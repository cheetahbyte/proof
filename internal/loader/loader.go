package loader

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/build"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"
)

// LoadedPackage contains the parsed AST, type information, and discovered
// Proof* functions for a single Go package (including its *_test.go files).
type LoadedPackage struct {
	Dir        string
	ImportPath string
	Name       string
	Fset       *token.FileSet
	Pkg        *types.Package
	Info       *types.Info
	Files      []*ast.File
	Proofs     []*ast.FuncDecl
	Funcs      map[*types.Func]*ast.FuncDecl
}

// ResolveDirs resolves Go package patterns (e.g. "./...", "./examples/budget")
// into deduplicated absolute directory paths.
func ResolveDirs(patterns []string, workDir string) ([]string, error) {
	if len(patterns) == 0 {
		patterns = []string{"."}
	}
	args := append([]string{"list", "-f", "{{.Dir}}"}, patterns...)
	cmd := exec.Command("go", args...)
	if workDir != "" {
		cmd.Dir = workDir
	}
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("go list %s: %w: %s", strings.Join(patterns, " "), err, strings.TrimSpace(stderr.String()))
	}
	seen := make(map[string]bool)
	var dirs []string
	for _, line := range strings.Split(stdout.String(), "\n") {
		d := strings.TrimSpace(line)
		if d == "" || seen[d] {
			continue
		}
		seen[d] = true
		dirs = append(dirs, d)
	}
	return dirs, nil
}

// LoadDir loads and type-checks all Go packages in dir (both the main package
// including internal *_test.go files, and any external *_test package).
func LoadDir(dir string) ([]*LoadedPackage, error) {
	absDir, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}

	entries, err := os.ReadDir(absDir)
	if err != nil {
		return nil, err
	}

	fset := token.NewFileSet()
	byPkg := make(map[string][]*ast.File)
	var pkgNames []string

	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") {
			continue
		}
		if match, err := build.Default.MatchFile(absDir, e.Name()); err != nil {
			return nil, fmt.Errorf("build constraints %s: %w", e.Name(), err)
		} else if !match {
			continue
		}
		fullPath := filepath.Join(absDir, e.Name())
		f, err := parser.ParseFile(fset, fullPath, nil, parser.ParseComments)
		if err != nil {
			return nil, fmt.Errorf("parse %s: %w", fullPath, err)
		}
		name := f.Name.Name
		if _, ok := byPkg[name]; !ok {
			pkgNames = append(pkgNames, name)
		}
		byPkg[name] = append(byPkg[name], f)
	}

	sort.Strings(pkgNames)
	// Ensure main package is checked before external _test package.
	sort.SliceStable(pkgNames, func(i, j int) bool {
		iTest := strings.HasSuffix(pkgNames[i], "_test")
		jTest := strings.HasSuffix(pkgNames[j], "_test")
		if iTest != jTest {
			return !iTest
		}
		return pkgNames[i] < pkgNames[j]
	})

	imp := newSourceImporter(fset, absDir)
	var result []*LoadedPackage

	for _, pkgName := range pkgNames {
		files := byPkg[pkgName]
		info := &types.Info{
			Types:      make(map[ast.Expr]types.TypeAndValue),
			Defs:       make(map[*ast.Ident]types.Object),
			Uses:       make(map[*ast.Ident]types.Object),
			Selections: make(map[*ast.SelectorExpr]*types.Selection),
			Implicits:  make(map[ast.Node]types.Object),
		}
		conf := &types.Config{
			Importer: imp,
			Sizes:    types.SizesFor("gc", "amd64"),
		}
		pkg, err := conf.Check(pkgName, fset, files, info)
		if err != nil {
			return nil, fmt.Errorf("typecheck %s (%s): %w", pkgName, absDir, err)
		}

		funcs := make(map[*types.Func]*ast.FuncDecl)
		// Include functions and type info from any source-imported packages so cross-package calls work.
		for fn, decl := range imp.funcs {
			funcs[fn] = decl
		}
		imp.mergeInfoInto(info)
		var proofs []*ast.FuncDecl
		for _, f := range files {
			for _, decl := range f.Decls {
				fn, ok := decl.(*ast.FuncDecl)
				if !ok || fn.Body == nil {
					continue
				}
				if obj, ok := info.Defs[fn.Name].(*types.Func); ok {
					funcs[obj] = fn
				}
				if fn.Recv == nil && isProofName(fn.Name.Name) {
					proofs = append(proofs, fn)
				}
			}
		}

		result = append(result, &LoadedPackage{
			Dir:        absDir,
			ImportPath: pkgName,
			Name:       pkgName,
			Fset:       fset,
			Pkg:        pkg,
			Info:       info,
			Files:      files,
			Proofs:     proofs,
			Funcs:      funcs,
		})
	}

	return result, nil
}

// isProofName applies the go test naming rule: "Proof" not followed by a lowercase letter.
func isProofName(name string) bool {
	rest, ok := strings.CutPrefix(name, "Proof")
	r, _ := utf8.DecodeRuneInString(rest)
	return ok && !unicode.IsLower(r)
}

// sourceImporter resolves imported packages via go/importer.Default() for
// standard library packages and falls back to `go list -json` + source
// type-checking for local module packages.
type sourceImporter struct {
	fset    *token.FileSet
	workDir string
	std     types.Importer
	cache   map[string]*types.Package
	funcs   map[*types.Func]*ast.FuncDecl
	infos   []*types.Info
}

func newSourceImporter(fset *token.FileSet, workDir string) *sourceImporter {
	return &sourceImporter{
		fset:    fset,
		workDir: workDir,
		std:     importer.Default(),
		cache:   make(map[string]*types.Package),
		funcs:   make(map[*types.Func]*ast.FuncDecl),
	}
}

func (s *sourceImporter) mergeInfoInto(dst *types.Info) {
	for _, src := range s.infos {
		for k, v := range src.Types {
			dst.Types[k] = v
		}
		for k, v := range src.Defs {
			dst.Defs[k] = v
		}
		for k, v := range src.Uses {
			dst.Uses[k] = v
		}
		for k, v := range src.Selections {
			dst.Selections[k] = v
		}
		for k, v := range src.Implicits {
			dst.Implicits[k] = v
		}
	}
}

type goListPkg struct {
	Dir        string   `json:"Dir"`
	ImportPath string   `json:"ImportPath"`
	Name       string   `json:"Name"`
	GoFiles    []string `json:"GoFiles"`
}

func (s *sourceImporter) Import(path string) (*types.Package, error) {
	if pkg, ok := s.cache[path]; ok {
		return pkg, nil
	}
	if pkg, err := s.std.Import(path); err == nil {
		s.cache[path] = pkg
		return pkg, nil
	}

	cmd := exec.Command("go", "list", "-json", path)
	cmd.Dir = s.workDir
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("import %q: go list failed: %w: %s", path, err, strings.TrimSpace(stderr.String()))
	}

	var meta goListPkg
	if err := json.Unmarshal(stdout.Bytes(), &meta); err != nil {
		return nil, fmt.Errorf("import %q: decode go list: %w", path, err)
	}

	var files []*ast.File
	for _, name := range meta.GoFiles {
		full := filepath.Join(meta.Dir, name)
		f, err := parser.ParseFile(s.fset, full, nil, 0)
		if err != nil {
			return nil, fmt.Errorf("import %q: parse %s: %w", path, full, err)
		}
		files = append(files, f)
	}

	info := &types.Info{
		Types:      make(map[ast.Expr]types.TypeAndValue),
		Defs:       make(map[*ast.Ident]types.Object),
		Uses:       make(map[*ast.Ident]types.Object),
		Selections: make(map[*ast.SelectorExpr]*types.Selection),
		Implicits:  make(map[ast.Node]types.Object),
	}
	conf := &types.Config{
		Importer: s,
		Sizes:    types.SizesFor("gc", "amd64"),
	}
	pkg, err := conf.Check(meta.ImportPath, s.fset, files, info)
	if err != nil {
		return nil, fmt.Errorf("import %q: typecheck: %w", path, err)
	}
	s.cache[path] = pkg
	s.infos = append(s.infos, info)
	for _, f := range files {
		for _, decl := range f.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && fn.Body != nil {
				if obj, ok := info.Defs[fn.Name].(*types.Func); ok {
					s.funcs[obj] = fn
				}
			}
		}
	}
	return pkg, nil
}
