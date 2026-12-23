package smt

import (
	"fmt"
	"math/big"
	"strings"
)

// SortKind classifies an SMT sort.
type SortKind int

const (
	SortBool SortKind = iota
	SortBV
	SortInt
)

// Sort represents the SMT type of an expression.
type Sort struct {
	Kind   SortKind
	Width  int  // bit width for SortBV (8, 16, 32, 64)
	Signed bool // signedness in Go for SortBV
}

func BoolSort() Sort { return Sort{Kind: SortBool} }
func IntSort() Sort  { return Sort{Kind: SortInt} }
func BVSort(width int, signed bool) Sort {
	return Sort{Kind: SortBV, Width: width, Signed: signed}
}

// SMT returns the SMT-LIB2 representation of the sort.
func (s Sort) SMT() string {
	switch s.Kind {
	case SortBool:
		return "Bool"
	case SortInt:
		return "Int"
	case SortBV:
		return fmt.Sprintf("(_ BitVec %d)", s.Width)
	default:
		panic(fmt.Sprintf("unknown sort kind %d", s.Kind))
	}
}

// Expr is an immutable SMT-LIB2 expression.
type Expr struct {
	sort    Sort
	smt     string
	isConst bool
	boolVal bool
	intVal  *big.Int // non-nil for constant BV or Int
}

func (e Expr) Sort() Sort    { return e.sort }
func (e Expr) SMT() string   { return e.smt }
func (e Expr) IsConst() bool { return e.isConst }

// Apply applies a declared function.
func Apply(fn string, sort Sort, args ...Expr) Expr {
	terms := make([]string, len(args))
	for i, a := range args {
		terms[i] = a.smt
	}
	return Expr{sort: sort, smt: "(" + fn + " " + strings.Join(terms, " ") + ")"}
}

// BoolConst returns a boolean constant expression.
func BoolConst(v bool) Expr {
	s := "false"
	if v {
		s = "true"
	}
	return Expr{sort: BoolSort(), smt: s, isConst: true, boolVal: v}
}

// BoolVal returns (val, true) if e is a constant boolean.
func (e Expr) BoolVal() (bool, bool) {
	if e.isConst && e.sort.Kind == SortBool {
		return e.boolVal, true
	}
	return false, false
}

// Var returns a symbolic variable reference.
func Var(name string, sort Sort) Expr {
	return Expr{sort: sort, smt: name}
}

// IntConst returns a constant integer expression (either BitVec or Int sort).
func IntConst(val *big.Int, sort Sort) Expr {
	v := new(big.Int).Set(val)
	switch sort.Kind {
	case SortInt:
		var s string
		if v.Sign() < 0 {
			s = fmt.Sprintf("(- %s)", new(big.Int).Neg(v).String())
		} else {
			s = v.String()
		}
		return Expr{sort: sort, smt: s, isConst: true, intVal: v}
	case SortBV:
		// Wrap value modulo 2^width into [0, 2^width - 1].
		mod := new(big.Int).Lsh(big.NewInt(1), uint(sort.Width))
		u := new(big.Int).Mod(v, mod)
		if u.Sign() < 0 {
			u.Add(u, mod)
		}
		hexDigits := sort.Width / 4
		s := fmt.Sprintf("#x%0*x", hexDigits, u)
		return Expr{sort: sort, smt: s, isConst: true, intVal: u}
	default:
		panic(fmt.Sprintf("IntConst on non-numeric sort %v", sort))
	}
}

// Int64Const is a convenience wrapper around IntConst.
func Int64Const(v int64, sort Sort) Expr {
	return IntConst(big.NewInt(v), sort)
}

// Not negates a boolean expression.
func Not(a Expr) Expr {
	if v, ok := a.BoolVal(); ok {
		return BoolConst(!v)
	}
	return Expr{sort: BoolSort(), smt: fmt.Sprintf("(not %s)", a.smt)}
}

// And builds a conjunction with constant folding.
func And(exprs ...Expr) Expr {
	var terms []string
	for _, e := range exprs {
		if v, ok := e.BoolVal(); ok {
			if !v {
				return BoolConst(false)
			}
			continue
		}
		terms = append(terms, e.smt)
	}
	switch len(terms) {
	case 0:
		return BoolConst(true)
	case 1:
		return Expr{sort: BoolSort(), smt: terms[0]}
	default:
		return Expr{sort: BoolSort(), smt: "(and " + strings.Join(terms, " ") + ")"}
	}
}

// Or builds a disjunction with constant folding.
func Or(exprs ...Expr) Expr {
	var terms []string
	for _, e := range exprs {
		if v, ok := e.BoolVal(); ok {
			if v {
				return BoolConst(true)
			}
			continue
		}
		terms = append(terms, e.smt)
	}
	switch len(terms) {
	case 0:
		return BoolConst(false)
	case 1:
		return Expr{sort: BoolSort(), smt: terms[0]}
	default:
		return Expr{sort: BoolSort(), smt: "(or " + strings.Join(terms, " ") + ")"}
	}
}

// Eq returns (= a b).
func Eq(a, b Expr) Expr {
	if a.smt == b.smt {
		return BoolConst(true)
	}
	if a.intVal != nil && b.intVal != nil {
		return BoolConst(a.intVal.Cmp(b.intVal) == 0)
	}
	if v, ok := a.BoolVal(); ok {
		if v {
			return b
		}
		return Not(b)
	}
	if v, ok := b.BoolVal(); ok {
		if v {
			return a
		}
		return Not(a)
	}
	return Expr{sort: BoolSort(), smt: fmt.Sprintf("(= %s %s)", a.smt, b.smt)}
}

// Neq returns the negation of Eq.
func Neq(a, b Expr) Expr { return Not(Eq(a, b)) }

// goVal returns the Go-level value of a numeric constant (sign-adjusted for signed BVs).
func (e Expr) goVal() (*big.Int, bool) {
	if e.intVal == nil {
		return nil, false
	}
	v := new(big.Int).Set(e.intVal)
	if e.sort.Kind == SortBV && e.sort.Signed && v.Bit(e.sort.Width-1) == 1 {
		v.Sub(v, new(big.Int).Lsh(big.NewInt(1), uint(e.sort.Width)))
	}
	return v, true
}

// Range returns the inclusive Go value range of a bitvector sort.
func (s Sort) Range() (lo, hi *big.Int) {
	one := big.NewInt(1)
	if s.Signed {
		hi = new(big.Int).Lsh(one, uint(s.Width-1))
		lo = new(big.Int).Neg(hi)
	} else {
		hi = new(big.Int).Lsh(one, uint(s.Width))
		lo = new(big.Int)
	}
	return lo, hi.Sub(hi, one)
}

// Fits reports whether v is representable in the sort.
func (s Sort) Fits(v int64) bool {
	if s.Kind != SortBV {
		return s.Kind == SortInt
	}
	lo, hi := s.Range()
	b := big.NewInt(v)
	return b.Cmp(lo) >= 0 && b.Cmp(hi) <= 0
}

func foldBinary(op string, a, b Expr) (Expr, bool) {
	x, ok1 := a.goVal()
	y, ok2 := b.goVal()
	if !ok1 || !ok2 {
		return Expr{}, false
	}
	num := func(v *big.Int) (Expr, bool) { return IntConst(v, a.sort), true }
	r := new(big.Int)
	switch op {
	case "+":
		return num(r.Add(x, y))
	case "-":
		return num(r.Sub(x, y))
	case "*":
		return num(r.Mul(x, y))
	case "<":
		return BoolConst(x.Cmp(y) < 0), true
	case "<=":
		return BoolConst(x.Cmp(y) <= 0), true
	case ">":
		return BoolConst(x.Cmp(y) > 0), true
	case ">=":
		return BoolConst(x.Cmp(y) >= 0), true
	case "/", "%":
		if y.Sign() == 0 {
			return Expr{}, false
		}
		if op == "/" {
			return num(r.Quo(x, y))
		}
		return num(r.Rem(x, y))
	}
	if a.sort.Kind != SortBV {
		return Expr{}, false
	}
	switch op {
	case "&":
		return num(r.And(x, y))
	case "|":
		return num(r.Or(x, y))
	case "^":
		return num(r.Xor(x, y))
	case "&^":
		return num(r.AndNot(x, y))
	case "<<", ">>":
		if y.Sign() < 0 {
			return Expr{}, false
		}
		n := uint(a.sort.Width)
		if y.Cmp(big.NewInt(int64(n))) < 0 {
			n = uint(y.Uint64())
		}
		if op == "<<" {
			return num(r.Lsh(x, n))
		}
		return num(r.Rsh(x, n))
	}
	return Expr{}, false
}

// shiftCount converts a non-negative count to dst's width, saturating at the
// width: plain truncation would turn uint8(x)<<256 into a shift by 0.
func shiftCount(n Expr, dst Sort) Expr {
	if n.sort.Width <= dst.Width {
		return CastBV(n, dst)
	}
	limit := Int64Const(int64(dst.Width), n.sort)
	tooBig := bvCmp(false, "bvuge", "bvuge", n, limit)
	if v, ok := n.goVal(); ok {
		tooBig = BoolConst(v.Cmp(big.NewInt(int64(dst.Width))) >= 0)
	}
	return Ite(tooBig, Int64Const(int64(dst.Width), dst), CastBV(n, dst))
}

// Ite returns (ite cond thenExpr elseExpr).
func Ite(cond, thenExpr, elseExpr Expr) Expr {
	if v, ok := cond.BoolVal(); ok {
		if v {
			return thenExpr
		}
		return elseExpr
	}
	if thenExpr.smt == elseExpr.smt {
		return thenExpr
	}
	return Expr{
		sort: thenExpr.sort,
		smt:  fmt.Sprintf("(ite %s %s %s)", cond.smt, thenExpr.smt, elseExpr.smt),
	}
}

// UnaryOp applies a Go unary operator (+, -, ^, !).
func UnaryOp(op string, a Expr) (Expr, error) {
	switch op {
	case "!":
		return Not(a), nil
	case "+":
		return a, nil
	case "-":
		if v, ok := a.goVal(); ok {
			return IntConst(v.Neg(v), a.sort), nil
		}
		switch a.sort.Kind {
		case SortInt:
			return Expr{sort: a.sort, smt: fmt.Sprintf("(- %s)", a.smt)}, nil
		case SortBV:
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvneg %s)", a.smt)}, nil
		}
	case "^":
		if a.sort.Kind == SortBV {
			if v, ok := a.goVal(); ok {
				return IntConst(v.Not(v), a.sort), nil
			}
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvnot %s)", a.smt)}, nil
		}
		return Expr{}, fmt.Errorf("bitwise complement ^ requires bitvector mode (disable -math-ints)")
	}
	return Expr{}, fmt.Errorf("unsupported unary operator %q on sort %v", op, a.sort)
}

// BinaryOp applies a Go binary operator on two expressions of matching sort.
func BinaryOp(op string, a, b Expr) (Expr, error) {
	if (op == "==" || op == "!=") && a.sort != b.sort {
		return Expr{}, fmt.Errorf("operator %q on mismatched sorts %v and %v", op, a.sort, b.sort)
	}
	switch op {
	case "&&":
		return And(a, b), nil
	case "||":
		return Or(a, b), nil
	case "==":
		return Eq(a, b), nil
	case "!=":
		return Neq(a, b), nil
	}

	if isShift := op == "<<" || op == ">>"; !isShift && a.sort != b.sort {
		return Expr{}, fmt.Errorf("operator %q on mismatched sorts %v and %v", op, a.sort, b.sort)
	}
	if e, ok := foldBinary(op, a, b); ok {
		return e, nil
	}

	if a.sort.Kind == SortInt {
		switch op {
		case "+":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(+ %s %s)", a.smt, b.smt)}, nil
		case "-":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(- %s %s)", a.smt, b.smt)}, nil
		case "*":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(* %s %s)", a.smt, b.smt)}, nil
		case "/":
			// Go truncates toward zero; SMT-LIB2 `div` is Euclidean.
			// For non-negative or general ints, define truncated division via ite.
			return intTruncDiv(a, b), nil
		case "%":
			// Go remainder satisfies a == (a/b)*b + a%b.
			q := intTruncDiv(a, b)
			return Expr{sort: a.sort, smt: fmt.Sprintf("(- %s (* %s %s))", a.smt, q.smt, b.smt)}, nil
		case "<", "<=", ">", ">=":
			return Expr{sort: BoolSort(), smt: fmt.Sprintf("(%s %s %s)", op, a.smt, b.smt)}, nil
		default:
			return Expr{}, fmt.Errorf("operator %q is not supported in -math-ints mode", op)
		}
	}

	if a.sort.Kind == SortBV {
		signed := a.sort.Signed
		switch op {
		case "+":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvadd %s %s)", a.smt, b.smt)}, nil
		case "-":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvsub %s %s)", a.smt, b.smt)}, nil
		case "*":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvmul %s %s)", a.smt, b.smt)}, nil
		case "/":
			if signed {
				return Expr{sort: a.sort, smt: fmt.Sprintf("(bvsdiv %s %s)", a.smt, b.smt)}, nil
			}
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvudiv %s %s)", a.smt, b.smt)}, nil
		case "%":
			if signed {
				return Expr{sort: a.sort, smt: fmt.Sprintf("(bvsrem %s %s)", a.smt, b.smt)}, nil
			}
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvurem %s %s)", a.smt, b.smt)}, nil
		case "&":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvand %s %s)", a.smt, b.smt)}, nil
		case "|":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvor %s %s)", a.smt, b.smt)}, nil
		case "^":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvxor %s %s)", a.smt, b.smt)}, nil
		case "&^":
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvand %s (bvnot %s))", a.smt, b.smt)}, nil
		case "<<":
			bCast := shiftCount(b, a.sort)
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvshl %s %s)", a.smt, bCast.smt)}, nil
		case ">>":
			bCast := shiftCount(b, a.sort)
			if signed {
				return Expr{sort: a.sort, smt: fmt.Sprintf("(bvashr %s %s)", a.smt, bCast.smt)}, nil
			}
			return Expr{sort: a.sort, smt: fmt.Sprintf("(bvlshr %s %s)", a.smt, bCast.smt)}, nil
		case "<":
			return bvCmp(signed, "bvslt", "bvult", a, b), nil
		case "<=":
			return bvCmp(signed, "bvsle", "bvule", a, b), nil
		case ">":
			return bvCmp(signed, "bvsgt", "bvugt", a, b), nil
		case ">=":
			return bvCmp(signed, "bvsge", "bvuge", a, b), nil
		}
	}

	return Expr{}, fmt.Errorf("unsupported binary operator %q on sort %v", op, a.sort)
}

func bvCmp(signed bool, sOp, uOp string, a, b Expr) Expr {
	op := uOp
	if signed {
		op = sOp
	}
	return Expr{sort: BoolSort(), smt: fmt.Sprintf("(%s %s %s)", op, a.smt, b.smt)}
}

func intTruncDiv(a, b Expr) Expr {
	zero := Int64Const(0, IntSort())
	// If a >= 0: if b > 0 then div(a,b) else -div(a,-b)
	// If a < 0:  if b > 0 then -div(-a,b) else div(-a,-b)
	aNeg := Expr{sort: IntSort(), smt: fmt.Sprintf("(- %s)", a.smt)}
	bNeg := Expr{sort: IntSort(), smt: fmt.Sprintf("(- %s)", b.smt)}
	posPos := Expr{sort: IntSort(), smt: fmt.Sprintf("(div %s %s)", a.smt, b.smt)}
	posNeg := Expr{sort: IntSort(), smt: fmt.Sprintf("(- (div %s %s))", a.smt, bNeg.smt)}
	negPos := Expr{sort: IntSort(), smt: fmt.Sprintf("(- (div %s %s))", aNeg.smt, b.smt)}
	negNeg := Expr{sort: IntSort(), smt: fmt.Sprintf("(div %s %s)", aNeg.smt, bNeg.smt)}
	aNonNeg := Expr{sort: BoolSort(), smt: fmt.Sprintf("(>= %s %s)", a.smt, zero.smt)}
	bPos := Expr{sort: BoolSort(), smt: fmt.Sprintf("(> %s %s)", b.smt, zero.smt)}
	return Ite(aNonNeg, Ite(bPos, posPos, posNeg), Ite(bPos, negPos, negNeg))
}

// CastBV converts a BitVec expression to dst sort (sign-extending, zero-extending,
// truncating, or reinterpreting signedness as Go integer conversions do).
func CastBV(e Expr, dst Sort) Expr {
	if e.sort.Kind != SortBV || dst.Kind != SortBV {
		e.sort = dst
		return e
	}
	if v, ok := e.goVal(); ok {
		return IntConst(v, dst)
	}
	if e.sort.Width == dst.Width {
		return Expr{sort: dst, smt: e.smt}
	}
	if e.sort.Width < dst.Width {
		diff := dst.Width - e.sort.Width
		if e.sort.Signed {
			return Expr{sort: dst, smt: fmt.Sprintf("((_ sign_extend %d) %s)", diff, e.smt)}
		}
		return Expr{sort: dst, smt: fmt.Sprintf("((_ zero_extend %d) %s)", diff, e.smt)}
	}
	return Expr{sort: dst, smt: fmt.Sprintf("((_ extract %d 0) %s)", dst.Width-1, e.smt)}
}

// NoOverflow returns a Bool expression that holds iff `a op b` does not overflow
// in Go's two's-complement / unsigned arithmetic.
func NoOverflow(op string, a, b Expr) (Expr, bool) {
	if a.sort.Kind != SortBV {
		return BoolConst(true), false
	}
	w := a.sort.Width
	if op == "/" {
		if !a.sort.Signed {
			return BoolConst(true), false
		}
		lo, _ := a.sort.Range()
		return Not(And(Eq(a, IntConst(lo, a.sort)), Eq(b, Int64Const(-1, b.sort)))), true
	}
	if a.sort.Signed {
		// Sign-extend to 2w bits and check that the result fits in signed w bits.
		wide := BVSort(w*2, true)
		aw := CastBV(a, wide)
		bw := CastBV(b, wide)
		var res Expr
		switch op {
		case "+":
			res = Expr{sort: wide, smt: fmt.Sprintf("(bvadd %s %s)", aw.smt, bw.smt)}
		case "-":
			res = Expr{sort: wide, smt: fmt.Sprintf("(bvsub %s %s)", aw.smt, bw.smt)}
		case "*":
			res = Expr{sort: wide, smt: fmt.Sprintf("(bvmul %s %s)", aw.smt, bw.smt)}
		default:
			return BoolConst(true), false
		}
		minVal := new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), uint(w-1)))
		maxVal := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(w-1)), big.NewInt(1))
		minE := IntConst(minVal, wide)
		maxE := IntConst(maxVal, wide)
		return And(
			bvCmp(true, "bvsge", "bvuge", res, minE),
			bvCmp(true, "bvsle", "bvule", res, maxE),
		), true
	}

	// Unsigned overflow check.
	wide := BVSort(w*2, false)
	aw := CastBV(a, wide)
	bw := CastBV(b, wide)
	var res Expr
	switch op {
	case "+":
		res = Expr{sort: wide, smt: fmt.Sprintf("(bvadd %s %s)", aw.smt, bw.smt)}
	case "-":
		// Unsigned underflow iff a < b.
		return bvCmp(false, "bvsge", "bvuge", a, b), true
	case "*":
		res = Expr{sort: wide, smt: fmt.Sprintf("(bvmul %s %s)", aw.smt, bw.smt)}
	default:
		return BoolConst(true), false
	}
	maxVal := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(w)), big.NewInt(1))
	maxE := IntConst(maxVal, wide)
	return bvCmp(false, "bvsle", "bvule", res, maxE), true
}
