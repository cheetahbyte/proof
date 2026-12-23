package verifier

import (
	"strings"
	"testing"
	"unicode/utf8"
)

// The solver relies on these facts, so check them exhaustively on short
// strings over bytes that exercise whitespace, multi-byte and invalid UTF-8.
func TestStringAxioms(t *testing.T) {
	alphabet := []string{" ", "\n", "a", "Z", "\u00a0", "\u2003", "İ", "ß", "\xff", "\xc2", "\xa0", "\x85", "\xe2\x80"}
	samples := []string{""}
	for start, n := 0, 0; n < 4; n++ {
		end := len(samples)
		for _, s := range samples[start:end] {
			for _, a := range alphabet {
				samples = append(samples, s+a)
			}
		}
		start = end
	}
	for _, s := range samples {
		trim := strings.TrimSpace(s)
		ok := strings.TrimSpace(trim) == trim &&
			len(trim) <= len(s) &&
			(!utf8.ValidString(s) || utf8.ValidString(trim)) &&
			(trim != "" || utf8.ValidString(s)) &&
			(strings.ToLower(s) == "") == (s == "") &&
			(strings.ToUpper(s) == "") == (s == "")
		if !ok {
			t.Fatalf("axiom violated for %q", s)
		}
	}
}

func TestWrapVerbs(t *testing.T) {
	for format, want := range map[string]int{"%w": 0, "%d%% %+v: %w": 2, "%-5.2f %w": 1} {
		if got, _, err := wrapVerbs(format); err != nil || len(got) != 1 || got[0] != want {
			t.Errorf("wrapVerbs(%q) = %v, %v", format, got, err)
		}
	}
	for _, format := range []string{"%[1]w", "%*d %w", "%"} {
		if _, _, err := wrapVerbs(format); err == nil {
			t.Errorf("wrapVerbs(%q) should be rejected", format)
		}
	}
}
