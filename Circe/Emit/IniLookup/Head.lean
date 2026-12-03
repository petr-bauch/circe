/- Part: slice header + entry names (split from `Circe.Emit.IniLookup`, line budget;
`Circe.Emit.IniLookup` re-exports this part). -/
import Circe.Emit.View
import Circe.Emit.VecMismatch


/-! Pillar-5 slice 1: INI-like config query over a read-only
`std::string_view` (`ini_lookup`): the string-kit parse core.

The exemplar scans one text view with a flat single-`while`
char state machine (no nested loops): line starts skip
whitespace, `#`/`;` open comments, `[c]` sets the current
section, `k=d` records a single-char key with a single-digit
value, and anything else aborts loudly (`std::abort`, the new
loud-abort skeleton fusing to `.fail`). The first pair matching
the wanted section + key returns its value at once (the
`vec_find` early-return precedent); exhaustion returns `dflt`.
A final line without a trailing newline is validated by the
epilogue (pending openers abort exactly like their
newline-terminated malformed siblings).

New surface (E0 probe): no new `CExpr` — `viewLen`/`viewAt`
cover the `size()`/`at()` leaves, `ult`/`ueq`/`uadd` cover the
guard, dispatch, and cursor. New kinds: the `size` leaf
(`.viewLen` read, name-disambiguated from the `end` leaf),
the checked `at()` leaf (fused guard + read, the vector-`at`
precedent in one def), and the entry. The oracle is
line-structured (split → classify → ordered fold) while the
forward mirrors the char machine: genuinely independent. -/

/-- `string_view::size` mangled name (as captured). -/
def viewSizeName : String :=
  "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE4sizeEv"

/-- `string_view::at` mangled name (as captured). -/
def viewAtName : String :=
  "_ZNKSt17basic_string_viewIcSt11char_traitsIcEE2atEm"

/-- Entry name (mangled, as captured). -/
def iniLookupName : String :=
  "_Z10ini_lookupSt17basic_string_viewIcSt11char_traitsIcEES2_S2_i"

