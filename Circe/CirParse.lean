/-
Circe.CirParse — structural CIR parser (Step 1 of the robustness plan).

The old front end (`Circe.Parser`) finds `cir.func` signatures with
substring search and keeps bodies as raw text. This module parses the
same text into `Circe.CirAST`: function boundaries, SSA binders, op
names, and nested regions, via a small tokenizer plus a
fuel-bounded recursive-descent parser. It rejects unknown ops loudly
with name + line (`opVocab` is the Step-1 vocabulary, inventoried from
`tests/cir/*.cir`).

Scope notes (deliberate, all loud on violation):
- Op heads never span lines in CIRGen output (verified: no continuation
  lines across the corpus); a head that does is a parse error, not a
  silent misread. Regions span lines freely.
- `{...}` after an op head is a nested region iff its contents parse
  as ops (possibly empty); otherwise it is an attribute dictionary
  kept in the head for the normaliser to sort.
- Trailing `loc(...)` is dropped (normaliser erasure is the point).
-/
import Circe.CirAST

namespace CirParse

/-- Statement-position op vocabulary (inventoried from `tests/cir/*.cir`,
    plus `cir.try` which the old gate names explicitly in its
    out-of-subset rejection; `cir.func` / `cir.global` are module-level
    only). Anything else at statement position is a loud parse error. -/
def opVocab : List String :=
  ["cir.load", "cir.store", "cir.const", "cir.alloca", "cir.call",
   "cir.get_member", "cir.return", "cir.base_class_addr", "cir.scope",
   "cir.cmp", "cir.cast", "cir.if", "cir.get_element", "cir.add",
   "cir.yield", "cir.ptr_stride", "cir.condition", "cir.shift",
   "cir.get_global", "cir.sub", "cir.ptr_diff", "cir.while", "cir.xor",
   "cir.inc", "cir.for", "cir.or", "cir.ternary", "cir.mul", "cir.copy",
   "cir.case", "cir.minus", "cir.div", "cir.rem", "cir.break", "cir.trap",
   "cir.switch", "cir.and", "cir.derived_class_addr", "cir.dec",
   "cir.do", "cir.continue", "cir.cleanup.scope", "cir.libc.memmove",
   "cir.try", "cir.not"]

/-- Dotted CIR name (`cir.load`, `cir.cleanup.scope`). -/
def isOpName (s : String) : Bool :=
  s.length > 4 && (s.toList.take 4 == "cir.".toList)

/-! ## Tokenizer -/

/-- Identifier characters (SSA, symbols, dotted names, integers). -/
def isTokChar : Char → Bool
  | c => c.isAlphanum || c == '_' || c == '.' || c == '$' || c == '-'

/-- Take an identifier off the front. -/
def takeIdent : List Char → List Char
  | [] => []
  | c :: cs => if isTokChar c then c :: takeIdent cs else []

/-- Take a `"..."` literal body (a backslash quotes the next char
    defensively). Returns the literal and the chars after the closing
    quote. -/
def takeStr : List Char → String × List Char
  | [] => ("", [])
  | '"' :: cs => ("", cs)
  | '\\' :: c :: cs => let (t, r) := takeStr cs; ("\\" ++ String.ofList [c] ++ t, r)
  | c :: cs => let (t, r) := takeStr cs; (String.ofList [c] ++ t, r)

/-- Tokenize one line (1-based `line`); `//` starts a comment.
    Fuel-bounded: identifier tails are dropped lengths, not subterms. -/
def tokenizeLine (line : Nat) (s : String) : List (CirTok × Nat) :=
  go s.toList.length s.toList
where go : Nat → List Char → List (CirTok × Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, ' ' :: cs => go f cs
  | f + 1, '\t' :: cs => go f cs
  | f + 1, '\r' :: cs => go f cs
  | _ + 1, '/' :: '/' :: _ => []
  | f + 1, '%' :: cs =>
    let n := takeIdent cs; (CirTok.pct (String.ofList n), line) :: go f (cs.drop n.length)
  | f + 1, '@' :: cs =>
    let n := takeIdent cs; (CirTok.at (String.ofList n), line) :: go f (cs.drop n.length)
  | f + 1, '^' :: cs =>
    let n := takeIdent cs; (CirTok.caret (String.ofList n), line) :: go f (cs.drop n.length)
  | f + 1, '#' :: cs =>
    let n := takeIdent cs; (CirTok.hash (String.ofList n), line) :: go f (cs.drop n.length)
  | f + 1, '!' :: cs =>
    let n := takeIdent cs; (CirTok.bang (String.ofList n), line) :: go f (cs.drop n.length)
  | f + 1, '"' :: cs =>
    match takeStr cs with
    | (lit, rest) => (CirTok.str lit, line) :: go f rest
  | f + 1, '(' :: cs => (CirTok.openP, line) :: go f cs
  | f + 1, ')' :: cs => (CirTok.closeP, line) :: go f cs
  | f + 1, '[' :: cs => (CirTok.openB, line) :: go f cs
  | f + 1, ']' :: cs => (CirTok.closeB, line) :: go f cs
  | f + 1, '{' :: cs => (CirTok.openBr, line) :: go f cs
  | f + 1, '}' :: cs => (CirTok.closeBr, line) :: go f cs
  | f + 1, '<' :: cs => (CirTok.openA, line) :: go f cs
  | f + 1, '>' :: cs => (CirTok.closeA, line) :: go f cs
  | f + 1, ',' :: cs => (CirTok.comma, line) :: go f cs
  | f + 1, ':' :: cs => (CirTok.colon, line) :: go f cs
  | f + 1, '=' :: cs => (CirTok.equals, line) :: go f cs
  | f + 1, '-' :: '>' :: cs => (CirTok.arrow, line) :: go f cs
  | f + 1, c :: cs =>
    if isTokChar c then
      let n := takeIdent (c :: cs); (CirTok.word (String.ofList n), line) :: go f ((c :: cs).drop n.length)
    else go f cs

/-- Tokenize whole text; each token carries its 1-based line. -/
def tokenize (text : String) : List (CirTok × Nat) :=
  let lines := text.splitOn "\n"
  (List.range lines.length).flatMap fun i =>
    tokenizeLine (i + 1) (lines.getD i "")

/-! ## Canonical rendering (heads are stored canonical, not verbatim) -/

/-- Render one token. -/
def renderTok : CirTok → String
  | .pct s => "%" ++ s | .at s => "@" ++ s | .caret s => "^" ++ s
  | .hash s => "#" ++ s | .bang s => "!" ++ s
  | .word s => s | .str s => "\"" ++ s ++ "\""
  | .openP => "(" | .closeP => ")"
  | .openB => "[" | .closeB => "]"
  | .openBr => "{" | .closeBr => "}"
  | .openA => "<" | .closeA => ">"
  | .comma => "," | .colon => ":" | .equals => "=" | .arrow => "->"

/-- Separator between two adjacent tokens: glued exactly where CIR
    surface text glues (prefixes, brackets, `, `/`: `), spaced
    elsewhere — so canonical rendering matches the checked-in text on
    every observed spelling. -/
def needsSpace : CirTok → CirTok → Bool
  | .bang _, _ | .hash _, _ | .pct _, _ | .at _, _ | .caret _, _ => false
  | .colon, .openP | .colon, .openB | .colon, .openA => true
  | _, .openP | _, .openB | _, .openA => false
  | _, .closeP | _, .closeB | _, .closeBr | _, .closeA => false
  | _, .comma | _, .colon => false
  | .openP, _ | .openB, _ | .openA, _ | .openBr, _ => false
  | _, _ => true

/-- Render tokens with canonical separation. -/
def renderToks (ts : List CirTok) : String :=
  match ts with
  | [] => ""
  | t :: rest =>
    (rest.foldl (fun (acc, prev) u =>
      ((if needsSpace prev u then acc ++ " " else acc) ++ renderTok u, u))
      (renderTok t, t)).1

/-- Render one head clause. -/
def renderClause : HeadClause → String
  | .tok t => renderToks [t]
  | .dict es => "{" ++ ", ".intercalate (es.map renderToks) ++ "}"

/-- First/last token of a clause (dicts act bracketed) for spacing. -/
def clauseFirst : HeadClause → CirTok
  | .tok t => t
  | .dict _ => .openBr
/-- Last token of a clause (dicts act bracketed) for spacing. -/
def clauseLast : HeadClause → CirTok
  | .tok t => t
  | .dict _ => .closeBr

/-- Render a head clause list with canonical separation. -/
def renderHead : List HeadClause → String
  | [] => ""
  | c :: cs =>
    (cs.foldl (fun (acc, prev) cl =>
      ((if needsSpace prev (clauseFirst cl) then acc ++ " " else acc) ++
        renderClause cl, clauseLast cl))
      (renderClause c, clauseLast c)).1

/-! ## Balanced groups -/

/-- Matching closer. -/
def closerOf : CirTok → Option CirTok
  | .openP => some .closeP | .openB => some .closeB
  | .openBr => some .closeBr | .openA => some .closeA
  | _ => none

/-- Is this token any group closer? -/
def isCloserTok : CirTok → Bool
  | .closeP | .closeB | .closeBr | .closeA => true
  | _ => false

/-- Is this token any group opener? -/
def isOpenerTok : CirTok → Bool
  | .openP | .openB | .openBr | .openA => true
  | _ => false

/-- Take a balanced group: `open` is already consumed. Returns the
    inner tokens (verbatim, nested groups included) and the rest after
    the matching closer. `fuel` bounds the token budget; unbalanced
    input fails loudly. -/
def takeBalanced : Nat → CirTok → List (CirTok × Nat) →
    Option (List (CirTok × Nat) × List (CirTok × Nat))
  | 0, _, _ => none
  | f + 1, opener, toks =>
    match closerOf opener with
    | none => none
    | some c => go f c 0 [] toks
where go : Nat → CirTok → Nat → List (CirTok × Nat) → List (CirTok × Nat) →
    Option (List (CirTok × Nat) × List (CirTok × Nat))
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => none
  | f + 1, c, d, acc, (t, ln) :: rest =>
    if isOpenerTok t then go f c (d + 1) ((t, ln) :: acc) rest
    else if isCloserTok t then
      if d == 0 then
        if t == c then some (acc.reverse, rest) else none
      else go f c (d - 1) ((t, ln) :: acc) rest
    else go f c d ((t, ln) :: acc) rest

/-! ## Region and op parsing (all fuel-bounded by token count) -/

/-- Split tokens at top-level commas (nesting-aware). -/
def splitTopToks : Nat → List (CirTok × Nat) → List (CirTok × Nat) →
    List (List (CirTok × Nat)) → Nat →
    Option (List (List (CirTok × Nat)))
  | 0, _, _, _, _ => none
  | _ + 1, [], cur, acc, _ => some (acc ++ [cur.reverse])
  | f + 1, (t, ln) :: rest, cur, acc, d =>
    if t == .comma && d == 0 then
      splitTopToks f rest [] (acc ++ [cur.reverse]) 0
    else if isOpenerTok t then
      splitTopToks f rest ((t, ln) :: cur) acc (d + 1)
    else if isCloserTok t then
      if d == 0 then none
      else splitTopToks f rest ((t, ln) :: cur) acc (d - 1)
    else splitTopToks f rest ((t, ln) :: cur) acc d

/-- Could these tokens start an op statement? `%x =`, `^x`, or a
    `cir.` word. -/
def startsOp : List (CirTok × Nat) → Bool
  | ((.pct _, _) :: (.equals, _) :: _) => true
  | ((.caret _, _) :: _) => true
  | ((.word w, _) :: _) => isOpName w
  | _ => false

/-- Render bare tokens (no line info) for messages. -/
def renderToksLn (ts : List (CirTok × Nat)) : String :=
  renderToks (ts.map (·.1))

/-- After a `:` in a head: same-line words then `{` form a region kind.
    Returns the kind and the rest (starting at `{`); `""` kind means
    the `:` is directly followed by `{`. -/
def takeKind (hl : Nat) : List (CirTok × Nat) →
    Option (String × List (CirTok × Nat))
  | [] => none
  | ((.word w, ln) :: rest) =>
    if ln != hl then none
    else match takeKind hl rest with
    | none => none
    | some (ks, after) =>
      some (if ks == "" then w else w ++ " " ++ ks, after)
  | ((.openBr, ln) :: rest) =>
    if ln != hl then none else some ("", (.openBr, ln) :: rest)
  | _ => none

/-- Drop a `loop_id` / `loop_hints` payload: same-line words and
    groups up to (but not including) `loc`, an op start, a region
    close, or end of line. The normaliser erases these pins; the
    parser must still consume them so regions close cleanly. -/
def dropHintPayload : Nat → Nat → List (CirTok × Nat) →
    Option (List (CirTok × Nat))
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | f + 1, ln, ((t, ll) :: rest) =>
    if ll != ln then some ((t, ll) :: rest)
    else if isOpenerTok t then
      match takeBalanced f t rest with
      | none => none
      | some (_, after) => dropHintPayload f ln after
    else match t with
    | .word w =>
      if w == "loc" || isOpName w || w == "cir.func" || w == "cir.global" then
        some ((t, ll) :: rest)
      else dropHintPayload f ln rest
    | _ => some ((t, ll) :: rest)

/-- Line of the closer of a just-consumed balanced group: `rest`
    is the stream the group was taken from, `inner` its contents, so
    dropping `inner` lands on the closer. -/
def closerLine (rest inner : List (CirTok × Nat)) : Option Nat :=
  match rest.drop inner.length with
  | ((_, ln) :: _) => some ln
  | [] => none

/-- Same-line words then `{`: the next region's kind. -/
def takeKindSameLine (ln : Nat) : List (CirTok × Nat) →
    Option (String × List (CirTok × Nat))
  | [] => none
  | ((.word w, wln) :: rest) =>
    if wln != ln then none
    else match takeKindSameLine ln rest with
    | none => none
    | some (ks, after) =>
      some (if ks == "" then w else w ++ " " ++ ks, after)
  | ((.openBr, bln) :: rest) =>
    if bln != ln then none else some ("", (.openBr, bln) :: rest)
  | _ => none

mutual
/-- Extract inline region operands from a head group's inner tokens
    (e.g. `cir.ternary`'s `true {…}, false {…}`). `{…}` subgroups that
    parse as regions are removed and returned (kind = preceding bare
    word, else `""`); anything else — attribute dicts — is kept
    verbatim. -/
def extractInlineRegions : Nat → List (CirTok × Nat) →
    Except String (List (CirTok × Nat) × List CirRegion)
  | 0, _ => .error "cir-parse: fuel exhausted extracting regions"
  | f + 1, toks => extractInlineGo f toks 0 [] []
termination_by f _ => f

/-- Worker for `extractInlineRegions`: walk group-inner tokens,
    lifting region-shaped `{…}` subgroups out. -/
def extractInlineGo : Nat → List (CirTok × Nat) → Nat →
    List (CirTok × Nat) → List CirRegion →
    Except String (List (CirTok × Nat) × List CirRegion)
  | 0, _, _, _, _ => .error "cir-parse: fuel exhausted extracting regions"
  | _ + 1, [], _, kept, regs => .ok (kept.reverse, regs.reverse)
  | f + 1, ((t, ln) :: rest), d, kept, regs =>
    if t == .openBr && d == 0 then
      match takeBalanced f t rest with
      | none => .error ("cir-parse: unbalanced '{' at line " ++ toString ln)
      | some (inner, after) =>
        match parseRegionFull f inner with
        | none =>
          match closerOf t with
          | none => .error "cir-parse: impossible closer"
          | some c =>
            extractInlineGo f after d
              ([(c, ln)] ++ inner.reverse ++ (t, ln) :: kept) regs
        | some (labs, ops) =>
          let kind := match kept with
            | ((.word w, _) :: _) => w
            | _ => ""
          extractInlineGo f after d kept (⟨kind, labs, ops⟩ :: regs)
    else if isOpenerTok t then
      extractInlineGo f rest (d + 1) ((t, ln) :: kept) regs
    else if isCloserTok t then
      extractInlineGo f rest (d - 1) ((t, ln) :: kept) regs
    else extractInlineGo f rest d ((t, ln) :: kept) regs
termination_by f _ _ _ _ => f

/-- Consume a balanced group in a head, extracting any inline region
    operands it contains. Returns the flattened group tokens (regions
    removed), the extracted regions in order, and the rest. -/
def consumeHeadGroup : Nat → CirTok → List (CirTok × Nat) →
    Except String (List CirTok × List CirRegion × Nat × List (CirTok × Nat))
  | 0, _, _ => .error "cir-parse: fuel exhausted in head"
  | f + 1, opener, rest =>
    match takeBalanced f opener rest with
    | none => .error "cir-parse: unbalanced group in head"
    | some (inner, after) =>
      match extractInlineRegions f inner with
      | .error e => .error e
      | .ok (kept, regs) =>
        match closerOf opener, closerLine rest inner with
        | some c, some closeLn => .ok ([opener] ++ kept.map (·.1) ++ [c], regs, closeLn, after)
        | _, _ => .error "cir-parse: impossible closer"
termination_by f _ _ => f

/-- Parse one op; returns the op and remaining tokens. -/
def parseOp : Nat → List (CirTok × Nat) →
    Except String (CirOp × List (CirTok × Nat))
  | 0, _ => .error "cir-parse: fuel exhausted in op"
  | _ + 1, [] => .error "cir-parse: unexpected end of input in op"
  | f + 1, toks =>
    let (res, t1) := match toks with
      | ((.pct s, _) :: (.equals, _) :: rest) => (some s, rest)
      | _ => (none, toks)
    match t1 with
    | ((.word w, wln) :: t2) =>
      if !isOpName w then
        .error s!"cir-parse: expected op name at line {wln}, found '{w}'"
      else if !opVocab.contains w then
        .error s!"cir-parse: unknown op '{w}' at line {wln} (Step-1 vocabulary; see CirParse.opVocab)"
      else match parseHead f t2 [] wln with
      | .error e => .error e
      | .ok (head, kind0, extraRegs, t3) =>
        match parseRegions f t3 kind0 with
        | .error e => .error e
        | .ok (regions, t4) =>
          .ok (⟨res, w, wln, head, extraRegs ++ regions⟩, t4)
    | ((t, tln) :: _) =>
      .error s!"cir-parse: expected op name at line {tln}, found '{renderTok t}'"
    | [] => .error "cir-parse: unexpected end of input in op head"
termination_by f _ => f

/-- Parse head clauses starting on `headLine`. A head continues
    while tokens stay on the current line `cur` (initially the head
    line); consuming a multi-line group advances `cur` to the closer's
    line, so `cir.ternary`'s trailing `: (…) -> …` still belongs to the
    head. Stops at a region-`{`, a line change, or a region-closing
    `}`. Returns the head, the pending region kind (`: kind` prefix,
    possibly empty), the inline regions extracted from head groups (in
    order, after `acc`), and the rest. -/
def parseHead : Nat → List (CirTok × Nat) → List CirRegion → Nat →
    Except String (List HeadClause × String × List CirRegion × List (CirTok × Nat))
  | 0, _, _, _ => .error "cir-parse: fuel exhausted in head"
  | _ + 1, [], acc, _ => .ok ([], "", acc, [])
  | f + 1, ((t, ln) :: rest), acc, cur =>
    if t == .closeBr then .ok ([], "", acc, (t, ln) :: rest)
    else if ln != cur then .ok ([], "", acc, (t, ln) :: rest)
    else match t with
    | .openBr =>
      match takeBalanced f .openBr rest with
      | none => .error ("cir-parse: unbalanced '{}' at line " ++ toString ln)
      | some (inner, after) =>
        match parseRegionFull f inner with
        | some (labs, ops) =>
          -- Attach the region directly: handing the `{` back for
          -- `parseRegions` to re-parse would traverse it again, which
          -- is exponential in nesting depth (each level re-parses its
          -- children). Continuation (`else`, kinds, `loc`) still parses
          -- from `after`.
          .ok ([], "", acc ++ [⟨"", labs, ops⟩], after)
        | none =>
          -- Attribute dictionary: keep entry form in the head.
          match splitTopToks f inner [] [] 0 with
          | none => .error s!"cir-parse: unbalanced dict at line {ln}"
          | some es => match closerLine rest inner with
            | none => .error "cir-parse: impossible closer"
            | some closeLn => match parseHead f after acc closeLn with
              | .error e => .error e
              | .ok (h, k, regs, r) =>
                .ok (.dict (es.map (·.map (·.1))) :: h, k, regs, r)
    | .colon =>
      -- `: kind {` opens a kinded region; otherwise an ordinary clause.
      match takeKind cur rest with
      | some (k, after) =>
        if k == "" then .ok ([], "", acc, after) else .ok ([], k, acc, after)
      | none => match parseHead f rest acc cur with
        | .error e => .error e
        | .ok (h, k, regs, r) => .ok (.tok t :: h, k, regs, r)
    | .word w =>
      if w == "loc" then
        match rest with
        | ((.openP, _) :: rest2) =>
          match takeBalanced f .openP rest2 with
          | none => .error s!"cir-parse: unbalanced 'loc(' at line {ln}"
          | some (inner, after) =>
            match closerLine rest2 inner with
            | none => parseHead f after acc cur
            | some closeLn => parseHead f after acc closeLn
        | _ => match parseHead f rest acc cur with
          | .error e => .error e
          | .ok (h, k, regs, r) => .ok (.tok t :: h, k, regs, r)
      else if isOpenerTok t then match consumeHeadGroup f t rest with
      | .error e => .error s!"{e} (head line {ln})"
      | .ok (ts, regs1, closeLn, after) =>
        match parseHead f after (acc ++ regs1) closeLn with
        | .error e => .error e
        | .ok (h, k, regs, r) =>
          .ok (ts.foldr (fun x ac => .tok x :: ac) h, k, regs, r)
      else match parseHead f rest acc cur with
      | .error e => .error e
      | .ok (h, k, regs, r) => .ok (.tok t :: h, k, regs, r)
    | _ =>
      if isOpenerTok t then match consumeHeadGroup f t rest with
      | .error e => .error s!"{e} (head line {ln})"
      | .ok (ts, regs1, closeLn, after) =>
        match parseHead f after (acc ++ regs1) closeLn with
        | .error e => .error e
        | .ok (h, k, regs, r) =>
          .ok (ts.foldr (fun x ac => .tok x :: ac) h, k, regs, r)
      else match parseHead f rest acc cur with
      | .error e => .error e
      | .ok (h, k, regs, r) => .ok (.tok t :: h, k, regs, r)
termination_by f _ _ _ => f

/-- Parse trailing regions after a head. `kind0` is a `: kind` prefix
    from the head. After each region, same-line words name the next
    region kind; `loc(...)` ends the op; anything else ends the op. -/
def parseRegions : Nat → List (CirTok × Nat) → String →
    Except String (List CirRegion × List (CirTok × Nat))
  | 0, _, _ => .error "cir-parse: fuel exhausted in regions"
  | _ + 1, [], _ => .ok ([], [])
  | f + 1, ((t, ln) :: rest), k =>
    match t with
    | .openBr =>
      match takeBalanced f .openBr rest with
      | none => .error ("cir-parse: unbalanced '{}' at line " ++ toString ln)
      | some (inner, after) =>
        match parseRegionFull f inner with
        | none =>
          .error ("cir-parse: '{' at line " ++ toString ln ++ " is neither a region nor a dict")
        | some (labs, ops) => match parseRegions f after "" with
          | .error e => .error e
          | .ok (rs, r2) => .ok (⟨k, labs, ops⟩ :: rs, r2)
    | .closeBr => .ok ([], (t, ln) :: rest)
    | .word w =>
      if w == "loc" then
        match rest with
        | ((.openP, _) :: rest2) =>
          match takeBalanced f .openP rest2 with
          | none => .error s!"cir-parse: unbalanced 'loc(' at line {ln}"
          | some (_, after) => parseRegions f after ""
        | _ => .ok ([], (t, ln) :: rest)
      else if isOpName w || w == "cir.func" || w == "cir.global" then
        .ok ([], (t, ln) :: rest)
      else if w == "loop_id" || w == "loop_hints" then
        match dropHintPayload f ln rest with
        | none => .error s!"cir-parse: unbalanced loop hint at line {ln}"
        | some after => parseRegions f after ""
      else
        match takeKindSameLine ln rest with
        | some (k2, after) =>
          parseRegions f after (if k == "" then k2 else k ++ " " ++ k2)
        | none => .ok ([], (t, ln) :: rest)
    | _ => .ok ([], (t, ln) :: rest)
termination_by f _ _ => f

/-- Parse ops plus labels; returns leftovers for full-consumption checks. -/
def parseOps : Nat → List (CirTok × Nat) → List CirOp → List String →
    Except String (List CirOp × List String × List (CirTok × Nat))
  | 0, _, _, _ => .error "cir-parse: fuel exhausted in region"
  | _ + 1, [], ops, labs => .ok (ops.reverse, labs.reverse, [])
  | f + 1, ((.caret s, _) :: (.colon, _) :: rest), ops, labs =>
    parseOps f rest ops (s :: labs)
  | _ + 1, ((.closeBr, _) :: _), _, _ =>
    .error "cir-parse: stray '}' in region"
  | f + 1, toks, ops, labs =>
    if !startsOp toks then
      .ok (ops.reverse, labs.reverse, toks)
    else match parseOp f toks with
    | .error e => .error e
    | .ok (op, rest) => parseOps f rest (op :: ops) labs
termination_by f _ _ _ => f
/-- Parse region contents: labels plus ops, consuming everything.
    Dict-shaped contents fail, so the caller falls back to dict. -/
def parseRegionFull : Nat → List (CirTok × Nat) →
    Option (List String × List CirOp)
  | 0, _ => none
  | f + 1, toks => match parseOps f toks [] [] with
    | .ok (ops, labs, []) => some (labs, ops)
    | _ => none
termination_by f _ => f

end



/-! ## Signatures and modules -/

/-- Attached `<...>` / `(...)` / `[...]` groups after a type name. -/
def takeTypeGroups : Nat → List (CirTok × Nat) → List CirTok →
    Except String (String × List (CirTok × Nat))
  | 0, _, _ => .error "cir-parse: fuel exhausted in type"
  | f + 1, toks, pre => match toks with
    | [] => .ok (renderToks pre, [])
    | ((t, _) :: rest) =>
      match closerOf t with
      | some _ =>
        if t == .openBr then .ok (renderToks pre, toks)
        else match takeBalanced f t rest with
        | none => .error "cir-parse: unbalanced group in type"
        | some (inner, after) =>
          takeTypeGroups f after
            (pre ++ [t] ++ inner.map (·.1) ++ [closerOf t |>.getD .closeP])
      | none => .ok (renderToks pre, toks)

/-- Inner tokens of a parenthesized type: a type run stopping at any
    `{...}` dict (C++ `(!s32i {llvm.noundef})` spellings). -/
def takeTypeRunInner : Nat → List (CirTok × Nat) → List (CirTok × Nat) →
    Except String (String × List (CirTok × Nat))
  | _, [], after => .ok ("", after)
  | f, ((.bang s, _) :: rest), after =>
    match takeTypeGroups f rest [.bang s] with
    | .error e => .error e
    | .ok (ty, _) => .ok (stripOuterParens ty, after)
  | f, ((.hash s, _) :: rest), after =>
    match takeTypeGroups f rest [.hash s] with
    | .error e => .error e
    | .ok (ty, _) => .ok (stripOuterParens ty, after)
  | _, inner, after =>
    .ok (stripOuterParens (renderToks (inner.map (·.1))), after)

/-- Consume a type run: `!name` / `#name` (single tokens) plus attached
    groups — but never a `{...}` dict, which ends the type. Returns
    the rendered type and the rest. -/
def takeTypeRun : Nat → List (CirTok × Nat) →
    Except String (String × List (CirTok × Nat))
  | _, [] => .error "cir-parse: expected type, found end of input"
  | f, ((.openP, _) :: rest) =>
    match takeBalanced f .openP rest with
    | none => .error "cir-parse: unbalanced '(' in return type"
    | some (inner, after) => takeTypeRunInner f inner after
  | f, ((.bang s, _) :: rest) => takeTypeGroups f rest [.bang s]
  | f, ((.hash s, _) :: rest) => takeTypeGroups f rest [.hash s]
  | _, ((t, ln) :: _) =>
    .error s!"cir-parse: expected type at line {ln}, found '{renderTok t}'"

/-- Drop a trailing `loc(...)` group if present. -/
def dropLoc : Nat → List (CirTok × Nat) → List (CirTok × Nat)
  | _, [] => []
  | f, ((.word "loc", _) :: (.openP, _) :: rest) =>
    match takeBalanced f .openP rest with
    | some (_, after) => after
    | none => []
  | _, toks => toks

/-- Optional `{...}` dict plus `loc(...)` after a param type. -/
def takeParamDict : Nat → List (CirTok × Nat) →
    Except String (List (CirTok × Nat) × List (CirTok × Nat))
  | _, [] => .ok ([], [])
  | f, ((.openBr, _) :: rest) =>
    match takeBalanced f .openBr rest with
    | none => .error "cir-parse: unbalanced '{' in parameter"
    | some (inner, after) => .ok (inner, dropLoc f after)
  | f, toks => .ok ([], dropLoc f toks)

/-- Parse one `%name : type {attrs} loc(...)` parameter. -/
def parseParamToks : Nat → List (CirTok × Nat) → Except String RawParam
  | _, [] => .error "cir-parse: empty parameter"
  | f, ((.pct s, _) :: (.colon, _) :: rest) =>
    match takeTypeRun f rest with
    | .error e => .error e
    | .ok (ty, rest2) =>
      match takeParamDict f rest2 with
      | .error e => .error e
      | .ok (dictToks, _) =>
        let words := dictToks.map (·.1) |>.filterMap fun
          | .word w => some w | _ => none
        .ok ⟨s, ty, words.contains "llvm.noalias",
          words.contains "llvm.nonnull" &&
          words.contains "llvm.dereferenceable" &&
          words.contains "llvm.noundef"⟩
  | _, ((_, pln) :: _) =>
    .error s!"cir-parse: expected '%name :' at line {pln} in parameter"

/-- Parse one optional parameter (empty token lists come from the
    `int f(void)` spelling). -/
def parseParamOpt (f : Nat) (p : List (CirTok × Nat)) :
    Except String (Option RawParam) :=
  if p.isEmpty then .ok none
  else match parseParamToks f p with
  | .error e => .error e
  | .ok r => .ok (some r)

/-- Decide a recorded `{` candidate: a body brace iff nothing
    follows it on the signature line (same rule as `isFuncDefSlice`).
    Anything else is an attribute dict — a declaration. -/
def decideBody (sl : Nat) : Option (List (CirTok × Nat)) →
    Except String (Option (List (CirTok × Nat) × List (CirTok × Nat)))
  | none => .ok none
  | some rest =>
    match rest with
    | [] => .error "cir-parse: truncated body brace"
    | ((_, lln) :: _) =>
      if lln == sl then .ok none
      else match takeBalanced rest.length .openBr rest with
      | none => .error "cir-parse: unbalanced body brace"
      | some (inner, after) => .ok (some (inner, after))

/-- Find the body `{` on `sigLine` (see `decideBody`). Returns the
    body inner tokens and the rest, or `none` for a declaration. -/
def findBody : Nat → Nat → List (CirTok × Nat) →
    Except String (Option (List (CirTok × Nat) × List (CirTok × Nat)))
  | 0, _, _ => .error "cir-parse: fuel exhausted in signature"
  | _ + 1, _, [] => .ok none
  | f + 1, sl, toks => go f sl toks 0 none
where go : Nat → Nat → List (CirTok × Nat) → Nat →
    Option (List (CirTok × Nat)) →
    Except String (Option (List (CirTok × Nat) × List (CirTok × Nat)))
  | 0, _, _, _, _ => .error "cir-parse: fuel exhausted in signature"
  | _ + 1, sl, [], _, last => decideBody sl last
  | f + 1, sl, ((t, ln) :: rest), d, last =>
    if ln != sl then decideBody sl last
    else if isOpenerTok t then
      if t == .openBr && d == 0 then go f sl rest (d + 1) (some rest)
      else go f sl rest (d + 1) last
    else if isCloserTok t then go f sl rest (d - 1) last
    else go f sl rest d last

/-- Parse the return type from post-`)` signature tokens on
    `sigLine`: `->` type or `""`. Stops at end of line or the body
    `{` — never runs into the body or later functions. Linkage and
    attribute words/groups are ignored. -/
def parseRetToks : Nat → Nat → List (CirTok × Nat) → Except String String
  | 0, _, _ => .error "cir-parse: fuel exhausted in signature"
  | _ + 1, _, [] => .ok ""
  | f + 1, sl, ((t, ln) :: rest) =>
    if ln != sl then .ok ""
    else if t == .openBr then .ok ""
    else match t with
    | .arrow =>
      match takeTypeRun f rest with
      | .error e => .error e
      | .ok (ty, _) => .ok ty
    | _ =>
      if isOpenerTok t then
        match takeBalanced f t rest with
        | none => .error "cir-parse: unbalanced group in signature"
        | some (_, after) => parseRetToks f sl after
      else parseRetToks f sl rest

/-- Capture a `func_info<…>` clause's rendered text, if present on the
    signature line (M2b `cxx_ctor` / `cxx_dtor` markers; appended to
    the linkage string, which otherwise drops them). Never runs past
    the signature line. -/
def takeFuncInfo : Nat → Nat → List (CirTok × Nat) → Option String
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | f + 1, sl, ((t, ln) :: rest) =>
    if ln != sl then none
    else match t with
    | .word "func_info" =>
      match rest with
      | ((.openA, _) :: rest') =>
        match takeBalanced f .openA rest' with
        | none => none
        | some (inner, _) => some (renderToks (inner.map (·.1)))
      | _ => none
    | _ => takeFuncInfo f sl rest
termination_by f _ _ => f

/-- Collect linkage tokens (up to `@name`), rendered canonically. -/
def takeLinkage : Nat → List (CirTok × Nat) → List CirTok →
    Option (String × String × List (CirTok × Nat))
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | _ + 1, ((.at n, _) :: rest), pre => some (n, renderToks pre, rest)
  | f + 1, ((t, _) :: rest), pre =>
    match closerOf t with
    | some _ =>
      match takeBalanced f t rest with
      | none => none
      | some (inner, after) =>
        takeLinkage f after (pre ++ [t] ++ inner.map (·.1) ++
          [closerOf t |>.getD .closeP])
    | none => takeLinkage f rest (pre ++ [t])

/-- Parse one declaration parameter (`type {attrs}`, no `%name` —
    Step 5.1): same type run and attribute-dict flags as
    `parseParamToks`, with an empty name. -/
def parseDeclParamToks : Nat → List (CirTok × Nat) →
    Except String RawParam
  | _, [] => .error "cir-parse: empty declaration parameter"
  | f, toks =>
    match takeTypeRun f toks with
    | .error e => .error e
    | .ok (ty, rest2) =>
      match takeParamDict f rest2 with
      | .error e => .error e
      | .ok (dictToks, _) =>
        let words := dictToks.map (·.1) |>.filterMap fun
          | .word w => some w | _ => none
        .ok ⟨"", ty, words.contains "llvm.noalias",
          words.contains "llvm.nonnull" &&
          words.contains "llvm.dereferenceable" &&
          words.contains "llvm.noundef"⟩

/-- Parse one function starting after the `cir.func` word (`sigLine`
    is its line). Returns `none` for declarations (no body `{` on the
    signature line — same rule as `isFuncDefSlice`), which Step 5.1
    retains as a `CirDecl`. -/
def parseFuncAt : Nat → Nat → List (CirTok × Nat) →
    Except String ((Option CirFunc × Option CirDecl) × List (CirTok × Nat))
  | _, _, [] => .error "cir-parse: unexpected end after 'cir.func'"
  | f, sl, toks =>
    match takeLinkage f toks [] with
    | none =>
      .error s!"cir-parse: no '@name' in function signature at line {sl}"
    | some (name, linkage, t1) =>
      match t1 with
      | ((.openP, _) :: rest) =>
        match takeBalanced f .openP rest with
        | none => .error s!"cir-parse: unbalanced params at line {sl}"
        | some (pin, t2) =>
          -- Def-vs-decl first: declarations carry bare types (no `%`
          -- names), so params are parsed only for definitions.
          let linkage := match takeFuncInfo f sl t2 with
            | some fi => linkage ++ " func_info<" ++ fi ++ ">"
            | none => linkage
          match findBody f sl t2 with
          | .error e => .error e
          | .ok none =>
            -- Declaration (Step 5.1): retain signature for linking.
            match splitTopToks f pin [] [] 0 with
            | none => .error s!"cir-parse: unbalanced declaration params at line {sl}"
            | some parts =>
              let variadic := parts.any (fun p =>
                (renderToks (p.map (·.1))).trimAscii.toString == "...")
              match parts.filterMapM (fun p =>
                if p.isEmpty then pure none
                else if (renderToks (p.map (·.1))).trimAscii.toString
                    == "..." then pure none
                else (parseDeclParamToks f p).map some) with
              | .error e => .error e
              | .ok params =>
                match parseRetToks f sl t2 with
                | .error e => .error e
                | .ok ret =>
                  .ok ((none, some ⟨⟨name, params, ret, ""⟩, linkage,
                    variadic⟩),
                    t2.dropWhile (fun (_, ln) => ln == sl))
          | .ok (some (inner, after)) =>
            match splitTopToks f pin [] [] 0 with
            | none => .error s!"cir-parse: unbalanced params at line {sl}"
            | some parts =>
              match parts.filterMapM (parseParamOpt f) with
              | .error e => .error e
              | .ok params => match parseRetToks f sl t2 with
                | .error e => .error e
                | .ok ret =>
                  match parseOps f inner [] [] with
                  | .error e => .error e
                  | .ok (ops, _, leftover) =>
                    if !leftover.isEmpty then
                      .error s!"cir-parse: trailing tokens in body of '{name}'"
                    else .ok ((some ⟨⟨name, params, ret, ""⟩, linkage,
                      ops, []⟩, none), after)
      | ((t, ln) :: _) =>
        .error s!"cir-parse: expected '(' after '@name' at line {ln}, found '{renderTok t}'"
      | [] => .error s!"cir-parse: truncated signature at line {sl}"

/-- Capture one module-level item's tokens (through end of line at
    depth 0). The capturing twin of `skipModuleItem`, for type-alias
    values that may span lines. -/
def takeModuleItem : Nat → List (CirTok × Nat) → Nat → Nat →
    List (CirTok × Nat) →
    Option (List (CirTok × Nat) × List (CirTok × Nat))
  | 0, _, _, _, _ => none
  | _ + 1, [], _, _, acc => some (acc.reverse, [])
  | f + 1, ((t, ln) :: rest), ln0, d, acc =>
    let d' := if isOpenerTok t then d + 1
      else if isCloserTok t then d - 1 else d
    if ln != ln0 && d' == 0 then some (acc.reverse, (t, ln) :: rest)
    else takeModuleItem f rest ln0 d' ((t, ln) :: acc)
termination_by f _ _ _ _ => f

/-- Skip one module-level item (alias, global, decl line): consume
    while on the start line or inside a group. -/
def skipModuleItem : Nat → List (CirTok × Nat) →
    Option (List (CirTok × Nat))
  | _, [] => some []
  | f, toks@((_, ln0) :: _) => go f ln0 0 toks
where go : Nat → Nat → Nat → List (CirTok × Nat) →
    Option (List (CirTok × Nat))
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => some []
  | _ + 1, _, _, ((.word "cir.func", ln) :: rest) =>
    some ((.word "cir.func", ln) :: rest)
  | _ + 1, _, _, ((.word "cir.global", ln) :: rest) =>
    -- Stop at globals: `parseModuleAux` records their names instead of
    -- skipping them (safe: the caller consumes the line via `dropWhile`).
    some ((.word "cir.global", ln) :: rest)
  | f + 1, ln0, d, ((t, ln) :: rest) =>
    let d' := if isOpenerTok t then d + 1
      else if isCloserTok t then d - 1 else d
    if ln != ln0 && d' == 0 then some ((t, ln) :: rest)
    else go f ln0 d' rest

/-- The `@`-name of a `cir.global` line (its first-line `@"…"`
    string, tokenized as `At` + `Str`); none when malformed. -/
def globalName (ln : Nat) : List (CirTok × Nat) → Option String
  | [] => none
  | ((.at _, _) :: (.str s, _) :: _) => some s
  | ((_, ln') :: rest) =>
    if ln' != ln then none else globalName ln rest

/-- Module loop: `cir.func` definitions, `!name = <type>` aliases, and
    `cir.global` names accumulate; everything else is skipped
    item-wise. -/
def parseModuleAux : Nat → List (CirTok × Nat) → List CirFunc →
    CirTypeTable → List String → List CirDecl →
    Except String (List CirFunc × CirTypeTable × List String × List CirDecl)
  | 0, _, _, _, _, _ => .error "cir-parse: fuel exhausted at module level"
  | _ + 1, [], funcs, types, globals, decls =>
    .ok (funcs.reverse, types.reverse, globals.reverse, decls.reverse)
  | f + 1, ((.word "cir.func", ln) :: rest), funcs, types, globals, decls =>
    match parseFuncAt f ln rest with
    | .error e => .error e
    | .ok ((none, some d), after) =>
      parseModuleAux f after funcs types globals (d :: decls)
    | .ok ((none, none), after) =>
      parseModuleAux f after funcs types globals decls
    | .ok ((some fn, _), after) =>
      parseModuleAux f after (fn :: funcs) types globals decls
  | f + 1, ((.bang aname, ln) :: (.equals, _) :: rest), funcs, types, globals, decls =>
    match takeModuleItem f rest ln 0 [] with
    | none => .error s!"cir-parse: unbalanced type alias '!{aname}'"
    | some ([], _) =>
      .error s!"cir-parse: empty type alias '!{aname}'"
    | some (val, after) =>
      let ty := renderToks (val.map (·.1))
      parseModuleAux f after funcs ((aname, ty) :: types) globals decls
  | f + 1, ((.word "cir.global", gln) :: rest), funcs, types, globals, decls =>
    -- Read-only constants (`cir.global`): recorded by name, still
    -- unadmitted downstream; single-line in CIRGen output.
    match globalName gln rest with
    | none => .error s!"cir-parse: global without address at line {gln}"
    | some name =>
      parseModuleAux f (rest.dropWhile (fun (_, ln) => ln == gln))
        funcs types (name :: globals) decls
  | f + 1, toks, funcs, types, globals, decls =>
    match skipModuleItem f toks with
    | none => .error "cir-parse: unbalanced module item"
    | some after => parseModuleAux f after funcs types globals decls

/-- Parse a whole `.cir` file into a `CirModule`, threading the module
    type table into every function for lowering. -/
def parseCirModule (text : String) : Except String CirModule :=
  let toks := tokenize text
  match parseModuleAux (toks.length + 1) toks [] [] [] [] with
  | .error e => .error e
  | .ok (funcs, types, globals, decls) =>
    .ok ⟨funcs.map (fun f => { f with types := types }), types, globals, decls⟩

end CirParse
