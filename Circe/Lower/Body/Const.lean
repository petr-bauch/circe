/-
Circe.Lower.Body.Const — `cir.const` head lowering: integer widths,
booleans, and u32 `std::array` const records (relocated from
`Circe.Lower.Body.Inline` for the line budget; behavior-preserving).
-/
import Circe.Lower.Sig
import Circe.Lower.Shape
import Circe.CirParse

namespace Lower

open CirParse

/-- All tokens of a head, dict contents flattened in order. -/
def flatHeadToks : List HeadClause → List CirTok
  | [] => []
  | .tok t :: rest => t :: flatHeadToks rest
  | .dict es :: rest => (es.flatMap id) ++ flatHeadToks rest

/-- Every `#cir.int < n >` literal value in a token list, in order. -/
def constIntVals : List CirTok → Option (List Nat)
  | [] => some []
  | .hash "cir.int" :: .openA :: .word n :: .closeA :: rest =>
    match n.toNat? with
    | some v => (constIntVals rest).map (v :: ·)
    | none => none
  | _ :: rest => constIntVals rest

/-- `(element type text, length)` from an `!cir.array < !T x N >`
    token pattern, if present. -/
def constArrayShape : List CirTok → Option (String × Nat)
  | .bang "cir.array" :: .openA :: .bang t :: .word "x" :: .word n ::
      .closeA :: _ =>
    (n.toNat?).map (fun m => (t, m))
  | _ :: rest => constArrayShape rest
  | [] => none

/-- `cir.const` head to literal: integer widths, booleans, and
    u32 `std::array` const records. Other aggregates fail closed. -/
def lowerConst (h : List HeadClause) : Option CExpr :=
  let arrBody : Option CExpr :=
    let toks := flatHeadToks h
    match constArrayShape toks, constIntVals toks with
    | some ("u32i", n), some vs =>
      let padded := if toks.any (· == .word "trailing_zeros") then
        vs ++ List.replicate (n - vs.length) 0
      else vs
      if padded.length == n then
        some (.lit (.arr32 (padded.map (BitVec.ofNat 32))))
      else none
    | _, _ => none
  match h with
  | .tok (.hash "cir.ptr") :: .tok .openA :: .tok (.word "null") :: _ =>
    some (.lit .nullptr)
  | .tok (.hash "false") :: _ => some (.lit (.b false))
  | .tok (.hash "true") :: _ => some (.lit (.b true))
  | .tok (.hash "cir.const_record") :: _ => arrBody
  | .tok (.hash "cir.const_array") :: _ => arrBody
  | .tok (.hash w) :: .tok .openA :: rest =>
    if w == "cir.int" then
      match rest with
      | .tok (.word n) :: _ =>
        let neg := n.toList.head? == some '-'
        let digits := if neg then String.ofList n.toList.tail else n
        match digits.toNat?, headSigToks h with
        | some v, some ty =>
          let rt := renderToks ty
          let mk (w : Nat) : BitVec w :=
            if neg then -(BitVec.ofNat w v) else BitVec.ofNat w v
          if isI32 rt then some (.lit (.i32 (mk 32)))
          else if isU32 rt then some (.lit (.u32 (mk 32)))
          else if isI64 rt then some (.lit (.i64 (mk 64)))
          else if isU64 rt then some (.lit (.u64 (mk 64)))
          -- Step 1.7: `!s8i` char constants reify as sign-extended
          -- i32 words (`vector<char>` precedent: the seed `1`).
          else if rt == "!s8i" then some (.lit (.i32 (mk 32)))
          else none
        | _, _ => none
      | _ => none
    else none
  | _ => none

end Lower
