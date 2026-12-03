/-
Circe.Mem.Model — the addressful memory model: blocks, layout,
consistency, `memEval`/`memEvalProgStmt`/`memEvalProgFunc`,
`bindMemArgs`, and `oracleNoalias`; transfer instances live in
`Circe.Mem.Agree`.
-/
/- Aggregator (line budget): tables live in `Circe.Mem.Model.*`;
this module re-exports them. -/
import Circe.Mem.Model.Core
import Circe.Mem.Model.Expr
import Circe.Mem.Model.Stmt
