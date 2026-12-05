/-
Circe.Conc — milestone C: concurrent execution layer (SC, v1).

Separate action IR over one shared `Mem` with per-thread local state
(`Model`), plus the sequential bridge collapsing a singleton thread
table to one atomic run (`Bridge`). `CStmt` stays untouched: this
layer never modifies existing files' semantics, only adds.
-/
import Circe.Conc.Model
import Circe.Conc.Bridge
import Circe.Conc.Program
import Circe.Iris.Conc.Counter
