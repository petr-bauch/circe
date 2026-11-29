/-
Circe.Transfer.IniLookup — mem footprint for INI lookup
(`ini_lookup`, Pillar 5 slice 1).

Mem-level mirror of the eval footprint in `Circe.Emit.IniLookup`:
the three `sharedBorrow` views pin reified snapshots (length
word up front, zero-extended bytes behind) while the owned
scalar allocates nothing. Nothing writes memory. The full
mem-body loop mirror follows the `VecFind` pattern (slice 2);
this slice pins the footprint (binding + disjointness) that
the gate and `Derived` noalias entry require.
-/
import Circe.Emit.IniLookup

/-- IniLookup binding pins three snapshots: `text` at addr 2,
    `section` at addr 1, `key` at addr 0 (right-to-left bind);
    the owned `dflt` allocates nothing. -/
theorem bindMemArgs_iniLookup (lt ls lk : List (BitVec 8)) (dflt : BitVec 32) :
    bindMemArgs iniLookupFunc.args
      [.viewVal lt, .viewVal ls, .viewVal lk, .i32 dflt] emptyMem =
      some ([("text", .viewVal lt), ("section", .viewVal ls),
        ("key", .viewVal lk), ("dflt", .i32 dflt)],
        ⟨3, [(2, ⟨2, true,
          (BitVec.ofNat 32 lt.length) ::
            lt.map (fun x => BitVec.ofNat 32 x.toNat)⟩),
          (1, ⟨1, true,
          (BitVec.ofNat 32 ls.length) ::
            ls.map (fun x => BitVec.ofNat 32 x.toNat)⟩),
          (0, ⟨0, true,
          (BitVec.ofNat 32 lk.length) ::
            lk.map (fun x => BitVec.ofNat 32 x.toNat)⟩)], []⟩,
        [("text", 2, 2), ("section", 1, 1), ("key", 0, 0)]) := by
  rfl
