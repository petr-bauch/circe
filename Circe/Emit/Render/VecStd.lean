/-
Circe.Emit.Render.VecStd — Lean file-text rendering, vector-algorithm, grow-step and misc rendering.

Split from `Circe.Emit.Render` (line budget); `Circe.Emit.Render`
re-exports this part. Pure string functions, no imports.
-/
import Circe.Emit.Render.Header

/-- Render the `list_append` entry forward definition: the
    normalize-then-swing tail insertion over `Mem` (the node link
    is normalized first, the tail is chased with the same
    guard-first link read as the entry leg, then the tail link
    swings to the node; null, missing, or short links are
    `AssertFail`; cyclic input exhausts fuel). -/
def emitListAppendText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (tail insertion over `Mem`; the node link is normalized first). -/\n"
  ++ s!"def {name}_append_tail_fwd (F : Nat) (m : Mem) (cur : Option Addr) :\n"
  ++ "    Result (Mem × Option Addr) :=\n"
  ++ "  match cur with\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "  | some a =>\n"
  ++ "    match memFind m a with\n"
  ++ "    | none => .error .AssertFail\n"
  ++ "    | some b =>\n"
  ++ "      match memLoad m a b.tag 1 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok w =>\n"
  ++ "        match addrOfWord w with\n"
  ++ "        | none => .ok (m, some a)\n"
  ++ "        | some n =>\n"
  ++ "          match F with\n"
  ++ "          | 0 => .error .AssertFail\n"
  ++ s!"          | F + 1 => {name}_append_tail_fwd F m (some n)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head nd : Option Addr) : Result (Mem × Option Addr) :=\n"
  ++ "  match nd with\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "  | some d =>\n"
  ++ "    match memFind m d with\n"
  ++ "    | none => .error .AssertFail\n"
  ++ "    | some bd =>\n"
  ++ "      match memStore m d bd.tag 1 (linkWord none) with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok m1 =>\n"
  ++ "        match head with\n"
  ++ "        | none => .ok (m1, nd)\n"
  ++ "        | some _ =>\n"
  ++ s!"          match {name}_append_tail_fwd F m1 head with\n"
  ++ "          | .error e => .error e\n"
  ++ "          | .ok (m2, tail) =>\n"
  ++ "            match tail with\n"
  ++ "            | none => .error .AssertFail\n"
  ++ "            | some t =>\n"
  ++ "              match memFind m2 t with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some bt =>\n"
  ++ "                match memStore m2 t bt.tag 1 (linkWord nd) with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok m3 => .ok (m3, head)\n"

/-- Render the `list_rotate_left` entry forward definition: the
    split chase to the `k`-th link, the cut store, three reversal
    passes over the prefix, the suffix, and the joined chain, and
    the tail-link store (unguarded null: `k > length` faults loud
    on the link read; `k == 0` and empty inputs return early). -/
def emitListRotateLeftText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (in-place left rotation over `Mem`; the split chase, cut, three reversals, and tail link). -/\n"
  ++ s!"def {name}_rotate_walk_fwd (F : Nat) (m : Mem) (cur prev : Option Addr) (i k : Nat) :\n"
  ++ "    Result (Mem × Option Addr × Option Addr) :=\n"
  ++ "  if i == k then .ok (m, prev, cur)\n"
  ++ "  else\n"
  ++ "    match F with\n"
  ++ "    | 0 => .error .AssertFail\n"
  ++ "    | F + 1 =>\n"
  ++ "      match cur with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some a =>\n"
  ++ "        match memFind m a with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some b =>\n"
  ++ "          match memLoad m a b.tag 1 with\n"
  ++ "          | .error e => .error e\n"
  ++ "          | .ok w =>\n"
  ++ s!"            {name}_rotate_walk_fwd F m (addrOfWord w) cur (i + 1) k\n"
  ++ "\n"
  ++ s!"def {name}_rev_fwd (F : Nat) (m : Mem) (prev cur : Option Addr) :\n"
  ++ "    Result (Mem × Option Addr) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    match cur with\n"
  ++ "    | none => .ok (m, prev)\n"
  ++ "    | some _ => .error .AssertFail\n"
  ++ "  | F + 1 =>\n"
  ++ "    match cur with\n"
  ++ "    | none => .ok (m, prev)\n"
  ++ "    | some a =>\n"
  ++ "      match memFind m a with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some b =>\n"
  ++ "        match memLoad m a b.tag 1 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok w =>\n"
  ++ "          match memStore m a b.tag 1 (linkWord prev) with\n"
  ++ "          | .error e => .error e\n"
  ++ s!"          | .ok m' => {name}_rev_fwd F m' cur (addrOfWord w)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m : Mem) (head : Option Addr) (k : Nat) : Result (Mem × Option Addr) :=\n"
  ++ "  match head with\n"
  ++ "  | none => .ok (m, none)\n"
  ++ "  | some h =>\n"
  ++ "    if k == 0 then .ok (m, head)\n"
  ++ "    else\n"
  ++ s!"      match {name}_rotate_walk_fwd F m head none 0 k with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok (m1, prev, split) =>\n"
  ++ "        match prev with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some p =>\n"
  ++ "          match memFind m1 p with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some bp =>\n"
  ++ "            match memStore m1 p bp.tag 1 (linkWord none) with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok m2 =>\n"
  ++ s!"              match {name}_rev_fwd F m2 none (some h) with\n"
  ++ "              | .error e => .error e\n"
  ++ "              | .ok (m3, revA) =>\n"
  ++ s!"                match {name}_rev_fwd F m3 none split with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok (m4, revB) =>\n"
  ++ "                  match memFind m4 h with\n"
  ++ "                  | none => .error .AssertFail\n"
  ++ "                  | some bh =>\n"
  ++ "                    match memStore m4 h bh.tag 1 (linkWord revB) with\n"
  ++ "                    | .error e => .error e\n"
  ++ "                    | .ok m5 =>\n"
  ++ s!"                      match {name}_rev_fwd F m5 none revA with\n"
  ++ "                      | .error e => .error e\n"
  ++ "                      | .ok (m6, revAll) => .ok (m6, revAll)\n"

/-- Render the `push_front` entry forward definition: allocate the
    fresh 2-word cell, store the payload at `[0]` and the head link
    at `[1]`, return the fresh address (total — every step succeeds
    on the fresh live block). -/
def emitPushFrontText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Mem.LinkedList\n\n"
  ++ s!"/-- Pure translation of `{name}` (node prepend over `Mem`; the cell is freshly allocated). -/\n"
  ++ s!"def {name}_fwd (m : Mem) (head : Option Addr) (v : BitVec 32) :\n"
  ++ "    Result (Mem × Option Addr) :=\n"
  ++ "  match memStore (memAlloc m 2).1 (memAlloc m 2).2\n"
  ++ "      (memAlloc m 2).2 0 v with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok m2 =>\n"
  ++ "    match memStore m2 (memAlloc m 2).2 (memAlloc m 2).2 1\n"
  ++ "        (linkWord head) with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok m3 => .ok (m3, some (memAlloc m 2).2)\n"

/-- Render the `vec_seg_reverse` entry forward definition: window
    reversal over the reified words (`take`/`drop` saturate, so the
    mirror agrees with native on every in-bounds `[lo, hi)`). -/
def emitVecSegReverseText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (in-place segment reverse over the reified words). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (lo hi : BitVec 64) : Result (List (BitVec 32)) :=\n"
  ++ "  .ok (l.take lo.toNat ++ ((l.drop lo.toNat).take (hi.toNat - lo.toNat)).reverse ++ l.drop hi.toNat)\n"

/-- Render the `vec_merge_into` entry forward definition: the
    out-of-place two-pointer merge over the reified words (short
    `out` aborts loudly). -/
def emitVecMergeIntoText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (out-of-place two-pointer merge over the reified words; short `out` aborts). -/\n"
  ++ s!"def {name}_fwd (la lb lo : List (BitVec 32)) : Result (List (BitVec 32)) :=\n"
  ++ "  match main la lb lo (la.length + lb.length) 0 0 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (i, j, k, lo') =>\n"
  ++ "    match drainA la lo' (la.length - i) i k with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok (_, k', lo'') =>\n"
  ++ "      match drainB lb lo'' (lb.length - j) j k' with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok (_, _, lo''') => .ok lo'''\n"
  ++ "where\n"
  ++ "  main (la lb : List (BitVec 32)) : List (BitVec 32) → Nat → Nat → Nat → Nat → Result (Nat × Nat × Nat × List (BitVec 32))\n"
  ++ "  | lo, 0, i, j, k => .ok (i, j, k, lo)\n"
  ++ "  | lo, fuel + 1, i, j, k =>\n"
  ++ "    if i < la.length then\n"
  ++ "      if j < lb.length then\n"
  ++ "        match lo[k]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some _ =>\n"
  ++ "          match la[i]?, lb[j]? with\n"
  ++ "          | some x, some y =>\n"
  ++ "            if x.slt y then main la lb (lo.set k x) fuel (i + 1) j (k + 1)\n"
  ++ "            else main la lb (lo.set k y) fuel i (j + 1) (k + 1)\n"
  ++ "          | _, _ => .error .AssertFail\n"
  ++ "      else .ok (i, j, k, lo)\n"
  ++ "    else .ok (i, j, k, lo)\n"
  ++ "  drainA (la : List (BitVec 32)) : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | lo, 0, i, k => .ok (i, k, lo)\n"
  ++ "  | lo, fuel + 1, i, k =>\n"
  ++ "    if i < la.length then\n"
  ++ "      match lo[k]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some _ =>\n"
  ++ "        match la[i]? with\n"
  ++ "        | some x => drainA la (lo.set k x) fuel (i + 1) (k + 1)\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "    else .ok (i, k, lo)\n"
  ++ "  drainB (lb : List (BitVec 32)) : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | lo, 0, j, k => .ok (j, k, lo)\n"
  ++ "  | lo, fuel + 1, j, k =>\n"
  ++ "    if j < lb.length then\n"
  ++ "      match lo[k]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some _ =>\n"
  ++ "        match lb[j]? with\n"
  ++ "        | some x => drainB lb (lo.set k x) fuel (j + 1) (k + 1)\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "    else .ok (j, k, lo)\n"

/-- Render the `vec_transform_add` entry forward definition: the
    out-of-place checked transform over the reified words (short
    `out` aborts; the `nsw` add is checked). -/
def emitVecTransformAddText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (out-of-place checked transform over the reified words; short `out` aborts). -/\n"
  ++ s!"def {name}_fwd (li lo : List (BitVec 32)) (c : BitVec 32) : Result (List (BitVec 32)) :=\n"
  ++ "  match loop li c lo li.length 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (_, lo') => .ok lo'\n"
  ++ "where\n"
  ++ "  loop (li : List (BitVec 32)) (c : BitVec 32) : List (BitVec 32) → Nat → Nat → Result (Nat × List (BitVec 32))\n"
  ++ "  | lo, 0, i => .ok (i, lo)\n"
  ++ "  | lo, fuel + 1, i =>\n"
  ++ "    if i < li.length then\n"
  ++ "      match lo[i]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some _ =>\n"
  ++ "        match li[i]? with\n"
  ++ "        | some x =>\n"
  ++ "          match checkedAddI32 x c with\n"
  ++ "          | .error e => .error e\n"
  ++ "          | .ok y => loop li c (lo.set i y) fuel (i + 1)\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "    else .ok (i, lo)\n"

/-- Render the `vec_partition` entry forward definition: the
    in-place Lomuto partition over the reified words (guard-justified
    accesses, so the model is total). -/
def emitVecPartitionText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (in-place Lomuto partition over the reified words; guard-justified, total). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (pivot : BitVec 32) : Result (List (BitVec 32)) :=\n"
  ++ "  match loop pivot l l.length 0 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (_, _, l') => .ok l'\n"
  ++ "where\n"
  ++ "  loop (pivot : BitVec 32) : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | l, 0, i, s => .ok (i, s, l)\n"
  ++ "  | l, fuel + 1, i, s =>\n"
  ++ "    if i < l.length then\n"
  ++ "      match l[i]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some x =>\n"
  ++ "        if x.slt pivot then\n"
  ++ "          match l[s]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some w => loop pivot ((l.set i w).set s x) fuel (i + 1) (s + 1)\n"
  ++ "        else loop pivot l fuel (i + 1) s\n"
  ++ "    else .ok (i, s, l)\n"

/-- Render the `vec_remove` entry forward definition: the
    erase-compress two-cursor scan over the reified words
    (guard-justified accesses, so the model is total). The
    forward returns the new logical length; the compacted
    prefix is `take` of the final words. -/
def emitVecRemoveText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (erase-compress over the reified words; guard-justified, total). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (x : BitVec 32) : Result Nat :=\n"
  ++ "  match loop x l l.length 0 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (_, w, _) => .ok w\n"
  ++ "where\n"
  ++ "  loop (x : BitVec 32) : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | l, 0, r, w => .ok (r, w, l)\n"
  ++ "  | l, fuel + 1, r, w =>\n"
  ++ "    if r < l.length then\n"
  ++ "      match l[r]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some y =>\n"
  ++ "        if (y != x) then loop x (l.set w y) fuel (r + 1) (w + 1)\n"
  ++ "        else loop x l fuel (r + 1) w\n"
  ++ "    else .ok (r, w, l)\n"

/-- Render the `vec_unique` entry forward definition: the
    adjacent-duplicate squeeze over the reified words (each
    element is kept iff it differs from the previous survivor;
    the predecessor read is guard-justified by the `1` seed, so
    the model is total). The forward returns the new logical
    length; the squeezed prefix is `take` of the final words. -/
def emitVecUniqueText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (adjacent-duplicate squeeze over the reified words; keep iff different from the previous survivor, guard-justified, total; empty input returns `0` via the entry early exit). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result Nat :=\n"
  ++ "  match l with\n"
  ++ "  | [] => .ok 0\n"
  ++ "  | _ :: _ =>\n"
  ++ "    match loop l l.length 1 1 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok (_, w, _) => .ok w\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | l, 0, r, w => .ok (r, w, l)\n"
  ++ "  | l, fuel + 1, r, w =>\n"
  ++ "    if r < l.length then\n"
  ++ "      match l[r]?, l[w - 1]? with\n"
  ++ "      | some y, some p =>\n"
  ++ "        if (y != p) then loop (l.set w y) fuel (r + 1) (w + 1)\n"
  ++ "        else loop l fuel (r + 1) w\n"
  ++ "      | _, _ => .error .AssertFail\n"
  ++ "    else .ok (r, w, l)\n"

/-- Render the `vec_partial_sum` entry forward definition: the
    in-place prefix-sum scan over the reified words
    (read-after-write through the vector; the checked `add` can
    fail loudly mid-scan, so the model is partial). The forward
    returns the final cursor alongside the rewritten words. -/
def emitVecPartialSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (in-place prefix sums over the reified words; read-after-write through the vector, checked add, partial). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result (Nat × List (BitVec 32)) :=\n"
  ++ "  match loop l l.length 1 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (i, l') => .ok (i, l')\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → Nat → Nat → Result (Nat × List (BitVec 32))\n"
  ++ "  | l, 0, i => .ok (i, l)\n"
  ++ "  | l, fuel + 1, i =>\n"
  ++ "    if i < l.length then\n"
  ++ "      match l[i]?, l[i - 1]? with\n"
  ++ "      | some cur, some prev =>\n"
  ++ "        match checkedAddI32 cur prev with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok sum => loop (l.set i sum) fuel (i + 1)\n"
  ++ "      | _, _ => .error .AssertFail\n"
  ++ "    else .ok (i, l)\n"

/-- Render the `vec_intersect` entry forward definition: the
    two-cursor sorted merge over the reified words, recording
    common heads into the caller-sized record; returns the
    survivor count (guard-justified, total). -/
def emitVecIntersectText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (two-cursor sorted-range intersection over the reified words; the `std::set_intersection` idiom on sorted inputs; caller-sized record; returns the survivor count). -/\n"
  ++ s!"def {name}_fwd (la lb : List (BitVec 32)) (lo : List (BitVec 32)) : Result Nat :=\n"
  ++ "  match loop la lb lo (la.length + lb.length + 1) 0 0 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (_, _, w, _) => .ok w\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Nat → Result (Nat × Nat × Nat × List (BitVec 32))\n"
  ++ "  | la, lb, lo, 0, i, j, w => .ok (i, j, w, lo)\n"
  ++ "  | la, lb, lo, fuel + 1, i, j, w =>\n"
  ++ "    if i < la.length then\n"
  ++ "      if j < lb.length then\n"
  ++ "        match la[i]?, lb[j]? with\n"
  ++ "        | some x, some y =>\n"
  ++ "          if x.slt y then loop la lb lo fuel (i + 1) j w\n"
  ++ "          else if y.slt x then loop la lb lo fuel i (j + 1) w\n"
  ++ "          else loop la lb (lo.set w x) fuel (i + 1) (j + 1) (w + 1)\n"
  ++ "        | _, _ => .error .AssertFail\n"
  ++ "      else .ok (i, j, w, lo)\n"
  ++ "    else .ok (i, j, w, lo)\n"

/-- Render the `vec_union` entry forward definition: the two-cursor
    sorted-range scan over the reified words, recording union heads
    (`std::set_union` idiom with max-count multiplicity) into the
    caller-sized record, then the two survivor drains; returns the
    survivor count (short-`out` is loud `AssertFail`). -/
def emitVecUnionText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (two-cursor sorted-range union over the reified words; the `std::set_union` idiom on sorted inputs with max-count multiplicity; caller-sized record; returns the survivor count). -/\n"
  ++ s!"def {name}_fwd (la lb : List (BitVec 32)) (lo : List (BitVec 32)) : Result Nat :=\n"
  ++ "  match main la lb lo (la.length + lb.length + 1) 0 0 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (i, j, w, lo₁) =>\n"
  ++ "    match drainA la lo₁ (la.length - i) i w with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok (_, w₂, lo₂) =>\n"
  ++ "      match drainB lb lo₂ (lb.length - j) j w₂ with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok (_, w₃, _) => .ok w₃\n"
  ++ "where\n"
  ++ "  main : List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Nat → Result (Nat × Nat × Nat × List (BitVec 32))\n"
  ++ "  | la, lb, lo, 0, i, j, w => .ok (i, j, w, lo)\n"
  ++ "  | la, lb, lo, fuel + 1, i, j, w =>\n"
  ++ "    if i < la.length then\n"
  ++ "      if j < lb.length then\n"
  ++ "        match la[i]?, lb[j]? with\n"
  ++ "        | some x, some y =>\n"
  ++ "          if x.slt y then main la lb (lo.set w x) fuel (i + 1) j (w + 1)\n"
  ++ "          else if y.slt x then main la lb (lo.set w y) fuel i (j + 1) (w + 1)\n"
  ++ "          else main la lb (lo.set w x) fuel (i + 1) (j + 1) (w + 1)\n"
  ++ "        | _, _ => .error .AssertFail\n"
  ++ "      else .ok (i, j, w, lo)\n"
  ++ "    else .ok (i, j, w, lo)\n"
  ++ "  drainA : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | la, lo, 0, i, w => .ok (i, w, lo)\n"
  ++ "  | la, lo, fuel + 1, i, w =>\n"
  ++ "    if i < la.length then\n"
  ++ "      match la[i]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some x =>\n"
  ++ "        match lo[w]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some _ => drainA la (lo.set w x) fuel (i + 1) (w + 1)\n"
  ++ "    else .ok (i, w, lo)\n"
  ++ "  drainB : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | lb, lo, 0, j, w => .ok (j, w, lo)\n"
  ++ "  | lb, lo, fuel + 1, j, w =>\n"
  ++ "    if j < lb.length then\n"
  ++ "      match lb[j]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some y =>\n"
  ++ "        match lo[w]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some _ => drainB lb (lo.set w y) fuel (j + 1) (w + 1)\n"
  ++ "    else .ok (j, w, lo)\n"

/-- Render the `vec_difference` entry forward definition: the
    two-cursor sorted-range scan over the reified words, recording
    `a`-only heads (`std::set_difference` idiom with max-count
    multiplicity) into the caller-sized record, then the single
    survivor drain; returns the survivor count (short-`out` is loud
    `AssertFail`). -/
def emitVecDifferenceText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (two-cursor sorted-range difference over the reified words; the `std::set_difference` idiom on sorted inputs with max-count multiplicity; caller-sized record; returns the survivor count). -/\n"
  ++ s!"def {name}_fwd (la lb : List (BitVec 32)) (lo : List (BitVec 32)) : Result Nat :=\n"
  ++ "  match main la lb lo (la.length + lb.length + 1) 0 0 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (i, _, w, lo₁) =>\n"
  ++ "    match drain la lo₁ (la.length - i) i w with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok (_, w₂, _) => .ok w₂\n"
  ++ "where\n"
  ++ "  main : List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Nat → Result (Nat × Nat × Nat × List (BitVec 32))\n"
  ++ "  | la, lb, lo, 0, i, j, w => .ok (i, j, w, lo)\n"
  ++ "  | la, lb, lo, fuel + 1, i, j, w =>\n"
  ++ "    if i < la.length then\n"
  ++ "      if j < lb.length then\n"
  ++ "        match la[i]?, lb[j]? with\n"
  ++ "        | some x, some y =>\n"
  ++ "          if x.slt y then main la lb (lo.set w x) fuel (i + 1) j (w + 1)\n"
  ++ "          else if y.slt x then main la lb lo fuel i (j + 1) w\n"
  ++ "          else main la lb lo fuel (i + 1) (j + 1) w\n"
  ++ "        | _, _ => .error .AssertFail\n"
  ++ "      else .ok (i, j, w, lo)\n"
  ++ "    else .ok (i, j, w, lo)\n"
  ++ "  drain : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | la, lo, 0, i, w => .ok (i, w, lo)\n"
  ++ "  | la, lo, fuel + 1, i, w =>\n"
  ++ "    if i < la.length then\n"
  ++ "      match la[i]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some x =>\n"
  ++ "        match lo[w]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some _ => drain la (lo.set w x) fuel (i + 1) (w + 1)\n"
  ++ "    else .ok (i, w, lo)\n"

/-- Render the `vec_copy_if` entry forward definition: the
    read-cursor scan over the reified words, recording non-`x`
    elements into the caller-sized record; returns the survivor
    count (short-`out` is loud `AssertFail`). -/
def emitVecCopyIfText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (read-cursor filter over the reified words; the `std::copy_if` idiom with predicate `!= x`; caller-sized record; returns the survivor count). -/\n"
  ++ s!"def {name}_fwd (la : List (BitVec 32)) (lo : List (BitVec 32)) (x : BitVec 32) : Result Nat :=\n"
  ++ "  match loop la lo la.length 0 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (_, w, _) => .ok w\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | la, lo, 0, r, w => .ok (r, w, lo)\n"
  ++ "  | la, lo, fuel + 1, r, w =>\n"
  ++ "    if r < la.length then\n"
  ++ "      match la[r]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some y =>\n"
  ++ "        if y != x then\n"
  ++ "          match lo[w]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some _ => loop la (lo.set w y) fuel (r + 1) (w + 1)\n"
  ++ "        else loop la lo fuel (r + 1) w\n"
  ++ "    else .ok (r, w, lo)\n"

/-- Render the `vec_mismatch` entry forward definition: the
    single-cursor first-difference scan over two read-only reified
    inputs (the `std::mismatch` idiom: the first unequal `at()` pair
    returns its position, exhaustion returns the shorter length). -/
def emitVecMismatchText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (single-cursor first-difference scan over the reified words; the `std::mismatch` idiom: the first unequal pair returns its position, exhaustion returns the shorter length). -/\n"
  ++ s!"def {name}_fwd (la lb : List (BitVec 32)) : Result Nat :=\n"
  ++ "  match loop la lb (la.length + lb.length + 1) 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok r => .ok r\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Result Nat\n"
  ++ "  | _, _, 0, i => .ok i\n"
  ++ "  | la, lb, fuel + 1, i =>\n"
  ++ "    if i < la.length then\n"
  ++ "      if i < lb.length then\n"
  ++ "        match la[i]?, lb[i]? with\n"
  ++ "        | some x, some y =>\n"
  ++ "          if x != y then .ok i else loop la lb fuel (i + 1)\n"
  ++ "        | _, _ => .error .AssertFail\n"
  ++ "      else .ok i\n"
  ++ "    else .ok i\n"

/-- Render the `vec_find` entry forward definition: the
    single-cursor value scan over one read-only reified input (the
    `std::find` idiom: the cursor walks the input, the first
    element equal to `x` returns its index at once, exhaustion
    returns `a.size()`). -/
def emitVecFindText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (single-cursor value scan over the reified words; the `std::find` idiom: the first element equal to `x` returns its index, exhaustion returns `a.size()`). -/\n"
  ++ s!"def {name}_fwd (la : List (BitVec 32)) (x : BitVec 32) : Result Nat :=\n"
  ++ "  match loop la x (la.length + 1) 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok r => .ok r\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → BitVec 32 → Nat → Nat → Result Nat\n"
  ++ "  | _, _, 0, i => .ok i\n"
  ++ "  | la, x, fuel + 1, i =>\n"
  ++ "    if i < la.length then\n"
  ++ "      match la[i]? with\n"
  ++ "      | some y =>\n"
  ++ "        if x == y then .ok i else loop la x fuel (i + 1)\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "    else .ok i\n"

/-- Render the `vec_search` entry forward definition: the nested
    start/offset chase over two read-only reified inputs (the
    `std::search` idiom: an outer start cursor walks the haystack
    while its window fits, an inner offset cursor walks the needle,
    a full window match returns the start at once, exhaustion
    returns `a.size()`, and the empty needle matches at once). -/
def emitVecSearchText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (nested start/offset chase over the reified words; the `std::search` idiom: the outer start cursor walks while its window fits, the inner offset cursor walks the needle, a full window match returns the start, exhaustion returns `a.size()`). -/\n"
  ++ s!"def {name}_fwd (la lb : List (BitVec 32)) : Result Nat :=\n"
  ++ "  match outer la lb ((la.length + 1) * (lb.length + 1) + la.length + 1) 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok r => .ok r\n"
  ++ "where\n"
  ++ "  outer : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Result Nat\n"
  ++ "  | la, lb, 0, i =>\n"
  ++ "    if lb.length + i ≤ la.length then .error .AssertFail else .ok la.length\n"
  ++ "  | la, lb, fuel + 1, i =>\n"
  ++ "    if lb.length + i ≤ la.length then\n"
  ++ "      match inner la lb fuel 0 i with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok (j', _k') =>\n"
  ++ "        if j' == lb.length then .ok i\n"
  ++ "        else outer la lb fuel (i + 1)\n"
  ++ "    else .ok la.length\n"
  ++ "  inner : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat)\n"
  ++ "  | _, _, 0, j, k =>\n"
  ++ "    if j < lb.length then .error .AssertFail else .ok (j, k)\n"
  ++ "  | la, lb, fuel + 1, j, k =>\n"
  ++ "    if j < lb.length then\n"
  ++ "      match la[k]?, lb[j]? with\n"
  ++ "      | some x, some y =>\n"
  ++ "        if x != y then .ok (j, k) else inner la lb fuel (j + 1) (k + 1)\n"
  ++ "      | _, _ => .error .AssertFail\n"
  ++ "    else .ok (j, k)\n"

/-- Render the `vec_unique_copy` entry forward definition:
    the predecessor-kept squeeze scan over the reified input,
    writing survivors into the caller-sized record (the
    `std::unique_copy` idiom: empty input returns `0` up front,
    otherwise the seed store plants `a[0]` and the `(1, 1)`
    scan keeps `a[r]` iff it differs from the last recorded
    survivor; a short record fails loud). Returns the survivor
    count. -/
def emitVecUniqueCopyText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (predecessor-kept squeeze over the reified input into the caller-sized record; the `std::unique_copy` idiom: seed the first survivor, keep `a[r]` iff it differs from the last recorded survivor, short record fails loud; returns the survivor count). -/\n"
  ++ s!"def {name}_fwd (la : List (BitVec 32)) (lo : List (BitVec 32)) : Result Nat :=\n"
  ++ "  match la with\n"
  ++ "  | [] => .ok 0\n"
  ++ "  | a0 :: _ =>\n"
  ++ "    match lo[0]? with\n"
  ++ "    | none => .error .AssertFail\n"
  ++ "    | some _ =>\n"
  ++ "      match loop la (lo.set 0 a0) la.length 1 1 with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok (_, w, _) => .ok w\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | la, lo, 0, r, w => .ok (r, w, lo)\n"
  ++ "  | la, lo, fuel + 1, r, w =>\n"
  ++ "    if r < la.length then\n"
  ++ "      match la[r]?, lo[w - 1]? with\n"
  ++ "      | some y, some p =>\n"
  ++ "        if (y != p) then\n"
  ++ "          match lo[w]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some _ => loop la (lo.set w y) fuel (r + 1) (w + 1)\n"
  ++ "        else loop la lo fuel (r + 1) w\n"
  ++ "      | _, _ => .error .AssertFail\n"
  ++ "    else .ok (r, w, lo)\n"

/-- Render the `vec_reverse_copy` entry forward definition: the
    countdown scan over the reified words into the caller-sized
    record (empty short-circuits; the guard is the per-step
    `w < out.size()` check; returns the copied count). -/
def emitVecReverseCopyText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (countdown reverse over the reified input into the caller-sized record: read `a[j - 1]`, store at `out[w]`, short record fails loud; returns the copied count). -/\n"
  ++ s!"def {name}_fwd (la : List (BitVec 32)) (lo : List (BitVec 32)) : Result Nat :=\n"
  ++ "  match la with\n"
  ++ "  | [] => .ok 0\n"
  ++ "  | _ :: _ =>\n"
  ++ "    match loop la lo la.length 0 la.length with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok (w, _, _) => .ok w\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | la, lo, 0, w, j => .ok (w, j, lo)\n"
  ++ "  | la, lo, fuel + 1, w, j =>\n"
  ++ "    if 0 < j then\n"
  ++ "      match la[j - 1]?, lo[w]? with\n"
  ++ "      | some y, some _ => loop la (lo.set w y) fuel (w + 1) (j - 1)\n"
  ++ "      | _, _ => .error .AssertFail\n"
  ++ "    else .ok (w, j, lo)\n"

/-- Render the `vec_partition_copy` entry forward definition: the
    read-cursor scan over the reified words, recording keepers
    (`a[r] < pivot`, signed) into one caller-sized record and
    droppers into a second (the `std::partition_copy` idiom);
    returns the keeper count (the dropper count is implied).
    A short record on either side fails loud. -/
def emitVecPartitionCopyText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (read-cursor partition over the reified words; the `std::partition_copy` idiom with predicate `a[r] < pivot` (signed); caller-sized keeper and dropper records; returns the keeper count). -/\n"
  ++ s!"def {name}_fwd (la yes no : List (BitVec 32)) (pivot : BitVec 32) : Result Nat :=\n"
  ++ "  match loop la yes no la.length 0 0 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (_, wYes, _, _, _) => .ok wYes\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → List (BitVec 32) → List (BitVec 32) → Nat → Nat → Nat → Nat → Result (Nat × Nat × Nat × List (BitVec 32) × List (BitVec 32))\n"
  ++ "  | la, yes, no, 0, r, wYes, wNo => .ok (r, wYes, wNo, yes, no)\n"
  ++ "  | la, yes, no, fuel + 1, r, wYes, wNo =>\n"
  ++ "    if r < la.length then\n"
  ++ "      match la[r]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some y =>\n"
  ++ "        if y.slt pivot then\n"
  ++ "          match yes[wYes]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some _ => loop la (yes.set wYes y) no fuel (r + 1) (wYes + 1) wNo\n"
  ++ "        else\n"
  ++ "          match no[wNo]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some _ => loop la yes (no.set wNo y) fuel (r + 1) wYes (wNo + 1)\n"
  ++ "    else .ok (r, wYes, wNo, yes, no)\n"

/-- Render the `min_index` leaf forward definition: the forward
    min-scan over the reified words (guard-justified, total). -/
def emitVecMinIndexText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (forward min-scan over the reified words; guard-justified, total). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (lo : Nat) : Result Nat :=\n"
  ++ "  match loop l l.length (lo + 1) lo with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (m, _) => .ok m\n"
  ++ "where\n"
  ++ "  loop : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat)\n"
  ++ "  | l, 0, j, m => .ok (m, j)\n"
  ++ "  | l, fuel + 1, j, m =>\n"
  ++ "    if j < l.length then\n"
  ++ "      match l[j]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some x =>\n"
  ++ "        match l[m]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some y =>\n"
  ++ "          if x.slt y then loop l fuel (j + 1) j\n"
  ++ "          else loop l fuel (j + 1) m\n"
  ++ "    else .ok (m, j)\n"

/-- Render the `vec_selection_sort` entry forward definition: the
    iterative selection sort over the reified words (the leaf scan
    inlined as a `where` helper; guard-justified, total). -/
def emitVecSelectionSortText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (iterative selection sort over the reified words; guard-justified, total). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result (List (BitVec 32)) :=\n"
  ++ "  match loop l l.length l.length 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (_, l') => .ok l'\n"
  ++ "where\n"
  ++ "  minLoop : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat)\n"
  ++ "  | l, 0, j, m => .ok (m, j)\n"
  ++ "  | l, fuel + 1, j, m =>\n"
  ++ "    if j < l.length then\n"
  ++ "      match l[j]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some x =>\n"
  ++ "        match l[m]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some y =>\n"
  ++ "          if x.slt y then minLoop l fuel (j + 1) j\n"
  ++ "          else minLoop l fuel (j + 1) m\n"
  ++ "    else .ok (m, j)\n"
  ++ "  loop : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × List (BitVec 32))\n"
  ++ "  | l, 0, _, i => .ok (i, l)\n"
  ++ "  | l, fuel + 1, inner, i =>\n"
  ++ "    if i < l.length then\n"
  ++ "      match minLoop l inner (i + 1) i with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok (m, _) =>\n"
  ++ "        match l[i]?, l[m]? with\n"
  ++ "        | some x, some y => loop ((l.set i y).set m x) fuel inner (i + 1)\n"
  ++ "        | _, _ => .error .AssertFail\n"
  ++ "    else .ok (i, l)\n"

/-- Render the `merge_runs` ranged callee forward definition: the
    in-place segment merge over the reified words (`a[lo,mid)` and
    `a[mid,hi)` merged into `tmp[lo,hi)`; short `tmp` aborts loudly). -/
def emitVecMergeRunsText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (ranged two-pointer merge over the reified words; short `tmp` aborts). -/\n"
  ++ s!"def {name}_fwd (la lt : List (BitVec 32)) (lo mid hi : Nat) : Result (List (BitVec 32)) :=\n"
  ++ "  match main la lt lt ((mid - lo) + (hi - lo)) lo mid lo with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (i, j, k, lt') =>\n"
  ++ "    match drainI la lt' (mid - i) i k with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok (_, k', lt'') =>\n"
  ++ "      match drainJ la lt'' (hi - j) j k' with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok (_, _, lt''') => .ok lt'''\n"
  ++ "where\n"
  ++ "  main (la lt : List (BitVec 32)) : List (BitVec 32) → Nat → Nat → Nat → Nat → Result (Nat × Nat × Nat × List (BitVec 32))\n"
  ++ "  | acc, 0, i, j, k => .ok (i, j, k, acc)\n"
  ++ "  | acc, fuel + 1, i, j, k =>\n"
  ++ "    if i < mid then\n"
  ++ "      if j < hi then\n"
  ++ "        match acc[k]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some _ =>\n"
  ++ "          match la[i]?, la[j]? with\n"
  ++ "          | some x, some y =>\n"
  ++ "            if x.slt y then main la lt (acc.set k x) fuel (i + 1) j (k + 1)\n"
  ++ "            else main la lt (acc.set k y) fuel i (j + 1) (k + 1)\n"
  ++ "          | _, _ => .error .AssertFail\n"
  ++ "      else .ok (i, j, k, acc)\n"
  ++ "    else .ok (i, j, k, acc)\n"
  ++ "  drainI (la : List (BitVec 32)) : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | acc, 0, i, k => .ok (i, k, acc)\n"
  ++ "  | acc, fuel + 1, i, k =>\n"
  ++ "    if i < mid then\n"
  ++ "      match acc[k]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some _ =>\n"
  ++ "        match la[i]? with\n"
  ++ "        | some x => drainI la (acc.set k x) fuel (i + 1) (k + 1)\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "    else .ok (i, k, acc)\n"
  ++ "  drainJ (la : List (BitVec 32)) : List (BitVec 32) → Nat → Nat → Nat → Result (Nat × Nat × List (BitVec 32))\n"
  ++ "  | acc, 0, j, k => .ok (j, k, acc)\n"
  ++ "  | acc, fuel + 1, j, k =>\n"
  ++ "    if j < hi then\n"
  ++ "      match acc[k]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some _ =>\n"
  ++ "        match la[j]? with\n"
  ++ "        | some x => drainJ la (acc.set k x) fuel (j + 1) (k + 1)\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "    else .ok (j, k, acc)\n"

/-- Render the `vec_merge_sort` entry forward definition: bottom-up
    merge sort over the reified words (width-doubling passes merge
    segments through the ranged callee, copying back each pass; the
    segment merges run the proved ranged callee, so the rendering
    delegates to the verified forward function like the composer
    forwarders). -/
def emitVecMergeSortText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecMergeRuns\nimport Circe.Emit.VecMergeSort\n\n"
  ++ s!"/-- Pure translation of `{name}` (bottom-up merge sort; passes double `width` until it covers `n`). -/\n"
  ++ s!"def {name}_fwd (la lt : List (BitVec 32)) (F : Nat) : Result Value :=\n"
  ++ "  VecMergeSort.vecMergeSortFwd la lt F\n"

/-- Render the `dfs_reachable` entry forward definition: the
    seeded stack drain over the flat `n × n` matrix (iterative DFS,
    caller stack, reserve-upfront). The seed marks `vis[src]` and
    pushes `src`; the outer loop pops into `v` while `top != 0` and
    the inner row scan pushes every unvisited neighbour. Every vector
    access is fused-guard `at()`-style (miss is `AssertFail`, loud
    like `at()`-throw); the `u64` index arithmetic wraps. Fuel is
    structural on `F` (one per row-scan step and drain step). -/
def emitVecDfsText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (iterative DFS over the flat matrix; seed miss, stack miss, and matrix miss are `AssertFail`). -/\n"
  ++ s!"def {name}_seed_fwd (vis st : List (BitVec 32)) (src : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × List (BitVec 32)) :=\n"
  ++ "  match vis[src.toNat]? with\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "  | some _ =>\n"
  ++ "    match st[(BitVec.ofNat 64 0).toNat]? with\n"
  ++ "    | none => .error .AssertFail\n"
  ++ "    | some _ =>\n"
  ++ "      .ok (vis.set src.toNat 1,\n"
  ++ "        st.set 0 (BitVec.ofNat 32 src.toNat))\n"
  ++ "\n"
  ++ s!"def {name}_row_fwd (F : Nat) (m vis st : List (BitVec 32))\n"
  ++ "    (n v top count u : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if u.ult n then .error .AssertFail\n"
  ++ "    else .ok (vis, st, top, count, u)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if u.ult n then\n"
  ++ "      match m[(v * n + u).toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some g =>\n"
  ++ "        if g != (BitVec.ofNat 32 0) then\n"
  ++ "          match vis[u.toNat]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some w =>\n"
  ++ "            if w == (BitVec.ofNat 32 0) then\n"
  ++ "              match st[top.toNat]? with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some _ =>\n"
  ++ s!"                {name}_row_fwd F m (vis.set u.toNat 1)\n"
  ++ "                  (st.set top.toNat (BitVec.ofNat 32 u.toNat))\n"
  ++ "                  n v (top + 1) (count + 1) (u + 1)\n"
  ++ s!"            else {name}_row_fwd F m vis st n v top count (u + 1)\n"
  ++ s!"        else {name}_row_fwd F m vis st n v top count (u + 1)\n"
  ++ "    else .ok (vis, st, top, count, u)\n"
  ++ "\n"
  ++ s!"def {name}_drain_fwd (F : Nat) (m vis st : List (BitVec 32))\n"
  ++ "    (n top count v u : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if top != (BitVec.ofNat 64 0) then .error .AssertFail\n"
  ++ "    else .ok (vis, st, top, count, v, u)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if top != (BitVec.ofNat 64 0) then\n"
  ++ "      let top1 := top - 1\n"
  ++ "      match st[top1.toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some w =>\n"
  ++ s!"        match {name}_row_fwd F m vis st n (w.signExtend 64) top1 count 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok (vis', st', top', count', u') =>\n"
  ++ s!"          {name}_drain_fwd F m vis' st' n top' count' (w.signExtend 64) u'\n"
  ++ "    else .ok (vis, st, top, count, v, u)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m vis st : List (BitVec 32)) (n src : BitVec 64) : Result (BitVec 64) :=\n"
  ++ s!"  match {name}_seed_fwd vis st src with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (vis1, st1) =>\n"
  ++ s!"    match {name}_drain_fwd F m vis1 st1 n 1 1 0 0 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok (_, _, _, count, _, _) => .ok count\n"

/-- Render the `bfs_order` entry forward definition: the seeded
    queue drain over the flat `n × n` matrix (iterative BFS,
    caller queue, reserve-upfront). The seed marks `vis[src]` and
    enqueues `src`; each drain step dequeues `q[head]` into `v`,
    records the visit in `order[head]`, and advances head; the
    inner row scan enqueues every unvisited neighbour. Every
    vector access is fused-guard `at()`-style (miss is
    `AssertFail`, loud like `at()`-throw); the `u64` index
    arithmetic wraps. Fuel is structural on `F` (one per row-scan
    step and drain step). -/
def emitVecBfsText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (iterative BFS over the flat matrix; seed miss, queue miss, order miss, and matrix miss are `AssertFail`). -/\n"
  ++ s!"def {name}_seed_fwd (vis q : List (BitVec 32)) (src : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × List (BitVec 32)) :=\n"
  ++ "  match vis[src.toNat]? with\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "  | some _ =>\n"
  ++ "    match q[(BitVec.ofNat 64 0).toNat]? with\n"
  ++ "    | none => .error .AssertFail\n"
  ++ "    | some _ =>\n"
  ++ "      .ok (vis.set src.toNat 1,\n"
  ++ "        q.set 0 (BitVec.ofNat 32 src.toNat))\n"
  ++ "\n"
  ++ s!"def {name}_row_fwd (F : Nat) (m vis q : List (BitVec 32))\n"
  ++ "    (n v tail count u : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if u.ult n then .error .AssertFail\n"
  ++ "    else .ok (vis, q, tail, count, u)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if u.ult n then\n"
  ++ "      match m[(v * n + u).toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some g =>\n"
  ++ "        if g != (BitVec.ofNat 32 0) then\n"
  ++ "          match vis[u.toNat]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some w =>\n"
  ++ "            if w == (BitVec.ofNat 32 0) then\n"
  ++ "              match q[tail.toNat]? with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some _ =>\n"
  ++ s!"                {name}_row_fwd F m (vis.set u.toNat 1)\n"
  ++ "                  (q.set tail.toNat (BitVec.ofNat 32 u.toNat))\n"
  ++ "                  n v (tail + 1) (count + 1) (u + 1)\n"
  ++ s!"            else {name}_row_fwd F m vis q n v tail count (u + 1)\n"
  ++ s!"        else {name}_row_fwd F m vis q n v tail count (u + 1)\n"
  ++ "    else .ok (vis, q, tail, count, u)\n"
  ++ "\n"
  ++ s!"def {name}_drain_fwd (F : Nat) (m vis q order : List (BitVec 32))\n"
  ++ "    (n head tail count v u : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if head != tail then .error .AssertFail\n"
  ++ "    else .ok (vis, q, order, head, tail, count, v, u)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if head != tail then\n"
  ++ "      match q[head.toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some w =>\n"
  ++ "        match order[head.toNat]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some _ =>\n"
  ++ s!"          match {name}_row_fwd F m vis q n (w.signExtend 64) tail count 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok (vis', q', tail', count', u') =>\n"
  ++ s!"          {name}_drain_fwd F m vis' q' (order.set head.toNat w)\n"
  ++ "            n (head + 1) tail' count' (w.signExtend 64) u'\n"
  ++ "    else .ok (vis, q, order, head, tail, count, v, u)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (m vis q order : List (BitVec 32)) (n src : BitVec 64) : Result (BitVec 64) :=\n"
  ++ s!"  match {name}_seed_fwd vis q src with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (vis1, q1) =>\n"
  ++ s!"    match {name}_drain_fwd F m vis1 q1 order n 0 1 1 0 0 with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok (_, _, _, _, _, count, _, _) => .ok count\n"

/-- Render the `dfs_grow` entry forward definition: the seeded
    stack drain over the flat `n × n` matrix with a caller-grown
    stack (the seed pushes `src` through the `push_back` composer;
    each discovery push reuses the popped slot when one is free and
    grows through the composer past the high-water mark; the
    rendering delegates to the verified forward function like the
    composer forwarders). -/
def emitVecDfsGrowText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecDfsGrow\n\n"
  ++ s!"/-- Pure translation of `{name}` (growing-stack DFS over the flat matrix; seed miss, stack miss, and matrix miss are `AssertFail`). -/\n"
  ++ s!"def {name}_fwd (F : Nat) (mL visL : List (BitVec 32)) (b : Vec32) (len cap : Nat) (n src : BitVec 64) : Result Value :=\n"
  ++ "  dfsGrowFwd F mL visL b len cap n src\n"

/-- Render the `vec_quicksort` entry forward definition: recursive
    quicksort over the reified words (ranges shrink strictly, fuel
    steps down per `callProg` — the rendering delegates to the
    verified forward function like the composer forwarders). -/
def emitVecQuicksortText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecQuicksort\n\n"
  ++ s!"/-- Pure translation of `{name}` (recursive Lomuto quicksort over `[lo, hi)`; fuel is the call-depth budget). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (lo hi F : Nat) : Result (List (BitVec 32)) :=\n"
  ++ "  VecQuicksort.vecQuicksortFwd l F lo hi\n"

/-- Render the `heap_sort` entry forward definition: iterative
    in-place heapsort over the reified words (down-counting heapify
    drain + extract-max drain; fuel is the drain/sift budget — the
    rendering delegates to the verified forward function like the
    composer forwarders). -/
def emitVecHeapSortText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecHeapSort\n\n"
  ++ s!"/-- Pure translation of `{name}` (iterative in-place heapsort over `[0, n)`; fuel is the drain/sift budget). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) (n F : Nat) : Result (List (BitVec 32)) :=\n"
  ++ "  match heapSortFwd F l (BitVec.ofNat 64 n) with\n"
  ++ "  | .ok (.stdVecVal l') => .ok l'\n"
  ++ "  | .ok _ => .error .AssertFail\n"
  ++ "  | .error e => .error e\n"

/-- Render the `vec_at_one` entry forward definition: the `at(0)` read
    over the reified words. -/
def emitVecAtOneText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `at(0)` read; `AssertFail` on empty). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match l[0]? with\n"
  ++ "  | some x => if 0 < l.length then .ok x else .error .AssertFail\n"
  ++ "  | none => .error .AssertFail\n"

/-- Render the `iter_next_deref` entry forward definition:
    the second-element read; `AssertFail` below length 2. -/
def emitIterNextDerefText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the advanced-iterator read; `AssertFail` below length 2). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  match l[1]? with\n"
  ++ "  | some x => if 1 < l.length then .ok x else .error .AssertFail\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "\n"

/-- Render the `vec_read_sum` entry forward definition: the
    checked-add fold over the reified words (the tag-erased
    `stdVecReadSumFwd`; the local `go` mirrors `stdVecFold` arm for
    arm, `nsw` errors short-circuit through the `do`). -/
def emitStdVecReadSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (index-sum over the reified words; `nsw` overflow is loud). -/\n"
  ++ s!"def {name}_fwd (l : List (BitVec 32)) : Result (BitVec 32) :=\n"
  ++ "  go l 0\n"
  ++ "where go : List (BitVec 32) → BitVec 32 → Result (BitVec 32)\n"
  ++ "  | [], acc => .ok acc\n"
  ++ "  | x :: xs, acc => do\n"
  ++ "      let a ← checkedAddI32 acc x\n"
  ++ "      go xs a\n"

/-- Render the default-ctor forward definition: the empty triple
    (the tag-erased `stdVecEmptyCtorFwd`). -/
def emitStdVecEmptyCtorText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the default-ctor chain fuses to the empty triple). -/\n"
  ++ s!"def {name}_fwd : Vec32 × Nat × Nat :=\n"
  ++ "  (⟨[], false⟩, 0, 0)\n"

/-- Render the empty-effect forward definition: void as `i32 0`
    (the tag-erased `stdVecUnitFwd`). -/
def emitStdVecUnitText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (empty effect: void as `i32 0`). -/\n"
  ++ s!"def {name}_fwd : BitVec 32 :=\n"
  ++ "  BitVec.ofNat 32 0\n"

/-- Render the destructor forward definition: the `0 < cap`-guarded
    consume (the tag-erased `stdVecDtorFwd`, triple threading). -/
def emitStdVecDtorText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `0 < cap`-guarded consume; the destroy range is a no-op for `int`). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) : Result (Vec32 × Nat × Nat) :=\n"
  ++ "  if 0 < cap then\n"
  ++ "    match vecFree b with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok b' => .ok (b', len, cap)\n"
  ++ "  else .ok (b, len, cap)\n"

/-- Render the destroy-range forward definition (the tag-erased
    `stdVecDestroyNoopFwd`). -/
def emitStdVecDestroyNoopText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the trivial-`int` destroy range: nothing destroyed). -/\n"
  ++ s!"def {name}_fwd (_a _b : BitVec 64) : BitVec 32 :=\n"
  ++ "  BitVec.ofNat 32 0\n"

/-- Render the element-destroy forward definition (the tag-erased
    `stdVecDestroyPtrFwd`). -/
def emitStdVecDestroyPtrText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (element destroy: no-op for `int`). -/\n"
  ++ s!"def {name}_fwd (_p : BitVec 64) : BitVec 32 :=\n"
  ++ "  BitVec.ofNat 32 0\n"

/-- Render the allocator-projection forward definition (the
    tag-erased `stdVecGetTpFwd`). -/
def emitStdVecGetTpText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_impl` access fuses to the erased allocator). -/\n"
  ++ s!"def {name}_fwd : BitVec 32 :=\n"
  ++ "  BitVec.ofNat 32 0\n"

/-- Render the max-size forward definition: the `diffmax` const
    (the tag-erased `stdVecDiffMaxFwd`). -/
def emitStdVecDiffMaxText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the max-size chain folds to `diffmax`). -/\n"
  ++ s!"def {name}_fwd : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 2305843009213693951\n"

/-- Render the `std::max` forward definition (the tag-erased
    `stdVecMaxFwd`). -/
def emitStdVecMaxText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the early-return-`if` max over `u64`). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 64) : BitVec 64 :=\n"
  ++ "  if a.ult b then b else a\n"

/-- Render the `std::min` forward definition (the tag-erased
    `stdVecMinFwd`). -/
def emitStdVecMinText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the early-return-`if` min over `u64`). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 64) : BitVec 64 :=\n"
  ++ "  if b.ult a then b else a\n"

/-- Render the `_M_check_len` forward definition (the tag-erased
    `stdVecCheckLenFwd`: `length_error` is loud, over-`maxDiff`
    clamps to `maxDiff`). -/
def emitStdVecCheckLenText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (checked length with `maxDiff` clamp; the throw fuses to `fail`). -/\n"
  ++ s!"def {name}_fwd (len : Nat) (n : BitVec 64) : Result (BitVec 64) :=\n"
  ++ "  if (BitVec.ofNat 64 2305843009213693951 - BitVec.ofNat 64 len).ult n then\n"
  ++ "    .error .AssertFail\n"
  ++ "  else if (BitVec.ofNat 64 len +\n"
  ++ "      (if (BitVec.ofNat 64 len).ult n then n\n"
  ++ "        else BitVec.ofNat 64 len)).ult (BitVec.ofNat 64 len) then\n"
  ++ "    .ok (BitVec.ofNat 64 2305843009213693951)\n"
  ++ "  else if (BitVec.ofNat 64 2305843009213693951).ult (BitVec.ofNat 64 len +\n"
  ++ "      (if (BitVec.ofNat 64 len).ult n then n\n"
  ++ "        else BitVec.ofNat 64 len)) then\n"
  ++ "    .ok (BitVec.ofNat 64 2305843009213693951)\n"
  ++ "  else\n"
  ++ "    .ok (BitVec.ofNat 64 len +\n"
  ++ "      (if (BitVec.ofNat 64 len).ult n then n\n"
  ++ "        else BitVec.ofNat 64 len))\n"

/-- Render the `begin` forward definition (the tag-erased
    `stdVecBeginFwd`). -/
def emitStdVecBeginText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_start` load fuses to the `0` offset). -/\n"
  ++ s!"def {name}_fwd : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 0\n"

/-- Render the `end` forward definition (the tag-erased
    `stdVecEndFwd`). -/
def emitStdVecEndText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_finish` load fuses to the `len` offset). -/\n"
  ++ s!"def {name}_fwd (len : Nat) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 len\n"

/-- Render the `capacity` forward definition (the tag-erased
    `stdVecGrowCapacityFwd`). -/
def emitStdVecCapacityText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `_M_end_of_storage` load fuses to the `cap` offset). -/\n"
  ++ s!"def {name}_fwd (cap : Nat) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 cap\n"

/-- Render the `back` forward definition (the tag-erased
    `stdVecBackFwd`). -/
def emitStdVecBackText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `end` / `miEl` / `deref` chain fuses to `len - 1`). -/\n"
  ++ s!"def {name}_fwd (len : Nat) : BitVec 64 :=\n"
  ++ "  BitVec.ofNat 64 len - 1\n"

/-- Render the iterator-identity forward definition (the tag-erased
    `stdVecIterIdFwd`). -/
def emitStdVecIterIdText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the stored pointer is the offset). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 64) : BitVec 64 :=\n"
  ++ "  x\n"

/-- Render the `miEl` forward definition (the tag-erased
    `stdVecMinusElFwd`). -/
def emitStdVecMinusElText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`cir.minus` + `ptr_stride` fuse to wrapping `usub`). -/\n"
  ++ s!"def {name}_fwd (it n : BitVec 64) : BitVec 64 :=\n"
  ++ "  it - n\n"

/-- Render the `plEl` forward definition (the tag-erased
    `stdVecPlusElFwd`: the `miEl` twin with wrapping `uadd`). -/
def emitStdVecPlusElText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`base` + `ptr_stride` fuse to wrapping `uadd`). -/\n"
  ++ s!"def {name}_fwd (it n : BitVec 64) : BitVec 64 :=\n"
  ++ "  it + n\n"

/-- Render the `mi` forward definition (the tag-erased
    `stdVecMinusFwd`; `s64` erases to the 64-bit word). -/
def emitStdVecMinusText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the double `base` + `ptr_diff` fuse to bit-exact `s64diff`). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 64) : BitVec 64 :=\n"
  ++ "  a - b\n"

/-- Render the const-iterator `operator==` forward definition (the
    tag-erased `stdVecIterEqFwd`: the double const-`base` + `cmp`
    fuse to `ueq` over erased offsets). -/
def emitStdVecIterEqText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (equality of erased offsets). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 64) : Bool :=\n"
  ++ "  a == b\n"

/-- Render the inequality forward definition (the tag-erased
    `stdVecIterNeFwd`: `une` of erased offsets). -/
def emitStdVecIterNeText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (inequality of erased offsets). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 64) : Bool :=\n"
  ++ "  a != b\n"

/-- Render the allocate forward definition (the tag-erased
    `stdVecAllocFwd`: `n > maxDiff` is loud, `n == 0` is the empty
    triple, else fresh storage). -/
def emitStdVecAllocText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (fresh storage like `boxNew`; the over-max throw pair fuses to `fail`). -/\n"
  ++ s!"def {name}_fwd (n : BitVec 64) : Result (Vec32 × Nat × Nat) :=\n"
  ++ "  if (BitVec.ofNat 64 0).ult n then\n"
  ++ "    if (BitVec.ofNat 64 2305843009213693951).ult n then .error .AssertFail\n"
  ++ "    else .ok (⟨List.replicate n.toNat 0, false⟩, 0, n.toNat)\n"
  ++ "  else .ok (⟨[], false⟩, 0, 0)\n"

/-- Render the deallocate forward definition (the tag-erased
    `stdVecDeallocFwd`: unconditional consume). -/
def emitStdVecDeallocText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (unconditional consume; operator `delete` consumes the token). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) : Result (Vec32 × Nat × Nat) :=\n"
  ++ "  match vecFree b with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok b' => .ok (b', len, cap)\n"

/-- Render the `_M_deallocate` forward definition (the tag-erased
    `stdVecDeallocGuardFwd`: the `n == 0` test around the consume). -/
def emitStdVecDeallocGuardText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (the `ptr_to_bool` guard as the `n == 0` test). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (n : BitVec 64) : Result (Vec32 × Nat × Nat) :=\n"
  ++ "  if (BitVec.ofNat 64 0).ult n then\n"
  ++ "    match vecFree b with\n"
  ++ "    | .error e => .error e\n"
  ++ "    | .ok b' => .ok (b', len, cap)\n"
  ++ "  else .ok (b, len, cap)\n"

/-- Render the `construct` forward definition (the tag-erased
    `stdVecConstructFwd`: placement store, updated triple). -/
def emitStdVecConstructText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (placement store of the `i32` word at the `u64` offset). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (p : BitVec 64) (x : BitVec 32) : Result (Vec32 × Nat × Nat) :=\n"
  ++ "  match vecSet b p.toNat x with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok b' => .ok (b', len, cap)\n"

/-- Render the relocate forward definition (the tag-erased
    `stdVecRelocFwd`: the `memmove`-fused bulk copy). -/
def emitStdVecRelocText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.GrowFwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (the copy loop over the destination triple; the source triple is unchanged). -/\n"
  ++ s!"def {name}_fwd (bS : Vec32) (lenS : Nat) (_capS : Nat) (bD : Vec32) (lenD capD : Nat) (first last result : BitVec 64) : Result (Vec32 × Nat × Nat) :=\n"
  ++ "  match stdVecBlitFold bS.val lenS bS.freed bD result.toNat first.toNat (last.toNat - first.toNat) with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok bD' => .ok (bD', lenD, capD)\n"

/-- Render the `_M_realloc_insert` growth composition (the tag-erased
    `stdVecGrowReallocFwd`: the bind chain over the frozen b1 leaf
    forwards). -/
def emitStdVecGrowReallocText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (the growth composition over the frozen leaf forwards). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (pos : BitVec 64) (x : BitVec 32) : Result Value :=\n"
  ++ "  (stdVecCheckLenFwd len (BitVec.ofNat 64 1)).bind fun ckv =>\n"
  ++ "  (vecGrowU64 ckv).bind fun newlen =>\n"
  ++ "  (stdVecBeginFwd).bind fun bgv =>\n"
  ++ "  (vecGrowU64 bgv).bind fun bpos =>\n"
  ++ "  (stdVecMinusFwd pos bpos).bind fun miv =>\n"
  ++ "  (vecGrowI64 miv).bind fun kd =>\n"
  ++ "  (stdVecAllocFwd newlen).bind fun alv =>\n"
  ++ "  (vecGrowOwned alv).bind fun (bNew, lenA, capA) =>\n"
  ++ "  (stdVecConstructFwd bNew lenA capA kd x).bind fun conv =>\n"
  ++ "  (vecGrowOwned conv).bind fun (bC, lenC, capC) =>\n"
  ++ "  (stdVecRelocFwd b len cap bC lenC capC (BitVec.ofNat 64 0) kd\n"
  ++ "    (BitVec.ofNat 64 0)).bind fun r1v =>\n"
  ++ "  (vecGrowOwned r1v).bind fun (bR1, lenR1, capR1) =>\n"
  ++ "  (stdVecRelocFwd b len cap bR1 lenR1 capR1 kd (BitVec.ofNat 64 len)\n"
  ++ "    (kd + BitVec.ofNat 64 1)).bind fun r2v =>\n"
  ++ "  (vecGrowOwned r2v).bind fun (bR2, _, capR2) =>\n"
  ++ "  (stdVecDeallocGuardFwd b len cap (BitVec.ofNat 64 cap)).bind fun _ =>\n"
  ++ "  .ok (.stdVecOwned bR2\n"
  ++ "    ((BitVec.ofNat 64 len + BitVec.ofNat 64 1).toNat) capR2)\n"

/-- Render the `reserve` growth composition (the tag-erased
    `stdVecReserveFwd`: the `max_size` throw arm fuses to `fail`, the
    `capacity < n` arm threads the owned triple through the frozen
    allocate / relocate / deallocate leaves, otherwise passthrough). -/
def emitStdVecReserveText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (the guarded composition over the frozen leaf forwards). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (n : BitVec 64) : Result Value :=\n"
  ++ "  if stdVecMaxDiffBV.ult n then .error .AssertFail\n"
  ++ "  else if (BitVec.ofNat 64 cap).ult n then\n"
  ++ "    (stdVecAllocFwd n).bind fun alv =>\n"
  ++ "    (vecGrowOwned alv).bind fun (bNew, lenA, capA) =>\n"
  ++ "    (stdVecRelocFwd b len cap bNew lenA capA (BitVec.ofNat 64 0)\n"
  ++ "      (BitVec.ofNat 64 len) (BitVec.ofNat 64 0)).bind fun rlv =>\n"
  ++ "    (vecGrowOwned rlv).bind fun (bR, _lenR, capR) =>\n"
  ++ "    (stdVecDeallocGuardFwd b len cap\n"
  ++ "      (BitVec.ofNat 64 cap)).bind fun _ =>\n"
  ++ "    .ok (.stdVecOwned bR ((BitVec.ofNat 64 len).toNat) capR)\n"
  ++ "  else .ok (.stdVecOwned b len cap)\n"

/-- Render the `emplace_back` composer (the tag-erased
    `stdVecEmplaceBackFwd`: capacity dispatch — slow arm is the
    realloc bind chain at `pos = len`, fast arm is the construct
    forward at `len` with length `len + 1`). -/
def emitStdVecEmplaceBackText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (fast construct / slow realloc composition over the frozen leaf forwards). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (x : BitVec 32) : Result Value :=\n"
  ++ "  if len == cap then\n"
  ++ "    (stdVecCheckLenFwd len (BitVec.ofNat 64 1)).bind fun ckv =>\n"
  ++ "    (vecGrowU64 ckv).bind fun newlen =>\n"
  ++ "    (stdVecBeginFwd).bind fun bgv =>\n"
  ++ "    (vecGrowU64 bgv).bind fun bpos =>\n"
  ++ "    (stdVecMinusFwd (BitVec.ofNat 64 len) bpos).bind fun miv =>\n"
  ++ "    (vecGrowI64 miv).bind fun kd =>\n"
  ++ "    (stdVecAllocFwd newlen).bind fun alv =>\n"
  ++ "    (vecGrowOwned alv).bind fun (bNew, lenA, capA) =>\n"
  ++ "    (stdVecConstructFwd bNew lenA capA kd x).bind fun conv =>\n"
  ++ "    (vecGrowOwned conv).bind fun (bC, lenC, capC) =>\n"
  ++ "    (stdVecRelocFwd b len cap bC lenC capC (BitVec.ofNat 64 0) kd\n"
  ++ "      (BitVec.ofNat 64 0)).bind fun r1v =>\n"
  ++ "    (vecGrowOwned r1v).bind fun (bR1, lenR1, capR1) =>\n"
  ++ "    (stdVecRelocFwd b len cap bR1 lenR1 capR1 kd (BitVec.ofNat 64 len)\n"
  ++ "      (kd + BitVec.ofNat 64 1)).bind fun r2v =>\n"
  ++ "    (vecGrowOwned r2v).bind fun (bR2, _, capR2) =>\n"
  ++ "    (stdVecDeallocGuardFwd b len cap (BitVec.ofNat 64 cap)).bind fun _ =>\n"
  ++ "    .ok (.stdVecOwned bR2\n"
  ++ "      ((BitVec.ofNat 64 len + BitVec.ofNat 64 1).toNat) capR2)\n"
  ++ "  else (stdVecConstructFwd b len cap (BitVec.ofNat 64 len) x).bind fun conv =>\n"
  ++ "    (vecGrowOwned conv).bind fun (b', _, _) =>\n"
  ++ "    .ok (.stdVecOwned b' (len + 1) cap)\n"

/-- Render the `push_back` forwarder definition: direct delegation to
    the verified `stdVecPushBackFwd` (the discarded reference never
    affects the triple; cf. `emitTranslateText` delegating to the
    verified `M2Fwd` op). -/
def emitStdVecPushBackText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (single-`callProg` forwarder into the proved `emplace_back` composer). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (x : BitVec 32) : Result Value :=\n"
  ++ "  stdVecPushBackFwd b len cap x\n"

/-- Render the backward-shift composition (the tag-erased
    `stdVecShiftBackFwd`: the descending blit over the owned triple). -/
def emitStdVecShiftBackText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (the guarded `memmove` chain fuses to the descending blit). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (first last result : BitVec 64) : Result Value :=\n"
  ++ "  stdVecShiftBackFwd b len cap first last result\n"

/-- Render the `_M_insert_aux` composition (the tag-erased
    `stdVecInsertAuxFwd`: copy-last-to-finish, shift right, write
    at `pos`). -/
def emitStdVecInsertAuxText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (room-guaranteed insert at `pos`). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (pos : BitVec 64) (x : BitVec 32) : Result Value :=\n"
  ++ "  stdVecInsertAuxFwd b len cap pos x\n"

/-- Render the `_M_insert_rval` composition (the tag-erased
    `stdVecInsertRvalFwd`: the 2-arm router over construct / aux /
    realloc). -/
def emitStdVecInsertRvalText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (room/fast, room/slow, full-capacity arms). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (pos : BitVec 64) (x : BitVec 32) : Result Value :=\n"
  ++ "  stdVecInsertRvalFwd b len cap pos x\n"

/-- Render the `insert` forwarder (the tag-erased `stdVecInsertFwd`:
    single delegation into the proved `_M_insert_rval` composer). -/
def emitStdVecInsertText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (single-`callProg` forwarder into the proved `insert_rval` composer). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (pos : BitVec 64) (x : BitVec 32) : Result Value :=\n"
  ++ "  stdVecInsertFwd b len cap pos x\n"

/-- Render the closed `vec_push_sum` entry: direct delegation to the
    verified `vecPushSumEntryFwd` (default ctor, three pushes, three
    reads, two adds, destructor; cf. `emitTranslateText` delegating to
    the verified `M2Fwd` op). -/
def emitVecPushSumEntryText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (closed entry over the proved growth composers). -/\n"
  ++ s!"def {name}_fwd : Result Value :=\n"
  ++ "  vecPushSumEntryFwd\n"

/-- Render the closed `vec_reserve_sum` entry: direct delegation to the
    verified `vecReserveSumEntryFwd` (default ctor, `reserve(10)`, two
    pushes, two reads, one add, destructor; cf. `emitVecPushSumEntryText`
    delegating to the verified `vecPushSumEntryFwd`). -/
def emitVecReserveSumEntryText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (closed entry over the proved growth composers). -/\n"
  ++ s!"def {name}_fwd : Result Value :=\n"
  ++ "  vecReserveSumEntryFwd\n"

/-- Render the closed `vec_insert_sum` entry: direct delegation to the
    verified `vecInsertSumEntryFwd` (default ctor, `reserve(10)`, two
    pushes, `begin` + one step, one `insert`, three reads, two adds,
    destructor; cf. `emitVecReserveSumEntryText` delegating to the
    verified `vecReserveSumEntryFwd`). -/
def emitVecInsertSumEntryText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (closed entry over the proved growth composers). -/\n"
  ++ s!"def {name}_fwd : Result Value :=\n"
  ++ "  vecInsertSumEntryFwd\n"

/-- Render the forward-shift composition (the tag-erased
    `stdVecShiftDownFwd`: the ascending blit over the owned triple). -/
def emitStdVecShiftDownText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (the guarded `memmove` chain fuses to the ascending blit). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (first last result : BitVec 64) : Result Value :=\n"
  ++ "  stdVecShiftDownFwd b len cap first last result\n"

/-- Render the `_M_erase` composition (the tag-erased
    `stdVecEraseCoreFwd`: guarded shift-down + shrink). -/
def emitStdVecEraseCoreText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (last-position fast arm, shift-down slow arm). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (pos : BitVec 64) : Result Value :=\n"
  ++ "  stdVecEraseCoreFwd b len cap pos\n"

/-- Render the `erase` forwarder (the tag-erased `stdVecEraseFwd`:
    single delegation into the proved `_M_erase` composer). -/
def emitStdVecEraseText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (single-`callProg` forwarder into the proved `erase` core). -/\n"
  ++ s!"def {name}_fwd (b : Vec32) (len cap : Nat) (pos : BitVec 64) : Result Value :=\n"
  ++ "  stdVecEraseFwd b len cap pos\n"

/-- Render the closed `vec_erase_sum` entry: direct delegation to the
    verified `vecEraseSumEntryFwd` (default ctor, `reserve(10)`,
    three pushes, `begin` + one step, one `erase`, two reads, one
    add, destructor). -/
def emitVecEraseSumEntryText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.VecGrow\nimport Circe.Emit.VecCompose\n\n"
  ++ s!"/-- Pure translation of `{name}` (closed entry over the proved growth composers). -/\n"
  ++ s!"def {name}_fwd : Result Value :=\n"
  ++ "  vecEraseSumEntryFwd\n"

/-- Render the `translate` forward definition: direct delegation to the
    verified `M2Fwd` op `pointTranslate` (field-wise checked addition;
    `translateFwd_*` bridge lemmas certify the delegation). -/
def emitTranslateText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (field-wise `Point` translation). -/\n"
  ++ s!"def {name}_fwd (p : Point) (dx dy : BitVec 32) : Result Point :=\n"
  ++ "  pointTranslate p dx dy\n"

/-- Render the `_ZNK5Point3sumEv` method-leaf forward definition:
    direct delegation to the verified `M2Fwd` op `pointSum`
    (`methodSumFwd_*` bridges certify the delegation). -/
def emitMethodSumText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (POD const-method `sum`: checked field addition). -/\n"
  ++ s!"def {name}_fwd (p : Point) : Result (BitVec 32) :=\n"
  ++ "  pointSum p\n"

/-- Render the `_Z13point_sum_refRK5Point` entry forward definition:
    direct delegation to `pointSum` (same `M2Fwd` op as the leaf, see
    `pointSumRefFwd_is_call`). -/
def emitPointSumRefText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (delegates to the `sum` method body). -/\n"
  ++ s!"def {name}_fwd (p : Point) : Result (BitVec 32) :=\n"
  ++ "  pointSum p\n"

/-- Render the `_ZN3AccC2Ev` ctor-leaf forward definition: the
    field-init (`accCtor` = `0`; `evalFuncFuel_accCtor` certifies it). -/
def emitAccCtorText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (value ctor: field-init `s = 0`). -/\n"
  ++ s!"def {name}_fwd : Result (BitVec 32) :=\n"
  ++ "  .ok accCtor\n"

/-- Render the `_ZN3Acc3addEi` method-leaf forward definition: checked
    `s += v` (`accAddFwd_ok/err` bridges certify the delegation). -/
def emitAccAddText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (mutating `add`: checked field addition). -/\n"
  ++ s!"def {name}_fwd (s v : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  accAdd s v\n"

/-- Render the `_ZNK3Acc3getEv` getter-leaf forward definition
    (identity; `evalFuncFuel_accGet` certifies it). -/
def emitAccGetText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (const getter: identity). -/\n"
  ++ s!"def {name}_fwd (s : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  accGet s\n"

/-- Render the `_ZN3AccD2Ev` trivial-dtor-leaf forward definition
    (no-op identity; `evalFuncFuel_accDtor` certifies it). -/
def emitAccDtorText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (trivial dtor: no-op identity). -/\n"
  ++ s!"def {name}_fwd (t : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  accDtor t\n"

/-- Render the `_Z7acc_twoii` entry forward definition: direct
    delegation to `accTwo` (ctor-init + two checked adds; see
    `evalProgFunc_accTwo`). -/
def emitAccTwoText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (ctor + two `add` + `get`, dtor no-op). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  accTwo a b\n"

/-- Render the Guard ctor-leaf forward definition
    (identity; `evalFuncFuel_guardCtor` certifies it). -/
def emitGuardCtorText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Guard\n\n"
  ++ s!"/-- Pure translation of `{name}` (arg-taking ctor: field-init identity). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result Value :=\n"
  ++ "  guardCtorFwd x\n"

/-- Render the Guard entry forward definition: direct
    delegation to `guardGetFwd` (ctor + get + dtor no-op;
    see `evalProgFunc_guardGet`). -/
def emitGuardGetText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.Guard\n\n"
  ++ s!"/-- Pure translation of `{name}` (ctor + `get`, dtor no-op). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result Value :=\n"
  ++ "  guardGetFwd x\n"

/-- Render the `_ZN3AccC2EOS_` move-ctor-leaf forward definition:
    destination takes the source word (`accMoveCtorFwd_is_ok`
    certifies it; the source-zeroing store is entry-level). -/
def emitAccMoveCtorText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (move ctor: dst takes src word). -/\n"
  ++ s!"def {name}_fwd (d s : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  accMoveCtor d s\n"

/-- Render the `_Z8move_accii` entry forward definition: direct
    delegation to `moveAcc` (ctor + `add` + move + zeroing `assign` +
    `add` + `get`, dtors no-op; see `evalProgFunc_moveAcc`). -/
def emitMoveAccText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (move + two `add` + `get`, dtors no-op). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  moveAcc a b\n"

/-- Render the `_Z11scope_earlyii` entry forward definition: direct
    delegation to `scopeEarly` (early `get` on `a == b`, else second
    `add` + `get`, dtors no-op; see `evalProgFunc_scopeEarly`). -/
def emitScopeEarlyText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (early return + `add` + `get`, dtors no-op). -/\n"
  ++ s!"def {name}_fwd (a b : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  scopeEarly a b\n"

/-- Render the `_Z11box_throughi` entry forward definition: direct
    delegation to `boxThrough` (`new` → read → `delete` passthrough;
    see `evalFuncFuel_boxThrough`). -/
def emitBoxThroughText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.M2Fwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (`new` → read → `delete` passthrough). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  boxThrough x\n"

/-- Render the `nested_sum` forward definition: the double fold over
    `FlowFwd.nestedSumU32` (both bounds travel as words; fuel sufficiency
    is the `emit_correct_nested` side condition). -/
def emitNestedText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.FlowFwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (nested bounded `u32` loops, wrapping). -/\n"
  ++ s!"def {name}_fwd (n m : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (nestedSumU32 n.toNat m.toNat)\n"

/-- Render the `skip_sum` forward definition (`break` caps iterations
    at 9, so no fuel hypothesis is needed downstream). -/
def emitSkipText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.FlowFwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (bounded loop with `break`/`continue`, wrapping). -/\n"
  ++ s!"def {name}_fwd (n : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (skipSumU32 n.toNat)\n"

/-- Render the `find_eq` forward definition (early return lowered to
    `FlowFwd.findEqOut`: first match, else length, else `OOB`). Stated
    over `BitVec` (not `Value`): rendered files import
    `Circe.Base` + `Circe.Emit.FlowFwd`, and tag erasure is trusted
    rendering anyway. -/
def emitFindEqText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\nimport Circe.Emit.FlowFwd\n\n"
  ++ s!"/-- Pure translation of `{name}` (bounded search with early return). -/\n"
  ++ s!"def {name}_fwd (a : List (BitVec 32)) (n k : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  findEqOut a n.toNat k\n"

/-- Render the `cls` forward definition (switch lowered to an
    if-chain on `ueq`). -/
def emitClsText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`switch` lowered to an if-chain). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if x == 0 then .ok 10\n"
  ++ "  else if x == 1 then .ok 20\n"
  ++ "  else .ok 30\n"

/-- Render the `cls_fall` forward definition (empty `case 0` falls
    through to `case 1`: both arms answer `10`). -/
def emitClsFallText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`switch` with fallthrough, lowered to an if-chain). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if x == 0 then .ok 10\n"
  ++ "  else if x == 1 then .ok 10\n"
  ++ "  else .ok 30\n"

/-- Render the `cls_dense` forward definition (eight equality cases +
    default, lowered to an 8-deep if-chain). -/
def emitClsDenseText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (dense `switch`, lowered to an if-chain). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  if x == 0 then .ok 0\n"
  ++ "  else if x == 1 then .ok 10\n"
  ++ "  else if x == 2 then .ok 20\n"
  ++ "  else if x == 3 then .ok 30\n"
  ++ "  else if x == 4 then .ok 40\n"
  ++ "  else if x == 5 then .ok 50\n"
  ++ "  else if x == 6 then .ok 60\n"
  ++ "  else if x == 7 then .ok 70\n"
  ++ "  else .ok 80\n"

/-- Render the `cls_break` forward definition (guarded assigns over a
    `99`-initialized local, value-level). -/
def emitClsBreakText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (break-`switch` without default, value-level). -/\n"
  ++ s!"def {name}_fwd (x : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (if x == 0 then 10 else if x == 1 then 20 else 99)\n"

/-- Render the `cls_add` forward definition (compute cases as wrapping
    adds, value-level). -/
def emitClsAddText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (`switch` with compute bodies, value-level). -/\n"
  ++ s!"def {name}_fwd (x y : BitVec 32) : Result (BitVec 32) :=\n"
  ++ "  .ok (if x == 0 then y + 1 else if x == 1 then y + 2 else y)\n"

/-- Render the `dijkstra` entry forward: init, seed, outer settle/relax
    drain with the all-unreachable break, unreachable early return,
    prev-chain walk, src append, in-place reversal, and the length
    return. Misses are `AssertFail`, like `at()`-throw. -/
def emitVecDijkstraText (name : String) : String :=
  emitHeader
  ++ "\nimport Circe.Base\n\n"
  ++ s!"/-- Pure translation of `{name}` (single-source Dijkstra over the flat matrix; init/seed, outer settle/relax drain with the all-unreachable break, unreachable early return, prev-chain walk, src append, in-place reversal, and the length return. Misses are `AssertFail`). -/\n"
  ++ s!"def {name}_init_fwd (F : Nat) (distL prevL doneL : List (BitVec 32))\n"
  ++ "    (n i : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × List (BitVec 32) ×\n"
  ++ "      List (BitVec 32) × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if i.ult n then .error .AssertFail\n"
  ++ "    else .ok (distL, prevL, doneL, i)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if i.ult n then\n"
  ++ "      match distL[i.toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some _ =>\n"
  ++ "        match prevL[i.toNat]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some _ =>\n"
  ++ "          match doneL[i.toNat]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some _ =>\n"
  ++ s!"            {name}_init_fwd F (distL.set i.toNat (BitVec.ofNat 32 1000000000))\n"
  ++ "              (prevL.set i.toNat (BitVec.ofNat 32 4294967295))\n"
  ++ "              (doneL.set i.toNat (BitVec.ofNat 32 0)) n (i + 1)\n"
  ++ "    else .ok (distL, prevL, doneL, i)\n"
  ++ "\n"
  ++ s!"def {name}_select_fwd (F : Nat) (doneL distL : List (BitVec 32))\n"
  ++ "    (n u i : BitVec 64) (best : BitVec 32) :\n"
  ++ "    Result (BitVec 64 × BitVec 32 × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if i.ult n then .error .AssertFail\n"
  ++ "    else .ok (u, best, i)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if i.ult n then\n"
  ++ "      match doneL[i.toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some d =>\n"
  ++ "        if d == (BitVec.ofNat 32 0) then\n"
  ++ "          match distL[i.toNat]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some x =>\n"
  ++ "            if x.slt best then\n"
  ++ "              match distL[i.toNat]? with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some y =>\n"
  ++ s!"                {name}_select_fwd F doneL distL n i (i + 1) y\n"
  ++ s!"            else {name}_select_fwd F doneL distL n u (i + 1) best\n"
  ++ s!"        else {name}_select_fwd F doneL distL n u (i + 1) best\n"
  ++ "    else .ok (u, best, i)\n"
  ++ "\n"
  ++ s!"def {name}_settle_fwd (doneL : List (BitVec 32)) (u settled : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × BitVec 64) :=\n"
  ++ "  match doneL[u.toNat]? with\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "  | some _ => .ok ((doneL.set u.toNat (BitVec.ofNat 32 1)), settled + 1)\n"
  ++ "\n"
  ++ s!"def {name}_relax_fwd (F : Nat) (mL distL prevL doneL : List (BitVec 32))\n"
  ++ "    (n u v : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × List (BitVec 32) × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if v.ult n then .error .AssertFail\n"
  ++ "    else .ok (distL, prevL, v)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if v.ult n then\n"
  ++ "      match mL[(u * n + v).toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some w =>\n"
  ++ "        if w != (BitVec.ofNat 32 0) then\n"
  ++ "          match doneL[v.toNat]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some d =>\n"
  ++ "            if d == (BitVec.ofNat 32 0) then\n"
  ++ "              match distL[u.toNat]? with\n"
  ++ "              | none => .error .AssertFail\n"
  ++ "              | some du =>\n"
  ++ "                if du != (BitVec.ofNat 32 1000000000) then\n"
  ++ "                  match distL[u.toNat]? with\n"
  ++ "                  | none => .error .AssertFail\n"
  ++ "                  | some du2 =>\n"
  ++ "                    match checkedAddI32 du2 w with\n"
  ++ "                    | .error e => .error e\n"
  ++ "                    | .ok nd =>\n"
  ++ "                      match distL[v.toNat]? with\n"
  ++ "                      | none => .error .AssertFail\n"
  ++ "                      | some dv =>\n"
  ++ "                        if nd.slt dv then\n"
  ++ "                          match distL[v.toNat]? with\n"
  ++ "                          | none => .error .AssertFail\n"
  ++ "                          | some _ =>\n"
  ++ "                            match prevL[v.toNat]? with\n"
  ++ "                            | none => .error .AssertFail\n"
  ++ "                            | some _ =>\n"
  ++ s!"                              {name}_relax_fwd F mL\n"
  ++ "                                (distL.set v.toNat nd)\n"
  ++ "                                (prevL.set v.toNat\n"
  ++ "                                  (BitVec.ofNat 32 u.toNat)) doneL n u (v + 1)\n"
  ++ s!"                        else {name}_relax_fwd F mL distL prevL doneL n u (v + 1)\n"
  ++ s!"                else {name}_relax_fwd F mL distL prevL doneL n u (v + 1)\n"
  ++ s!"            else {name}_relax_fwd F mL distL prevL doneL n u (v + 1)\n"
  ++ s!"        else {name}_relax_fwd F mL distL prevL doneL n u (v + 1)\n"
  ++ "    else .ok (distL, prevL, v)\n"
  ++ "\n"
  ++ s!"def {name}_outer_fwd (F : Nat) (mL distL prevL doneL : List (BitVec 32))\n"
  ++ "    (n settled : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × List (BitVec 32) × List (BitVec 32) × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if settled.ult n then .error .AssertFail\n"
  ++ "    else .ok (distL, prevL, doneL, settled)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if settled.ult n then\n"
  ++ s!"      match {name}_select_fwd F doneL distL n n 0 (BitVec.ofNat 32 1000000000) with\n"
  ++ "      | .error e => .error e\n"
  ++ "      | .ok (u', best', _) =>\n"
  ++ "        if u' == n || best' == (BitVec.ofNat 32 1000000000) then\n"
  ++ "          .ok (distL, prevL, doneL, settled)\n"
  ++ "        else\n"
  ++ s!"          match {name}_settle_fwd doneL u' settled with\n"
  ++ "          | .error e => .error e\n"
  ++ "          | .ok (doneL', settled') =>\n"
  ++ s!"            match {name}_relax_fwd F mL distL prevL doneL' n u' 0 with\n"
  ++ "            | .error e => .error e\n"
  ++ "            | .ok (distL', prevL', _) =>\n"
  ++ s!"              {name}_outer_fwd F mL distL' prevL' doneL' n settled'\n"
  ++ "    else .ok (distL, prevL, doneL, settled)\n"
  ++ "\n"
  ++ s!"def {name}_walk_fwd (F : Nat) (pathL prevL : List (BitVec 32))\n"
  ++ "    (len cur src : BitVec 64) :\n"
  ++ "    Result (List (BitVec 32) × BitVec 64 × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if cur != src then .error .AssertFail\n"
  ++ "    else .ok (pathL, len, cur)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if cur != src then\n"
  ++ "      match pathL[len.toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some _ =>\n"
  ++ "        match prevL[cur.toNat]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some p =>\n"
  ++ s!"          {name}_walk_fwd F\n"
  ++ "            (pathL.set len.toNat (BitVec.ofNat 32 cur.toNat))\n"
  ++ "            prevL (len + 1) (p.signExtend 64) src\n"
  ++ "    else .ok (pathL, len, cur)\n"
  ++ "\n"
  ++ s!"def {name}_srcAppend_fwd (pathL : List (BitVec 32))\n"
  ++ "    (len src : BitVec 64) : Result (List (BitVec 32) × BitVec 64) :=\n"
  ++ "  match pathL[len.toNat]? with\n"
  ++ "  | none => .error .AssertFail\n"
  ++ "  | some _ => .ok ((pathL.set len.toNat (BitVec.ofNat 32 src.toNat)), len + 1)\n"
  ++ "\n"
  ++ s!"def {name}_reverse_fwd (F : Nat) (pathL : List (BitVec 32))\n"
  ++ "    (len i : BitVec 64) : Result (List (BitVec 32) × BitVec 64) :=\n"
  ++ "  match F with\n"
  ++ "  | 0 =>\n"
  ++ "    if (2 * i + 1).ult len then .error .AssertFail\n"
  ++ "    else .ok (pathL, i)\n"
  ++ "  | F + 1 =>\n"
  ++ "    if (2 * i + 1).ult len then\n"
  ++ "      match pathL[i.toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some tv =>\n"
  ++ "        match pathL[(len - 1 - i).toNat]? with\n"
  ++ "        | none => .error .AssertFail\n"
  ++ "        | some pj =>\n"
  ++ s!"          {name}_reverse_fwd F\n"
  ++ "            ((pathL.set i.toNat pj).set (len - 1 - i).toNat tv) len (i + 1)\n"
  ++ "    else .ok (pathL, i)\n"
  ++ "\n"
  ++ s!"def {name}_fwd (F : Nat) (mL distL prevL doneL pathL : List (BitVec 32))\n"
  ++ "    (n src dst : BitVec 64) :\n"
  ++ "    Result (BitVec 64 × List (BitVec 32) × List (BitVec 32) ×\n"
  ++ "      List (BitVec 32) × List (BitVec 32)) :=\n"
  ++ s!"  match {name}_init_fwd F distL prevL doneL n 0 with\n"
  ++ "  | .error e => .error e\n"
  ++ "  | .ok (dist1, prev1, done1, _) =>\n"
  ++ "    match dist1[src.toNat]? with\n"
  ++ "    | none => .error .AssertFail\n"
  ++ "    | some _ =>\n"
  ++ "      match prev1[src.toNat]? with\n"
  ++ "      | none => .error .AssertFail\n"
  ++ "      | some _ =>\n"
  ++ s!"        match {name}_outer_fwd F mL\n"
  ++ "            (dist1.set src.toNat (BitVec.ofNat 32 0))\n"
  ++ "            (prev1.set src.toNat (BitVec.ofNat 32 4294967295)) done1 n 0 with\n"
  ++ "        | .error e => .error e\n"
  ++ "        | .ok (dist3, prev3, done3, _) =>\n"
  ++ "          match dist3[dst.toNat]? with\n"
  ++ "          | none => .error .AssertFail\n"
  ++ "          | some d =>\n"
  ++ "            if d == (BitVec.ofNat 32 1000000000) then .ok (0, dist3, prev3, done3, pathL)\n"
  ++ "            else\n"
  ++ s!"              match {name}_walk_fwd F pathL prev3 0 dst src with\n"
  ++ "              | .error e => .error e\n"
  ++ "              | .ok (path1, len1, cur1) =>\n"
  ++ s!"                match {name}_srcAppend_fwd path1 len1 src with\n"
  ++ "                | .error e => .error e\n"
  ++ "                | .ok (path2, len2) =>\n"
  ++ s!"                  match {name}_reverse_fwd F path2 len2 0 with\n"
  ++ "                  | .error e => .error e\n"
  ++ "                  | .ok (path3, _) => .ok (len2, dist3, prev3, done3, path3)\n"
  ++ "\n"
