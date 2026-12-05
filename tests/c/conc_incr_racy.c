/* Milestone C (v1): racy twin of `conc_incr_guarded` — the same
   load-add-store with no lock discipline. Admitted as the negative
   case: the gate pins the missing lock/unlock and the two-thread
   schedule exhibits the lost update (final cell reads 1), so the DRF
   spec is unprovable. See docs/DELIVERED.md § C. */

void conc_incr_racy(int *p) {
  *p = *p + 1;
}
