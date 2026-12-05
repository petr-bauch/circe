/* Milestone C (v1): mutex-guarded shared-counter increment.

   The per-thread body: acquire the mutex, load-add-store the shared
   cell, release. The gate admits this exact shape and pins the
   `cir.call` sites for lock/unlock plus the single read-modify-write;
   anything else (missing unlock, extra calls, relaxed orderings)
   rejects loudly. See docs/SUBSET.md (C slice) and
   docs/DELIVERED.md § C. */
#include <pthread.h>

void conc_incr_guarded(int *p, pthread_mutex_t *mu) {
  pthread_mutex_lock(mu);
  *p = *p + 1;
  pthread_mutex_unlock(mu);
}
