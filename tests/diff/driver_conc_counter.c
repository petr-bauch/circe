// Differential-test driver for the milestone-C counter: two threads
// each run one increment on a shared cell, either guarded
// (`conc_incr_guarded`, argv mode 0) or racy (`conc_incr_racy`,
// mode 1), starting from the argv initial value. Prints the final
// cell. The guarded runs must print exactly `init + 2` (the DRF
// spec); racy runs must print `init + 1` or `init + 2` (the Lean
// SC-outcome enumeration — anything else is a P0).
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>

void conc_incr_guarded(int *p, pthread_mutex_t *mu);
void conc_incr_racy(int *p);

static int cell;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static int mode;

static void *work(void *a) {
  (void)a;
  if (mode == 0)
    conc_incr_guarded(&cell, &mu);
  else
    conc_incr_racy(&cell);
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  mode = atoi(argv[1]);
  cell = atoi(argv[2]);
  pthread_t t0, t1;
  pthread_create(&t0, 0, work, 0);
  pthread_create(&t1, 0, work, 0);
  pthread_join(t0, 0);
  pthread_join(t1, 0);
  printf("%d\n", cell);
  return 0;
}
