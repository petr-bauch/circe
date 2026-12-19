// robust_delegate: held-out rename of the Step 5.4 scheme
// delegation base (`tests/cpp/delegate.cpp`): fresh callee
// and caller names, same admitted shapes. Pins that
// delegation admission is name-free (any add-shaped callee).
#include <cstdint>
int32_t rdl_add(int32_t a, int32_t b) { return a + b; }
int32_t rdl_use(int32_t a, int32_t b) { return rdl_add(a, b); }
