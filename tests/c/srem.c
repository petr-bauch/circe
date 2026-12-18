// srem: signed-32 remainder leaf (Phase 2.6a: `cir.rem` on `!s32i`,
// signedness from the type, no flag). Spec: srem(a,b) = a%b truncated
// toward zero; division by zero reports DivZero, INT_MIN%-1 reports
// Overflow (checkedRemI32, mirroring sdiv).
int srem(int a, int b) {
  return a % b;
}
