// list_rotate_left: in-place left rotation of a raw-pointer
// singly-linked list by k positions (P1 first composing slice:
// three list_reverse passes over the two segments and the whole
// chain). Discipline: `Node` is a two-field struct (`int val`,
// `Node *next`); the entry takes the head pointer by value (single
// pointer, so the single-pointer exemption applies — no
// `__restrict__` needed) and the rotation count `k` (`unsigned
// long`, the G-track cursor convention). All nodes are
// caller-owned (the test driver builds the chain with `new`; the
// entry itself never allocates and never frees — still no
// allocation or free). The split chase advances `split` k steps
// with an unguarded link read: `k > length` faults loud on the
// null dereference (the L-ptr miss discipline — no explicit
// checks, no branches on fault conditions). `k == 0` and the
// empty chain exit early (identity); `k == length` flows through
// the three passes and returns the chain unchanged. The cut
// store, the three classic three-pointer swings, and the tail
// link are plain stores — payloads ride along untouched.
// Cycles are out of scope (the contract assumes an acyclic
// chain; fuel bounds every chase as a backstop).
// Spec: on exit with `k <= length` the links run rotated left
// by `k` (`drop k ++ take k` on payloads); return = the new head
// (`head` for `k == 0`, old head for `k == length`, `nullptr`
// for empty); `k > length` aborts loud.
struct Node {
  int val;
  Node *next;
};

Node *list_rotate_left(Node *head, unsigned long k) {
  if (head == nullptr) {
    return nullptr;
  }
  if (k == 0) {
    return head;
  }
  Node *split = head;
  Node *prev = nullptr;
  unsigned long i = 0;
  while (i < k) {
    prev = split;
    split = split->next;
    i = i + 1;
  }
  prev->next = nullptr;
  Node *prevA = nullptr;
  Node *curA = head;
  while (curA != nullptr) {
    Node *nxtA = curA->next;
    curA->next = prevA;
    prevA = curA;
    curA = nxtA;
  }
  Node *prevB = nullptr;
  Node *curB = split;
  while (curB != nullptr) {
    Node *nxtB = curB->next;
    curB->next = prevB;
    prevB = curB;
    curB = nxtB;
  }
  head->next = prevB;
  Node *prevAll = nullptr;
  Node *curAll = prevA;
  while (curAll != nullptr) {
    Node *nxtAll = curAll->next;
    curAll->next = prevAll;
    prevAll = curAll;
    curAll = nxtAll;
  }
  return prevAll;
}
