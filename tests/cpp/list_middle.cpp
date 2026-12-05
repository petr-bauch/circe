// list_middle: return the middle node of a raw-pointer singly-linked
// list via the two-speed chase (P1 queued shape, G6 priced consumer).
// Discipline: `Node` is a two-field struct (`int val`, `Node *next`);
// the entry takes the head pointer (caller-owned, possibly null) and
// returns the middle node — `nullptr` on empty input. The slow cursor
// advances one link per step, the fast cursor two (with a null guard
// before the second hop); when fast reaches the end, slow is at the
// middle (second middle on even lengths). The single pointer param
// needs no `__restrict__` (single-pointer exemption, the P1-find
// precedent); the interior-pointer return rides the same precedent
// as `list_find`. The function is read-only by design: no stores,
// no `malloc`, no `free`. Faults are loud, not branched.
// Cycles are out of scope (the contract assumes an acyclic chain;
// fuel bounds the chase as a backstop). Spec: on exit the returned
// pointer is the node at index `len / 2` of the head chain
// (`nullptr` iff empty); memory is untouched.
struct Node {
  int val;
  Node *next;
};

Node *list_middle(Node *head) {
  Node *slow = head;
  Node *fast = head;
  while (fast != nullptr) {
    if (fast->next == nullptr) {
      break;
    }
    slow = slow->next;
    fast = fast->next->next;
  }
  return slow;
}
