import BML.GuardedQueue

/-! All-tag release under the existing protected CLASSIC queue premise. -/
namespace BML

private theorem queue_iterate_add (f : α → α) (j i : Nat) (p : α) :
    BML.iterate f i (BML.iterate f j p) = BML.iterate f (j + i) p := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change f (BML.iterate f i (BML.iterate f j p)) =
        f (BML.iterate f (j + i) p)
      rw [ih]

private theorem queue_guard_shift (east north : Direction α)
    (hc : ∀ q, north.prev (east.next q) = east.next (north.prev q))
    (j : Nat) (p : α) :
    north.prev (east.next (BML.iterate east.next j p)) =
      BML.iterate east.next j (north.prev (east.next p)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      change north.prev (east.next (east.next (BML.iterate east.next j p))) =
        east.next (BML.iterate east.next j (north.prev (east.next p)))
      rw [hc, ih]

theorem guardedQueue_suffix (east north : Direction α)
    (hc : ∀ q, north.prev (east.next q) = east.next (north.prev q))
    (j k : Nat) (p : α) (s : Config α)
    (hq : GuardedEastQueue east north (j + k) p s) :
    GuardedEastQueue east north k (BML.iterate east.next j p) s := by
  constructor
  · intro i hi
    rw [queue_iterate_add]
    exact hq.main (j + i) (by omega)
  · intro i hi
    rw [queue_guard_shift east north hc, queue_iterate_add]
    exact hq.guard (j + i) (by omega)
  · rw [queue_iterate_add]
    exact hq.hole

theorem guardedQueue_all_tags (east north : Direction α)
    (hc : ∀ q, north.prev (east.next q) = east.next (north.prev q))
    (j k : Nat) (p : α) (s : Config α)
    (hq : GuardedEastQueue east north (j + k) p s) :
    let q := BML.iterate east.next j p
    (∀ t, t ≤ k → carTrace east north .east s t q = q) ∧
      carTrace east north .east s (k + 1) q = east.next q ∧ east.next q ≠ q := by
  exact GuardedEastQueue.rear_first_move east north hc k _ s
    (guardedQueue_suffix east north hc j k p s hq)

end BML
