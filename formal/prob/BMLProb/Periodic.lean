import BMLProb.Weight
import BML.Fixation
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators

/-!
Eventual periodicity of the CLASSIC orbit and a decision horizon for gridlock.

The state space of the `w × h` torus has `3^(w h)` elements, so every orbit
repeats within that many rounds. A fixed point on the orbit is therefore
reached by round `3^(w h)`: eventual gridlock is decided at that round.
-/
namespace BML.Prob

/-- Pigeonhole on an orbit of a map of a finite type. -/
theorem orbit_repeats {α : Type*} [Fintype α] (f : α → α) (a : α) :
    ∃ i j, i < j ∧ j ≤ Fintype.card α ∧ BML.iterate f i a = BML.iterate f j a := by
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card α + 1) => BML.iterate f k.val a) (by simp)
  have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
  · exact ⟨x.val, y.val, hlt, Nat.lt_succ_iff.mp y.isLt, heq⟩
  · exact ⟨y.val, x.val, hlt, Nat.lt_succ_iff.mp x.isLt, heq.symm⟩

/-- Every orbit of a map of a finite type is eventually periodic, with
preperiod plus period at most the number of states. -/
theorem eventually_periodic {α : Type*} [Fintype α] (f : α → α) (a : α) :
    ∃ T P, 0 < P ∧ T + P ≤ Fintype.card α ∧
      ∀ t, T ≤ t → BML.iterate f (t + P) a = BML.iterate f t a := by
  obtain ⟨i, j, hij, hj, heq⟩ := orbit_repeats f a
  refine ⟨i, j - i, by omega, by omega, ?_⟩
  intro t ht
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h1 : i + d + (j - i) = j + d := by omega
  rw [h1, BML.iterate_add, BML.iterate_add, heq]

theorem periodic_multiples {α : Type*} (f : α → α) (a : α) (T P : ℕ)
    (hper : ∀ t, T ≤ t → BML.iterate f (t + P) a = BML.iterate f t a) (m : ℕ) :
    BML.iterate f (T + m * P) a = BML.iterate f T a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : T + (m + 1) * P = T + m * P + P := by ring
    rw [h1, hper _ (Nat.le_add_right _ _), ih]

theorem card_config (w h : ℕ) : Fintype.card (Config (Position w h)) = 3 ^ (w * h) := by
  have hcell : Fintype.card Cell = 3 := rfl
  simp [Config, hcell]

variable {w h : ℕ}

/-- The CLASSIC orbit on the `w × h` torus is eventually periodic within
`3^(w h)` rounds. -/
theorem torus_eventually_periodic (hw : 0 < w) (hh : 0 < h) (s : Config (Position w h)) :
    ∃ T P, 0 < P ∧ T + P ≤ 3 ^ (w * h) ∧
      ∀ t, T ≤ t → iterate (torusStep w h hw hh) (t + P) s =
        iterate (torusStep w h hw hh) t s := by
  rw [← card_config w h]
  exact eventually_periodic _ s

/-- Eventual gridlock is decided at round `3^(w h)`. -/
theorem eventuallyJammed_iff_jam_at_horizon (hw : 0 < w) (hh : 0 < h)
    (s : Config (Position w h)) :
    EventuallyJammed (eastDirection w h hw) (northDirection w h hh) s ↔
      Jam (eastDirection w h hw) (northDirection w h hh)
        (iterate (torusStep w h hw hh) (3 ^ (w * h)) s) := by
  refine ⟨fun ⟨t₀, hjam⟩ => ?_, fun hj => ⟨_, hj⟩⟩
  obtain ⟨T, P, hP, hTP, hper⟩ := torus_eventually_periodic hw hh s
  let e := eastDirection w h hw
  let n := northDirection w h hh
  have hstay : ∀ u, iterate (step e n) (t₀ + u) s = iterate (step e n) t₀ s :=
    reached_frozen_persists e n s t₀ hjam.2
  -- the periodic point at time `T` is the frozen state
  have hT : iterate (step e n) T s = iterate (step e n) t₀ s := by
    have hmul := periodic_multiples (step e n) s T P hper t₀
    have hge : t₀ ≤ T + t₀ * P := by nlinarith
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hge
    rw [← hmul, hu, hstay]
  have hfrozenT : Frozen e n (iterate (step e n) T s) := by rw [hT]; exact hjam.2
  have hN : iterate (step e n) (3 ^ (w * h)) s = iterate (step e n) t₀ s := by
    have hle : T ≤ 3 ^ (w * h) := by omega
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hle
    rw [hu, reached_frozen_persists e n s T hfrozenT u, hT]
  change Jam e n (iterate (step e n) (3 ^ (w * h)) s)
  rw [hN]
  exact hjam

end BML.Prob
