import Std

/- Exact nonnegative distance budgets (one common integer unit).
   The physical geometry and policy provenance are external premises. -/
namespace Traffic.R1H

structure Row where
  head : Nat
  ordinary : Nat
  extra : Nat
  deriving Repr, DecidableEq

def heads : List Row → Nat
  | [] => 0
  | r :: rs => r.head + heads rs

def extras : List Row → Nat
  | [] => 0
  | r :: rs => r.extra + extras rs

def budgets : List Row → Nat
  | [] => 0
  | r :: rs => (r.ordinary + r.extra) + budgets rs

def localOK : List Row → Bool
  | [] => true
  | r :: rs => decide (r.head ≤ r.ordinary + r.extra) && localOK rs

def ordinaryOK (s : Nat) : List Row → Bool
  | [] => true
  | r :: rs => decide (r.ordinary ≤ s) && ordinaryOK s rs

theorem local_sound (rs : List Row) (h : localOK rs = true) :
    heads rs ≤ budgets rs := by
  induction rs with
  | nil => simp [heads, budgets]
  | cons r rs ih =>
    simp [localOK] at h
    have hr := h.1
    have ht := ih h.2
    simp only [heads, budgets]
    omega

theorem uniform_sound (rs : List Row) (s : Nat)
    (h : ordinaryOK s rs = true) :
    budgets rs ≤ rs.length * s + extras rs := by
  induction rs with
  | nil => simp [budgets, extras]
  | cons r rs ih =>
    simp [ordinaryOK] at h
    have hr := h.1
    have ht := ih h.2
    simp only [budgets, extras, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Heterogeneous theorem. L is a certified lower bound on loop length,
    heads are upper bounds on consecutive arc lengths. -/
theorem heterogeneous (rs : List Row) (L : Nat)
    (hgeom : L ≤ heads rs) (hloc : localOK rs = true) :
    L ≤ budgets rs :=
  Nat.le_trans hgeom (local_sound rs hloc)

theorem aggregate (rs : List Row) (L S A : Nat)
    (hg : L ≤ heads rs) (hl : localOK rs = true)
    (hs : ordinaryOK S rs = true) (ha : extras rs ≤ A) :
    L ≤ rs.length * S + A := by
  have h1 := heterogeneous rs L hg hl
  have h2 := uniform_sound rs S hs
  omega

/-- Claimed lower count k is sound if even k-1 vehicles cannot cover L.
    Avoids division, rounding, and nonlinear arithmetic tactics. -/
theorem count_sound (n L S A k : Nat)
    (h : L ≤ n * S + A)
    (hk : k = 0 ∨ (k - 1) * S + A < L) : k ≤ n := by
  rcases hk with hz | hp
  · omega
  · by_cases hn : k ≤ n
    · exact hn
    · have hkn : n ≤ k - 1 := by omega
      have hm := Nat.mul_le_mul_right S hkn
      omega

def check (rs : List Row) (L S A k : Nat) : Bool :=
  localOK rs && (ordinaryOK S rs &&
    (decide (L ≤ heads rs) && (decide (extras rs ≤ A) &&
    (decide (0 < S) && decide (k = 0 ∨ (k - 1) * S + A < L)))))

theorem check_sound (rs : List Row) (L S A k : Nat)
    (h : check rs L S A k = true) : k ≤ rs.length := by
  simp [check] at h
  rcases h with ⟨hloc, hord, hg, ha, _hpos, hk⟩
  exact count_sound rs.length L S A k (aggregate rs L S A hg hloc hord ha) hk

-- The wrong-direction substitution really fails, even with positive B.
example : ∃ n L S A B : Nat,
    0 < B ∧ B ≤ A ∧ L ≤ n * S + A ∧ n * S + B < L := by
  exact ⟨10, 1000, 75, 250, 100, by decide⟩

example : check [⟨10, 7, 3⟩, ⟨12, 8, 4⟩] 22 8 7 2 = true := by decide
example : check [⟨10, 7, 3⟩, ⟨12, 8, 4⟩] 22 8 7 3 = false := by decide
example : check [⟨11, 7, 3⟩] 10 7 3 1 = false := by decide

#print axioms local_sound
#print axioms uniform_sound
#print axioms heterogeneous
#print axioms aggregate
#print axioms count_sound
#print axioms check_sound
end Traffic.R1H
