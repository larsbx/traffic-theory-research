import BMLProb.Weight
import BML.Counting
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
The number of east cars under the iid law is binomial.

Each cell is east with weight `p/2`, so on `n` cells the weight of "exactly
`k` east cars" is `C(n,k) (p/2)^k (1 - p/2)^(n-k)`. This gives the first term
of Theorem A's upper bound in closed form.
-/
namespace BML.Prob

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An event imposed cell by cell, with a condition that may depend on the
cell, has product weight. -/
theorem prob_forall_dep (p : ℚ) (P : ι → Cell → Prop) :
    prob p (fun s : ι → Cell => ∀ i, P i (s i)) =
      ∏ i, ∑ c, open Classical in if P i c then cellWeight p c else 0 := by
  let _ : ∀ i, DecidablePred (P i) := fun i c => Classical.propDecidable (P i c)
  unfold prob
  refine (Finset.sum_congr rfl fun s _ => ?_ :
    _ = ∑ s : ι → Cell, ∏ i, if P i (s i) then cellWeight p (s i) else 0).trans ?_
  · by_cases h : ∀ i, P i (s i)
    · simp [h, weight]
    · simp only [h, ↓reduceIte]
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm
  · rw [← Fintype.prod_sum (fun i c => if P i c then cellWeight p c else 0)]

/-- Splitting an event by the value of a statistic. -/
theorem prob_eq_sum_fibers {κ : Type*} (p : ℚ) (K : Finset κ) (f : (ι → Cell) → κ)
    {A : (ι → Cell) → Prop} (hA : ∀ s, A s ↔ f s ∈ K) :
    prob p A = ∑ k ∈ K, prob p (fun s => f s = k) := by
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : A s
  · rw [Finset.sum_eq_single_of_mem (f s) ((hA s).mp h)
      (fun k _ hk => by simp [Ne.symm hk])]
    simp [h]
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hne : f s ≠ k := fun e => h ((hA s).mpr (e ▸ hk))
    simp [hne]

/-- The cells holding an east car. -/
def eastSet (s : ι → Cell) : Finset ι := univ.filter fun i => s i = .east

theorem prob_eastSet_eq (p : ℚ) (T : Finset ι) :
    prob p (fun s : ι → Cell => eastSet s = T) =
      (p / 2) ^ T.card * (1 - p / 2) ^ (Fintype.card ι - T.card) := by
  have hev : ∀ s : ι → Cell, eastSet s = T ↔ ∀ i, (s i = .east ↔ i ∈ T) := by
    intro s
    simp [eastSet, Finset.ext_iff]
  rw [prob_congr p hev, prob_forall_dep p (fun i c => c = .east ↔ i ∈ T)]
  refine (Finset.prod_congr rfl fun i _ => ?_ :
    _ = ∏ i, if i ∈ T then p / 2 else 1 - p / 2).trans ?_
  · by_cases hi : i ∈ T
    · simp [cellWeight, hi]
    · simp [sum_cell, cellWeight, hi]
      ring
  · have h1 : (univ.filter fun i => i ∈ T) = T := by ext i; simp
    have h2 : (univ.filter fun i => ¬ i ∈ T) = Tᶜ := by ext i; simp
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1, h2, Finset.card_compl]

/-- The number of east cars is binomial. -/
theorem prob_east_card_eq (p : ℚ) (k : ℕ) :
    prob p (fun s : ι → Cell => (eastSet s).card = k) =
      (Fintype.card ι).choose k * (p / 2) ^ k * (1 - p / 2) ^ (Fintype.card ι - k) := by
  rw [prob_eq_sum_fibers p (powersetCard k univ) eastSet
    (fun s => by simp [mem_powersetCard])]
  rw [Finset.sum_congr rfl (fun T hT => by
    rw [prob_eastSet_eq, (mem_powersetCard.mp hT).2])]
  rw [Finset.sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_assoc]

/-- The upper tail of the number of east cars. -/
theorem prob_east_card_ge (p : ℚ) (m : ℕ) :
    prob p (fun s : ι → Cell => m ≤ (eastSet s).card) =
      ∑ k ∈ Icc m (Fintype.card ι),
        ((Fintype.card ι).choose k * (p / 2) ^ k * (1 - p / 2) ^ (Fintype.card ι - k) : ℚ) := by
  rw [prob_eq_sum_fibers p (Icc m (Fintype.card ι)) (fun s => (eastSet s).card)
    (fun s => by simp [Finset.card_le_univ])]
  exact Finset.sum_congr rfl fun k _ => prob_east_card_eq p k

/-- The kernel's executable east count is the size of the east set. -/
theorem speciesCount_east_eq_card {w h : ℕ} (s : Config (Position w h)) :
    speciesCount w h .east s = (eastSet s).card := by
  rw [speciesCount_eq_length_speciesCells]
  have hset : eastSet s = (speciesCells w h .east s).toFinset := by
    ext q
    simp only [eastSet, speciesCells, mem_filter, mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, mem_positions, Species.cell]
    exact ⟨fun hq => decide_eq_true hq, fun hq => of_decide_eq_true hq⟩
  rw [hset, List.toFinset_card_of_nodup (speciesCells_nodup w h .east s)]

/-- `P(#east ≥ m)` on the `w × h` torus is the binomial tail on `w h` cells. -/
theorem prob_east_count_ge {w h : ℕ} (p : ℚ) (m : ℕ) :
    prob p (fun s : Config (Position w h) => m ≤ speciesCount w h .east s) =
      ∑ k ∈ Icc m (w * h), ((w * h).choose k * (p / 2) ^ k * (1 - p / 2) ^ (w * h - k) : ℚ) := by
  have h := prob_east_card_ge (ι := Position w h) p m
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  rw [← h]
  exact prob_congr p fun s => by rw [speciesCount_east_eq_card]

end BML.Prob
