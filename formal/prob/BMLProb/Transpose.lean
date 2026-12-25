import BMLProb.TheoremP
import BML.TransposeJam

/-!
The W×2 orientation (blueprint B10.9).

Transposition exchanges coordinates and species and preserves the iid weight.
On the 2-row torus the north half-step is an involution that exchanges the two
cells of a column or keeps them, so it preserves the weight too. With the
kernel transfer `eventuallyJammed_iff_transpose`, the torus of width 2 and
height `W` has the jam probability of the 2×W torus at every density
(`jamProb_two_transpose`). Every thin-torus theorem therefore holds for W×2;
Theorem P is restated as `thin_jamProb_tendsto_zero'`.
-/
namespace BML.Prob

open Finset Filter Topology

theorem cellWeight_swapCell (p : ℚ) (c : Cell) : cellWeight p (swapCell c) = cellWeight p c := by
  cases c <;> rfl

variable {w h : ℕ}

theorem weight_transposeConfig (p : ℚ) (s : Config (Position w h)) :
    weight p (transposeConfig s) = weight p s := by
  unfold weight
  rw [← (Equiv.prodComm (Fin w) (Fin h)).prod_comp]
  exact prod_congr rfl fun q _ => cellWeight_swapCell p _

/-- Transposition as an equivalence of configurations. -/
def transposeEquiv : Config (Position w h) ≃ Config (Position h w) where
  toFun := transposeConfig
  invFun := transposeConfig
  left_inv := transposeConfig_transposeConfig
  right_inv := transposeConfig_transposeConfig

theorem prob_transpose (p : ℚ) (A : Config (Position h w) → Prop) :
    prob p (fun s : Config (Position w h) => A (transposeConfig s)) = prob p A := by
  classical
  unfold prob
  refine Fintype.sum_equiv transposeEquiv _ _ fun s => ?_
  simp only [transposeEquiv, Equiv.coe_fn_mk, weight_transposeConfig]

/-- The north half-step of the 2-row torus. -/
abbrev northHalf (w : ℕ) : Config (Position w 2) → Config (Position w 2) :=
  halfStep (northDirection w 2 (by decide)) .north

theorem weight_northHalf (p : ℚ) (s : Config (Position w 2)) :
    weight p (northHalf w s) = weight p s := by
  unfold weight
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine prod_congr rfl fun x _ => ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  unfold northHalf
  rw [halfStep_north_two, halfStep_north_two]
  have h0 : cyclicNext 2 (by decide) (0 : Fin 2) = 1 := rfl
  have h1 : cyclicNext 2 (by decide) (1 : Fin 2) = 0 := rfl
  rw [h0, h1]
  rcases twoCellNorth_perm (s (x, 0)) (s (x, 1)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
  · rw [ha, hb, mul_comm]

/-- The north half-step as an equivalence of 2-row configurations. -/
def northHalfEquiv (w : ℕ) : Config (Position w 2) ≃ Config (Position w 2) where
  toFun := northHalf w
  invFun := northHalf w
  left_inv := halfStep_north_two_involutive
  right_inv := halfStep_north_two_involutive

theorem prob_northHalf (p : ℚ) (A : Config (Position w 2) → Prop) :
    prob p (fun s => A (northHalf w s)) = prob p A := by
  classical
  unfold prob
  refine Fintype.sum_equiv (northHalfEquiv w) _ _ fun s => ?_
  simp only [northHalfEquiv, Equiv.coe_fn_mk, weight_northHalf]

/-- **B10.9**: the torus of width 2 and height `W` has the jam probability of
the 2×W torus, at every density. -/
theorem jamProb_two_transpose (hW : 0 < w) (p : ℚ) :
    jamProb (w := 2) (h := w) two_pos hW p = jamProb (w := w) (h := 2) hW two_pos p := by
  unfold jamProb
  calc prob p (fun s : Config (Position 2 w) =>
          EventuallyJammed (eastDirection 2 w two_pos) (northDirection 2 w hW) s)
      = prob p (fun s : Config (Position 2 w) =>
          EventuallyJammed (eastDirection w 2 hW) (northDirection w 2 two_pos)
            (northHalf w (transposeConfig s))) :=
        prob_congr p fun s => eventuallyJammed_iff_transpose two_pos hW s
    _ = prob p (fun u : Config (Position w 2) =>
          EventuallyJammed (eastDirection w 2 hW) (northDirection w 2 two_pos) (northHalf w u)) :=
        prob_transpose (w := 2) (h := w) p (fun u : Config (Position w 2) =>
          EventuallyJammed (eastDirection w 2 hW) (northDirection w 2 two_pos) (northHalf w u))
    _ = _ := prob_northHalf p _

/-- **Theorem P on W×2**: for every `0 ≤ p < 1`, the jam probability of the torus
of width 2 and height `W` tends to `0`. -/
theorem thin_jamProb_tendsto_zero' {p : ℚ} (h0 : 0 ≤ p) (h1 : p < 1) :
    Tendsto (fun n : ℕ => (jamProb (w := 2) (h := n + 1) two_pos (Nat.succ_pos n) p : ℝ))
      atTop (𝓝 0) := by
  simp only [jamProb_two_transpose]
  exact thin_jamProb_tendsto_zero h0 h1

/-- The explicit rate of Theorem P on W×2. -/
theorem thin_decay' {p : ℚ} (h0 : 0 < p) (h1 : p < 1) (n : ℕ) :
    jamProb (w := 2) (h := n + 1) two_pos (Nat.succ_pos n) p ≤
      (p * (2 - p)) ^ (n + 1) + (n + 1) / decayZ p ^ (n + 1) := by
  rw [jamProb_two_transpose]
  exact thin_decay h0 h1 n

end BML.Prob
