import BMLProb.ThinExact
import BMLProb.Chernoff
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Theorem P: no jammed phase on thin tori (blueprint B10.7).

For every `0 ≤ p < 1` the gridlock probability of the 2×W torus tends to `0`:
`thin_jamProb_tendsto_zero`. The proof uses only finite sums:

* `q_W ≤ P(plug ∧ jam) + P(#E ≥ W)` (`thin_exact_sandwich`), and
  `P(#E ≥ W) ≤ (p(2−p))^W` (Chernoff);
* `P(plug ∧ jam) = ∑ l·b_l·C_{W−l}` (`prob_plug_and_jam`). If `∑ b_l z^l ≤ 1` for some
  `z > 0`, then `C_m z^m ≤ 1`, so the renewal sum is at most `W·z^{−W}`
  (`renewal_sum_le`);
* the block weights are `b_l = a·J_{l−1}` with `a = (p/2)²`. A walled gap of `g`
  columns has no plug, so `J_g ≤ (1−a)^g`. A one-column gap holding one north car
  beside an empty cell oscillates forever, so `J_1 ≤ 1 − a − p(1−p)`. With
  `ε = p(1−p)`, the rational `z = (1 + aε)/(1 + aε(1−a)) > 1` then has `∑ b_l z^l ≤ 1`.

Hence `q_W(p) ≤ (p(2−p))^W + W·z^{−W}` for every `W` (`thin_decay`), with explicit
bases `p(2−p) < 1` and `1/z < 1`.
-/
namespace BML.Prob

open Finset Filter Topology

/-! ### The renewal tail -/

section RenewalTail

variable {b C : ℕ → ℚ} (hb : ∀ l, 0 ≤ b l) (hC0 : C 0 = 1)
  (hC : ∀ m, C (m + 1) = ∑ l : Fin (m + 1), b (l + 1) * C (m - l))

include hb hC0 hC in
theorem renewal_nonneg : ∀ m, 0 ≤ C m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [hC0]; norm_num
    · rw [hC]
      exact sum_nonneg fun l _ => mul_nonneg (hb _) (ih _ (by omega))

include hb hC0 hC in
/-- If `∑_{l ≤ m} b_l z^l ≤ 1` for every `m`, then `C_m z^m ≤ 1`. -/
theorem renewal_mul_pow_le {z : ℚ} (hz : 0 < z)
    (hβ : ∀ m, ∑ l ∈ range m, b (l + 1) * z ^ (l + 1) ≤ 1) : ∀ m, C m * z ^ m ≤ 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · rw [hC0]; norm_num
    · rw [hC, sum_mul, Fin.sum_univ_eq_sum_range (fun l => b (l + 1) * C (m - l) * z ^ (m + 1))]
      refine le_trans (sum_le_sum fun l hl => ?_) (hβ (m + 1))
      have hl := mem_range.mp hl
      have hzl : z ^ (m + 1) = z ^ (l + 1) * z ^ (m - l) := by
        rw [← pow_add]; congr 1; omega
      rw [hzl, show b (l + 1) * C (m - l) * (z ^ (l + 1) * z ^ (m - l)) =
        b (l + 1) * z ^ (l + 1) * (C (m - l) * z ^ (m - l)) by ring]
      exact mul_le_of_le_one_right (mul_nonneg (hb _) (pow_pos hz _).le) (ih _ (by omega))

include hb hC0 hC in
/-- The renewal sum is at most `(n+1)·z^{-(n+1)}`. -/
theorem renewal_sum_le {z : ℚ} (hz : 0 < z)
    (hβ : ∀ m, ∑ l ∈ range m, b (l + 1) * z ^ (l + 1) ≤ 1) (n : ℕ) :
    ∑ l ∈ range (n + 1), ((l : ℚ) + 1) * b (l + 1) * C (n - l) ≤ (n + 1) / z ^ (n + 1) := by
  have hCz := renewal_mul_pow_le hb hC0 hC hz hβ
  have hzn : 0 < z ^ (n + 1) := pow_pos hz _
  rw [le_div_iff₀ hzn, sum_mul]
  calc ∑ l ∈ range (n + 1), ((l : ℚ) + 1) * b (l + 1) * C (n - l) * z ^ (n + 1)
      ≤ ∑ l ∈ range (n + 1), ((n : ℚ) + 1) * (b (l + 1) * z ^ (l + 1)) := by
        refine sum_le_sum fun l hl => ?_
        have hl := mem_range.mp hl
        have hzl : z ^ (n + 1) = z ^ (l + 1) * z ^ (n - l) := by
          rw [← pow_add]; congr 1; omega
        rw [hzl, show ((l : ℚ) + 1) * b (l + 1) * C (n - l) * (z ^ (l + 1) * z ^ (n - l)) =
          ((l : ℚ) + 1) * (b (l + 1) * z ^ (l + 1)) * (C (n - l) * z ^ (n - l)) by ring]
        have hbz : 0 ≤ b (l + 1) * z ^ (l + 1) := mul_nonneg (hb _) (pow_pos hz _).le
        have hl' : ((l : ℚ) + 1) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ (by omega)
        calc ((l : ℚ) + 1) * (b (l + 1) * z ^ (l + 1)) * (C (n - l) * z ^ (n - l))
            ≤ ((l : ℚ) + 1) * (b (l + 1) * z ^ (l + 1)) :=
              mul_le_of_le_one_right (by positivity) (hCz _)
          _ ≤ ((n : ℚ) + 1) * (b (l + 1) * z ^ (l + 1)) := mul_le_mul_of_nonneg_right hl' hbz
    _ = ((n : ℚ) + 1) * ∑ l ∈ range (n + 1), b (l + 1) * z ^ (l + 1) := by rw [mul_sum]
    _ ≤ (n + 1) * 1 := mul_le_mul_of_nonneg_left (hβ _) (by positivity)
    _ = n + 1 := mul_one _

end RenewalTail

/-! ### Weights of walled gaps -/

section Gaps

variable {h : ℕ} (hh : 0 < h)

theorem prob_nonneg' {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (A : (ι → Cell) → Prop) : 0 ≤ prob p A := by
  unfold prob
  exact sum_nonneg fun s _ => by split <;> simp [weight_nonneg h0 h1 s]

/-- A walled gap of `g` columns holds no full north column: `J_g ≤ (1 − (p/2)^h)^g`. -/
theorem gapJamProb_le {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : ℕ) :
    gapJamProb hh p g ≤ (1 - (p / 2) ^ h) ^ g := by
  have hcol : prob p (fun col : Fin h → Cell => ¬ ∀ y, col y = .north) = 1 - (p / 2) ^ h := by
    rw [prob_not, prob_all_north, Fintype.card_fin]
  rw [← hcol, ← prob_forall_column (w := g), gapJamProb]
  exact prob_mono h0 h1 fun u hu => hu.1

/-- One north car beside an empty cell, in front of a plug. -/
def loneUp : Fin 2 → Cell := ![.north, .empty]
/-- The same with the rows exchanged. -/
def loneDown : Fin 2 → Cell := ![.empty, .north]

private theorem not_gapJams_of_flip (col : Fin 2 → Cell)
    (hflip : torusStep 2 2 (by decide) (by decide)
        (torusStep 2 2 (by decide) (by decide) (gapConfig 1 fun _ => col)) =
      gapConfig 1 fun _ => col)
    (hmove : torusStep 2 2 (by decide) (by decide) (gapConfig 1 fun _ => col) ≠
      gapConfig 1 fun _ => col) :
    ¬ GapJams (h := 2) (by decide) 1 fun _ => col := by
  set s := gapConfig (h := 2) 1 fun _ => col
  set f := torusStep 2 2 (by decide) (by decide)
  have horbit : ∀ t, iterate f t s = s ∨ iterate f t s = f s := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      rcases ih with h | h
      · exact Or.inr (by rw [iterate, h])
      · exact Or.inl (by rw [iterate, h]; exact hflip)
  rintro ⟨t, ht⟩
  have hfix := ((jam_iff_nonempty_fixed _ _ _).mp ht).2
  change f (iterate f t s) = iterate f t s at hfix
  rcases horbit t with h | h <;> rw [h] at hfix
  · exact hmove hfix
  · exact hmove (hflip.symm.trans hfix).symm

theorem not_gapJams_loneUp : ¬ GapJams (h := 2) (by decide) 1 fun _ => loneUp :=
  not_gapJams_of_flip _ (by decide) (by decide)

theorem not_gapJams_loneDown : ¬ GapJams (h := 2) (by decide) 1 fun _ => loneDown :=
  not_gapJams_of_flip _ (by decide) (by decide)

private theorem prob_col_eq (p : ℚ) (c₀ : Fin 2 → Cell) :
    prob p (fun col : Fin 2 → Cell => col = c₀) = weight p c₀ := by
  classical
  unfold prob
  rw [Fintype.sum_eq_single c₀ fun s hs => by simp [hs]]
  simp

/-- On two rows a one-column walled gap with a lone north car beside an empty
cell never jams, so `J_1 ≤ 1 − (p/2)² − p(1−p)`. -/
theorem gapJamProb_one_le {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    gapJamProb (h := 2) (by decide) p 1 ≤ 1 - (p / 2) ^ 2 - p * (1 - p) := by
  classical
  let C : (Fin 2 → Cell) → Prop := fun col =>
    ¬ ((∀ y, col y = .north) ∨ col = loneUp ∨ col = loneDown)
  have hC : prob p C = 1 - (p / 2) ^ 2 - p * (1 - p) := by
    have hd1 : ∀ col : Fin 2 → Cell, ¬ (col = loneUp ∧ col = loneDown) := by
      rintro col ⟨rfl, h⟩
      exact absurd (congrFun h 0) (by decide)
    have hd2 : ∀ col : Fin 2 → Cell, ¬ ((∀ y, col y = .north) ∧ (col = loneUp ∨ col = loneDown)) := by
      rintro col ⟨hn, rfl | rfl⟩
      · exact absurd (hn 1) (by decide)
      · exact absurd (hn 0) (by decide)
    rw [prob_not, prob_or_disjoint p hd2, prob_or_disjoint p hd1, prob_all_north, prob_col_eq,
      prob_col_eq, Fintype.card_fin]
    simp [weight, Fin.prod_univ_two, loneUp, loneDown, cellWeight]
    ring
  rw [← hC, ← pow_one (prob p C), ← prob_forall_column (w := 1), gapJamProb]
  refine prob_mono h0 h1 fun u ⟨hfree, hjam⟩ x => ?_
  have hx : x = 0 := Subsingleton.elim _ _
  subst hx
  have hcol : (fun (i : Fin 1) y => u (i, y)) = fun _ => column u 0 :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rintro (hn | hup | hdown)
  · exact hfree 0 hn
  · rw [hcol, hup] at hjam; exact not_gapJams_loneUp hjam
  · rw [hcol, hdown] at hjam; exact not_gapJams_loneDown hjam

end Gaps

/-! ### Decay -/

/-- The plug weight on two rows. -/
def plugA (p : ℚ) : ℚ := (p / 2) ^ 2

/-- The renewal radius: `z = (1 + aε)/(1 + aε(1−a))` with `a = (p/2)²`, `ε = p(1−p)`. -/
def decayZ (p : ℚ) : ℚ :=
  (1 + plugA p * (p * (1 - p))) / (1 + plugA p * (p * (1 - p)) * (1 - plugA p))

theorem one_lt_decayZ {p : ℚ} (h0 : 0 < p) (h1 : p < 1) : 1 < decayZ p := by
  unfold decayZ plugA
  have ha : 0 < (p / 2) ^ 2 := by positivity
  have he : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  have ha1 : (p / 2) ^ 2 < 1 := by nlinarith
  rw [lt_div_iff₀ (by nlinarith [mul_pos ha he])]
  nlinarith [mul_pos (mul_pos ha he) ha]

private theorem radius_aux (a η : ℚ) (hD : 0 < 1 + η * (1 - a)) :
    1 - (1 - a) * ((1 + η) / (1 + η * (1 - a))) = a / (1 + η * (1 - a)) := by
  rw [eq_div_iff hD.ne', sub_mul, mul_div_assoc', div_mul_cancel₀ _ hD.ne']
  ring

/-- `∑_{l < m} a J_l z^{l+1} ≤ 1` for every `m`. -/
theorem decay_weights_le {p : ℚ} (h0 : 0 < p) (h1 : p < 1) (m : ℕ) :
    ∑ l ∈ range m, plugA p * gapJamProb (h := 2) (by decide) p l * decayZ p ^ (l + 1) ≤ 1 := by
  set a := plugA p with ha_def
  set ε := p * (1 - p) with he_def
  set z := decayZ p with hz_def
  have ha : 0 < a := by rw [ha_def, plugA]; positivity
  have ha4 : a ≤ 1 / 4 := by rw [ha_def, plugA]; nlinarith
  have he : 0 < ε := mul_pos h0 (by linarith)
  have he1 : ε ≤ 1 := by rw [he_def]; nlinarith
  set η := a * ε with hη
  have hη0 : 0 < η := mul_pos ha he
  have hD : 0 < 1 + η * (1 - a) := by nlinarith
  have hz : z = (1 + η) / (1 + η * (1 - a)) := rfl
  have hz1 : 1 ≤ z := (one_lt_decayZ h0 h1).le
  set y := (1 - a) * z with hy
  have hy0 : 0 ≤ y := mul_nonneg (by linarith) (by linarith)
  have h1y : 1 - y = a / (1 + η * (1 - a)) := by
    rw [hy, hz]
    exact radius_aux a η hD
  have hy1 : y < 1 := by
    have : 0 < 1 - y := by rw [h1y]; positivity
    linarith
  have haz : a * z = (1 + η) * (1 - y) := by
    rw [h1y, hz]; field_simp
  -- pointwise bound on the gap weights
  have hJ : ∀ l, gapJamProb (h := 2) (by decide) p l ≤ (1 - a) ^ l - if l = 1 then ε else 0 := by
    intro l
    by_cases hl : l = 1
    · subst hl
      have := gapJamProb_one_le (p := p) h0.le h1.le
      simp only [ite_true, pow_one]
      rw [ha_def, plugA, he_def]
      linarith
    · simp only [hl, ite_false, sub_zero]
      rw [ha_def, plugA]
      exact gapJamProb_le (by decide) h0.le h1.le l
  have hgeo : ∑ l ∈ range m, y ^ l ≤ 1 / (1 - y) := by
    rw [le_div_iff₀ (by linarith), mul_comm, mul_neg_geom_sum]
    linarith [pow_nonneg hy0 m]
  calc ∑ l ∈ range m, a * gapJamProb (h := 2) (by decide) p l * z ^ (l + 1)
      ≤ ∑ l ∈ range m, a * ((1 - a) ^ l - if l = 1 then ε else 0) * z ^ (l + 1) :=
        sum_le_sum fun l _ => by gcongr; exact hJ l
    _ = a * z * ∑ l ∈ range m, y ^ l - if 1 < m then a * ε * z ^ 2 else 0 := by
        simp only [mul_sub, sub_mul, sum_sub_distrib, mul_sum]
        congr 1
        · refine sum_congr rfl fun l _ => ?_
          rw [hy, mul_pow, pow_succ]; ring
        · rw [show (fun l => a * (if l = 1 then ε else 0) * z ^ (l + 1)) =
              fun l => if l = 1 then a * ε * z ^ 2 else 0 from
            funext fun l => by split <;> simp_all]
          rw [sum_ite_eq' (range m) 1 (fun _ => a * ε * z ^ 2)]
          simp
    _ ≤ 1 := by
        have hsum : a * z * ∑ l ∈ range m, y ^ l ≤ 1 + η := by
          calc a * z * ∑ l ∈ range m, y ^ l ≤ a * z * (1 / (1 - y)) :=
                mul_le_mul_of_nonneg_left hgeo (by positivity)
            _ = 1 + η := by
                rw [haz, mul_one_div, mul_div_assoc, div_self (by linarith : (1 : ℚ) - y ≠ 0),
                  mul_one]
        split
        · have : η ≤ a * ε * z ^ 2 := by
            rw [hη]; nlinarith [one_le_pow₀ (n := 2) hz1, mul_pos ha he]
          linarith
        · rename_i hm
          have hm : m ≤ 1 := by omega
          interval_cases m
          · simp
          · simp only [range_one, sum_singleton, pow_zero, mul_one]
            have hz2 : z ≤ 2 := by
              rw [hz, div_le_iff₀ hD]; nlinarith
            nlinarith

/-- B10.7 with an explicit rate: for `0 < p < 1` and every width,
`q_W(p) ≤ (p(2−p))^W + W·z^{−W}` with `z = decayZ p > 1`. -/
theorem thin_decay {p : ℚ} (h0 : 0 < p) (h1 : p < 1) (n : ℕ) :
    jamProb (Nat.succ_pos n) (h := 2) (by decide) p ≤
      (p * (2 - p)) ^ (n + 1) + (n + 1) / decayZ p ^ (n + 1) := by
  have hsand := (thin_exact_sandwich (h := 2) (by decide) h0.le h1.le n).2
  refine le_trans hsand ?_
  rw [add_comm ((p * (2 - p)) ^ (n + 1))]
  refine add_le_add ?_ ?_
  · rw [prob_plug_and_jam]
    let b : ℕ → ℚ := fun l => plugA p * gapJamProb (h := 2) (by decide) p (l - 1)
    have hb : ∀ l, 0 ≤ b l := fun l =>
      mul_nonneg (by unfold plugA; positivity) (prob_nonneg' h0.le h1.le _)
    have hC : ∀ m, thinC (h := 2) (by decide) p (m + 1) =
        ∑ l : Fin (m + 1), b (l + 1) * thinC (h := 2) (by decide) p (m - l) := fun m => by
      rw [thinC_succ]
      simp [b, plugA]
    have := renewal_sum_le hb (thinC_zero (h := 2) (by decide) p) hC
      (lt_trans zero_lt_one (one_lt_decayZ h0 h1))
      (fun m => by simpa [b] using decay_weights_le h0 h1 m) n
    simpa [b, plugA, mul_assoc] using this
  · refine le_trans (prob_mono h0.le h1.le fun s hs => hs.2) ?_
    exact prob_speciesCount_east_ge_thin h0.le h1.le

/-- **Theorem P** (B10.7): for every `0 ≤ p < 1`, the gridlock probability of the
2×W torus tends to `0` as `W → ∞`. -/
theorem thin_jamProb_tendsto_zero {p : ℚ} (h0 : 0 ≤ p) (h1 : p < 1) :
    Tendsto (fun n : ℕ => (jamProb (Nat.succ_pos n) (h := 2) (by decide) p : ℝ)) atTop (𝓝 0) := by
  have hnn : ∀ n, (0 : ℝ) ≤ jamProb (Nat.succ_pos n) (h := 2) (by decide) p := fun n => by
    exact_mod_cast prob_nonneg' h0 h1.le _
  rcases h0.eq_or_lt with rfl | hp
  · -- p = 0: no cars, no jam
    have hzero : ∀ n, jamProb (Nat.succ_pos n) (h := 2) (by decide) (0 : ℚ) = 0 := fun n => by
      have := thin_upper_bound_chernoff (Nat.succ_pos n) (p := 0) le_rfl zero_le_one
      have hn := prob_nonneg' (p := 0) le_rfl zero_le_one
        (fun s : Config (Position (n+1) 2) =>
          EventuallyJammed (eastDirection (n+1) 2 (Nat.succ_pos n)) (northDirection (n+1) 2 (by decide)) s)
      simp at this
      exact le_antisymm this hn
    simp [hzero]
  · set x : ℝ := ((p * (2 - p) : ℚ) : ℝ)
    set r : ℝ := (((decayZ p)⁻¹ : ℚ) : ℝ)
    have hz := one_lt_decayZ hp h1
    have hx0 : 0 ≤ x := by simp only [x]; exact_mod_cast mul_nonneg hp.le (by linarith)
    have hx1 : x < 1 := by simp only [x]; exact_mod_cast (by nlinarith : p * (2 - p) < 1)
    have hr0 : 0 ≤ r := by simp only [r]; exact_mod_cast (inv_pos.mpr (by linarith)).le
    have hr1 : r < 1 := by simp only [r]; exact_mod_cast inv_lt_one_of_one_lt₀ hz
    have hbound : ∀ n, (jamProb (Nat.succ_pos n) (h := 2) (by decide) p : ℝ) ≤
        x ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := fun n => by
      have := thin_decay hp h1 n
      have hcast : ((p * (2 - p)) ^ (n + 1) + (n + 1) / decayZ p ^ (n + 1) : ℚ) =
          (p * (2 - p)) ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * (decayZ p)⁻¹ ^ (n + 1) := by
        rw [inv_pow, div_eq_mul_inv]; push_cast; ring
      rw [hcast] at this
      simp only [x, r]
      exact_mod_cast this
    have hlim : Tendsto (fun n : ℕ => x ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) atTop (𝓝 0) := by
      have h1' := (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).comp (tendsto_add_atTop_nat 1)
      have h2' := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
      simpa using h1'.add h2'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hnn hbound

end BML.Prob
