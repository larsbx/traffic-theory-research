import BMLProb.ThinExact

/-!
The gap condition gap by gap, and its weight as a renewal sum (blueprint B10.5,
second identity).

`GapCondition` (`BML/ThinRigidity.lean`) asks, for every column set `G` bounded by
full north columns and every run of non-full columns starting at a north car,
that `G` hold at least as many east cars as the run is long. Every such `G` is a
union of gaps, and a run never leaves its gap, so this is a condition on each
gap separately (`gapCondition_iff_cyc`):

  a gap of `g` columns is good (`GapOK`) when, for each column `i` holding a north
  car, it holds at least `g − i` east cars, the distance from `i` to the plug.

So `P(GapCondition)` is the renewal sum of `Renewal` with the weights
`gapOkProb g` (`prob_gapCondition`). This is `gap_event` of `bml/thin.py`, the
term `Γ_W` of Theorem A's upper bound.
-/
namespace BML.Prob

open Finset Renewal

open scoped Fin.NatCast

variable {h : Nat}

/-- East cars in a column. -/
def eastCols (col : Fin h → Cell) : ℕ := #{y | col y = .east}

/-- A gap word is good: each column holding a north car is at most as far from
the plug as there are east cars in the gap. -/
def GapOK (l : List (Fin h → Cell)) : Prop :=
  ∀ i (hi : i < l.length), (∃ y, l[i] y = .north) → l.length - i ≤ (l.map eastCols).sum

variable {w : Nat}

/-- The kernel's east count of a column set, column by column. -/
theorem eastCountIn_eq_sum (G : Fin w → Prop) [DecidablePred G] (s : Config (Position w h)) :
    eastCountIn G s = ∑ x, if G x then eastCols (column s x) else 0 := by
  have h1 : eastCountIn G s = #{q : Position w h | s q = .east ∧ G q.1} := by
    rw [eastCountIn, speciesCells, List.countP_filter, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((positions_nodup w h).filter _)]
    congr 1
    ext q
    simp only [List.mem_toFinset, List.mem_filter, mem_positions, true_and, Species.cell,
      decide_eq_true_eq, mem_filter, mem_univ, Bool.and_eq_true]
    by_cases hq : s q = .east <;> simp [hq]
  rw [h1, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : G x
  · simp only [hx, ite_true, and_true, eastCols, column]
    exact (card_filter _ _).symm
  · simp [hx]

/-- A column set walled by full north columns is plug-bounded. -/
theorem plugBounded_of_walled (hw : 0 < w) (G : Fin w → Prop) (s : Config (Position w h))
    (hG : Walled hw G s) : PlugBounded hw G s := by
  intro z hz
  by_cases hgz : G z
  · have hn : ¬ G (cyclicNext w hw z) := fun h' => hz ⟨fun _ => h', fun _ => hgz⟩
    exact Or.inr ((hG z hgz).1.resolve_left hn)
  · have hn : G (cyclicNext w hw z) := by
      by_contra h'
      exact hz ⟨fun h'' => absurd h'' hgz, fun h'' => absurd h'' h'⟩
    have := (hG _ hn).2
    rw [cyclicPrev_next] at this
    exact Or.inl (this.resolve_left hgz)

/-- `GapOK` of a word given by its columns. -/
theorem gapOK_ofFn {g : ℕ} (F : Fin g → Fin h → Cell) :
    GapOK (List.ofFn F) ↔ ∀ i : Fin g, (∃ y, F i y = .north) → g - i.val ≤ ∑ j, eastCols (F j) := by
  simp only [GapOK, List.length_ofFn, List.getElem_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_def]
  exact ⟨fun H i => H i.val i.isLt, fun H i hi => H ⟨i, hi⟩⟩

section Gaps

variable (hw : 0 < w)

private theorem eastOf_add' (x : Fin w) (a b : ℕ) :
    iterate (cyclicNext w hw) b (eastOf hw x a) = eastOf hw x (a + b) := (iterate_add _ x a b).symm

/-- A sum over the columns of a gap. -/
theorem sum_gapSet (s : Config (Position w h)) (x : Fin w) (g : ℕ) (hgap : IsGapAfter hw s x g)
    (f : Fin w → ℕ) [DecidablePred (gapSet hw s x g)] :
    (∑ z, if gapSet hw s x g z then f z else 0) = ∑ i : Fin g, f (eastOf hw x (i.val + 1)) := by
  rw [← sum_filter]
  have hg := hgap.lt
  have himage : univ.filter (gapSet hw s x g) =
      univ.image fun i : Fin g => eastOf hw x (i.val + 1) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨_, i, h1, h2, rfl⟩
      exact ⟨⟨i - 1, by omega⟩, by simp only; congr 1; omega⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨hgap, i.val + 1, by omega, i.isLt, rfl⟩
  rw [himage, sum_image]
  intro i _ j _ hij
  exact Fin.ext (by
    have := iterate_cyclicNext_injective_lt hw x (a := i.val + 1) (b := j.val + 1)
      (by omega) (by omega) hij
    omega)

/-- B10.5: the gap condition holds iff there is a full north column and every
gap after one is good. -/
theorem gapCondition_iff_gaps (s : Config (Position w h)) :
    GapCondition hw s ↔ (∃ x, FullNorthColumn s x) ∧
      ∀ x g, IsGapAfter hw s x g →
        GapOK (List.ofFn fun i : Fin g => column s (eastOf hw x (i.val + 1))) := by
  classical
  constructor
  · rintro ⟨hplug, hall⟩
    refine ⟨hplug, fun x g hgap => (gapOK_ofFn _).mpr fun i hnorth => ?_⟩
    let G : Fin w → Bool := fun z => decide (gapSet hw s x g z)
    have hG : (fun z => G z = true) = gapSet hw s x g := funext fun z => by simp [G]
    have hpb : PlugBounded hw (fun z => G z = true) s := by
      rw [hG]; exact plugBounded_of_walled hw _ s (gapSet_walled hw s x g)
    have hd := hall G (eastOf hw x (i.val + 1)) (g - i.val) hpb hnorth (by have := hgap.lt; omega)
      (fun j hj => by
        rw [eastOf_add']
        exact ⟨by simp only [G, decide_eq_true_eq]; exact ⟨hgap, _, by omega, by omega, rfl⟩,
          hgap.2.1 _ (by omega) (by omega)⟩)
    have heq : (∑ z, if G z = true then eastCols (column s z) else 0) =
        ∑ z, if gapSet hw s x g z then eastCols (column s z) else 0 :=
      sum_congr rfl fun z _ => by by_cases hz : gapSet hw s x g z <;> simp [G, hz]
    rw [eastCountIn_eq_sum, heq, sum_gapSet hw s x g hgap] at hd
    exact hd
  · rintro ⟨hplug, hok⟩
    refine ⟨hplug, fun G c d hpb hnorth hd hrun => ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · exact Nat.zero_le _
    have hc := (hrun 0 hdpos).2
    obtain ⟨x, g, hgap, i₀, h1, h2, rfl⟩ := exists_gap hw s hplug _ hc
    -- the run stays in the gap
    have hdle : d ≤ g - i₀ + 1 := by
      rcases Nat.lt_or_ge (g - i₀ + 1) d with hlt | hge
      · have := (hrun (g - i₀ + 1) hlt).2
        rw [eastOf_add', show i₀ + (g - i₀ + 1) = g + 1 by omega] at this
        exact absurd hgap.2.2 this
      · exact hge
    -- the gap condition at the column of `c`
    have hwd : g - (i₀ - 1) ≤ ∑ i : Fin g, eastCols (column s (eastOf hw x (i.val + 1))) :=
      (gapOK_ofFn _).mp (hok x g hgap) ⟨i₀ - 1, by omega⟩ (by
      obtain ⟨y, hy⟩ := hnorth
      exact ⟨y, by simp only [column]; rw [show i₀ - 1 + 1 = i₀ by omega]; exact hy⟩)
    -- the gap lies in `G`
    have hcG : G (eastOf hw x i₀) = true := (hrun 0 hdpos).1
    have hnf : ∀ j, 1 ≤ j → j ≤ g → ¬ FullNorthColumn s (eastOf hw x j) := hgap.2.1
    have edge : ∀ j, 1 ≤ j → j + 1 ≤ g →
        (G (eastOf hw x j) = true ↔ G (eastOf hw x (j + 1)) = true) := fun j h1 h2 => by
      by_contra hne
      rcases hpb _ hne with hf | hf
      · exact hnf j h1 (by omega) hf
      · exact hnf (j + 1) (by omega) h2 hf
    have up : ∀ k, i₀ + k ≤ g → G (eastOf hw x (i₀ + k)) = true := by
      intro k
      induction k with
      | zero => intro; exact hcG
      | succ k ih => intro hk; exact (edge (i₀ + k) (by omega) (by omega)).mp (ih (by omega))
    have down : ∀ k, k + 1 ≤ i₀ → G (eastOf hw x (i₀ - k)) = true := by
      intro k
      induction k with
      | zero => intro; exact hcG
      | succ k ih =>
        intro hk
        have := (edge (i₀ - (k + 1)) (by omega) (by omega)).mpr
          (by rw [show i₀ - (k + 1) + 1 = i₀ - k by omega]; exact ih (by omega))
        exact this
    have hsub : ∀ j, 1 ≤ j → j ≤ g → G (eastOf hw x j) = true := fun j h1 h2 => by
      rcases Nat.lt_or_ge j i₀ with hlt | hge
      · have := down (i₀ - j) (by omega); rwa [show i₀ - (i₀ - j) = j by omega] at this
      · have := up (j - i₀) (by omega); rwa [show i₀ + (j - i₀) = j by omega] at this
    have hle : ∑ i : Fin g, eastCols (column s (eastOf hw x (i.val + 1))) ≤
        eastCountIn (fun z => G z = true) s := by
      rw [eastCountIn_eq_sum, ← sum_gapSet hw s x g hgap (fun z => eastCols (column s z))]
      refine sum_le_sum fun z _ => ?_
      by_cases hz : gapSet hw s x g z
      · obtain ⟨_, j, hj1, hj2, rfl⟩ := hz
        simp [show gapSet hw s x g (eastOf hw x j) from ⟨hgap, j, hj1, hj2, rfl⟩, hsub j hj1 hj2]
      · simp [hz]
    omega

end Gaps

/-- B10.5, read column by column. -/
theorem gapCondition_iff_cyc {n : ℕ} (s : Config (Position (n+1) h)) :
    GapCondition (Nat.succ_pos n) s ↔ Cyc IsPlug GapOK (column s) := by
  rw [gapCondition_iff_gaps, Cyc]
  refine and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun g => ?_)
  rw [isGapAfter_iff_isGapC, wordC_column]

/-- The weight of the good gaps of `g` columns. -/
noncomputable def gapOkProb (p : ℚ) (g : ℕ) : ℚ :=
  prob p fun u : Config (Position g h) => (∀ x, ¬ FullNorthColumn u x) ∧ GapOK (List.ofFn (column u))

theorem Gw_gapOK (p : ℚ) (g : ℕ) :
    Gw (weight p) (IsPlug (h := h)) GapOK g = gapOkProb (h := h) p g := by
  classical
  rw [gapOkProb, prob_eq_sum_columns, Gw, wsum_eq]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  have hfree : Free IsPlug (List.ofFn c) ↔
      ∀ x, ¬ FullNorthColumn (fun q : Position g h => c q.1 q.2) x :=
    ⟨fun hf x hx => hf (c x) (List.mem_ofFn.mpr ⟨x, rfl⟩) hx,
      fun hf a ha hpa => by obtain ⟨x, rfl⟩ := List.mem_ofFn.mp ha; exact hf x hpa⟩
  exact ite_iff (and_congr hfree Iff.rfl) _ _

/-- The renewal sequence of `gap_event` in `bml/thin.py`. -/
noncomputable def gapCondC (p : ℚ) : ℕ → ℚ := C (weight p) (IsPlug (h := h)) GapOK

theorem gapCondC_zero (p : ℚ) : gapCondC (h := h) p 0 = 1 := by rw [gapCondC, C]

theorem gapCondC_succ (p : ℚ) (m : ℕ) :
    gapCondC (h := h) p (m + 1) =
      ∑ l : Fin (m + 1), (p / 2) ^ h * gapOkProb (h := h) p l * gapCondC (h := h) p (m - l) := by
  rw [gapCondC, C]
  simp only [plugWeight_eq, Gw_gapOK]

/-- **B10.5, second identity**: the weight of the gap condition is the cyclic
renewal sum `Γ_W` (`gap_event` in `bml/thin.py`). -/
theorem prob_gapCondition (p : ℚ) (n : ℕ) :
    prob p (fun s : Config (Position (n+1) h) => GapCondition (Nat.succ_pos n) s) =
      ∑ l ∈ range (n + 1), (l + 1 : ℚ) * ((p / 2) ^ h * gapOkProb (h := h) p l) * gapCondC (h := h) p (n - l) := by
  classical
  rw [prob_eq_sum_columns]
  have := sum_cyc_renewal (weight p) (IsPlug (h := h)) GapOK n
  simp only [plugWeight_eq, Gw_gapOK] at this
  rw [show gapCondC (h := h) p = C (weight p) IsPlug GapOK from rfl, ← this]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  exact ite_iff (gapCondition_iff_cyc (fun q => c q.1 q.2)) _ _

/-- **Theorem A's upper bound** in the closed form of `bml/thin.py` (`upper`):
the binomial tail plus the renewal sum `Γ_W`. -/
theorem jamProb_le_upper {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hh : 0 < h) (n : ℕ) :
    jamProb (Nat.succ_pos n) hh p ≤
      (∑ k ∈ Icc (n + 1) ((n + 1) * h),
        (((n + 1) * h).choose k * (p / 2) ^ k * (1 - p / 2) ^ ((n + 1) * h - k) : ℚ)) +
      ∑ l ∈ range (n + 1), (l + 1 : ℚ) * ((p / 2) ^ h * gapOkProb (h := h) p l) * gapCondC (h := h) p (n - l) := by
  rw [← prob_gapCondition]
  exact jamProb_binomial_gap_upper_bound _ hh h0 h1

end BML.Prob
