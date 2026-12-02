import BML.NetRBF

/-! Candidate for RB-F necessity, based on merge 5be21a7c02c5c4659426bd2a95695dbcd1c61d0d.
The largest independent fibre is used instead of computing the independence number.
This file requires fresh Lean kernel replay before being accepted. -/
namespace BML.Net

private theorem rbf_sum_bound {α : Type} (l : List α) (f : α → Nat) (b : Nat)
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem rbf_maximum {α : Type} (l : List α) (f : α → Nat) (hn : l ≠ []) :
    ∃ a ∈ l, ∀ b ∈ l, f b ≤ f a := by
  classical
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases hl : l = []
    · subst l; exact ⟨a, by simp, by simp⟩
    · obtain ⟨c, hc, hmax⟩ := ih hl
      by_cases hac : f a ≤ f c
      · refine ⟨c, List.mem_cons_of_mem a hc, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hac
        · exact hmax b hb
      · refine ⟨a, by simp, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax b hb) (by omega)

private theorem rbf_small_multiple {D : Nat} (_hD : 0 < D) {z : Int}
    (hl : -(D : Int) < z) (hu : z < D) (hd : (D : Int) ∣ z) : z = 0 := by
  by_cases hz : 0 ≤ z
  · have he := Int.emod_eq_of_lt hz hu
    rw [Int.dvd_iff_emod_eq_zero.mp hd] at he
    omega
  · have hd' : (D : Int) ∣ -z := by
      obtain ⟨k, hk⟩ := hd
      exact ⟨-k, by rw [hk, Int.mul_neg]⟩
    have he := Int.emod_eq_of_lt (by omega : 0 ≤ -z) (by omega : -z < (D : Int))
    rw [Int.dvd_iff_emod_eq_zero.mp hd'] at he
    omega

/-- Independence on the cycle: distinct representatives, and no adjacent residues. -/
def RBFIndependent {α : Type} (D : Nat) (phase : α → Nat) (l : List α) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, ∀ δ : Int, -1 ≤ δ → δ ≤ 1 →
    (D : Int) ∣ ((phase b : Int) - phase a + δ) → a = b ∧ δ = 0

private theorem rbf_rot_transfer {D P x y shift : Nat} (hdiv : D ∣ P) (δ : Int)
    (hd : (D : Int) ∣ ((y : Int) - x + δ)) :
    (D : Int) ∣ ((((y + shift) % P : Nat) : Int) - ((x + shift) % P : Nat) + δ) := by
  have hx := int_dvd_trans_nat hdiv (int_dvd_of_mod_eq (P := x + shift) (m := P) rfl)
  have hy := int_dvd_trans_nat hdiv (int_dvd_of_mod_eq (P := y + shift) (m := P) rfl)
  have ht := Int.dvd_add (Int.dvd_sub hd hy) hx
  have he : ((y : Int) - x + δ) - (((y + shift : Nat) : Int) - ((y + shift) % P : Nat)) +
      (((x + shift : Nat) : Int) - ((x + shift) % P : Nat)) =
      (((y + shift) % P : Nat) : Int) - ((x + shift) % P : Nat) + δ := by
    push_cast; omega
  rwa [he] at ht

private theorem rbf_shift_zero {D : Nat} (hD : 0 < D) (anchor : Nat) :
    (D : Int) ∣ ((anchor : Int) + (D - anchor % D : Nat)) := by
  have hr := Nat.mod_lt anchor hD
  have he := Nat.div_add_mod anchor D
  refine ⟨((anchor / D : Nat) : Int) + 1, ?_⟩
  rw [Int.mul_add, Int.mul_one]
  have hm : ((D * (anchor / D) : Nat) : Int) = (D : Int) * (anchor / D : Nat) := Int.natCast_mul _ _
  have hc : ((D - anchor % D : Nat) : Int) = (D : Int) - (anchor % D : Nat) := by omega
  omega

private theorem rbf_nonzero_cut {D P x anchor : Nat} (hD : 0 < D) (hdiv : D ∣ P)
    (hne : ¬ (D : Int) ∣ ((x : Int) - anchor)) :
    ((x + (D - anchor % D)) % P) % D ≠ 0 := by
  intro hz
  let sh := D - anchor % D
  have h1 := int_dvd_trans_nat hdiv (int_dvd_of_mod_eq (P := x + sh) (m := P) rfl)
  have h2 := int_dvd_of_mod_eq (P := (x + sh) % P) (m := D) hz
  have h3 := Int.dvd_sub (Int.dvd_add h1 h2) (rbf_shift_zero hD anchor)
  apply hne
  have he : (((x + sh : Nat) : Int) - ((x + sh) % P : Nat)) +
      ((((x + sh) % P : Nat) : Int) - (0 : Nat)) -
      ((anchor : Int) + (D - anchor % D : Nat)) = (x : Int) - anchor := by
    dsimp [sh]; push_cast; omega
  rwa [he] at h3

/-- Lemma A, cut-and-fibre form. A list of cars lives in L lanes of period D*q.
An absent residue gives a cut in every lane. The largest block supplies a
cyclic independent list I with at least ceil(n/(L*q)) representatives. -/
theorem rbf_species_counting {α : Type} (cars : List α) (hn : cars.Nodup)
    (D q L anchor : Nat) (hD : 2 ≤ D) (hq : 0 < q) (hL : 0 < L)
    (lane phase : α → Nat) (hlane : ∀ a ∈ cars, lane a < L)
    (hcut : ∀ a ∈ cars, ¬ (D : Int) ∣ ((phase a : Int) - anchor))
    (hsame : ∀ a ∈ cars, ∀ b ∈ cars, lane a = lane b →
      ((D*q : Nat) : Int) ∣ ((phase b : Int) - phase a) → a = b)
    (hadj : ∀ a ∈ cars, ∀ b ∈ cars, lane a = lane b →
      ((D*q : Nat) : Int) ∣ ((phase b : Int) - phase a - 1) → False) :
    ∃ I : List α, I.Nodup ∧ (∀ a ∈ I, a ∈ cars) ∧ RBFIndependent D phase I ∧
      cars.length ≤ (L*q)*I.length := by
  classical
  let P := D*q
  let sh := D - anchor % D
  let rot := fun a => (phase a + sh) % P
  let block := fun a => rot a / D
  let layer := fun a => q * lane a + block a
  have hP2 : 2 ≤ P := by
    have hh := Nat.mul_le_mul_left D (show 1 ≤ q by omega)
    simp only [Nat.mul_one] at hh
    exact Nat.le_trans hD hh
  have hP : 0 < P := by omega
  have hdiv : D ∣ P := ⟨q, rfl⟩
  have hrot : ∀ a, rot a < P := fun a => Nat.mod_lt _ hP
  have hb : ∀ a, block a < q := by
    intro a
    have hr := hrot a
    have he := Nat.div_add_mod (rot a) D
    change D * block a + rot a % D = rot a at he
    apply Classical.byContradiction
    intro h
    have hm := Nat.mul_le_mul_left D (show q ≤ block a by omega)
    change rot a < D*q at hr
    omega
  have hlayer : ∀ a ∈ cars, layer a < L*q := by
    intro a ha
    have h := Nat.mul_le_mul_left q (show lane a + 1 ≤ L by have := hlane a ha; omega)
    rw [Nat.mul_succ, Nat.mul_comm q L] at h
    have := hb a
    change q * lane a + block a < L*q
    omega
  have hdecode : ∀ a b, layer a = layer b → lane a = lane b ∧ block a = block b := by
    intro a b he
    change q * lane a + block a = q * lane b + block b at he
    have hba := hb a
    have hbb := hb b
    have hl : lane a = lane b := by
      apply Classical.byContradiction
      intro hne
      rcases (show lane a < lane b ∨ lane b < lane a by omega) with ht | ht
      · have hm := Nat.mul_le_mul_left q (show lane a + 1 ≤ lane b by omega)
        rw [Nat.mul_succ] at hm; omega
      · have hm := Nat.mul_le_mul_left q (show lane b + 1 ≤ lane a by omega)
        rw [Nat.mul_succ] at hm; omega
    exact ⟨hl, by rw [hl] at he; omega⟩
  let F := fun t => cars.filter (fun a => decide (layer a = t))
  have hslots : List.range (L*q) ≠ [] := by
    intro he
    have h := congrArg List.length he
    simp at h
    have := Nat.mul_pos hL hq
    omega
  obtain ⟨t, ht, hmax⟩ := rbf_maximum (List.range (L*q)) (fun t => (F t).length) hslots
  refine ⟨F t, hn.sublist List.filter_sublist, fun a ha => (List.mem_filter.mp ha).1, ?_, ?_⟩
  · intro a ha b hb' δ hlo hhi hd
    obtain ⟨ha', hta⟩ := List.mem_filter.mp ha
    obtain ⟨hb'', htb⟩ := List.mem_filter.mp hb'
    have hla := of_decide_eq_true hta
    have hlb := of_decide_eq_true htb
    obtain ⟨hl, hblock⟩ := hdecode a b (hla.trans hlb.symm)
    have hza : rot a % D ≠ 0 := rbf_nonzero_cut (by omega) hdiv (hcut a ha')
    have hzb : rot b % D ≠ 0 := rbf_nonzero_cut (by omega) hdiv (hcut b hb'')
    have hra := Nat.mod_lt (rot a) (by omega : 0 < D)
    have hrb := Nat.mod_lt (rot b) (by omega : 0 < D)
    have hda := Nat.div_add_mod (rot a) D
    have hdb := Nat.div_add_mod (rot b) D
    change D * block a + rot a % D = rot a at hda
    change D * block b + rot b % D = rot b at hdb
    rw [hblock] at hda
    have hdiff : (rot b : Int) - rot a = ((rot b % D : Nat) : Int) - (rot a % D : Nat) := by omega
    have hd' : (D : Int) ∣ ((rot b : Int) - rot a + δ) := rbf_rot_transfer hdiv δ hd
    rw [hdiff] at hd'
    have hz := rbf_small_multiple (by omega : 0 < D) (by omega) (by omega) hd'
    have hzero : (rot b : Int) - rot a + δ = 0 := by rw [hdiff]; exact hz
    have congrRot : ∀ x y : α, ∀ e : Nat, rot y = rot x + e → e ≤ 1 →
        (P : Int) ∣ ((phase y : Int) - phase x - e) := by
      intro x y e hr he
      have hlt := hrot y
      have hmod : (phase y + sh) % P = (phase x + sh + e) % P := by
        change rot y = (phase x + sh + e) % P
        rw [Nat.add_mod, ← show rot x = (phase x + sh) % P from rfl,
          Nat.mod_eq_of_lt (by omega : e < P), ← hr, Nat.mod_eq_of_lt hlt]
      have hh := int_dvd_of_mod_eq_mod hmod
      have he' : ((phase y + sh : Nat) : Int) - ((phase x + sh + e : Nat) : Int) =
          (phase y : Int) - phase x - e := by push_cast; omega
      rwa [he'] at hh
    rcases (show δ = -1 ∨ δ = 0 ∨ δ = 1 by omega) with rfl | rfl | rfl
    · exact (hadj a ha' b hb'' hl (congrRot a b 1 (by omega) (by decide))).elim
    · exact ⟨hsame a ha' b hb'' hl (by simpa [P] using congrRot a b 0 (by omega) (by decide)), rfl⟩
    · exact (hadj b hb'' a ha' hl.symm (congrRot b a 1 (by omega) (by decide))).elim
  · have hsum := sum_fibres cars layer (L*q) hlayer
    have hbound := rbf_sum_bound (List.range (L*q)) (fun t => (F t).length) (F t).length hmax
    rw [List.length_range] at hbound
    change ((List.range (L*q)).map fun t => (F t).length).sum = cars.length at hsum
    omega

private def rbfEndpoint (D : Nat) (p : Nat) (offset : Int) : Nat :=
  (((p : Int) + offset) % (D : Int)).toNat

private theorem rbf_endpoint_lt {D : Nat} (hD : 0 < D) (p : Nat) (δ : Int) :
    rbfEndpoint D p δ < D := by
  have hn := Int.emod_nonneg ((p : Int) + δ) (by omega : (D : Int) ≠ 0)
  have ht := Int.emod_lt_of_pos ((p : Int) + δ) (by omega : 0 < (D : Int))
  unfold rbfEndpoint
  omega

private theorem rbf_endpoint_eq {D : Nat} (hD : 0 < D) {p q : Nat} {u v : Int}
    (he : rbfEndpoint D p u = rbfEndpoint D q v) :
    (D : Int) ∣ ((q : Int) - p + (v-u)) := by
  unfold rbfEndpoint at he
  have hp := Int.emod_nonneg ((p : Int) + u) (by omega : (D : Int) ≠ 0)
  have hq := Int.emod_nonneg ((q : Int) + v) (by omega : (D : Int) ≠ 0)
  have hmod : ((q : Int) + v) % (D : Int) = ((p : Int) + u) % (D : Int) := by omega
  have hd := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  have hdiff : ((q : Int) + v) - ((p : Int) + u) = (q : Int) - p + (v-u) := by omega
  rwa [hdiff] at hd

private theorem rbf_map_nd {α β : Type} (l : List α) (f : α → β) (hl : l.Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne] at hl ⊢
  exact List.pairwise_map.mpr (hl.imp_of_mem fun ha hb hne he => hne (hinj _ ha _ hb he))

/-- Full cyclic support has an independent transversal of all even residues. -/
private theorem rbf_full_support {α : Type} (g : Nat) (hg : 0 < g)
    (phase : α → Nat) (occupied : α → Prop)
    (hfull : ∀ r : Nat, ∃ a, occupied a ∧ ((2*g : Nat) : Int) ∣ ((phase a : Int) - r)) :
    ∃ I : List α, I.Nodup ∧ (∀ a ∈ I, occupied a) ∧
      RBFIndependent (2*g) phase I ∧ I.length = g := by
  classical
  let pick := fun i : Nat => Classical.choose (hfull (2*i))
  have hpick : ∀ i, occupied (pick i) ∧
      ((2*g : Nat) : Int) ∣ ((phase (pick i) : Int) - ((2*i : Nat) : Int)) :=
    fun i => Classical.choose_spec (hfull (2*i))
  have hidx : ∀ i j : Nat, i < g → j < g → ∀ δ : Int, -1 ≤ δ → δ ≤ 1 →
      ((2*g : Nat) : Int) ∣ ((phase (pick j) : Int) - phase (pick i) + δ) → i = j ∧ δ = 0 := by
    intro i j hi hj δ hlo hhi hd
    have ht := Int.dvd_add (Int.dvd_sub hd (hpick j).2) (hpick i).2
    have he : ((phase (pick j) : Int) - phase (pick i) + δ) -
        ((phase (pick j) : Int) - ((2*j : Nat) : Int)) +
        ((phase (pick i) : Int) - ((2*i : Nat) : Int)) =
        2*(j : Int) - 2*(i : Int) + δ := by push_cast; omega
    rw [he] at ht
    have hz := rbf_small_multiple (by omega : 0 < 2*g) (by omega) (by omega) ht
    exact ⟨by omega, by omega⟩
  let I := (List.range g).map pick
  refine ⟨I, rbf_map_nd _ _ List.nodup_range ?_, ?_, ?_, by simp [I]⟩
  · intro i hi j hj he
    have hd : ((2*g : Nat) : Int) ∣ ((phase (pick j) : Int) - phase (pick i) + 0) := by
      rw [he]; simp
    exact (hidx i j (List.mem_range.mp hi) (List.mem_range.mp hj) 0 (by decide) (by decide) hd).1
  · intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    exact (hpick i).1
  · intro a ha b hb δ hlo hhi hd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hij, hz⟩ := hidx i j (List.mem_range.mp hi) (List.mem_range.mp hj) δ hlo hhi hd
    exact ⟨congrArg pick hij, hz⟩

private theorem rbf_interval_nd {α : Type} {D : Nat} (hD : 0 < D) (phase : α → Nat)
    (I : List α) (hn : I.Nodup) (hi : RBFIndependent D phase I)
    (u v : Int) (hd : -1 ≤ v-u) (hu : v-u ≤ 1) (hne : v-u ≠ 0) :
    ((I.map fun a => rbfEndpoint D (phase a) u) ++
      (I.map fun a => rbfEndpoint D (phase a) v)).Nodup := by
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact rbf_map_nd _ _ hn (fun a ha b hb he =>
      (hi a ha b hb 0 (by decide) (by decide) (by simpa using rbf_endpoint_eq hD he)).1)
  · exact rbf_map_nd _ _ hn (fun a ha b hb he =>
      (hi a ha b hb 0 (by decide) (by decide) (by simpa using rbf_endpoint_eq hD he)).1)
  · intro a ha b hb he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    exact hne (hi x hx y hy (v-u) hd hu (rbf_endpoint_eq hD he)).2

/-- Lemma B. East intervals are {p-1,p}; north intervals are {q,q+1}.
All endpoints are distinct, including at the cyclic seam. -/
theorem rbf_interval_packing {α β : Type} {g : Nat} (hg : 0 < g)
    (E : List α) (N : List β) (pe : α → Nat) (pn : β → Nat)
    (he : E.Nodup) (hn : N.Nodup)
    (hE : RBFIndependent (2*g) pe E) (hN : RBFIndependent (2*g) pn N)
    (hcross : ∀ a ∈ E, ∀ b ∈ N, ¬ Bad g ((pn b : Int) - pe a)) : E.length + N.length ≤ g := by
  let X := (E.map fun a => rbfEndpoint (2*g) (pe a) (-1)) ++
           (E.map fun a => rbfEndpoint (2*g) (pe a) 0)
  let Y := (N.map fun a => rbfEndpoint (2*g) (pn a) 0) ++
           (N.map fun a => rbfEndpoint (2*g) (pn a) 1)
  have hD : 0 < 2*g := by omega
  have hnd : (X ++ Y).Nodup := by
    refine List.nodup_append.mpr ⟨rbf_interval_nd hD pe E he hE (-1) 0 (by decide) (by decide) (by decide),
      rbf_interval_nd hD pn N hn hN 0 1 (by decide) (by decide) (by decide), ?_⟩
    intro x hx y hy hxy
    rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy <;>
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx <;>
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy <;>
      apply hcross a ha b hb <;> unfold Bad
    · exact Or.inr (Or.inl (by simpa using rbf_endpoint_eq hD hxy))
    · exact Or.inr (Or.inr (by simpa using rbf_endpoint_eq hD hxy))
    · exact Or.inl (by simpa using rbf_endpoint_eq hD hxy)
    · exact Or.inr (Or.inl (by simpa using rbf_endpoint_eq hD hxy))
  have hlen : (X ++ Y).length ≤ (List.range (2*g)).length := by
    apply hnd.length_le_of_subset
    intro a ha
    apply List.mem_range.mpr
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp ha with ha | ha <;>
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha <;> exact rbf_endpoint_lt hD _ _
  simp [X,Y] at hlen
  omega

private theorem rbf_ceil_le {n m i : Nat} (hm : 0 < m) (hn : n ≤ m*i) :
    (n+m-1)/m ≤ i := by
  have h := Nat.div_add_mod (n+m-1) m
  apply Classical.byContradiction
  intro hn'
  have hmul := Nat.mul_le_mul_left m (show i+1 ≤ (n+m-1)/m by omega)
  rw [Nat.mul_succ] at hmul
  omega

private theorem rbf_count_le_total {w h : Nat} (s : Config (Grid w h) Species) (k : Species) :
    count (allSites w h) s k ≤ carCount s := by
  unfold count
  apply length_le_carCount _ ((allSites_nodup w h).sublist List.filter_sublist)
  intro c hc
  have hs := of_decide_eq_true (List.mem_filter.mp hc).2
  simp [hs]

section Torus
variable {w h : Nat} {hw : 0 < w} {hh : 0 < h} {s : Config (Grid w h) Species}

private theorem rbf_species_witness (hx : Valid (mixed (rtorus hw hh)) s)
    (hf : Free (mixed (rtorus hw hh)) s) (k : Species) (anchor : Nat)
    (hcut : ∀ c, s c = some k → ¬ ((2*Nat.gcd w h : Nat) : Int) ∣
      ((((if k = .east then classE else classN) c : Nat) : Int) - (anchor : Int))) :
    ∃ I : List (Grid w h), I.Nodup ∧ (∀ c ∈ I, s c = some k) ∧
      RBFIndependent (2*Nat.gcd w h) (if k = .east then classE else classN) I ∧
      count (allSites w h) s k ≤ (w*h/Nat.gcd w h)*I.length := by
  let g := Nat.gcd w h
  have hg : 0 < g := Nat.gcd_pos_of_pos_left h hw
  have hnt := free_noTailgate hf
  cases k with
  | east =>
    let C := (allSites w h).filter fun c => decide (s c = some .east)
    have hc : ∀ c ∈ C, s c = some .east := fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2
    have hwg : g * (w/g) = w := Nat.mul_div_cancel' (Nat.gcd_dvd_left w h)
    have hq : 0 < w/g := by
      rcases Nat.eq_zero_or_pos (w/g) with hz | hp
      · rw [hz, Nat.mul_zero] at hwg
        exact (Nat.ne_of_gt hw hwg.symm).elim
      · exact hp
    have hp : 2*g*(w/g) = 2*w := by rw [Nat.mul_assoc, hwg]
    have hm : h*(w/g) = w*h/g := by
      have hd : g * (w*h/g) = w*h := Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_left w h) (Nat.dvd_mul_right w h))
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g * (h*(w/g)) = h*(g*(w/g)) := Nat.mul_left_comm _ _ _
        _ = w*h := by rw [hwg, Nat.mul_comm h w]
        _ = g*(w*h/g) := hd.symm
    obtain ⟨I, hi, hsub, hind, hcount⟩ := rbf_species_counting C
      ((allSites_nodup w h).sublist List.filter_sublist) (2*g) (w/g) h anchor (by omega) hq hh
      (fun c => (Site.where_ c).2.val) classE (fun c _ => (Site.where_ c).2.isLt)
      (fun c h => hcut c (hc c h)) (by
        intro a ha b hb hl hd
        rw [hp] at hd
        have hrow : (Site.where_ a).2 = (Site.where_ b).2 := Fin.ext hl
        have hd' : ((2*w : Nat) : Int) ∣ ((ePos b : Int) - ePos a) := by
          have he : (classE b : Int) - classE a = (ePos b : Int) - ePos a := by
            simp only [classE]; push_cast; omega
          rwa [he] at hd
        rw [east_cell hx (hc a ha), east_cell hx (hc b hb), hrow]
        exact (eCell_congr hw _ hd').symm) (by
        intro a ha b hb hl hd
        rw [hp] at hd
        have hrow : (Site.where_ a).2 = (Site.where_ b).2 := Fin.ext hl
        have hd' : ((2*w : Nat) : Int) ∣ ((ePos b : Int) - ((ePos a + 1 : Nat) : Int)) := by
          have he : (classE b : Int) - classE a - 1 =
              (ePos b : Int) - ((ePos a + 1 : Nat) : Int) := by
            simp only [classE]; push_cast; omega
          rwa [he] at hd
        apply hnt a b .east (hc a ha) _ (hc b hb)
        rw [east_cell hx (hc a ha), next_eCell, east_cell hx (hc b hb), hrow]
        congr 1
        exact (eCell_congr hw _ hd').symm)
    exact ⟨I, hi, fun a ha => hc a (hsub a ha), hind, by rw [hm] at hcount; exact hcount⟩
  | north =>
    let C := (allSites w h).filter fun c => decide (s c = some .north)
    have hc : ∀ c ∈ C, s c = some .north := fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2
    have hhg : g * (h/g) = h := Nat.mul_div_cancel' (Nat.gcd_dvd_right w h)
    have hq : 0 < h/g := by
      rcases Nat.eq_zero_or_pos (h/g) with hz | hp
      · rw [hz, Nat.mul_zero] at hhg
        exact (Nat.ne_of_gt hh hhg.symm).elim
      · exact hp
    have hp : 2*g*(h/g) = 2*h := by rw [Nat.mul_assoc, hhg]
    have hm : w*(h/g) = w*h/g := by
      have hd : g * (w*h/g) = w*h := Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_left w h) (Nat.dvd_mul_right w h))
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g * (w*(h/g)) = w*(g*(h/g)) := Nat.mul_left_comm _ _ _
        _ = w*h := by rw [hhg]
        _ = g*(w*h/g) := hd.symm
    obtain ⟨I, hi, hsub, hind, hcount⟩ := rbf_species_counting C
      ((allSites_nodup w h).sublist List.filter_sublist) (2*g) (h/g) w anchor (by omega) hq hw
      (fun c => (Site.where_ c).1.val) classN (fun c _ => (Site.where_ c).1.isLt)
      (fun c h => hcut c (hc c h)) (by
        intro a ha b hb hl hd
        rw [hp] at hd
        have hrow : (Site.where_ a).1 = (Site.where_ b).1 := Fin.ext hl
        have hd' : ((2*h : Nat) : Int) ∣ ((nPos b : Int) - nPos a) := by
          have he : (classN b : Int) - classN a = (nPos b : Int) - nPos a := by
            simp only [classN]; push_cast; omega
          rwa [he] at hd
        rw [north_cell hx (hc a ha), north_cell hx (hc b hb), hrow]
        exact (nCell_congr hh _ hd').symm) (by
        intro a ha b hb hl hd
        rw [hp] at hd
        have hrow : (Site.where_ a).1 = (Site.where_ b).1 := Fin.ext hl
        have hd' : ((2*h : Nat) : Int) ∣ ((nPos b : Int) - ((nPos a + 1 : Nat) : Int)) := by
          have he : (classN b : Int) - classN a - 1 =
              (nPos b : Int) - ((nPos a + 1 : Nat) : Int) := by
            simp only [classN]; push_cast; omega
          rwa [he] at hd
        apply hnt a b .north (hc a ha) _ (hc b hb)
        rw [north_cell hx (hc a ha), next_nCell, north_cell hx (hc b hb), hrow]
        congr 1
        exact (nCell_congr hh _ hd').symm)
    exact ⟨I, hi, fun a ha => hc a (hsub a ha), hind, by rw [hm] at hcount; exact hcount⟩

/-- Lemma A, complete witness form.  For a proper support use the cyclic cut;
for full support select all even residues and use RB-C.  Since the witness is
independent and supported by the species, its length is at most the cyclic
independence number.  No executable maximization is required. -/
theorem rbf_species_independence (hx : Valid (mixed (rtorus hw hh)) s)
    (hf : Free (mixed (rtorus hw hh)) s) (k : Species) :
    ∃ I : List (Grid w h), I.Nodup ∧ (∀ c ∈ I, s c = some k) ∧
      RBFIndependent (2*Nat.gcd w h) (if k = .east then classE else classN) I ∧
      count (allSites w h) s k ≤ (w*h/Nat.gcd w h)*I.length := by
  classical
  let g := Nat.gcd w h
  let phase : Grid w h → Nat := if k = .east then classE else classN
  have hg : 0 < g := Nat.gcd_pos_of_pos_left h hw
  by_cases hcut : ∃ anchor : Nat, ∀ c, s c = some k →
      ¬ ((2*g : Nat) : Int) ∣ ((phase c : Int) - anchor)
  · obtain ⟨a, ha⟩ := hcut
    exact rbf_species_witness hx hf k a ha
  · have hfull : ∀ r : Nat, ∃ c, s c = some k ∧
        ((2*g : Nat) : Int) ∣ ((phase c : Int) - r) := by
      intro r
      apply Classical.byContradiction
      intro hn
      apply hcut
      exact ⟨r, fun c hc hd => hn ⟨c, hc, hd⟩⟩
    obtain ⟨I, hi, hocc, hind, hlen⟩ := rbf_full_support g hg phase (fun c => s c = some k) hfull
    refine ⟨I, hi, hocc, hind, ?_⟩
    have hm : g*(w*h/g) = w*h := Nat.mul_div_cancel'
      (Nat.dvd_trans (Nat.gcd_dvd_left w h) (Nat.dvd_mul_right w h))
    change count (allSites w h) s k ≤ (w*h/g)*I.length
    rw [hlen, Nat.mul_comm (w*h/g) g, hm]
    exact Nat.le_trans (rbf_count_le_total s k) (free_carCount_le hf hx)

/-- RB-F necessity: no extra hypotheses on positive rectangular dimensions. -/
theorem frontier_necessary (hx : Valid (mixed (rtorus hw hh)) s)
    (hf : Free (mixed (rtorus hw hh)) s) :
    (count (allSites w h) s .east + w*h/Nat.gcd w h - 1)/(w*h/Nat.gcd w h) +
    (count (allSites w h) s .north + w*h/Nat.gcd w h - 1)/(w*h/Nat.gcd w h) ≤ Nat.gcd w h := by
  let g := Nat.gcd w h
  let m := w*h/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left h hw
  have hm : g*m = w*h := Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_left w h) (Nat.dvd_mul_right w h))
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hz | hp
    · rw [hz, Nat.mul_zero] at hm
      exact (Nat.ne_of_gt (Nat.mul_pos hw hh) hm.symm).elim
    · exact hp
  obtain ⟨I, hi, hI, hIind, hIc⟩ := rbf_species_independence hx hf .east
  obtain ⟨J, hj, hJ, hJind, hJc⟩ := rbf_species_independence hx hf .north
  have hok := free_classOK hf hx
  have hpack := rbf_interval_packing hg I J classE classN hi hj hIind hJind
    (fun a ha b hb => hok a b (hI a ha) (hJ b hb))
  have hce := rbf_ceil_le hmpos hIc
  have hcn := rbf_ceil_le hmpos hJc
  change (count (allSites w h) s .east + m - 1)/m +
    (count (allSites w h) s .north + m - 1)/m ≤ g
  omega

/-- The exact frontier, with the attainment direction reused verbatim. -/
theorem frontier_iff {nE nN : Nat} :
    (∃ u : Config (Grid w h) Species, Valid (mixed (rtorus hw hh)) u ∧ Free (mixed (rtorus hw hh)) u ∧
      count (allSites w h) u .east = nE ∧ count (allSites w h) u .north = nN) ↔
    (nE + w*h/Nat.gcd w h - 1)/(w*h/Nat.gcd w h) +
    (nN + w*h/Nat.gcd w h - 1)/(w*h/Nat.gcd w h) ≤ Nat.gcd w h := by
  constructor
  · intro hfree
    obtain ⟨u, hu, hf, he, hn⟩ := hfree
    simpa [he, hn] using frontier_necessary hu hf
  · exact frontier_attained

end Torus
end BML.Net
