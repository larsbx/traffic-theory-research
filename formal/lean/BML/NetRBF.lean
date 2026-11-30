import BML.NetRBR
import BML.NetPulse

/-!
# The species frontier of the roundabout torus (Theorem RB-F)

* `no_mixed_free_of_coprime`: if `gcd(w, h) = 1`, no free state has both species;
* `diagonal_free`: east cars on the east quadrants of the diagonals
  `(x + y) mod g < i` and north cars on the north quadrants of the next `j`
  diagonals, with `i + j ≤ g`, flow freely for ever.
-/
namespace BML.Net

section

variable {w h : Nat} {hw : 0 < w} {hh : 0 < h} {s : Config (Grid w h) Species}

/-- **RB-F, `g = 1`.** On a torus with coprime sides, east and north cars never
flow freely together. -/
theorem no_mixed_free_of_coprime (hg : Nat.gcd w h = 1) (hx : Valid (mixed (rtorus hw hh)) s)
    (hf : Free (mixed (rtorus hw hh)) s) {c c' : Grid w h} (he : s c = some .east)
    (hn : s c' = some .north) : False := by
  apply free_classOK hf hx c c' he hn
  unfold Bad
  rw [hg]
  simp only [Nat.mul_one]
  omega

/-- The diagonal state with `i` east diagonals and `j` north diagonals. -/
def diagonals (w h : Nat) (i j : Nat) : Config (Grid w h) Species
  | .quadE p => if (p.1.val + p.2.val) % Nat.gcd w h < i then some .east else none
  | .quadN p => if (p.1.val + p.2.val + 1 + Nat.gcd w h - i) % Nat.gcd w h < j then some .north else none
  | _ => none

theorem diagonals_valid (i j : Nat) : Valid (mixed (rtorus hw hh)) (diagonals w h i j) := by
  intro c k hc
  cases c <;> simp only [diagonals] at hc <;> (try split at hc) <;> simp at hc <;> subst hc <;>
    simp [mixed, Layout.next, rtorus, torus, Layout.outN]

theorem diagonals_noTailgate (i j : Nat) : NoTailgate (mixed (rtorus hw hh)) (diagonals w h i j) := by
  intro c d k hc hn hd
  cases c <;> simp only [diagonals] at hc <;> (try split at hc) <;> simp at hc <;> subst hc <;>
    simp [mixed, Layout.next, rtorus, torus, Layout.outN] at hn <;> subst hn <;> simp [diagonals] at hd

/-- **RB-F, construction.** With `i + j ≤ g`, the diagonal state is free. -/
theorem diagonals_free {i j : Nat} (hij : i + j ≤ Nat.gcd w h) :
    Free (mixed (rtorus hw hh)) (diagonals w h i j) := by
  refine classOK_free (diagonals_valid i j) (diagonals_noTailgate i j) ?_
  intro c c' hc hc' hbad
  have hg : 0 < Nat.gcd w h := Nat.gcd_pos_of_pos_left h hw
  cases c <;> simp only [diagonals] at hc <;> (try split at hc) <;> simp at hc
  rename_i p hp
  cases c' <;> simp only [diagonals] at hc' <;> (try split at hc') <;> simp at hc'
  rename_i q hq
  simp only [classE, classN, ePos, nPos, Site.where_] at hbad
  generalize hg' : Nat.gcd w h = g at *
  have hgi : i ≤ g := by omega
  -- reduce both diagonal indices modulo g
  have hd := Nat.div_add_mod (p.1.val + p.2.val) g
  have he := Nat.div_add_mod (q.1.val + q.2.val + 1 + g - i) g
  generalize (p.1.val + p.2.val) % g = d at hp hd
  generalize (q.1.val + q.2.val + 1 + g - i) % g = e at hq he
  generalize (p.1.val + p.2.val) / g = a at hd
  generalize (q.1.val + q.2.val + 1 + g - i) / g = b at he
  have hdI : (g : Int) * a + d = (p.1.val : Int) + p.2.val := by exact_mod_cast hd
  have heI : (g : Int) * b + e = (q.1.val : Int) + q.2.val + 1 + g - i := by
    have : ((q.1.val + q.2.val + 1 + g - i : Nat) : Int) = (q.1.val : Int) + q.2.val + 1 + g - i := by
      omega
    rw [← this]; exact_mod_cast he
  -- the class difference is 2g(b - a - 1) + r with 1 ≤ r ≤ 2g - 3
  let r : Int := 2 * e + 2 * i - 1 - 2 * d
  have hmul : ((2 * g : Nat) : Int) ∣
      (((2 * q.2.val + 1 + 2 * q.1.val : Nat) : Int) - ((2 * p.1.val + 2 * p.2.val : Nat) : Int)) - r :=
    ⟨(b : Int) - a - 1, by
      simp only [r]; push_cast; simp only [Int.mul_sub, Int.mul_one, Int.mul_assoc]; omega⟩
  have small : ∀ z : Int, 0 < z → z < ((2 * g : Nat) : Int) → ¬ ((2 * g : Nat) : Int) ∣ z := by
    intro z h1 h2 hz
    have := Int.emod_eq_of_lt (Int.le_of_lt h1) h2
    rw [Int.dvd_iff_emod_eq_zero.mp hz] at this
    omega
  rcases hbad with h0 | h1 | h2
  · exact small r (by omega) (by push_cast; omega) (by
      have := Int.dvd_sub h0 hmul
      have e : ((2 * q.2.val + 1 + 2 * q.1.val : Nat) : Int) - ((2 * p.1.val + 2 * p.2.val : Nat) : Int) -
          ((((2 * q.2.val + 1 + 2 * q.1.val : Nat) : Int) - ((2 * p.1.val + 2 * p.2.val : Nat) : Int)) - r) =
          r := by omega
      rwa [e] at this)
  · exact small (r + 1) (by omega) (by push_cast; omega) (by
      have := Int.dvd_sub h1 hmul
      have e : ((2 * q.2.val + 1 + 2 * q.1.val : Nat) : Int) - ((2 * p.1.val + 2 * p.2.val : Nat) : Int) + 1 -
          ((((2 * q.2.val + 1 + 2 * q.1.val : Nat) : Int) - ((2 * p.1.val + 2 * p.2.val : Nat) : Int)) - r) =
          r + 1 := by omega
      rwa [e] at this)
  · exact small (r + 2) (by omega) (by push_cast; omega) (by
      have := Int.dvd_sub h2 hmul
      have e : ((2 * q.2.val + 1 + 2 * q.1.val : Nat) : Int) - ((2 * p.1.val + 2 * p.2.val : Nat) : Int) + 2 -
          ((((2 * q.2.val + 1 + 2 * q.1.val : Nat) : Int) - ((2 * p.1.val + 2 * p.2.val : Nat) : Int)) - r) =
          r + 2 := by omega
      rwa [e] at this)


/-! ## Counting diagonals -/

theorem sum_map_add {α : Type} (l : List α) (u v : α → Nat) :
    (l.map fun a => u a + v a).sum = (l.map u).sum + (l.map v).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_indicator (c g : Nat) :
    ((List.range g).map fun d => if c = d then 1 else 0).sum = if c < g then 1 else 0 := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    by_cases hc : c < g
    · have : c ≠ g := by omega
      simp [hc, this, show c < g + 1 by omega]
    · by_cases hcg : c = g
      · subst hcg; simp
      · simp [hc, hcg, show ¬ c < g + 1 by omega]

theorem sum_zero_range (g : Nat) : ((List.range g).map fun _ => (0 : Nat)).sum = 0 := by
  induction g with
  | zero => simp
  | succ g ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp

/-- The fibres of a function into `[0, g)` partition a list. -/
theorem sum_fibres {α : Type} (l : List α) (f : α → Nat) (g : Nat) (hf : ∀ a, a ∈ l → f a < g) :
    ((List.range g).map fun d => (l.filter fun a => f a = d).length).sum = l.length := by
  induction l with
  | nil => simpa using sum_zero_range g
  | cons a l ih =>
    have hfun : (fun d => ((a :: l).filter fun b => f b = d).length) =
        fun d => (if f a = d then 1 else 0) + (l.filter fun b => f b = d).length := by
      funext d
      simp only [List.filter_cons]
      by_cases h : f a = d <;> simp [h, Nat.add_comm]
    rw [hfun, sum_map_add, sum_indicator, ih fun b hb => hf b (List.mem_cons_of_mem a hb)]
    simp [hf a List.mem_cons_self, Nat.add_comm]

theorem sum_const_range (g v : Nat) : ((List.range g).map fun _ => v).sum = g * v := by
  induction g with
  | zero => simp
  | succ g ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]

theorem mod_succ_eq (a g : Nat) : (a + 1) % g = (a % g + 1) % g := by
  have e : a + 1 = (a % g + 1) + g * (a / g) := by have := Nat.mod_add_div a g; omega
  rw [e, Nat.add_mul_mod_self_left]

theorem mod_succ_inj {a b g : Nat} (ha : a < g) (hb : b < g) (h : (a + 1) % g = (b + 1) % g) : a = b := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · omega
  · rw [succ_mod g a hg, succ_mod g b hg, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
    split at h <;> split at h <;> omega

section Diag

variable {w h : Nat}

variable (w h) in
/-- Intersections on the diagonal `(x + y + c) mod g = d`. -/
def diagSize (c d : Nat) : Nat :=
  ((positions w h).filter fun p => decide ((p.1.val + p.2.val + c) % Nat.gcd w h = d)).length

theorem diag_shift (hw : 0 < w) (c : Nat) (p : Position w h) :
    (((eastDirection w h hw).next p).1.val + p.2.val + c) % Nat.gcd w h =
      (p.1.val + p.2.val + c + 1) % Nat.gcd w h := by
  simp only [eastDirection, cyclicNext]
  split
  · congr 1; simp only; omega
  · have hx : p.1.val = w - 1 := by have := p.1.isLt; omega
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left w h
    simp only [Nat.zero_add]
    have e : p.1.val + p.2.val + c + 1 = (p.2.val + c) + Nat.gcd w h * k := by omega
    rw [e, Nat.add_mul_mod_self_left]

/-- Neighbouring diagonals have the same size. -/
theorem diagSize_succ (hw : 0 < w) (c : Nat) {d : Nat} (hd : d < Nat.gcd w h) :
    diagSize w h c d = diagSize w h c ((d + 1) % Nat.gcd w h) := by
  apply Nat.le_antisymm
  · refine length_le_of_injOn _ _ ((positions_nodup w h).sublist List.filter_sublist)
      (eastDirection w h hw).next (fun a _ b _ hab => by
        have := congrArg (eastDirection w h hw).prev hab
        rwa [(eastDirection w h hw).prev_next, (eastDirection w h hw).prev_next] at this) ?_
    intro p hp
    have hpd := of_decide_eq_true (List.mem_filter.mp hp).2
    refine List.mem_filter.mpr ⟨mem_positions w h _, decide_eq_true ?_⟩
    have h2 : ((eastDirection w h hw).next p).2 = p.2 := rfl
    rw [h2, diag_shift hw c p, mod_succ_eq, hpd]
  · refine length_le_of_injOn _ _ ((positions_nodup w h).sublist List.filter_sublist)
      (eastDirection w h hw).prev (fun a _ b _ hab => by
        have := congrArg (eastDirection w h hw).next hab
        rwa [(eastDirection w h hw).next_prev, (eastDirection w h hw).next_prev] at this) ?_
    intro p hp
    have hpd := of_decide_eq_true (List.mem_filter.mp hp).2
    refine List.mem_filter.mpr ⟨mem_positions w h _, decide_eq_true ?_⟩
    have := diag_shift hw c ((eastDirection w h hw).prev p)
    rw [(eastDirection w h hw).next_prev] at this
    have h2 : ((eastDirection w h hw).prev p).2 = p.2 := rfl
    rw [h2] at this
    rw [h2]
    have hg : 0 < Nat.gcd w h := Nat.gcd_pos_of_pos_left h hw
    refine mod_succ_inj (Nat.mod_lt _ hg) hd ?_
    rw [← mod_succ_eq, ← this, hpd]

/-- Every diagonal has `w·h/g` intersections. -/
theorem diagSize_eq (hw : 0 < w) (c : Nat) {d : Nat} (hd : d < Nat.gcd w h) :
    Nat.gcd w h * diagSize w h c d = w * h := by
  have hg : 0 < Nat.gcd w h := Nat.gcd_pos_of_pos_left h hw
  have hall : ∀ d, d < Nat.gcd w h → diagSize w h c d = diagSize w h c 0 := by
    intro d hd
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← ih (by omega), diagSize_succ hw c (by omega : d < Nat.gcd w h), Nat.mod_eq_of_lt hd]
  have hsum := sum_fibres (positions w h) (fun p => (p.1.val + p.2.val + c) % Nat.gcd w h)
    (Nat.gcd w h) (fun p _ => Nat.mod_lt _ hg)
  have hmap : ((List.range (Nat.gcd w h)).map fun d =>
      ((positions w h).filter fun p => decide ((p.1.val + p.2.val + c) % Nat.gcd w h = d)).length) =
      (List.range (Nat.gcd w h)).map fun _ => diagSize w h c 0 := by
    apply List.map_congr_left
    intro d hdm
    exact hall d (List.mem_range.mp hdm)
  rw [hmap, sum_const_range, positions_length] at hsum
  rw [hall d hd]
  exact hsum

/-- The first `i ≤ g` diagonals hold `i·w·h/g` intersections. -/
theorem diag_below (hw : 0 < w) (c : Nat) {i : Nat} (hi : i ≤ Nat.gcd w h) :
    Nat.gcd w h * ((positions w h).filter fun p => decide ((p.1.val + p.2.val + c) % Nat.gcd w h < i)).length =
      i * (w * h) := by
  induction i with
  | zero =>
    have : ((positions w h).filter fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    simp [this]
  | succ i ih =>
    rw [length_filter_split _ _ (fun p => decide ((p.1.val + p.2.val + c) % Nat.gcd w h < i))]
    have e1 : ((positions w h).filter fun p =>
          decide ((p.1.val + p.2.val + c) % Nat.gcd w h < i + 1) &&
            decide ((p.1.val + p.2.val + c) % Nat.gcd w h < i)) =
        (positions w h).filter fun p => decide ((p.1.val + p.2.val + c) % Nat.gcd w h < i) := by
      apply List.filter_congr; intro p _
      generalize (p.1.val + p.2.val + c) % Nat.gcd w h = X
      by_cases h1 : X < i <;> simp [h1] <;> omega
    have e2 : ((positions w h).filter fun p =>
          decide ((p.1.val + p.2.val + c) % Nat.gcd w h < i + 1) &&
            !decide ((p.1.val + p.2.val + c) % Nat.gcd w h < i)) =
        (positions w h).filter fun p => decide ((p.1.val + p.2.val + c) % Nat.gcd w h = i) := by
      apply List.filter_congr; intro p _
      generalize (p.1.val + p.2.val + c) % Nat.gcd w h = X
      by_cases h1 : X < i <;> by_cases h2 : X = i <;> simp [h1, h2] <;> omega
    have hi' : i ≤ Nat.gcd w h := by omega
    rw [e1, e2, Nat.mul_add, ih hi']
    have hig : i < Nat.gcd w h := by omega
    have := diagSize_eq (h := h) hw c hig
    unfold diagSize at this
    rw [this, Nat.succ_mul]

end Diag

end

/-! ## Exact counts -/

section Counts

variable {w h : Nat} {hw : 0 < w} {hh : 0 < h}

theorem count_diag (i j : Nat) (k : Species) (P : Position w h → Prop) [DecidablePred P]
    (hP : ∀ p, diagonals w h i j (if k = .east then .quadE p else .quadN p) = some k ↔ P p)
    (hother : ∀ c, diagonals w h i j c = some k → ∃ p, c = (if k = .east then .quadE p else .quadN p)) :
    count (allSites w h) (diagonals w h i j) k = ((positions w h).filter fun p => decide (P p)).length := by
  let cell : Position w h → Grid w h := fun p => if k = .east then .quadE p else .quadN p
  apply Nat.le_antisymm
  · refine length_le_of_injOn _ _ ((allSites_nodup w h).sublist List.filter_sublist) Site.where_ ?_ ?_
    · intro a ha b hb hab
      obtain ⟨pa, rfl⟩ := hother a (of_decide_eq_true (List.mem_filter.mp ha).2)
      obtain ⟨pb, rfl⟩ := hother b (of_decide_eq_true (List.mem_filter.mp hb).2)
      cases k <;> simp_all [Site.where_]
    · intro c hc
      have hc' := of_decide_eq_true (List.mem_filter.mp hc).2
      obtain ⟨p, rfl⟩ := hother c hc'
      refine List.mem_filter.mpr ⟨mem_positions w h _, decide_eq_true ?_⟩
      have := (hP p).mp hc'
      cases k <;> simpa [Site.where_] using this
  · refine length_le_of_injOn _ _ ((positions_nodup w h).sublist List.filter_sublist) cell ?_ ?_
    · intro a _ b _ hab
      cases k <;> simpa [cell] using hab
    · intro p hp
      exact List.mem_filter.mpr ⟨mem_allSites _, decide_eq_true ((hP p).mpr
        (of_decide_eq_true (List.mem_filter.mp hp).2))⟩

theorem diagonals_east (hw : 0 < w) (i j : Nat) :
    Nat.gcd w h * count (allSites w h) (diagonals w h i j) .east = min i (Nat.gcd w h) * (w * h) := by
  rw [count_diag i j .east (fun p => (p.1.val + p.2.val + 0) % Nat.gcd w h < min i (Nat.gcd w h))]
  · exact diag_below hw 0 (Nat.min_le_right _ _)
  · intro p
    have := Nat.mod_lt (p.1.val + p.2.val) (Nat.gcd_pos_of_pos_left h hw)
    simp only [diagonals, ↓reduceIte, Nat.add_zero]
    split <;> simp <;> omega
  · intro c hc
    cases c <;> simp only [diagonals] at hc <;> (try split at hc) <;> simp at hc
    exact ⟨_, rfl⟩

theorem diagonals_north (hw : 0 < w) {i j : Nat} (hi : i ≤ Nat.gcd w h) :
    Nat.gcd w h * count (allSites w h) (diagonals w h i j) .north = min j (Nat.gcd w h) * (w * h) := by
  rw [count_diag i j .north
    (fun p => (p.1.val + p.2.val + (1 + Nat.gcd w h - i)) % Nat.gcd w h < min j (Nat.gcd w h))]
  · exact diag_below hw _ (Nat.min_le_right _ _)
  · intro p
    have hg := Nat.gcd_pos_of_pos_left h hw
    have e : p.1.val + p.2.val + 1 + Nat.gcd w h - i = p.1.val + p.2.val + (1 + Nat.gcd w h - i) := by
      omega
    have := Nat.mod_lt (p.1.val + p.2.val + (1 + Nat.gcd w h - i)) hg
    simp only [diagonals, reduceCtorEq, ↓reduceIte, e]
    split <;> simp <;> omega
  · intro c hc
    cases c <;> simp only [diagonals] at hc <;> (try split at hc) <;> simp at hc
    exact ⟨_, rfl⟩

/-- Remove the car in cell `c`. -/
def unplace (u : Config (Grid w h) Species) (c : Grid w h) : Config (Grid w h) Species :=
  fun c' => if c' = c then none else u c'

theorem unplace_sub (u : Config (Grid w h) Species) (c : Grid w h) : Sub (unplace u c) u := by
  intro c' k hc'
  unfold unplace at hc'
  split at hc' <;> simp_all

theorem count_unplace (u : Config (Grid w h) Species) {c : Grid w h} {k : Species} (hc : u c = some k)
    (k' : Species) :
    count (allSites w h) (unplace u c) k' + (if k' = k then 1 else 0) = count (allSites w h) u k' := by
  unfold count
  have gen : ∀ l : List (Grid w h), l.Nodup →
      (l.filter fun x => decide (unplace u c x = some k')).length + (if k' = k ∧ c ∈ l then 1 else 0) =
        (l.filter fun x => decide (u x = some k')).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
      have ih' := ih hl'
      by_cases hac : a = c
      · subst hac
        have hrest : (l.filter fun x => decide (unplace u a x = some k')) =
            l.filter fun x => decide (u x = some k') := by
          apply List.filter_congr; intro x hx
          have : x ≠ a := fun h => ha (h ▸ hx)
          simp [unplace, this]
        have hua : unplace u a a = none := by simp [unplace]
        simp only [List.filter_cons, hua, hc, hrest]
        by_cases hk : k' = k
        · subst hk; simp
        · have hk2 : ¬ k = k' := fun h => hk h.symm
          simp [hk, hk2]
      · have hmem : (c ∈ a :: l) ↔ c ∈ l := by
          simp only [List.mem_cons]
          exact ⟨fun h => h.resolve_left (fun h' => hac h'.symm), Or.inr⟩
        have hua : unplace u c a = u a := by simp [unplace, hac]
        simp only [List.filter_cons, hua, hmem]
        by_cases hu2 : u a = some k' <;> simp [hu2] <;> omega
  have := gen (allSites w h) (allSites_nodup w h)
  simpa [mem_allSites] using this

/-- Keep exactly `n` cars of class `k`, all other cars untouched. -/
theorem trim (u : Config (Grid w h) Species) (k : Species) (n : Nat) (hn : n ≤ count (allSites w h) u k) :
    ∃ u', Sub u' u ∧ count (allSites w h) u' k = n ∧
      ∀ k', k' ≠ k → count (allSites w h) u' k' = count (allSites w h) u k' := by
  induction hd : count (allSites w h) u k - n generalizing u with
  | zero => exact ⟨u, fun _ _ h => h, by omega, fun _ _ => rfl⟩
  | succ d ih =>
    -- some cell holds a car of class k
    have hpos : 0 < count (allSites w h) u k := by omega
    obtain ⟨c, hc⟩ : ∃ c, u c = some k := by
      obtain ⟨c, hcm⟩ := List.exists_mem_of_length_pos hpos
      exact ⟨c, of_decide_eq_true (List.mem_filter.mp hcm).2⟩
    have hk := count_unplace u hc k
    simp only [↓reduceIte] at hk
    obtain ⟨u', hsub, hcount, hrest⟩ := ih (unplace u c) (by omega) (by omega)
    refine ⟨u', fun c' j h => unplace_sub u c c' j (hsub c' j h), hcount, fun k' hk' => ?_⟩
    rw [hrest k' hk']
    have := count_unplace u hc k'
    simp only [hk', ↓reduceIte, Nat.add_zero] at this
    exact this

/-- **RB-F, attainment.** If `⌈n_E/m⌉ + ⌈n_N/m⌉ ≤ g`, with `m = w·h/g`, some
valid free state has exactly `n_E` east and `n_N` north cars. -/
theorem frontier_attained {nE nN : Nat}
    (hfront : (nE + w * h / Nat.gcd w h - 1) / (w * h / Nat.gcd w h) +
      (nN + w * h / Nat.gcd w h - 1) / (w * h / Nat.gcd w h) ≤ Nat.gcd w h) :
    ∃ s : Config (Grid w h) Species, Valid (mixed (rtorus hw hh)) s ∧ Free (mixed (rtorus hw hh)) s ∧
      count (allSites w h) s .east = nE ∧ count (allSites w h) s .north = nN := by
  have hg : 0 < Nat.gcd w h := Nat.gcd_pos_of_pos_left h hw
  have hm : Nat.gcd w h * (w * h / Nat.gcd w h) = w * h :=
    Nat.mul_div_cancel' (Nat.dvd_trans (Nat.gcd_dvd_left w h) (Nat.dvd_mul_right w h))
  generalize hmdef : w * h / Nat.gcd w h = m at *
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.mul_zero] at hm; have := Nat.mul_pos hw hh; omega
    · exact h0
  generalize hi : (nE + m - 1) / m = i at hfront
  generalize hj : (nN + m - 1) / m = j at hfront
  -- ceilings
  have hci : nE ≤ i * m := by
    have := Nat.div_add_mod (nE + m - 1) m
    have := Nat.mod_lt (nE + m - 1) hmpos
    rw [hi] at *
    have : m * i = i * m := Nat.mul_comm m i
    omega
  have hcj : nN ≤ j * m := by
    have := Nat.div_add_mod (nN + m - 1) m
    have := Nat.mod_lt (nN + m - 1) hmpos
    rw [hj] at *
    have : m * j = j * m := Nat.mul_comm m j
    omega
  let D := diagonals w h i j
  have hE : count (allSites w h) D .east = i * m := by
    have := diagonals_east (h := h) hw i j
    rw [Nat.min_eq_left (by omega), ← hm, Nat.mul_left_comm] at this
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hN : count (allSites w h) D .north = j * m := by
    have := diagonals_north (h := h) hw (j := j) (by omega : i ≤ Nat.gcd w h)
    rw [Nat.min_eq_left (by omega), ← hm, Nat.mul_left_comm] at this
    exact Nat.eq_of_mul_eq_mul_left hg this
  have hfree : Free (mixed (rtorus hw hh)) D := diagonals_free hfront
  obtain ⟨u1, hs1, hc1, hr1⟩ := trim D .east nE (by omega)
  obtain ⟨u2, hs2, hc2, hr2⟩ := trim u1 .north nN (by rw [hr1 .north (by decide)]; omega)
  have hsub : Sub u2 D := fun c k h => hs1 c k (hs2 c k h)
  refine ⟨u2, fun c k hc => diagonals_valid i j c k (hsub c k hc), hfree.sub hsub, ?_, hc2⟩
  rw [hr2 .east (by decide), hc1]

end Counts

/-! ## Mixed capacity states pulse in unison (RB-P, second part) -/

section Unison

variable {w h : Nat} {hw : 0 < w} {hh : 0 < h} {s : Config (Grid w h) Species}

/-- Junction `p` is occupied at tick `t`. -/
def occAt (hw : 0 < w) (hh : 0 < h) (s : Config (Grid w h) Species) (t : Nat) (p : Position w h) : Bool :=
  (run (mixed (rtorus hw hh)) s t (.junction p)).isSome

theorem occ_mod_two (hf : Free (mixed (rtorus hw hh)) s) (hx : Valid (mixed (rtorus hw hh)) s)
    (hcap : carCount s = w * h) (t : Nat) (p : Position w h) :
    occAt hw hh s t p = occAt hw hh s (t % 2) p := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases Nat.lt_or_ge t 2 with ht | ht
    · rw [Nat.mod_eq_of_lt ht]
    · have h1 := pulse hf hx hcap (t - 2) p
      have h2 := pulse hf hx hcap (t - 1) p
      rw [show t - 2 + 1 = t - 1 by omega] at h1
      rw [show t - 1 + 1 = t by omega] at h2
      rw [show t % 2 = (t - 2) % 2 by omega, ← ih (t - 2) (by omega)]
      unfold occAt at *
      cases ha : (run (mixed (rtorus hw hh)) s t (.junction p)).isSome <;>
        cases hb : (run (mixed (rtorus hw hh)) s (t - 2) (.junction p)).isSome <;>
        cases hc : (run (mixed (rtorus hw hh)) s (t - 1) (.junction p)).isSome <;> simp_all

/-- Exactly one of ticks 0 and 1 has the junction occupied. -/
theorem occ_zero_one (hf : Free (mixed (rtorus hw hh)) s) (hx : Valid (mixed (rtorus hw hh)) s)
    (hcap : carCount s = w * h) (p : Position w h) : occAt hw hh s 1 p = !occAt hw hh s 0 p := by
  have := pulse hf hx hcap 0 p
  unfold occAt at *
  cases ha : (run (mixed (rtorus hw hh)) s 0 (.junction p)).isSome <;>
    cases hb : (run (mixed (rtorus hw hh)) s 1 (.junction p)).isSome <;> simp_all

/-- An east car sweeps every junction of its row, at ticks of one parity. -/
theorem row_swept (hf : Free (mixed (rtorus hw hh)) s) (hx : Valid (mixed (rtorus hw hh)) s)
    (hcap : carCount s = w * h) {a : Grid w h} (ha : s a = some .east) (x : Fin w) :
    occAt hw hh s ((ePos a + 1) % 2) (x, (Site.where_ a).2) = true := by
  let t := 2 * x.val + 1 + 2 * w - ePos a % (2 * w)
  have hlt := Nat.mod_lt (ePos a) (by omega : 0 < 2 * w)
  have hrun := (free_run_iff hf t _ _).mpr ⟨a, ha, by rw [east_cell hx ha, solo_eCell]⟩
  have hcell : eCell hw (Site.where_ a).2 (ePos a + t) = .junction (x, (Site.where_ a).2) := by
    rw [← eCell_odd hw x]; apply eCell_congr; apply int_dvd_of_mod_eq_mod
    have e : ePos a + t = (2 * x.val + 1) + 2 * w * (ePos a / (2 * w) + 1) := by
      have := Nat.div_add_mod (ePos a) (2 * w)
      simp only [t]; rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.add_mul_mod_self_left]
  rw [hcell] at hrun
  have hocc : occAt hw hh s t (x, (Site.where_ a).2) = true := by simp [occAt, hrun]
  rw [occ_mod_two hf hx hcap] at hocc
  have : t % 2 = (ePos a + 1) % 2 := by
    have : ePos a % (2 * w) % 2 = ePos a % 2 := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 w)
    simp only [t]; omega
  rwa [this] at hocc

/-- A north car sweeps every junction of its column, at ticks of one parity. -/
theorem col_swept (hf : Free (mixed (rtorus hw hh)) s) (hx : Valid (mixed (rtorus hw hh)) s)
    (hcap : carCount s = w * h) {b : Grid w h} (hb : s b = some .north) (y : Fin h) :
    occAt hw hh s (nPos b % 2) ((Site.where_ b).1, y) = true := by
  let t := 2 * y.val + 2 * h - nPos b % (2 * h)
  have hlt := Nat.mod_lt (nPos b) (by omega : 0 < 2 * h)
  have hrun := (free_run_iff hf t _ _).mpr ⟨b, hb, by rw [north_cell hx hb, solo_nCell]⟩
  have hcell : nCell hh (Site.where_ b).1 (nPos b + t) = .junction ((Site.where_ b).1, y) := by
    rw [← nCell_even hh _ y]; apply nCell_congr; apply int_dvd_of_mod_eq_mod
    have e : nPos b + t = 2 * y.val + 2 * h * (nPos b / (2 * h) + 1) := by
      have := Nat.div_add_mod (nPos b) (2 * h)
      simp only [t]; rw [Nat.mul_add, Nat.mul_one]; omega
    rw [e, Nat.add_mul_mod_self_left]
  rw [hcell] at hrun
  have hocc : occAt hw hh s t ((Site.where_ b).1, y) = true := by simp [occAt, hrun]
  rw [occ_mod_two hf hx hcap] at hocc
  have : t % 2 = nPos b % 2 := by
    have : nPos b % (2 * h) % 2 = nPos b % 2 := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 2 h)
    simp only [t]; omega
  rwa [this] at hocc

/-- Two parities of one junction agree. -/
theorem parity_eq (hf : Free (mixed (rtorus hw hh)) s) (hx : Valid (mixed (rtorus hw hh)) s)
    (hcap : carCount s = w * h) {p : Position w h} {e f : Nat} (he : e < 2) (hf' : f < 2)
    (h1 : occAt hw hh s e p = true) (h2 : occAt hw hh s f p = true) : e = f := by
  have := occ_zero_one hf hx hcap p
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;>
    rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;> simp_all

/-- **RB-P, second part.** In a valid free state with one car per roundabout and
both species present, all junctions are occupied at the same ticks. -/
theorem unison (hf : Free (mixed (rtorus hw hh)) s) (hx : Valid (mixed (rtorus hw hh)) s)
    (hcap : carCount s = w * h) {a b : Grid w h} (ha : s a = some .east) (hb : s b = some .north)
    (t : Nat) (p q : Position w h) : occAt hw hh s t p = occAt hw hh s t q := by
  let π := (ePos a + 1) % 2
  have hπ : π < 2 := Nat.mod_lt _ (by omega)
  -- column of b sweeps at parity π too
  have hcolπ : nPos b % 2 = π :=
    (parity_eq hf hx hcap (Nat.mod_lt _ (by omega)) hπ
      (col_swept hf hx hcap hb (Site.where_ a).2) (row_swept hf hx hcap ha (Site.where_ b).1))
  -- every junction is occupied at parity π
  have hall : ∀ r : Position w h, occAt hw hh s π r = true := by
    intro r
    -- r is occupied at tick 0 or tick 1
    obtain ⟨τ, hτ, hocc⟩ : ∃ τ, τ < 2 ∧ occAt hw hh s τ r = true := by
      by_cases h0 : occAt hw hh s 0 r = true
      · exact ⟨0, by omega, h0⟩
      · refine ⟨1, by omega, ?_⟩
        rw [occ_zero_one hf hx hcap]; simpa using h0
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (show
      (run (mixed (rtorus hw hh)) s τ (.junction r)).isSome = true from hocc)
    obtain ⟨a1, ha1, hs1⟩ := (free_run_iff hf τ _ _).mp hk
    cases k with
    | east =>
      -- row r.2 holds an east car
      rw [east_cell hx ha1, solo_eCell] at hs1
      have hrow : (Site.where_ a1).2 = r.2 := by
        have := Option.some.inj hs1
        rw [← eCell_odd hw r.1 r.2] at this
        exact (eCell_inj hw this).1
      have h1 := row_swept hf hx hcap ha1 r.1
      have h2 := row_swept hf hx hcap ha1 (Site.where_ b).1
      rw [hrow] at h1 h2
      have h3 := col_swept hf hx hcap hb r.2
      rw [hcolπ] at h3
      have := parity_eq hf hx hcap (Nat.mod_lt _ (by omega)) hπ h2 h3
      rw [← this]
      exact h1
    | north =>
      rw [north_cell hx ha1, solo_nCell] at hs1
      have hcol : (Site.where_ a1).1 = r.1 := by
        have := Option.some.inj hs1
        rw [← nCell_even hh r.1 r.2] at this
        exact (nCell_inj hh this).1
      have h1 := col_swept hf hx hcap ha1 r.2
      have h2 := col_swept hf hx hcap ha1 (Site.where_ a).2
      rw [hcol] at h1 h2
      have h3 := row_swept hf hx hcap ha r.1
      have := parity_eq hf hx hcap (Nat.mod_lt _ (by omega)) hπ h2 h3
      rw [← this]
      exact h1
  rw [occ_mod_two hf hx hcap t p, occ_mod_two hf hx hcap t q]
  have ht := Nat.mod_lt t (by omega : 0 < 2)
  by_cases htπ : t % 2 = π
  · rw [htπ, hall p, hall q]
  · have hp := occ_zero_one hf hx hcap p
    have hq := occ_zero_one hf hx hcap q
    have hpπ := hall p
    have hqπ := hall q
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with h0 | h0 <;>
      rcases (show π = 0 ∨ π = 1 by omega) with h1 | h1 <;> rw [h0] <;> rw [h1] at hpπ hqπ <;>
      simp_all

end Unison

end BML.Net
