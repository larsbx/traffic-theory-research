import BML.NetRingCoords
import BML.Congruence

/-!
# The static free-flow criterion on the roundabout torus (Lemma RB-R)

An east car at ring position `p` of row `y` has phase class `κ_E = p + 2y`, a
north car at ring position `r` of column `x` has `κ_N = r + 2x`. With
`g = gcd(w, h)`, a valid state of the roundabout torus is free iff

* (i) no car has a car of its own class in its next cell (`NoTailgate`), and
* (ii) for every east car and north car, `κ_N − κ_E` is not `0`, `−1` or `−2`
  modulo `2g` (`ClassOK`).

`rbr` proves both directions: a bad pair meets in a conflict at some tick,
found by the Chinese remainder theorem (`coset_dvd_iff`); and at the first
delayed tick every car sits on its solo position, so the cause of the delay is
already visible at tick 0.
-/
namespace BML.Net

section Arith

theorem int_dvd_of_mod_eq {P v m : Nat} (h : P % m = v) : (m : Int) ∣ ((P : Int) - v) := by
  refine ⟨((P / m : Nat) : Int), ?_⟩
  have hd := Nat.div_add_mod P m
  have : ((m * (P / m) : Nat) : Int) = (m : Int) * ((P / m : Nat) : Int) := Int.natCast_mul _ _
  omega

theorem mod_eq_of_int_dvd {P Q m : Nat} (h : (m : Int) ∣ ((P : Int) - Q)) : P % m = Q % m := by
  have := (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.dvd_iff_emod_eq_zero.mp h)
  exact_mod_cast this

/-- The Chinese remainder theorem, with a natural solution. -/
theorem crt_nat (m n : Nat) (hm : 0 < m) (hn : 0 < n) (A B : Int)
    (h : (Nat.gcd m n : Int) ∣ (A + B)) :
    ∃ t : Nat, (m : Int) ∣ ((t : Int) - A) ∧ (n : Int) ∣ (B + t) := by
  obtain ⟨t, hta, htb⟩ := (coset_dvd_iff m n A B).mp h
  have hmn : ((m * n : Nat) : Int) ≠ 0 := by
    have : 0 < m * n := Nat.mul_pos hm hn
    omega
  have hnn := Int.emod_nonneg t hmn
  refine ⟨(t % ((m * n : Nat) : Int)).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg hnn, Int.emod_def]
    have : (m : Int) ∣ ((m * n : Nat) : Int) * (t / ((m * n : Nat) : Int)) :=
      Int.dvd_trans ⟨n, by push_cast; rfl⟩ (Int.dvd_mul_right _ _)
    have := Int.dvd_sub hta this
    have e : t - A - ((m * n : Nat) : Int) * (t / ((m * n : Nat) : Int)) =
        t - ((m * n : Nat) : Int) * (t / ((m * n : Nat) : Int)) - A := by omega
    rwa [e] at this
  · rw [Int.toNat_of_nonneg hnn, Int.emod_def]
    have : (n : Int) ∣ ((m * n : Nat) : Int) * (t / ((m * n : Nat) : Int)) :=
      Int.dvd_trans ⟨m, by push_cast; rw [Int.mul_comm]⟩ (Int.dvd_mul_right _ _)
    have := Int.dvd_sub htb this
    have e : B + t - ((m * n : Nat) : Int) * (t / ((m * n : Nat) : Int)) =
        B + (t - ((m * n : Nat) : Int) * (t / ((m * n : Nat) : Int))) := by omega
    rwa [e] at this

/-- `2g` divides both ring lengths. -/
theorem two_gcd_dvd_left (w h : Nat) : (2 * Nat.gcd w h : Nat) ∣ 2 * w :=
  Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_left w h)

theorem two_gcd_dvd_right (w h : Nat) : (2 * Nat.gcd w h : Nat) ∣ 2 * h :=
  Nat.mul_dvd_mul_left 2 (Nat.gcd_dvd_right w h)

theorem int_dvd_trans_nat {a b : Nat} {z : Int} (hab : a ∣ b) (h : (b : Int) ∣ z) : (a : Int) ∣ z :=
  Int.dvd_trans (Int.natCast_dvd_natCast.mpr hab) h

end Arith

section

variable {w h : Nat}

/-! ## Cells and their ring positions -/

theorem eCell_even (hw : 0 < w) (x : Fin w) (y : Fin h) : eCell hw y (2 * x.val) = .quadE (x, y) := by
  have := x.isLt
  simp only [eCell, Nat.mod_eq_of_lt (by omega : 2 * x.val < 2 * w)]
  simp only [Nat.mul_mod_right, ↓reduceIte]
  congr 2; exact Fin.ext (by simp)

theorem eCell_odd (hw : 0 < w) (x : Fin w) (y : Fin h) :
    eCell hw y (2 * x.val + 1) = .junction (x, y) := by
  have := x.isLt
  simp only [eCell, Nat.mod_eq_of_lt (by omega : 2 * x.val + 1 < 2 * w)]
  have : ¬ (2 * x.val + 1) % 2 = 0 := by omega
  simp only [this, ↓reduceIte]
  congr 2; exact Fin.ext (by simp; omega)

theorem nCell_even (hh : 0 < h) (x : Fin w) (y : Fin h) : nCell hh x (2 * y.val) = .junction (x, y) := by
  have := y.isLt
  simp only [nCell, Nat.mod_eq_of_lt (by omega : 2 * y.val < 2 * h)]
  simp only [Nat.mul_mod_right, ↓reduceIte]
  congr 2; exact Fin.ext (by simp)

theorem nCell_odd (hh : 0 < h) (x : Fin w) (y : Fin h) :
    nCell hh x (2 * y.val + 1) = .quadN (x, y) := by
  have := y.isLt
  simp only [nCell, Nat.mod_eq_of_lt (by omega : 2 * y.val + 1 < 2 * h)]
  have : ¬ (2 * y.val + 1) % 2 = 0 := by omega
  simp only [this, ↓reduceIte]
  congr 2; exact Fin.ext (by simp; omega)

theorem eCell_congr (hw : 0 < w) (y : Fin h) {p q : Nat} (hpq : ((2 * w : Nat) : Int) ∣ ((p : Int) - q)) :
    eCell hw y p = eCell hw y q := by
  rw [← eCell_mod hw y p, mod_eq_of_int_dvd hpq, eCell_mod]

theorem nCell_congr (hh : 0 < h) (x : Fin w) {p q : Nat} (hpq : ((2 * h : Nat) : Int) ∣ ((p : Int) - q)) :
    nCell hh x p = nCell hh x q := by
  rw [← nCell_mod hh x p, mod_eq_of_int_dvd hpq, nCell_mod]

theorem eCell_inj (hw : 0 < w) {y y' : Fin h} {p q : Nat} (he : eCell hw y p = eCell hw y' q) :
    y = y' ∧ p % (2 * w) = q % (2 * w) := by
  unfold eCell at he
  split at he <;> split at he <;> simp only [Site.quadE.injEq, Site.junction.injEq, Prod.mk.injEq,
    reduceCtorEq] at he <;> obtain ⟨hx, hy⟩ := he <;> refine ⟨hy, ?_⟩ <;>
    have := congrArg Fin.val hx <;> simp at this <;> omega

theorem nCell_inj (hh : 0 < h) {x x' : Fin w} {p q : Nat} (he : nCell hh x p = nCell hh x' q) :
    x = x' ∧ p % (2 * h) = q % (2 * h) := by
  unfold nCell at he
  split at he <;> split at he <;> simp only [Site.quadN.injEq, Site.junction.injEq, Prod.mk.injEq,
    reduceCtorEq] at he <;> obtain ⟨hx, hy⟩ := he <;> refine ⟨hx, ?_⟩ <;>
    have := congrArg Fin.val hy <;> simp at this <;> omega

/-- An east cell and a north cell coincide only at the junction where they cross. -/
theorem eCell_eq_nCell (hw : 0 < w) (hh : 0 < h) {y : Fin h} {x : Fin w} {p r : Nat}
    (he : eCell hw y p = nCell hh x r) : p % (2 * w) = 2 * x.val + 1 ∧ r % (2 * h) = 2 * y.val := by
  unfold eCell nCell at he
  split at he <;> split at he <;> simp only [Site.junction.injEq, Prod.mk.injEq, reduceCtorEq] at he
  obtain ⟨hx, hy⟩ := he
  have h1 := congrArg Fin.val hx
  have h2 := congrArg Fin.val hy
  simp at h1 h2
  omega

/-- Ring position and row of an east car's cell, and the same for north cars. -/
def ePos : Grid w h → Nat
  | .quadE p => 2 * p.1.val
  | .junction p => 2 * p.1.val + 1
  | _ => 0

def nPos : Grid w h → Nat
  | .junction p => 2 * p.2.val
  | .quadN p => 2 * p.2.val + 1
  | _ => 0

/-- Phase classes. -/
def classE (c : Grid w h) : Nat := ePos c + 2 * (Site.where_ c).2.val
def classN (c : Grid w h) : Nat := nPos c + 2 * (Site.where_ c).1.val

variable {hw : 0 < w} {hh : 0 < h} {s : Config (Grid w h) Species}

theorem east_cell (hx : Valid (mixed (rtorus hw hh)) s) {c : Grid w h} (hc : s c = some .east) :
    c = eCell hw (Site.where_ c).2 (ePos c) := by
  have hv := hx c .east hc
  cases c with
  | quadE p => simp [ePos, Site.where_, eCell_even]
  | junction p => simp [ePos, Site.where_, eCell_odd]
  | _ => simp [mixed, Layout.next, rtorus, torus] at hv

theorem north_cell (hx : Valid (mixed (rtorus hw hh)) s) {c : Grid w h} (hc : s c = some .north) :
    c = nCell hh (Site.where_ c).1 (nPos c) := by
  have hv := hx c .north hc
  cases c with
  | junction p => simp [nPos, Site.where_, nCell_even]
  | quadN p => simp [nPos, Site.where_, nCell_odd]
  | _ => simp [mixed, Layout.next, rtorus, torus] at hv


/-! ## The criterion -/

/-- No car has a car of its own class in its next cell. -/
def NoTailgate {Cell Class : Type} (net : Net Cell Class) (s : Config Cell Class) : Prop :=
  ∀ c d k, s c = some k → net.next k c = some d → s d ≠ some k

/-- The three class differences that lead to a conflict. -/
def Bad (g : Nat) (d : Int) : Prop :=
  ((2 * g : Nat) : Int) ∣ d ∨ ((2 * g : Nat) : Int) ∣ (d + 1) ∨ ((2 * g : Nat) : Int) ∣ (d + 2)

/-- Condition (ii) of RB-R. -/
def ClassOK (s : Config (Grid w h) Species) : Prop :=
  ∀ c c', s c = some .east → s c' = some .north →
    ¬ Bad (Nat.gcd w h) ((classN c' : Int) - (classE c : Int))

/-- Two ring congruences give a congruence modulo `2g`. -/
theorem two_gcd_dvd {A B D : Int} (hA : ((2 * w : Nat) : Int) ∣ A) (hB : ((2 * h : Nat) : Int) ∣ B)
    (hD : D = B - A) : ((2 * Nat.gcd w h : Nat) : Int) ∣ D :=
  hD ▸ Int.dvd_sub (int_dvd_trans_nat (two_gcd_dvd_right w h) hB)
    (int_dvd_trans_nat (two_gcd_dvd_left w h) hA)

/-- A north car loses a merge only to an east car wanting the same cell. -/
theorem winner_ne_cases {u : Config (Grid w h) Species} {t : Nat} {p0 c : Grid w h} {k : Species}
    (hp0 : u p0 = some k) (hn : (mixed (rtorus hw hh)).next k p0 = some c)
    (hw' : winner (mixed (rtorus hw hh)) t u c ≠ some k) :
    (u c).isSome = true ∨
      (k = .north ∧ ∃ q, (mixed (rtorus hw hh)).next .east q = some c ∧ u q = some .east) := by
  cases hc : u c with
  | some j => exact Or.inl rfl
  | none =>
    right
    have hwk : wants (mixed (rtorus hw hh)) u k c = true :=
      wants_iff.mpr ⟨p0, ((mixed (rtorus hw hh)).prev_iff k p0 c).mpr hn, hp0⟩
    unfold winner at hw'
    simp only [hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hw'
    have hgate := rtorus_gate (hw := hw) (hh := hh) t
    have hord : (mixed (rtorus hw hh)).order c = [.east, .north] := rfl
    rw [hord] at hw'
    cases k with
    | east => exact (hw' (by simp [List.find?, hgate, hwk])).elim
    | north =>
      refine ⟨rfl, ?_⟩
      cases hwe : wants (mixed (rtorus hw hh)) u .east c with
      | true =>
        obtain ⟨q, hq, huq⟩ := wants_iff.mp hwe
        exact ⟨q, ((mixed (rtorus hw hh)).prev_iff .east q c).mp hq, huq⟩
      | false => exact (hw' (by simp [List.find?, hgate, hwk, hwe])).elim

/-- A north car cannot win a cell an east car also wants. -/
theorem winner_not_north {u : Config (Grid w h) Species} {t : Nat} {c q : Grid w h}
    (hq : (mixed (rtorus hw hh)).next .east q = some c) (huq : u q = some .east) :
    winner (mixed (rtorus hw hh)) t u c ≠ some .north := by
  intro hw'
  have hwe : wants (mixed (rtorus hw hh)) u .east c = true :=
    wants_iff.mpr ⟨q, ((mixed (rtorus hw hh)).prev_iff .east q c).mpr hq, huq⟩
  have hv := winner_vacant hw'
  have hord : (mixed (rtorus hw hh)).order c = [.east, .north] := rfl
  unfold winner at hw'
  rw [hord] at hw'
  simp [hv, List.find?, rtorus_gate, hwe] at hw'

/-! ### Free states satisfy the criterion -/

theorem free_noTailgate (hf : Free (mixed (rtorus hw hh)) s) : NoTailgate (mixed (rtorus hw hh)) s := by
  intro c d k hc hn hd
  have := winner_vacant (hf 0 c k d hc hn (rtorus_gate 0 k d))
  simp [run, hd] at this

theorem free_classOK (hf : Free (mixed (rtorus hw hh)) s) (hx : Valid (mixed (rtorus hw hh)) s) :
    ClassOK s := by
  intro c c' hc hc' hbad
  have hce := east_cell hx hc
  have hcn := north_cell hx hc'
  -- names for the coordinates
  generalize hy : (Site.where_ c).2 = y at hce
  generalize hp : ePos c = p at hce
  generalize hxx : (Site.where_ c').1 = x at hcn
  generalize hr : nPos c' = r at hcn
  have hδ : (classN c' : Int) - (classE c : Int) = ((r : Int) + 2 * x.val) - ((p : Int) + 2 * y.val) := by
    simp only [classN, classE, hy, hp, hxx, hr]; push_cast; omega
  rw [hδ] at hbad
  have hg : Nat.gcd (2 * w) (2 * h) = 2 * Nat.gcd w h := Nat.gcd_mul_left 2 w h
  -- where the two cars are at tick t
  have at_t : ∀ t, run (mixed (rtorus hw hh)) s t (eCell hw y (p + t)) = some .east ∧
      run (mixed (rtorus hw hh)) s t (nCell hh x (r + t)) = some .north := fun t =>
    ⟨(free_run_iff hf t _ _).mpr ⟨c, hc, by rw [hce, solo_eCell]⟩,
     (free_run_iff hf t _ _).mpr ⟨c', hc', by rw [hcn, solo_nCell]⟩⟩
  have hx2 := x.isLt
  have hy2 := y.isLt
  rcases hbad with h0 | h1 | h2
  · -- the east car runs into the north car in the junction
    obtain ⟨t, ht1, ht2⟩ := crt_nat (2 * w) (2 * h) (by omega) (by omega)
      ((2 * x.val : Int) - p) ((r : Int) - 2 * y.val) (by
        rw [hg]
        have e : ((2 * x.val : Int) - p) + ((r : Int) - 2 * y.val) =
            ((r : Int) + 2 * x.val) - ((p : Int) + 2 * y.val) := by omega
        rw [e]; exact h0)
    have hE : eCell hw y (p + t) = .quadE (x, y) := by
      rw [← eCell_even hw x y]; apply eCell_congr
      have e : (((p + t : Nat) : Int) - ((2 * x.val : Nat) : Int)) = (t : Int) - ((2 * x.val : Int) - p) := by
        push_cast; omega
      rw [e]; exact_mod_cast ht1
    have hN : nCell hh x (r + t) = .junction (x, y) := by
      rw [← nCell_even hh x y]; apply nCell_congr
      have e : (((r + t : Nat) : Int) - ((2 * y.val : Nat) : Int)) = ((r : Int) - 2 * y.val) + t := by
        push_cast; omega
      rw [e]; exact_mod_cast ht2
    obtain ⟨hEt, hNt⟩ := at_t t
    rw [hE] at hEt
    rw [hN] at hNt
    have := hf t _ .east (.junction (x, y)) hEt (by simp [mixed, Layout.next, rtorus, torus])
      (rtorus_gate t _ _)
    rw [winner_vacant this] at hNt
    cases hNt
  · -- the north car loses the merge into the junction
    obtain ⟨t, ht1, ht2⟩ := crt_nat (2 * w) (2 * h) (by omega) (by omega)
      ((2 * x.val : Int) - p) ((r : Int) - (2 * y.val + 2 * h - 1)) (by
        rw [hg]
        have := Int.dvd_sub h1 (int_dvd_trans_nat (two_gcd_dvd_right w h) (Int.dvd_refl _))
        have e : ((2 * x.val : Int) - p) + ((r : Int) - (2 * y.val + 2 * h - 1)) =
            (((r : Int) + 2 * x.val) - ((p : Int) + 2 * y.val) + 1) - ((2 * h : Nat) : Int) := by
          push_cast; omega
        rw [e]; exact this)
    have hE : eCell hw y (p + t) = .quadE (x, y) := by
      rw [← eCell_even hw x y]; apply eCell_congr
      have e : (((p + t : Nat) : Int) - ((2 * x.val : Nat) : Int)) = (t : Int) - ((2 * x.val : Int) - p) := by
        push_cast; omega
      rw [e]; exact_mod_cast ht1
    have hN : nCell hh x (r + t) = nCell hh x (2 * y.val + 2 * h - 1) := by
      apply nCell_congr
      have e : (((r + t : Nat) : Int) - ((2 * y.val + 2 * h - 1 : Nat) : Int)) =
          ((r : Int) - (2 * y.val + 2 * h - 1)) + t := by
        omega
      rw [e]; exact_mod_cast ht2
    have hnext : (mixed (rtorus hw hh)).next .north (nCell hh x (2 * y.val + 2 * h - 1)) =
        some (.junction (x, y)) := by
      rw [next_nCell, ← nCell_even hh x y]; congr 1; apply nCell_congr
      refine ⟨1, ?_⟩; omega
    obtain ⟨hEt, hNt⟩ := at_t t
    rw [hE] at hEt
    rw [hN] at hNt
    exact winner_not_north (t := t) (c := .junction (x, y)) (q := .quadE (x, y))
      (by simp [mixed, Layout.next, rtorus, torus]) hEt
      (hf t _ .north _ hNt hnext (rtorus_gate t _ _))
  · -- the north car runs into the east car in the junction
    obtain ⟨t, ht1, ht2⟩ := crt_nat (2 * w) (2 * h) (by omega) (by omega)
      ((2 * x.val + 1 : Int) - p) ((r : Int) - (2 * y.val + 2 * h - 1)) (by
        rw [hg]
        have := Int.dvd_sub h2 (int_dvd_trans_nat (two_gcd_dvd_right w h) (Int.dvd_refl _))
        have e : ((2 * x.val + 1 : Int) - p) + ((r : Int) - (2 * y.val + 2 * h - 1)) =
            (((r : Int) + 2 * x.val) - ((p : Int) + 2 * y.val) + 2) - ((2 * h : Nat) : Int) := by
          push_cast; omega
        rw [e]; exact this)
    have hE : eCell hw y (p + t) = .junction (x, y) := by
      rw [← eCell_odd hw x y]; apply eCell_congr
      have e : (((p + t : Nat) : Int) - ((2 * x.val + 1 : Nat) : Int)) =
          (t : Int) - ((2 * x.val + 1 : Int) - p) := by
        push_cast; omega
      rw [e]; exact_mod_cast ht1
    have hN : nCell hh x (r + t) = nCell hh x (2 * y.val + 2 * h - 1) := by
      apply nCell_congr
      have e : (((r + t : Nat) : Int) - ((2 * y.val + 2 * h - 1 : Nat) : Int)) =
          ((r : Int) - (2 * y.val + 2 * h - 1)) + t := by
        omega
      rw [e]; exact_mod_cast ht2
    have hnext : (mixed (rtorus hw hh)).next .north (nCell hh x (2 * y.val + 2 * h - 1)) =
        some (.junction (x, y)) := by
      rw [next_nCell, ← nCell_even hh x y]; congr 1; apply nCell_congr
      refine ⟨1, ?_⟩; omega
    obtain ⟨hEt, hNt⟩ := at_t t
    rw [hE] at hEt
    rw [hN] at hNt
    have := hf t _ .north _ hNt hnext (rtorus_gate t _ _)
    rw [winner_vacant this] at hEt
    cases hEt


/-! ### The criterion implies free flow -/

theorem int_dvd_of_mod_eq_mod {P Q m : Nat} (h : P % m = Q % m) : (m : Int) ∣ ((P : Int) - Q) := by
  have : (P : Int) % m = (Q : Int) % m := by exact_mod_cast h
  exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp this)

/-- **Lemma RB-R, sufficiency.** -/
theorem classOK_free (hx : Valid (mixed (rtorus hw hh)) s)
    (hnt : NoTailgate (mixed (rtorus hw hh)) s) (hok : ClassOK s) : Free (mixed (rtorus hw hh)) s := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have htt := timetabled_of_undelayed (net := mixed (rtorus hw hh)) (s := s) t ih
    intro p0 k c hp0 hn _
    apply Classical.byContradiction
    intro hwin
    obtain ⟨a0, ha0, hsa⟩ := (htt p0 k).mp hp0
    rcases winner_ne_cases hp0 hn hwin with hocc | ⟨rfl, q, hq, hquq⟩
    · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hocc
      obtain ⟨b0, hb0, hsb⟩ := (htt c j).mp hj
      cases k with
      | east =>
        have ha := east_cell hx ha0
        rw [ha, solo_eCell] at hsa
        cases Option.some.inj hsa
        rw [next_eCell] at hn
        cases Option.some.inj hn
        cases j with
        | east =>
          -- the car ahead was already directly ahead at tick 0
          have hb := east_cell hx hb0
          rw [hb, solo_eCell] at hsb
          obtain ⟨hyy, hmod⟩ := eCell_inj hw (Option.some.inj hsb)
          apply hnt a0 b0 .east ha0 _ hb0
          rw [ha, next_eCell, hb, hyy]
          congr 1
          apply eCell_congr
          have := int_dvd_of_mod_eq_mod hmod.symm
          have e : ((ePos a0 + t + 1 : Nat) : Int) - ((ePos b0 + t : Nat) : Int) =
              ((ePos a0 + 1 : Nat) : Int) - (ePos b0 : Int) := by push_cast; omega
          rwa [e] at this
        | north =>
          -- the east car runs into a north car in a junction
          have hb := north_cell hx hb0
          rw [hb, solo_nCell] at hsb
          obtain ⟨he1, he2⟩ := eCell_eq_nCell hw hh (Option.some.inj hsb).symm
          apply hok a0 b0 ha0 hb0
          left
          refine two_gcd_dvd (int_dvd_of_mod_eq he1) (int_dvd_of_mod_eq he2) ?_
          simp only [classN, classE]
          push_cast; omega
      | north =>
        have ha := north_cell hx ha0
        rw [ha, solo_nCell] at hsa
        cases Option.some.inj hsa
        rw [next_nCell] at hn
        cases Option.some.inj hn
        cases j with
        | north =>
          have hb := north_cell hx hb0
          rw [hb, solo_nCell] at hsb
          obtain ⟨hxx, hmod⟩ := nCell_inj hh (Option.some.inj hsb)
          apply hnt a0 b0 .north ha0 _ hb0
          rw [ha, next_nCell, hb, hxx]
          congr 1
          apply nCell_congr
          have := int_dvd_of_mod_eq_mod hmod.symm
          have e : ((nPos a0 + t + 1 : Nat) : Int) - ((nPos b0 + t : Nat) : Int) =
              ((nPos a0 + 1 : Nat) : Int) - (nPos b0 : Int) := by push_cast; omega
          rwa [e] at this
        | east =>
          -- the north car runs into an east car in a junction
          have hb := east_cell hx hb0
          rw [hb, solo_eCell] at hsb
          obtain ⟨he1, he2⟩ := eCell_eq_nCell hw hh (Option.some.inj hsb)
          apply hok b0 a0 hb0 ha0
          right; right
          refine two_gcd_dvd (int_dvd_of_mod_eq he1) (int_dvd_of_mod_eq he2) ?_
          simp only [classN, classE]
          push_cast; omega
    · -- the north car loses the merge to an east car
      have ha := north_cell hx ha0
      rw [ha, solo_nCell] at hsa
      cases Option.some.inj hsa
      rw [next_nCell] at hn
      cases Option.some.inj hn
      obtain ⟨b0, hb0, hsb⟩ := (htt q .east).mp hquq
      have hb := east_cell hx hb0
      rw [hb, solo_eCell] at hsb
      cases Option.some.inj hsb
      rw [next_eCell] at hq
      obtain ⟨he1, he2⟩ := eCell_eq_nCell hw hh (Option.some.inj hq)
      apply hok b0 a0 hb0 ha0
      right; left
      refine two_gcd_dvd (int_dvd_of_mod_eq he1) (int_dvd_of_mod_eq he2) ?_
      simp only [classN, classE]
      push_cast; omega

/-- **Lemma RB-R.** A valid state of the roundabout torus is free iff no car
tailgates a car of its own species and no east/north pair has a class
difference of `0`, `−1` or `−2` modulo `2·gcd(w, h)`. -/
theorem rbr (hx : Valid (mixed (rtorus hw hh)) s) :
    Free (mixed (rtorus hw hh)) s ↔ NoTailgate (mixed (rtorus hw hh)) s ∧ ClassOK s :=
  ⟨fun hf => ⟨free_noTailgate hf, free_classOK hf hx⟩, fun ⟨hnt, hok⟩ => classOK_free hx hnt hok⟩
end

end BML.Net
