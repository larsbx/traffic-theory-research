import BML.Fixation
import BML.Profiles
import Train.Torus

/-! Candidate deterministic strip bridge, based on the actual CLASSIC lane invariants. -/
namespace BML.SparseStrip

private theorem count_mono (xs : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp_all [List.countP] <;> omega

/-- A frozen, nonempty board with an empty column contains a full N column. -/
theorem jam_empty_column_full_north {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (s : Config (Position w h)) (x : Fin w)
    (hj : Jam (eastDirection w h hw) (northDirection w h hh) s)
    (he : ∀ y, s (x,y) = .empty) : ∃ z, FullNorthColumn s z := by
  let core : BlockingCore (eastDirection w h hw) (northDirection w h hh) s := {
    sites := fun p => s p ≠ .empty
    occupied := fun _ hp => hp
    east_closed := fun p _ hp => hj.2.1 p hp
    north_closed := fun p _ hp => hj.2.2 p hp }
  exact core.full_north_column_of_missed_column hj.1 x (fun y hy => hy (he y))

/-- A nonwrapping N-free strip with k columns and fewer than k east cars in
    every row has an empty first column in any frozen state. -/
theorem strip_empty_column {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (s : Config (Position w h)) (a k : Nat) (hk : 0 < k) (hfit : a+k ≤ w)
    (hn : ∀ x : Fin w, a ≤ x.val → x.val < a+k → NorthFreeColumn s x)
    (hr : EastRowsBelow s k)
    (hf : Frozen (eastDirection w h hw) (northDirection w h hh) s) :
    ∀ y, s (⟨a, by omega⟩,y) = .empty := by
  intro y
  cases hcell : s (⟨a, by omega⟩,y) with
  | empty => rfl
  | north => exact False.elim (hn ⟨a, by omega⟩ (by omega) (by omega) y hcell)
  | east =>
    exfalso
    have run : ∀ (i : Nat) (hi : i < k), s (⟨a+i, by omega⟩,y) = .east := by
      intro i
      induction i with
      | zero => intro _; simpa using hcell
      | succ i ih =>
        intro hi
        have hp := ih (by omega)
        have hb := hf.1 (⟨a+i, by omega⟩,y) hp
        have hnext : (eastDirection w h hw).next (⟨a+i, by omega⟩,y) =
            (⟨a+(i+1), by omega⟩,y) := by
          simp [eastDirection, cyclicNext, show a+i+1 < w by omega, Nat.add_assoc]
        rw [hnext] at hb
        have hnn := hn ⟨a+(i+1), by omega⟩ (by omega) (by omega) y
        cases hc : s (⟨a+(i+1), by omega⟩,y) with
        | empty => exact False.elim (hb hc)
        | north => exact False.elim (hnn hc)
        | east => rfl
    let z : Fin w := ⟨a+k-1, by omega⟩
    have hequiv (x : Fin w) : cyclicDistance w x z < k ↔
        a ≤ x.val ∧ x.val < a+k := by
      have hx := x.isLt
      simp only [cyclicDistance, z]
      split <;> omega
    have hc : (List.finRange w).countP (fun x => decide (cyclicDistance w x z < k)) = k := by
      simpa using profileDistance_interval_count w hw z 0 k (by omega)
    have hm := count_mono (List.finRange w)
      (fun x => decide (cyclicDistance w x z < k)) (fun x => decide (s (x,y) = .east)) (by
        intro x hx
        have hmem := (hequiv x).mp (of_decide_eq_true hx)
        have hrun := run (x.val-a) (by omega)
        have heq : (⟨a+(x.val-a), by omega⟩ : Fin w) = x := Fin.ext (by omega)
        rw [heq] at hrun
        exact decide_eq_true hrun)
    rw [hc] at hm
    change k ≤ eastRowCount s y at hm
    exact (Nat.not_le_of_lt (hr y)) hm

/-- One invariant strip excludes every future CLASSIC jam, not just time zero. -/
theorem strip_never_jam {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (s : Config (Position w h)) (a k : Nat) (hk : 0 < k) (hfit : a+k ≤ w)
    (hn : ∀ x : Fin w, a ≤ x.val → x.val < a+k → NorthFreeColumn s x)
    (hr : EastRowsBelow s k) (hfull : ∀ x, ¬ FullNorthColumn s x) (t : Nat) :
    ¬ Jam (eastDirection w h hw) (northDirection w h hh)
      (iterate (torusStep w h hw hh) t s) := by
  intro hj
  let u := iterate (torusStep w h hw hh) t s
  have hn' : ∀ x : Fin w, a ≤ x.val → x.val < a+k → NorthFreeColumn u x := by
    intro x h1 h2
    exact (northFreeColumn_iterate_iff hw hh s x t).mpr (hn x h1 h2)
  have hr' : EastRowsBelow u k := (eastRowsBelow_iterate_iff hw hh s k t).mpr hr
  have he := strip_empty_column hw hh u a k hk hfit hn' hr' hj.2
  obtain ⟨x,hx⟩ := jam_empty_column_full_north hw hh u ⟨a,by omega⟩ hj he
  exact hfull x ((fullNorthColumn_iterate_iff hw hh s x t).mp hx)

/-- At a stuck TRAIN state full rings are impossible, so the same static strip
    certificate excludes it without the CLASSIC full-N exception. -/
theorem strip_not_train_jam {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (s : Config (Position w h)) (a k : Nat) (hk : 0 < k) (hfit : a+k ≤ w)
    (hn : ∀ x : Fin w, a ≤ x.val → x.val < a+k → NorthFreeColumn s x)
    (hr : EastRowsBelow s k) : ¬ Train.Jam (Train.eastRing w h hw) (Train.northRing w h hh) s := by
  intro hj
  have hs := (Train.stuck_iff_classic_no_fullRing (Train.eastRing w h hw)
    (Train.northRing w h hh) s).mp hj.2
  have hf : Frozen (eastDirection w h hw) (northDirection w h hh) s := hs.1
  have he := strip_empty_column hw hh s a k hk hfit hn hr hf
  obtain ⟨x,hx⟩ := jam_empty_column_full_north hw hh s ⟨a,by omega⟩ ⟨hj.1,hf⟩ he
  let y : Fin h := ⟨0,hh⟩
  exact hs.2.2 (x,y) ((Train.north_fullRing_iff_column w h hh s x y).mpr hx)

#print axioms strip_never_jam
#print axioms strip_not_train_jam
end BML.SparseStrip
