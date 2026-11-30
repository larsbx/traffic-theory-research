import BML.SparseStrip
import Train.Conservation

/-! TRAIN-specific transport proof. CLASSIC lane conservation is not used for TRAIN. -/
namespace BML.Train

def eastLaneImage {w h : Nat} (hw : 0 < w) (s : Config (Position w h))
    (y : Fin h) (x : Fin w) : Fin w :=
  if CanMove (eastRing w h hw) .east s (x,y) then cyclicNext w hw x else x

def northLaneImage {w h : Nat} (hh : 0 < h) (s : Config (Position w h))
    (x : Fin w) (y : Fin h) : Fin h :=
  if CanMove (northRing w h hh) .north s (x,y) then cyclicNext h hh y else y

theorem east_image_pair {w h : Nat} (hw : 0 < w) (s : Config (Position w h))
    (x : Fin w) (y : Fin h) :
    transport (eastRing w h hw) .east s (x,y) = (eastLaneImage hw s y x,y) := by
  unfold transport eastLaneImage
  split <;> rfl

theorem north_image_pair {w h : Nat} (hh : 0 < h) (s : Config (Position w h))
    (x : Fin w) (y : Fin h) :
    transport (northRing w h hh) .north s (x,y) = (x,northLaneImage hh s x y) := by
  unfold transport northLaneImage
  split <;> rfl

theorem train_eastRowCount_east {w h : Nat} (hw : 0 < w)
    (s : Config (Position w h)) (y : Fin h) :
    eastRowCount (halfStep (eastRing w h hw) .east s) y = eastRowCount s y := by
  simp only [eastRowCount, List.countP_eq_length_filter]
  symm
  apply Counting.filter_length_eq_of_bijection (List.finRange w)
    (List.nodup_finRange w) (fun x => List.mem_finRange x)
    (fun x => decide (s (x,y) = .east))
    (fun x => decide (halfStep (eastRing w h hw) .east s (x,y) = .east))
    (eastLaneImage hw s y)
  · intro x hx
    have hp := transport_preserves_car (eastRing w h hw) .east s (x,y)
      (of_decide_eq_true hx)
    rw [east_image_pair] at hp
    exact decide_eq_true hp
  · intro x z hx hz heq
    have hpair : transport (eastRing w h hw) .east s (x,y) =
        transport (eastRing w h hw) .east s (z,y) := by simp only [east_image_pair, heq]
    exact congrArg Prod.fst (transport_injective_on_cars (eastRing w h hw) .east s
      (x,y) (z,y) (of_decide_eq_true hx) (of_decide_eq_true hz) hpair)
  · intro z hz
    obtain ⟨⟨x,v⟩, hx, heq⟩ := transport_surjective_on_cars
      (eastRing w h hw) .east s (z,y) (of_decide_eq_true hz)
    rw [east_image_pair] at heq
    have hv : v = y := congrArg Prod.snd heq
    subst v
    exact ⟨x, decide_eq_true hx, congrArg Prod.fst heq⟩

theorem train_northColumnCount_north {w h : Nat} (hh : 0 < h)
    (s : Config (Position w h)) (x : Fin w) :
    northColumnCount (halfStep (northRing w h hh) .north s) x = northColumnCount s x := by
  simp only [northColumnCount, List.countP_eq_length_filter]
  symm
  apply Counting.filter_length_eq_of_bijection (List.finRange h)
    (List.nodup_finRange h) (fun y => List.mem_finRange y)
    (fun y => decide (s (x,y) = .north))
    (fun y => decide (halfStep (northRing w h hh) .north s (x,y) = .north))
    (northLaneImage hh s x)
  · intro y hy
    have hp := transport_preserves_car (northRing w h hh) .north s (x,y)
      (of_decide_eq_true hy)
    rw [north_image_pair] at hp
    exact decide_eq_true hp
  · intro y z hy hz heq
    have hpair : transport (northRing w h hh) .north s (x,y) =
        transport (northRing w h hh) .north s (x,z) := by simp only [north_image_pair, heq]
    exact congrArg Prod.snd (transport_injective_on_cars (northRing w h hh) .north s
      (x,y) (x,z) (of_decide_eq_true hy) (of_decide_eq_true hz) hpair)
  · intro z hz
    obtain ⟨⟨u,y⟩, hy, heq⟩ := transport_surjective_on_cars
      (northRing w h hh) .north s (x,z) (of_decide_eq_true hz)
    rw [north_image_pair] at heq
    have hu : u = x := congrArg Prod.fst heq
    subst u
    exact ⟨y, decide_eq_true hy, congrArg Prod.snd heq⟩

theorem train_eastRowCount_north {w h : Nat} (d : CyclicDirection (Position w h))
    (s : Config (Position w h)) (y : Fin h) :
    eastRowCount (halfStep d .north s) y = eastRowCount s y := by
  have hf : (fun x : Fin w => decide (halfStep d .north s (x,y) = .east)) =
      (fun x : Fin w => decide (s (x,y) = .east)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using
      other_species_unchanged d .north s (x,y) .east (by decide) (by decide)
  unfold eastRowCount
  rw [hf]

theorem train_northColumnCount_east {w h : Nat} (d : CyclicDirection (Position w h))
    (s : Config (Position w h)) (x : Fin w) :
    northColumnCount (halfStep d .east s) x = northColumnCount s x := by
  have hf : (fun y : Fin h => decide (halfStep d .east s (x,y) = .north)) =
      (fun y : Fin h => decide (s (x,y) = .north)) := by
    funext y
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq] using
      other_species_unchanged d .east s (x,y) .north (by decide) (by decide)
  unfold northColumnCount
  rw [hf]

theorem train_eastRowCount_iterate {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (s : Config (Position w h)) (y : Fin h) (t : Nat) :
    eastRowCount (BML.iterate (Train.torusStep w h hw hh) t s) y = eastRowCount s y := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [BML.iterate, Train.torusStep, step,
      train_eastRowCount_north, train_eastRowCount_east] using ih

theorem train_northColumnCount_iterate {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (s : Config (Position w h)) (x : Fin w) (t : Nat) :
    northColumnCount (BML.iterate (Train.torusStep w h hw hh) t s) x = northColumnCount s x := by
  induction t with
  | zero => rfl
  | succ t ih => simpa only [BML.iterate, Train.torusStep, step,
      train_northColumnCount_north, train_northColumnCount_east] using ih

theorem train_strip_never_jam {w h : Nat} (hw : 0 < w) (hh : 0 < h)
    (s : Config (Position w h)) (a k : Nat) (hk : 0 < k) (hfit : a+k ≤ w)
    (hn : ∀ x : Fin w, a ≤ x.val → x.val < a+k → NorthFreeColumn s x)
    (hr : EastRowsBelow s k) (t : Nat) :
    ¬ Jam (eastRing w h hw) (northRing w h hh)
      (BML.iterate (Train.torusStep w h hw hh) t s) := by
  apply SparseStrip.strip_not_train_jam hw hh _ a k hk hfit
  · intro x h1 h2
    apply (northColumnCount_eq_zero_iff _ x).mp
    rw [train_northColumnCount_iterate]
    exact (northColumnCount_eq_zero_iff s x).mpr (hn x h1 h2)
  · intro y
    rw [train_eastRowCount_iterate]
    exact hr y

#print axioms train_strip_never_jam
end BML.Train
