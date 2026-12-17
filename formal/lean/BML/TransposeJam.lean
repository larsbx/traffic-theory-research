import BML.Fixation

/-!
Transposition and the north checkpoint (blueprint B10.9a–b).

`transposeConfig` exchanges the two coordinates and the two species. It
conjugates the CLASSIC round `H_N ∘ H_E` of a `w × h` torus to the north-first
round `H_E ∘ H_N` of the `h × w` torus. The two orders are conjugate through
one north half-step, `H_N ∘ (H_E ∘ H_N) = (H_N ∘ H_E) ∘ H_N`, and a frozen state
is fixed by both half-steps. So `s` eventually jams iff `H_N (transposeConfig s)`
does, on the transposed torus (`eventuallyJammed_iff_transpose`). Together with
the bijectivity of `H_N` on columns of height 2 (`formal/prob`), this gives
`q_{W×2} = q_{2×W}`.
-/
namespace BML

variable {w h : Nat} (hw : 0 < w) (hh : 0 < h)

/-- Exchange the two species. -/
def swapCell : Cell → Cell
  | .empty => .empty
  | .east => .north
  | .north => .east

@[simp] theorem swapCell_swapCell (c : Cell) : swapCell (swapCell c) = c := by cases c <;> rfl

@[simp] theorem swapCell_eq_empty (c : Cell) : swapCell c = .empty ↔ c = .empty := by
  cases c <;> decide

@[simp] theorem swapCell_eq_east (c : Cell) : swapCell c = .east ↔ c = .north := by
  cases c <;> decide

@[simp] theorem swapCell_eq_north (c : Cell) : swapCell c = .north ↔ c = .east := by
  cases c <;> decide

/-- Exchange coordinates and species. -/
def transposeConfig (s : Config (Position w h)) : Config (Position h w) :=
  fun q => swapCell (s (q.2, q.1))

@[simp] theorem transposeConfig_transposeConfig (s : Config (Position w h)) :
    transposeConfig (transposeConfig s) = s := by
  funext q; simp [transposeConfig]

theorem transposeConfig_injective {s u : Config (Position w h)}
    (he : transposeConfig s = transposeConfig u) : s = u := by
  rw [← transposeConfig_transposeConfig s, he, transposeConfig_transposeConfig]

private theorem swap_update (e n : Cell) (hen : (e = .east ∧ n = .north) ∨ (e = .north ∧ n = .east))
    (a b c : Cell) :
    swapCell (if a = e then (if b = .empty then .empty else e)
      else if a = .empty ∧ c = e then e else a) =
    (if swapCell a = n then (if swapCell b = .empty then .empty else n)
      else if swapCell a = .empty ∧ swapCell c = n then n else swapCell a) := by
  rcases hen with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases a <;> cases b <;> cases c <;> decide

/-- Transposition turns the east half-step into the north half-step. -/
theorem transpose_halfStep_east (s : Config (Position w h)) :
    transposeConfig (halfStep (eastDirection w h hw) .east s) =
      halfStep (northDirection h w hw) .north (transposeConfig s) := by
  funext ⟨x, y⟩
  simp only [transposeConfig, halfStep, northDirection, eastDirection, Species.cell]
  exact swap_update .east .north (Or.inl ⟨rfl, rfl⟩) _ _ _

/-- Transposition turns the north half-step into the east half-step. -/
theorem transpose_halfStep_north (s : Config (Position w h)) :
    transposeConfig (halfStep (northDirection w h hh) .north s) =
      halfStep (eastDirection h w hh) .east (transposeConfig s) := by
  funext ⟨x, y⟩
  simp only [transposeConfig, halfStep, eastDirection, northDirection, Species.cell]
  exact swap_update .north .east (Or.inr ⟨rfl, rfl⟩) _ _ _

/-- The north-first round of the `h × w` torus. -/
def northFirst (u : Config (Position h w)) : Config (Position h w) :=
  halfStep (eastDirection h w hh) .east (halfStep (northDirection h w hw) .north u)

theorem transpose_torusStep (s : Config (Position w h)) :
    transposeConfig (torusStep w h hw hh s) = northFirst hw hh (transposeConfig s) := by
  change transposeConfig (halfStep _ .north (halfStep _ .east s)) = _
  rw [transpose_halfStep_north, transpose_halfStep_east]
  rfl

theorem transpose_iterate (s : Config (Position w h)) (t : Nat) :
    transposeConfig (iterate (torusStep w h hw hh) t s) =
      iterate (northFirst hw hh) t (transposeConfig s) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate, transpose_torusStep, ih]

/-- Transposition preserves jams. -/
theorem jam_transpose_iff (s : Config (Position w h)) :
    Jam (eastDirection w h hw) (northDirection w h hh) s ↔
      Jam (eastDirection h w hh) (northDirection h w hw) (transposeConfig s) := by
  unfold Jam Frozen
  have hne : Nonempty s ↔ Nonempty (transposeConfig s) :=
    ⟨fun ⟨p, hp⟩ => ⟨p.swap, by simpa [transposeConfig] using hp⟩,
      fun ⟨p, hp⟩ => ⟨p.swap, by simpa [transposeConfig, Prod.swap] using hp⟩⟩
  have he : Blocked (eastDirection w h hw) .east s ↔
      Blocked (northDirection h w hw) .north (transposeConfig s) := by
    rw [← halfStep_eq_iff_blocked, ← halfStep_eq_iff_blocked, ← transpose_halfStep_east]
    exact ⟨fun h' => by rw [h'], transposeConfig_injective⟩
  have hn : Blocked (northDirection w h hh) .north s ↔
      Blocked (eastDirection h w hh) .east (transposeConfig s) := by
    rw [← halfStep_eq_iff_blocked, ← halfStep_eq_iff_blocked, ← transpose_halfStep_north]
    exact ⟨fun h' => by rw [h'], transposeConfig_injective⟩
  rw [hne, he, hn, and_comm (a := Blocked _ .north _)]

/-- B10.9b: the north half-step conjugates north-first rounds to CLASSIC rounds. -/
theorem north_checkpoint_iterate (u : Config (Position h w)) (t : Nat) :
    halfStep (northDirection h w hw) .north (iterate (northFirst hw hh) t u) =
      iterate (torusStep h w hh hw) t (halfStep (northDirection h w hw) .north u) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change halfStep _ .north (halfStep _ .east (halfStep _ .north (iterate (northFirst hw hh) t u))) =
      torusStep h w hh hw (iterate (torusStep h w hh hw) t _)
    rw [ih]
    rfl

/-- B10.9a–b: `s` eventually jams iff the north half-step of its transpose
eventually jams on the transposed torus. -/
theorem eventuallyJammed_iff_transpose (s : Config (Position w h)) :
    EventuallyJammed (eastDirection w h hw) (northDirection w h hh) s ↔
      EventuallyJammed (eastDirection h w hh) (northDirection h w hw)
        (halfStep (northDirection h w hw) .north (transposeConfig s)) := by
  constructor
  · rintro ⟨t, ht⟩
    have hj : Jam (eastDirection h w hh) (northDirection h w hw)
        (transposeConfig (iterate (torusStep w h hw hh) t s)) := (jam_transpose_iff hw hh _).mp ht
    rw [transpose_iterate] at hj
    refine ⟨t, ?_⟩
    change Jam _ _ (iterate (torusStep h w hh hw) t _)
    rw [← north_checkpoint_iterate, halfStep_eq_of_blocked _ _ _ hj.2.2]
    exact hj
  · rintro ⟨t, ht⟩
    have ht' : Jam (eastDirection h w hh) (northDirection h w hw)
        (iterate (torusStep h w hh hw) t
          (halfStep (northDirection h w hw) .north (transposeConfig s))) := ht
    refine ⟨t + 1, (jam_transpose_iff hw hh _).mpr ?_⟩
    change Jam _ _ (transposeConfig (iterate (torusStep w h hw hh) (t + 1) s))
    rw [transpose_iterate]
    change Jam _ _ (halfStep (eastDirection h w hh) .east
      (halfStep (northDirection h w hw) .north (iterate (northFirst hw hh) t _)))
    rw [north_checkpoint_iterate]
    change Jam _ _ (halfStep _ .east (iterate (torusStep h w hh hw) t _))
    rw [halfStep_eq_of_blocked _ _ _ ht'.2.1]
    exact ht'

/-! ### B10.9c: on columns of height 2 the north half-step is an involution -/

/-- The north half-step on a column of two cells, read at one of them. -/
def twoCellNorth (a b : Cell) : Cell :=
  if a = .north then (if b = .empty then .empty else .north)
  else if a = .empty ∧ b = .north then .north else a

theorem twoCellNorth_involutive (a b : Cell) :
    twoCellNorth (twoCellNorth a b) (twoCellNorth b a) = a := by
  cases a <;> cases b <;> decide

/-- The cells of a two-cell column are exchanged or kept by the half-step. -/
theorem twoCellNorth_perm (a b : Cell) :
    (twoCellNorth a b = a ∧ twoCellNorth b a = b) ∨ (twoCellNorth a b = b ∧ twoCellNorth b a = a) := by
  cases a <;> cases b <;> decide

private theorem cyclicPrev_two (y : Fin 2) : cyclicPrev 2 (by decide) y = cyclicNext 2 (by decide) y := by
  revert y; decide

private theorem cyclicNext_two_twice (y : Fin 2) :
    cyclicNext 2 (by decide) (cyclicNext 2 (by decide) y) = y := by
  revert y; decide

theorem halfStep_north_two (s : Config (Position w 2)) (x : Fin w) (y : Fin 2) :
    halfStep (northDirection w 2 (by decide)) .north s (x, y) =
      twoCellNorth (s (x, y)) (s (x, cyclicNext 2 (by decide) y)) := by
  simp only [halfStep, northDirection, Species.cell, cyclicPrev_two, twoCellNorth]

/-- B10.9c: on the 2-row torus the north half-step is an involution. -/
theorem halfStep_north_two_involutive (s : Config (Position w 2)) :
    halfStep (northDirection w 2 (by decide)) .north
      (halfStep (northDirection w 2 (by decide)) .north s) = s := by
  funext ⟨x, y⟩
  rw [halfStep_north_two, halfStep_north_two, halfStep_north_two, cyclicNext_two_twice,
    twoCellNorth_involutive]

end BML
