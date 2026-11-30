import BML.FleetWait

/-!
# Theorem W with stack heights, and variable against single height

Aisle positions are vertical stacks. Position `c` holds up to `κ c` units, its stack
height: a single-height design has `κ ≡ H`, a variable design `κ = h`, and a vertical
offload stack of height `b c` next to `c` raises it to `h c + b c`. A unit may enter a
position whose stack has room at the start of the step (CLASSIC).

* `noStall_of_stackGirth`: if every simple cycle holds at least `g` units in total,
  meaning `Σ κ` over its positions, and the population is below `g`, some unit can act.
  This is the Kundu–Akyildiz criterion with node capacities. A chain of blocked units
  runs through full positions. A minimal repetition gap makes it a simple cycle, whose
  units, at least its capacity, are at most the population.
* `fleet_wait_stacked`: Theorem W for stacked layouts under the admission gate.
* Comparison:
  - `stackGirth_mono`: raising stacks never lowers the threshold;
  - `stackGirth_uniform`: a single height `H` gives `H · girth`;
  - `stackGirth_absorb`: variable heights with offload stacks absorbing every shortfall
    (`H ≤ h + b`) are at least as safe as the single height `H`;
  - `cycle_deficit`: without offload, a cycle loses at most its total shortfall
    `Σ (H − h)`.
-/
namespace BML.FleetWait

open TrafficWork

variable {cells cars : Nat}

/-- Units of `R` standing at `c`. -/
def occIn (R : List (Fin cars)) (p : Pos cells cars) (c : Fin cells) : Nat :=
  (R.filter fun r => p r == some c).length

/-- Units standing at `c`. -/
def occ (p : Pos cells cars) (c : Fin cells) : Nat := occIn (List.finRange cars) p c

/-- The stack at `c` has room. -/
def Room (κ : Fin cells → Nat) (p : Pos cells cars) (c : Fin cells) : Prop := occ p c < κ c

/-! ## Counting units over distinct positions -/

theorem list_sum_mono {α : Type} (L : List α) (f g : α → Nat) (le : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have := le x (List.mem_cons_self ..)
    have := ih fun y hy => le y (List.mem_cons_of_mem _ hy)
    omega

theorem list_sum_const {α : Type} (L : List α) (k : Nat) :
    (L.map fun _ => k).sum = k * L.length := by
  induction L with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; rw [Nat.mul_succ]; omega

theorem list_sum_add {α : Type} (L : List α) (f g : α → Nat) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- A unit stands at no more than one of several distinct positions. -/
private theorem indicator_le (p : Pos cells cars) (r : Fin cars) (cs : List (Fin cells))
    (nd : cs.Nodup) :
    (cs.map fun c => if p r = some c then 1 else 0).sum ≤ if (p r).isSome then 1 else 0 := by
  cases h : p r with
  | none => simp [list_sum_zero]
  | some d =>
    simp only [Option.isSome_some, ite_true, Option.some.injEq]
    induction cs with
    | nil => simp
    | cons x rest ih =>
      have ⟨notin, nd'⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons, List.sum_cons]
      by_cases hx : d = x
      · subst hx
        rw [list_sum_zero rest _ fun c hc => by
          have : d ≠ c := fun e => notin (e ▸ hc)
          simp [this]]
        simp
      · have := ih nd'
        simp [hx]; omega

/-- Units summed over pairwise distinct positions are at most the population. -/
theorem sum_occIn_le (p : Pos cells cars) (cs : List (Fin cells)) (nd : cs.Nodup)
    (R : List (Fin cars)) :
    (cs.map (occIn R p)).sum ≤ (R.filter fun r => (p r).isSome).length := by
  induction R with
  | nil => exact Nat.le_of_eq (list_sum_zero _ _ fun _ _ => rfl)
  | cons r R ih =>
    have split : occIn (r :: R) p = fun c => occIn R p c + (if p r = some c then 1 else 0) := by
      funext c
      by_cases h : p r = some c <;> simp [occIn, h]
    have each := indicator_le p r cs nd
    rw [split, list_sum_add]
    have ih' : (cs.map fun c => occIn R p c).sum ≤ (R.filter fun r => (p r).isSome).length := ih
    cases hs : (p r).isSome <;> simp [hs] at each ⊢ <;> omega

theorem sum_occ_le_population (p : Pos cells cars) (cs : List (Fin cells)) (nd : cs.Nodup) :
    (cs.map (occ p)).sum ≤ population p :=
  sum_occIn_le p cs nd (List.finRange cars)

/-! ## The stall lemma for stacks -/

/-- A present unit at its goal, or with a descending option whose stack has room. -/
def CanActStack (F : Fleet cells cars) (κ : Fin cells → Nat) (p : Pos cells cars)
    (r : Fin cars) : Prop :=
  ∃ c, p r = some c ∧
    (F.dist r c = 0 ∨ ∃ c', F.adj c c' = true ∧ F.dist r c' < F.dist r c ∧ Room κ p c')

def NoStallStack (F : Fleet cells cars) (κ : Fin cells → Nat) (p : Pos cells cars) : Prop :=
  (∃ r c, p r = some c) → ∃ r, CanActStack F κ p r

/-- Every simple cycle `w 0, …, w (k−1)` (pairwise distinct, consecutive adjacent,
closing up) has total stack capacity at least `g`. With `κ ≡ 1` this says every simple
cycle has at least `g` positions. -/
def StackGirth (F : Fleet cells cars) (κ : Fin cells → Nat) (g : Nat) : Prop :=
  ∀ (w : Nat → Fin cells) (k : Nat), 0 < k → w k = w 0 →
    (∀ i < k, F.adj (w i) (w (i + 1)) = true) → (∀ i j, i < j → j < k → w i ≠ w j) →
    g ≤ ((List.range k).map fun i => κ (w i)).sum

/-- **Stall lemma for stacks.** Fewer units than the least capacity of a simple cycle,
with every stack at least one high, cannot stall. -/
theorem noStall_of_stackGirth (F : Fleet cells cars) (κ : Fin cells → Nat) (g : Nat)
    (girth : StackGirth F κ g) (pos : ∀ c, 0 < κ c) (p : Pos cells cars)
    (cap : population p < g) : NoStallStack F κ p := by
  rintro ⟨r0, c0, h0⟩
  apply Classical.byContradiction
  intro stuck
  have next : ∀ c : Fin cells, ∃ c' : Fin cells,
      (∃ r, p r = some c) → F.adj c c' = true ∧ κ c' ≤ occ p c' := by
    intro c
    by_cases hocc : ∃ r, p r = some c
    · obtain ⟨r, hr⟩ := hocc
      have hd : 0 < F.dist r c := Nat.pos_of_ne_zero fun z => stuck ⟨r, c, hr, Or.inl z⟩
      obtain ⟨c', ha, hlt⟩ := F.descent r c hd
      exact ⟨c', fun _ => ⟨ha, Nat.le_of_not_gt fun room =>
        stuck ⟨r, c, hr, Or.inr ⟨c', ha, hlt, room⟩⟩⟩⟩
    · exact ⟨c, fun h => absurd h hocc⟩
  let τ : Fin cells → Fin cells := fun c => Classical.choose (next c)
  have spec := fun c => Classical.choose_spec (next c)
  have occupied : ∀ c, 0 < occ p c → ∃ r, p r = some c := by
    intro c h
    obtain ⟨r, mem⟩ := List.exists_mem_of_length_pos h
    exact ⟨r, by simpa using (List.mem_filter.mp mem).2⟩
  let u : Nat → Fin cells := fun t => iterate τ t c0
  have occ_u : ∀ t, ∃ r, p r = some (u t) := by
    intro t
    induction t with
    | zero => exact ⟨r0, h0⟩
    | succ t ih => exact occupied _ (Nat.lt_of_lt_of_le (pos _) (spec _ ih).2)
  have adj_u : ∀ t, F.adj (u t) (u (t + 1)) = true := fun t => (spec _ (occ_u t)).1
  have full_u : ∀ t, κ (u (t + 1)) ≤ occ p (u (t + 1)) := fun t => (spec _ (occ_u t)).2
  obtain ⟨i, j, hij, _, same⟩ :=
    orbit_prefix_repeats τ (List.finRange cells) c0 (fun _ _ => List.mem_finRange _)
  -- A minimal repetition gap is a simple cycle.
  obtain ⟨d, ⟨dpos, a, ha⟩, _, least⟩ :=
    exists_minimum_le (fun d => 0 < d ∧ ∃ a, u a = u (a + d)) (j - i)
      ⟨by omega, i, by
        show iterate τ i c0 = iterate τ (i + (j - i)) c0
        rw [Nat.add_sub_cancel' (Nat.le_of_lt hij)]; exact same⟩
  have distinct : ∀ x y, x < y → y < d → u (a + x) ≠ u (a + y) := by
    intro x y hxy hyd e
    apply least (y - x) (by omega)
    refine ⟨by omega, a + x, ?_⟩
    rw [e]; congr 1; omega
  have full : ∀ s < d, κ (u (a + s)) ≤ occ p (u (a + s)) := by
    intro s _
    by_cases zero : a + s = 0
    · have e : u (a + s) = u (d - 1 + 1) := by
        have : a + s = a := by omega
        rw [this, ha]; congr 1; omega
      rw [e]; exact full_u (d - 1)
    · have e : a + s = (a + s - 1) + 1 := by omega
      rw [e]; exact full_u _
  have bound := girth (fun s => u (a + s)) d dpos (by simpa using ha.symm)
    (fun s _ => adj_u (a + s)) (fun x y hxy hyd => distinct x y hxy hyd)
  let cs := (List.range d).map fun s => u (a + s)
  have nd : cs.Nodup := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp_of_mem fun hx hy lt =>
      distinct _ _ lt (List.mem_range.mp hy)
  have units : ((List.range d).map fun s => κ (u (a + s))).sum ≤ (cs.map (occ p)).sum := by
    rw [List.map_map]
    exact list_sum_mono _ _ _ fun s hs => full s (List.mem_range.mp hs)
  have := sum_occ_le_population p cs nd
  omega

/-! ## Stacked runs and Theorem W -/

/-- An accepted stacked step: legal moves into stacks with room, capacity respected
afterwards, and work-conserving. -/
structure StackStep (F : Fleet cells cars) (D : Nat) (κ : Fin cells → Nat)
    (p p' : Pos cells cars) : Prop where
  legal : ∀ r, MoveIn F D p (Room κ p) r (p' r)
  capacity : ∀ c, occ p' c ≤ κ c
  conserving : (∃ r, CanActStack F κ p r) → ∃ r, Moved p p' r

structure StackRun (F : Fleet cells cars) (D : Nat) (κ : Fin cells → Nat) where
  pos : Nat → Pos cells cars
  step : ∀ t, StackStep F D κ (pos t) (pos (t + 1))

variable {F : Fleet cells cars} {D : Nat} {κ : Fin cells → Nat}

def StackRun.toWorkRun (run : StackRun F D κ) (noStall : ∀ t, NoStallStack F κ (run.pos t)) :
    WorkRun F D where
  pos := run.pos
  work t := step_work_in F D (run.step t).legal
  progress t present := (run.step t).conserving (noStall t present)

theorem StackRun.capped (run : StackRun F D κ) (g : Nat) (initial : population (run.pos 0) < g)
    (gate : ∀ t, Gated g (run.pos t) (run.pos (t + 1))) :
    ∀ t, population (run.pos t) < g
  | 0 => initial
  | t + 1 => Nat.lt_of_le_of_lt (population_step_in F D (run.step t).legal) (gate t)

/-- **Theorem W for stacked layouts.** If every simple cycle holds at least `g` units,
every stack is at least one high, and admissions keep the population below `g`, then a
present unit moves within the certified deadline. -/
theorem fleet_wait_stacked (run : StackRun F D κ) (g : Nat) (girth : StackGirth F κ g)
    (pos : ∀ c, 0 < κ c) (initial : population (run.pos 0) < g)
    (gate : ∀ t, Gated g (run.pos t) (run.pos (t + 1)))
    (r0 : Fin cars) (start quota : Nat) (c : Fin cells) (present : run.pos start r0 = some c)
    (admitted : count (fun t => admissions (run.pos t) (run.pos (t + 1))) start
      (fleetBound F D (run.pos start) r0 c quota) ≤ quota) :
    ∃ i < fleetBound F D (run.pos start) r0 c quota,
      Moved (run.pos (start + i)) (run.pos (start + i + 1)) r0 :=
  (run.toWorkRun fun t => noStall_of_stackGirth F κ g girth pos _ (run.capped g initial gate t)).wait
    r0 start quota c present admitted

/-! ## Variable against single stack height -/

/-- Raising any stack never lowers the cycle-capacity threshold. -/
theorem stackGirth_mono {κ κ' : Fin cells → Nat} {g : Nat} (girth : StackGirth F κ g)
    (le : ∀ c, κ c ≤ κ' c) : StackGirth F κ' g :=
  fun w k k0 close adj dist =>
    Nat.le_trans (girth w k k0 close adj dist) (list_sum_mono _ _ _ fun i _ => le (w i))

/-- A single stack height `H` on a layout whose simple cycles have at least `g0`
positions gives the threshold `H · g0`. -/
theorem stackGirth_uniform {g0 : Nat} (cells0 : StackGirth F (fun _ => 1) g0) (H : Nat) :
    StackGirth F (fun _ => H) (H * g0) := by
  intro w k k0 close adj dist
  have len := cells0 w k k0 close adj dist
  rw [list_sum_const, List.length_range] at len ⊢
  exact Nat.mul_le_mul_left H (by simpa using len)

/-- **Offload stacks absorb the difference.** Variable heights `h` with offload stacks
`b` such that `H ≤ h c + b c` everywhere are at least as safe as the single height `H`. -/
theorem stackGirth_absorb {g0 : Nat} (cells0 : StackGirth F (fun _ => 1) g0)
    (H : Nat) (h b : Fin cells → Nat) (absorb : ∀ c, H ≤ h c + b c) :
    StackGirth F (fun c => h c + b c) (H * g0) :=
  stackGirth_mono (stackGirth_uniform cells0 H) absorb

/-- **Cycle deficit.** Without offload, a cycle of `k` positions holds at least `H · k`
less its total shortfall `Σ (H − h)` (truncated per position). Offload stacks with
`Σ b ≥ Σ (H − h)` on every cycle restore the single-height threshold. -/
theorem cycle_deficit (H : Nat) (h : Fin cells → Nat) (w : Nat → Fin cells) (k : Nat) :
    H * k ≤ ((List.range k).map fun i => h (w i)).sum +
      ((List.range k).map fun i => H - h (w i)).sum := by
  have hk : H * k = ((List.range k).map fun _ => H).sum := by
    rw [list_sum_const, List.length_range]
  rw [hk, ← list_sum_add]
  exact list_sum_mono _ (fun _ => H) (fun i => h (w i) + (H - h (w i))) fun i _ => by omega

end BML.FleetWait
