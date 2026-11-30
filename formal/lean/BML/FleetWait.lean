import BML.TrafficWork
import BML.FiniteCycle

/-!
# Bounded waiting for robot fleets on cyclic graphs

`TrafficWork` proves focal waiting bounds from two premises: a work ledger and
`BlockProgress`. Its concrete instance uses a per-cell height that must strictly
decrease on every legal hop, so the region must be acyclic, and it leaves
`BlockProgress` as an explicit controller premise.

This file removes both restrictions for a fleet kernel on an arbitrary finite
directed cell graph, cycles included.

* **Work on cycles.** Work is indexed by tag: each robot `r` carries a goal
  distance `dist r`. A hop must decrease the hopping robot's own distance. Two
  robots may traverse a cycle in opposite senses of progress, so no global cell
  height exists, yet every hop or exit spends at least one unit of the sum
  `Σ (dist + 1)` over robots on the grid.
* **Progress from occupancy.** Vacancy is read at the start of the step (CLASSIC).
  If occupied cells admit a rank that increases along every graph edge between
  them, which holds iff the occupied subgraph is acyclic, then some present robot
  can act: it is at its goal or has a vacant descending option. A work-conserving
  step therefore moves somebody, which is `BlockProgress` with block length `1`.

`fleet_wait` (Theorem W) combines the two with `Focal.quota_wait`. The acyclicity
premise is per state. The admission rule that maintains it, for example a
population cap below the girth of each strongly connected component, is a separate
controller obligation; `checkRank` certifies it on any recorded state.
-/
namespace BML.FleetWait

open TrafficWork

/-- A fleet on a finite directed graph. Each tag has a goal distance whose every
positive value has a strictly descending graph neighbour. -/
structure Fleet (cells cars : Nat) where
  adj : Fin cells → Fin cells → Bool
  dist : Fin cars → Fin cells → Nat
  descent : ∀ r c, 0 < dist r c → ∃ c', adj c c' = true ∧ dist r c' < dist r c

/-- Tag positions; `none` is off the grid (not yet admitted, or exited). -/
abbrev Pos (cells cars : Nat) := Fin cars → Option (Fin cells)

variable {cells cars : Nat}

/-- No tag occupies `c` at the start of the step. -/
def Vacant (p : Pos cells cars) (c : Fin cells) : Prop := ∀ r, p r ≠ some c

/-- One tag's legal transition when cells satisfying `room` may be entered,
judged at the start of the step (CLASSIC). -/
inductive MoveIn (F : Fleet cells cars) (D : Nat) (p : Pos cells cars)
    (room : Fin cells → Prop) (r : Fin cars) : Option (Fin cells) → Prop
  | stay : MoveIn F D p room r (p r)
  | hop {c c' : Fin cells} : p r = some c → F.adj c c' = true → F.dist r c' < F.dist r c →
      room c' → MoveIn F D p room r (some c')
  | exit {c : Fin cells} : p r = some c → F.dist r c = 0 → MoveIn F D p room r none
  | admit {c' : Fin cells} : p r = none → F.dist r c' ≤ D → room c' →
      MoveIn F D p room r (some c')

/-- Unit-capacity cells: a cell may be entered only if it is vacant. -/
abbrev Move (F : Fleet cells cars) (D : Nat) (p : Pos cells cars) (r : Fin cars) :=
  MoveIn F D p (Vacant p) r

/-- A present tag that is at its goal, or has a vacant descending option. -/
def CanAct (F : Fleet cells cars) (p : Pos cells cars) (r : Fin cars) : Prop :=
  ∃ c, p r = some c ∧
    (F.dist r c = 0 ∨ ∃ c', F.adj c c' = true ∧ F.dist r c' < F.dist r c ∧ Vacant p c')

/-- A present tag changed position: a hop or an exit. -/
def Moved (p p' : Pos cells cars) (r : Fin cars) : Prop :=
  (p r).isSome = true ∧ p' r ≠ p r

/-- An accepted fleet step. `conserving` is the scheduler obligation: when some
tag can act, some tag does. Oldest-first claim resolution satisfies it. -/
structure Step (F : Fleet cells cars) (D : Nat) (p p' : Pos cells cars) : Prop where
  legal : ∀ r, Move F D p r (p' r)
  exclusive : ∀ r r' c, p' r = some c → p' r' = some c → r = r'
  conserving : (∃ r, CanAct F p r) → ∃ r, Moved p p' r

/-! ## Work accounting -/

def moveC (before after : Option (Fin cells)) : Nat :=
  if before.isSome = true ∧ after ≠ before then 1 else 0

def admitC (before after : Option (Fin cells)) : Nat :=
  if before = none ∧ after.isSome = true then 1 else 0

def work (F : Fleet cells cars) (r : Fin cars) : Option (Fin cells) → Nat
  | none => 0
  | some c => F.dist r c + 1

def potential (F : Fleet cells cars) (p : Pos cells cars) : Nat :=
  sumOn cars fun r => work F r (p r)

def movements (p p' : Pos cells cars) : Nat := sumOn cars fun r => moveC (p r) (p' r)

def admissions (p p' : Pos cells cars) : Nat := sumOn cars fun r => admitC (p r) (p' r)

/-- Per-tag work law: a hop or exit spends a unit, an admission injects at most
`D + 1`. Nothing here refers to a cell height, so cycles are allowed. -/
theorem tag_work (F : Fleet cells cars) (D : Nat) (p : Pos cells cars)
    {room : Fin cells → Prop} (r : Fin cars)
    {q : Option (Fin cells)} (m : MoveIn F D p room r q) :
    work F r q + moveC (p r) q ≤ work F r (p r) + (D + 1) * admitC (p r) q := by
  cases m with
  | stay => simp [moveC]
  | @hop c c' h _ lt _ =>
    have ne : c' ≠ c := fun e => by subst e; omega
    rw [h]; simp [work, moveC, admitC, ne]; omega
  | @exit c h _ => rw [h]; simp [work, moveC, admitC]
  | @admit c' h le _ => rw [h]; simp [work, moveC, admitC]; omega

theorem list_sum_le {α : Type} (L : List α) (a b c e : α → Nat) (K : Nat)
    (each : ∀ k ∈ L, a k + b k ≤ c k + K * e k) :
    (L.map a).sum + (L.map b).sum ≤ (L.map c).sum + K * (L.map e).sum := by
  induction L with
  | nil => simp
  | cons k rest ih =>
    have here := each k (List.mem_cons_self ..)
    have later := ih fun j hj => each j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

theorem list_sum_zero {α : Type} (L : List α) (f : α → Nat)
    (zero : ∀ k ∈ L, f k = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => simp
  | cons k rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [zero k (List.mem_cons_self ..), ih fun j hj => zero j (List.mem_cons_of_mem _ hj)]

/-- The work law of one step, for any entry rule `room`. -/
theorem step_work_in (F : Fleet cells cars) (D : Nat) {p p' : Pos cells cars}
    {room : Fin cells → Prop} (legal : ∀ r, MoveIn F D p room r (p' r)) :
    potential F p' + movements p p' ≤ potential F p + (D + 1) * admissions p p' :=
  list_sum_le _ _ _ _ _ _ fun r _ => tag_work F D p r (legal r)

theorem step_work (F : Fleet cells cars) (D : Nat) {p p' : Pos cells cars}
    (s : Step F D p p') :
    potential F p' + movements p p' ≤ potential F p + (D + 1) * admissions p p' :=
  step_work_in F D s.legal

/-! ## Progress from acyclic occupancy -/

/-- A rank that strictly increases along every **wait-for edge**: from an occupied
cell to an occupied cell that is a descending option of the robot standing at the
first. It exists iff the wait-for graph is acyclic. Edges that no present robot
wants are unconstrained, so two-way aisles carrying robots in one direction pass. -/
def RankCert (F : Fleet cells cars) (p : Pos cells cars) (rank : Fin cells → Nat) : Prop :=
  ∀ r r' c c', p r = some c → p r' = some c' → F.adj c c' = true →
    F.dist r c' < F.dist r c → rank c < rank c'

/-- **Stall lemma.** With acyclic occupancy, a nonempty fleet always has a tag
that can act: no robot set can block itself without an occupied cycle. -/
theorem some_canAct (F : Fleet cells cars) (p : Pos cells cars) (rank : Fin cells → Nat)
    (cert : RankCert F p rank) {r0 : Fin cars} {c0 : Fin cells} (h0 : p r0 = some c0) :
    ∃ r, CanAct F p r := by
  apply Classical.byContradiction
  intro stuck
  have up : ∀ r c, p r = some c → ∃ r' c', p r' = some c' ∧ rank c < rank c' := by
    intro r c hc
    have hd : 0 < F.dist r c :=
      Nat.pos_of_ne_zero fun z => stuck ⟨r, c, hc, Or.inl z⟩
    obtain ⟨c', ha, hlt⟩ := F.descent r c hd
    have occupied : ∃ r', p r' = some c' :=
      Classical.byContradiction fun none =>
        stuck ⟨r, c, hc, Or.inr ⟨c', ha, hlt, fun r' e => none ⟨r', e⟩⟩⟩
    obtain ⟨r', e⟩ := occupied
    exact ⟨r', c', e, cert r r' c c' hc e ha hlt⟩
  have climb : ∀ k, ∃ r c, p r = some c ∧ k ≤ rank c := by
    intro k
    induction k with
    | zero => exact ⟨r0, c0, h0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨r, c, hc, hk⟩ := ih
      obtain ⟨r', c', e, lt⟩ := up r c hc
      exact ⟨r', c', e, by omega⟩
  obtain ⟨_, c, _, hk⟩ := climb (sumOn cells rank + 1)
  have bound := sumOn_term_le rank c
  omega

/-- The progress premise used below: a nonempty fleet has a tag that can act. -/
def NoStall (F : Fleet cells cars) (p : Pos cells cars) : Prop :=
  (∃ r c, p r = some c) → ∃ r, CanAct F p r

theorem noStall_of_rank (F : Fleet cells cars) (p : Pos cells cars) (rank : Fin cells → Nat)
    (cert : RankCert F p rank) : NoStall F p :=
  fun ⟨_, _, h0⟩ => some_canAct F p rank cert h0

/-- Every closed walk of the graph has length at least `g`. -/
def GirthAtLeast (F : Fleet cells cars) (g : Nat) : Prop :=
  ∀ (w : Nat → Fin cells) (k : Nat), 0 < k → w k = w 0 →
    (∀ i < k, F.adj (w i) (w (i + 1)) = true) → g ≤ k

/-- Tags currently on the grid. -/
def present (p : Pos cells cars) : List (Fin cars) :=
  (List.finRange cars).filter fun r => (p r).isSome

def population (p : Pos cells cars) : Nat := (present p).length

/-- **Girth cap.** Fewer robots than the shortest closed walk cannot stall:
following blocked robots to the occupants of their descending options would
close a walk through at most `population` robots. -/
theorem noStall_of_girth (F : Fleet cells cars) (p : Pos cells cars) (g : Nat)
    (girth : GirthAtLeast F g) (cap : population p < g) : NoStall F p := by
  rintro ⟨r0, c0, h0⟩
  apply Classical.byContradiction
  intro stuck
  have succ : ∀ r : Fin cars, ∃ r' : Fin cars, ∀ c, p r = some c →
      ∃ c', p r' = some c' ∧ F.adj c c' = true := by
    intro r
    cases hr : p r with
    | none => exact ⟨r, fun c h => nomatch h⟩
    | some c =>
      have hd : 0 < F.dist r c :=
        Nat.pos_of_ne_zero fun z => stuck ⟨r, c, hr, Or.inl z⟩
      obtain ⟨c', ha, hlt⟩ := F.descent r c hd
      have occupied : ∃ r', p r' = some c' :=
        Classical.byContradiction fun none =>
          stuck ⟨r, c, hr, Or.inr ⟨c', ha, hlt, fun r' e => none ⟨r', e⟩⟩⟩
      obtain ⟨r', e⟩ := occupied
      exact ⟨r', fun d hd => ⟨c', e, by cases hd; exact ha⟩⟩
  let σ : Fin cars → Fin cars := fun r => Classical.choose (succ r)
  have spec : ∀ r c, p r = some c → ∃ c', p (σ r) = some c' ∧ F.adj c c' = true :=
    fun r => Classical.choose_spec (succ r)
  let w : Nat → Fin cells := fun t => (p (iterate σ t r0)).getD c0
  have onGrid : ∀ t, p (iterate σ t r0) = some (w t) := by
    intro t
    induction t with
    | zero => simp [w, iterate, h0]
    | succ t ih =>
      obtain ⟨c', e, _⟩ := spec _ _ ih
      simp only [w, iterate] at e ⊢
      rw [e]; rfl
  have step : ∀ t, F.adj (w t) (w (t + 1)) = true := by
    intro t
    obtain ⟨c', e, ha⟩ := spec _ _ (onGrid t)
    have same : c' = w (t + 1) := by
      have := onGrid (t + 1)
      simp only [iterate] at this
      rw [e] at this; exact Option.some.inj this
    rw [← same]; exact ha
  have members : ∀ t ≤ (present p).length, iterate σ t r0 ∈ present p := by
    intro t _
    simp [present, onGrid t]
  obtain ⟨i, j, hij, hj, same⟩ := orbit_prefix_repeats σ (present p) r0 members
  have closes : w j = w i := by
    have a := onGrid i; have b := onGrid j
    rw [same] at a; rw [a] at b; exact (Option.some.inj b).symm
  have long := girth (fun t => w (i + t)) (j - i) (by omega)
    (by simp only [Nat.add_sub_cancel' (Nat.le_of_lt hij), Nat.add_zero]; exact closes)
    (fun t _ => by simpa [Nat.add_assoc] using step (i + t))
  unfold population at cap
  omega

theorem present_of_potential (F : Fleet cells cars) (p : Pos cells cars)
    (positive : 0 < potential F p) : ∃ r c, p r = some c := by
  apply Classical.byContradiction
  intro empty
  have zero : potential F p = 0 :=
    list_sum_zero _ _ fun r _ => by
      cases h : p r with
      | none => rfl
      | some c => exact absurd ⟨r, c, h⟩ empty
  omega

theorem moved_counts {p p' : Pos cells cars} {r : Fin cars} (m : Moved p p' r) :
    0 < movements p p' := by
  have one : moveC (p r) (p' r) = 1 := by simp [moveC, m.1, m.2]
  have le := sumOn_term_le (fun k => moveC (p k) (p' k)) r
  simp only [one] at le
  exact le

/-! ## Runs, the ledger and Theorem W -/

/-- What the deadline needs from any fleet kernel: the per-step work law, and a
move in every step that starts with a robot on the grid. -/
structure WorkRun (F : Fleet cells cars) (D : Nat) where
  pos : Nat → Pos cells cars
  work : ∀ t, potential F (pos (t + 1)) + movements (pos t) (pos (t + 1)) ≤
    potential F (pos t) + (D + 1) * admissions (pos t) (pos (t + 1))
  progress : ∀ t, (∃ r c, pos t r = some c) → ∃ r, Moved (pos t) (pos (t + 1)) r

variable {F : Fleet cells cars} {D : Nat}

/-- The run's work ledger, with admission cost `D + 1`. -/
def WorkRun.ledger (run : WorkRun F D) : Ledger (D + 1) where
  potential t := potential F (run.pos t)
  movements t := movements (run.pos t) (run.pos (t + 1))
  admissions t := admissions (run.pos t) (run.pos (t + 1))
  step := run.work

/-- `BlockProgress` with block length one. -/
theorem WorkRun.blockProgress (run : WorkRun F D) (horizon : Nat) :
    BlockProgress run.ledger.potential run.ledger.events horizon 1 := by
  intro start _ positive
  have here : 0 < potential F (run.pos start) := by
    have h := positive 0 (by omega)
    simp only [Nat.add_zero] at h
    exact h
  obtain ⟨r, m⟩ := run.progress start (present_of_potential F _ here)
  refine ⟨0, by omega, ?_⟩
  have := moved_counts m
  simp only [Nat.add_zero, Ledger.events]
  change 0 < movements (run.pos start) (run.pos (start + 1)) + _
  omega

/-- The focal interface of `TrafficWork` for one tag. -/
def WorkRun.focal (run : WorkRun F D) (r0 : Fin cars) : Focal run.ledger (Fin cells) where
  position t := run.pos t r0
  height c := F.dist r0 c + 1
  moved t := Moved (run.pos t) (run.pos (t + 1)) r0
  recorded _ m := moved_counts m
  stays t c h still := by
    apply Classical.byContradiction
    intro ne
    exact still ⟨by simp [h], by rw [h]; exact ne⟩
  contributes t c h := by
    have le := sumOn_term_le (fun r => BML.FleetWait.work F r (run.pos t r)) r0
    simp only [h, BML.FleetWait.work] at le
    exact le

/-- The certified deadline of Theorem W. -/
def fleetBound (F : Fleet cells cars) (D : Nat) (p : Pos cells cars) (r0 : Fin cars)
    (c : Fin cells) (quota : Nat) : Nat :=
  waitBound 1 (potential F p) (F.dist r0 c + 1) (D + 1) quota

/-- The deadline for any kernel that supplies a `WorkRun`. -/
theorem WorkRun.wait (run : WorkRun F D) (r0 : Fin cars) (start quota : Nat) (c : Fin cells)
    (present : run.pos start r0 = some c)
    (admitted : count run.ledger.admissions start
      (fleetBound F D (run.pos start) r0 c quota) ≤ quota) :
    ∃ i < fleetBound F D (run.pos start) r0 c quota,
      Moved (run.pos (start + i)) (run.pos (start + i + 1)) r0 :=
  (run.focal r0).quota_wait start 1 (start + fleetBound F D (run.pos start) r0 c quota)
    quota c present (Nat.succ_pos _) (run.blockProgress _) (Nat.le_refl _) admitted

/-- An infinite run of accepted unit-capacity fleet steps. -/
structure Run (F : Fleet cells cars) (D : Nat) where
  pos : Nat → Pos cells cars
  step : ∀ t, Step F D (pos t) (pos (t + 1))

/-- The run's work ledger, with admission cost `D + 1`. -/
def Run.ledger (run : Run F D) : Ledger (D + 1) where
  potential t := potential F (run.pos t)
  movements t := movements (run.pos t) (run.pos (t + 1))
  admissions t := admissions (run.pos t) (run.pos (t + 1))
  step t := step_work F D (run.step t)

/-- A unit-capacity run without stalls is a `WorkRun`. -/
def Run.toWorkRun (run : Run F D) (noStall : ∀ t, NoStall F (run.pos t)) : WorkRun F D where
  pos := run.pos
  work t := step_work F D (run.step t)
  progress t present := (run.step t).conserving (noStall t present)

/-- `BlockProgress` with block length one, derived rather than assumed: no stall
at any state and a work-conserving scheduler. -/
theorem Run.blockProgress (run : Run F D) (noStall : ∀ t, NoStall F (run.pos t))
    (horizon : Nat) :
    BlockProgress run.ledger.potential run.ledger.events horizon 1 :=
  (run.toWorkRun noStall).blockProgress horizon

/-- **Theorem W.** On any finite directed graph, cycles included: if no state
stalls, every step is legal and work-conserving, and at most `quota` admissions
occur in the window, then a present robot moves (hops toward its goal or exits
there) within `Φ(start) − (dist + 1) + (D + 2)·quota + 1` steps. -/
theorem fleet_wait (run : Run F D) (noStall : ∀ t, NoStall F (run.pos t))
    (r0 : Fin cars) (start quota : Nat)
    (c : Fin cells) (present : run.pos start r0 = some c)
    (admitted : count run.ledger.admissions start
      (fleetBound F D (run.pos start) r0 c quota) ≤ quota) :
    ∃ i < fleetBound F D (run.pos start) r0 c quota,
      Moved (run.pos (start + i)) (run.pos (start + i + 1)) r0 :=
  (run.toWorkRun noStall).wait r0 start quota c present admitted

/-- With no admissions, every robot moves within `Φ(start)` steps. -/
theorem fleet_wait_closed (run : Run F D) (noStall : ∀ t, NoStall F (run.pos t))
    (r0 : Fin cars) (start : Nat)
    (c : Fin cells) (present : run.pos start r0 = some c)
    (closed : count run.ledger.admissions start
      (fleetBound F D (run.pos start) r0 c 0) ≤ 0) :
    ∃ i < potential F (run.pos start) - (F.dist r0 c + 1) + 1,
      Moved (run.pos (start + i)) (run.pos (start + i + 1)) r0 := by
  have := fleet_wait run noStall r0 start 0 c present closed
  simpa [fleetBound, waitBound] using this

/-! ## Admission gating maintains the girth cap -/

def presentC (o : Option (Fin cells)) : Nat := if o.isSome = true then 1 else 0

private theorem tag_population (F : Fleet cells cars) (D : Nat) (p : Pos cells cars)
    {room : Fin cells → Prop} (r : Fin cars) {q : Option (Fin cells)}
    (m : MoveIn F D p room r q) :
    presentC q + 0 ≤ presentC (p r) + 1 * admitC (p r) q := by
  cases m with
  | stay => simp
  | @hop c c' h _ _ _ => rw [h]; simp [presentC, admitC]
  | @exit c h _ => rw [h]; simp [presentC, admitC]
  | @admit c' h _ _ => rw [h]; simp [presentC, admitC]

theorem length_filter_eq {α : Type} (L : List α) (b : α → Bool) :
    (L.filter b).length = (L.map fun x => if b x = true then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => by_cases hb : b x = true <;> simp [hb, ih] <;> omega

theorem population_eq (p : Pos cells cars) :
    population p = sumOn cars fun r => presentC (p r) := by
  simp only [population, present, sumOn, presentC]
  exact length_filter_eq _ _

/-- Hops and exits never raise the population, for any entry rule. -/
theorem population_step_in (F : Fleet cells cars) (D : Nat) {p p' : Pos cells cars}
    {room : Fin cells → Prop} (legal : ∀ r, MoveIn F D p room r (p' r)) :
    population p' ≤ population p + admissions p p' := by
  have sum := list_sum_le (List.finRange cars) (fun r => presentC (p' r)) (fun _ => 0)
    (fun r => presentC (p r)) (fun r => admitC (p r) (p' r)) 1
    (fun r _ => tag_population F D p r (legal r))
  have zero : ((List.finRange cars).map fun (_ : Fin cars) => 0).sum = 0 :=
    list_sum_zero _ _ fun _ _ => rfl
  rw [zero, Nat.add_zero, Nat.one_mul] at sum
  rw [population_eq, population_eq]
  exact sum

theorem population_step (F : Fleet cells cars) (D : Nat) {p p' : Pos cells cars}
    (s : Step F D p p') : population p' ≤ population p + admissions p p' :=
  population_step_in F D s.legal

/-- An admission gate: a step may admit only while the population stays below `g`. -/
def Gated (g : Nat) (p p' : Pos cells cars) : Prop := population p + admissions p p' < g

theorem Run.capped (run : Run F D) (g : Nat) (initial : population (run.pos 0) < g)
    (gate : ∀ t, Gated g (run.pos t) (run.pos (t + 1))) :
    ∀ t, population (run.pos t) < g
  | 0 => initial
  | t + 1 => Nat.lt_of_le_of_lt (population_step F D (run.step t)) (gate t)

/-- **Theorem W, gated form.** On a graph whose closed walks all have length at
least `g`, a fleet admitted only while its population stays below `g` gives
every present robot a move within the certified deadline. No per-state
certificate is needed: the gate alone maintains the premise. -/
theorem fleet_wait_gated (run : Run F D) (g : Nat) (girth : GirthAtLeast F g)
    (initial : population (run.pos 0) < g) (gate : ∀ t, Gated g (run.pos t) (run.pos (t + 1)))
    (r0 : Fin cars) (start quota : Nat) (c : Fin cells) (present : run.pos start r0 = some c)
    (admitted : count run.ledger.admissions start
      (fleetBound F D (run.pos start) r0 c quota) ≤ quota) :
    ∃ i < fleetBound F D (run.pos start) r0 c quota,
      Moved (run.pos (start + i)) (run.pos (start + i + 1)) r0 :=
  fleet_wait run (fun t => noStall_of_girth F _ g girth (run.capped g initial gate t))
    r0 start quota c present admitted

/-! ## The scheduler obligation is satisfiable -/

/-- No two tags share a cell. -/
def Exclusive (p : Pos cells cars) : Prop := ∀ r r' c, p r = some c → p r' = some c → r = r'

/-- Move one tag to `target` and keep every other tag in place. -/
def single (p : Pos cells cars) (r : Fin cars) (target : Option (Fin cells)) : Pos cells cars :=
  fun k => if k = r then target else p k

theorem single_exit_step (F : Fleet cells cars) (D : Nat) (p : Pos cells cars)
    (excl : Exclusive p) {r : Fin cars} {c : Fin cells} (hc : p r = some c)
    (z : F.dist r c = 0) : Step F D p (single p r none) where
  legal k := by
    by_cases hk : k = r
    · subst hk; simp only [single, ite_true]; exact .exit hc z
    · simp only [single, hk, ite_false]; exact .stay
  exclusive k k' x h1 h2 := by
    by_cases a : k = r
    · simp [single, a] at h1
    by_cases b : k' = r
    · simp [single, b] at h2
    simp only [single, a, b, ite_false] at h1 h2
    exact excl k k' x h1 h2
  conserving _ := ⟨r, by simp [hc], by simp [single, hc]⟩

theorem single_hop_step (F : Fleet cells cars) (D : Nat) (p : Pos cells cars)
    (excl : Exclusive p) {r : Fin cars} {c c' : Fin cells} (hc : p r = some c)
    (ha : F.adj c c' = true) (hlt : F.dist r c' < F.dist r c) (vac : Vacant p c') :
    Step F D p (single p r (some c')) where
  legal k := by
    by_cases hk : k = r
    · subst hk; simp only [single, ite_true]; exact .hop hc ha hlt vac
    · simp only [single, hk, ite_false]; exact .stay
  exclusive k k' x h1 h2 := by
    by_cases a : k = r <;> by_cases b : k' = r
    · exact a.trans b.symm
    · simp only [single, a, b, ite_true, ite_false] at h1 h2
      exact absurd (h1 ▸ h2) (vac k')
    · simp only [single, a, b, ite_true, ite_false] at h1 h2
      exact absurd (h2 ▸ h1) (vac k)
    · simp only [single, a, b, ite_false] at h1 h2
      exact excl k k' x h1 h2
  conserving _ := by
    have ne : c' ≠ c := fun e => by subst e; omega
    refine ⟨r, by simp [hc], ?_⟩
    simp only [single, ite_true, hc]
    intro e; exact ne (Option.some.inj e)

/-- From any exclusive state in which some tag can act, letting that tag act
alone is an accepted, work-conserving step. A parallel scheduler such as
oldest-first claim resolution may move more tags; this shows that the `Step`
premise of Theorem W never asks for the impossible. -/
theorem exists_step (F : Fleet cells cars) (D : Nat) (p : Pos cells cars)
    (excl : Exclusive p) {r : Fin cars} (act : CanAct F p r) : ∃ p', Step F D p p' := by
  obtain ⟨c, hc, z | ⟨c', ha, hlt, vac⟩⟩ := act
  · exact ⟨_, single_exit_step F D p excl hc z⟩
  · exact ⟨_, single_hop_step F D p excl hc ha hlt vac⟩

/-! ## Executable occupancy certificate -/

/-- Checks a rank certificate on a recorded state. -/
def checkRank (F : Fleet cells cars) (p : Pos cells cars) (rank : Fin cells → Nat) : Bool :=
  (List.finRange cars).all fun r => (List.finRange cars).all fun r' =>
    match p r, p r' with
    | some c, some c' =>
      !F.adj c c' || !decide (F.dist r c' < F.dist r c) || decide (rank c < rank c')
    | _, _ => true

theorem checkRank_sound {F : Fleet cells cars} {p : Pos cells cars} {rank : Fin cells → Nat}
    (accepted : checkRank F p rank = true) : RankCert F p rank := by
  intro r r' c c' hc hc' ha hlt
  have row := List.all_eq_true.mp accepted r (List.mem_finRange r)
  have entry := List.all_eq_true.mp row r' (List.mem_finRange r')
  simp only [hc, hc', ha, hlt, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at entry
  exact entry

end BML.FleetWait
