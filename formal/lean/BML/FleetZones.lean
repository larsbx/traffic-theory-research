import BML.FleetWait

/-!
# Theorem W on arbitrary layouts: zones

`FleetWait` proves Theorem W under a single fleet-wide cap below the girth of the
whole layout. A two-way aisle anywhere makes that girth 2, so the global cap
admits one robot. This file replaces the global cap with **zones**.

A *zoning* partitions the cells and ranks the zones so that every edge between
two different zones climbs the rank. The zone graph is then acyclic. The strongly
connected components of the traffic-rule graph give the finest zoning; coarser
ones are allowed. Every closed walk stays inside one zone, so each zone needs
only its own cap: fewer robots than the shortest closed walk inside it.

* `noStall_of_zones`: per-zone caps imply `NoStall`, hence Theorem W
  (`fleet_wait_zoned`) whenever every state is capped.
* `gated_action`, `exists_gated_step`: the per-zone cap can be maintained. From
  any capped exclusive state with a robot present, one robot can make a legal,
  work-conserving move after which every zone is still below its cap. So a
  scheduler that refuses hops into full zones is never forced to stall.

A zone containing a two-way segment has internal girth 2 and cap 1. For
goal-independent admission this is tight: two robots facing each other across the
segment, each with its goal beyond the other, block each other.
-/
namespace BML.FleetWait

open TrafficWork

variable {cells cars : Nat}

/-- A partition of the cells into zones whose cross-zone edges climb a zone rank. -/
structure Zoning (F : Fleet cells cars) where
  zone : Fin cells → Nat
  level : Nat → Nat
  cross : ∀ u v, F.adj u v = true → zone u ≠ zone v → level (zone u) < level (zone v)

/-- Every closed walk inside zone `z` has length at least `g z`. -/
def ZoneGirth (F : Fleet cells cars) (Z : Zoning F) (g : Nat → Nat) : Prop :=
  ∀ (w : Nat → Fin cells) (k : Nat), 0 < k → w k = w 0 →
    (∀ i < k, F.adj (w i) (w (i + 1)) = true) → (∀ i ≤ k, Z.zone (w i) = Z.zone (w 0)) →
    g (Z.zone (w 0)) ≤ k

def inZone {F : Fleet cells cars} (Z : Zoning F) (z : Nat) : Option (Fin cells) → Bool
  | some c => Z.zone c == z
  | none => false

def zoneMembers {F : Fleet cells cars} (Z : Zoning F) (p : Pos cells cars) (z : Nat) :
    List (Fin cars) :=
  (List.finRange cars).filter fun r => inZone Z z (p r)

def zonePop {F : Fleet cells cars} (Z : Zoning F) (p : Pos cells cars) (z : Nat) : Nat :=
  (zoneMembers Z p z).length

/-- Every zone is strictly below its cap. -/
def Capped {F : Fleet cells cars} (Z : Zoning F) (g : Nat → Nat) (p : Pos cells cars) : Prop :=
  ∀ z, zonePop Z p z < g z

theorem mem_zoneMembers {F : Fleet cells cars} {Z : Zoning F} {p : Pos cells cars}
    {r : Fin cars} {c : Fin cells} (hc : p r = some c) : r ∈ zoneMembers Z p (Z.zone c) := by
  simp [zoneMembers, inZone, hc]

/-- **Zone chain lemma.** If every robot on the grid points to another robot that is
either its graph successor in the same zone or in a strictly higher zone, the caps
fail. The zone rank along the chain climbs finitely often; afterwards the chain is
a closed walk inside one zone through at most that zone's population of robots. -/
theorem zone_chain_absurd (F : Fleet cells cars) (Z : Zoning F) (g : Nat → Nat)
    (girth : ZoneGirth F Z g) (p : Pos cells cars) (cap : Capped Z g p)
    (succ : ∀ r c, p r = some c → ∃ r' c', p r' = some c' ∧
      ((F.adj c c' = true ∧ Z.zone c = Z.zone c') ∨ Z.level (Z.zone c) < Z.level (Z.zone c')))
    {r0 : Fin cars} {c0 : Fin cells} (h0 : p r0 = some c0) : False := by
  have total : ∀ r : Fin cars, ∃ r' : Fin cars, ∀ c, p r = some c → ∃ c', p r' = some c' ∧
      ((F.adj c c' = true ∧ Z.zone c = Z.zone c') ∨
        Z.level (Z.zone c) < Z.level (Z.zone c')) := by
    intro r
    cases hr : p r with
    | none => exact ⟨r, fun c h => nomatch h⟩
    | some c =>
      obtain ⟨r', c', e, rel⟩ := succ r c hr
      exact ⟨r', fun d hd => ⟨c', e, by cases hd; exact rel⟩⟩
  let σ : Fin cars → Fin cars := fun r => Classical.choose (total r)
  have spec := fun r => Classical.choose_spec (total r)
  let w : Nat → Fin cells := fun t => (p (iterate σ t r0)).getD c0
  have onGrid : ∀ t, p (iterate σ t r0) = some (w t) := by
    intro t
    induction t with
    | zero => simp [w, iterate, h0]
    | succ t ih =>
      obtain ⟨c', e, _⟩ := spec _ _ ih
      simp only [w, iterate] at e ⊢
      rw [e]; rfl
  have rel : ∀ t, (F.adj (w t) (w (t + 1)) = true ∧ Z.zone (w t) = Z.zone (w (t + 1))) ∨
      Z.level (Z.zone (w t)) < Z.level (Z.zone (w (t + 1))) := by
    intro t
    obtain ⟨c', e, h⟩ := spec _ _ (onGrid t)
    have same : c' = w (t + 1) := by
      have := onGrid (t + 1)
      simp only [iterate] at this
      rw [e] at this; exact Option.some.inj this
    rw [← same]; exact h
  -- The zone rank along the chain is monotone and bounded, so it settles.
  let f : Nat → Nat := fun t => Z.level (Z.zone (w t))
  have mono : ∀ t, f t ≤ f (t + 1) := fun t => by
    rcases rel t with ⟨_, hz⟩ | hl
    · simp only [f, hz]; exact Nat.le_refl _
    · exact Nat.le_of_lt hl
  let B := sumOn cells fun c => Z.level (Z.zone c)
  have bounded : ∀ t, f t ≤ B := fun t => sumOn_term_le (fun c => Z.level (Z.zone c)) (w t)
  obtain ⟨k, ⟨t0, ht0⟩, _, least⟩ :=
    exists_minimum_le (fun k => ∃ t, B - f t = k) (B - f 0) ⟨0, rfl⟩
  have up : ∀ s, f t0 ≤ f (t0 + s) := by
    intro s
    induction s with
    | zero => exact Nat.le_refl _
    | succ s ih => exact Nat.le_trans ih (mono (t0 + s))
  have flat : ∀ s, f (t0 + s) = f t0 := by
    intro s
    have low : k ≤ B - f (t0 + s) :=
      Nat.le_of_not_gt fun lt => least _ lt ⟨t0 + s, rfl⟩
    have := up s; have := bounded (t0 + s); have := bounded t0
    omega
  have inside : ∀ s, F.adj (w (t0 + s)) (w (t0 + s + 1)) = true ∧
      Z.zone (w (t0 + s)) = Z.zone (w (t0 + s + 1)) := by
    intro s
    rcases rel (t0 + s) with h | hl
    · exact h
    · have a := flat s; have b := flat (s + 1)
      simp only [f, ← Nat.add_assoc] at a b hl
      omega
  let z := Z.zone (w t0)
  have stay : ∀ s, Z.zone (w (t0 + s)) = z := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [← Nat.add_assoc, ← (inside s).2, ih]
  -- Pigeonhole inside the settled zone.
  have members : ∀ s ≤ (zoneMembers Z p z).length,
      iterate σ s (iterate σ t0 r0) ∈ zoneMembers Z p z := by
    intro s _
    rw [← iterate_add]
    have h := mem_zoneMembers (Z := Z) (onGrid (t0 + s))
    rwa [stay s] at h
  obtain ⟨i, j, hij, hj, same⟩ :=
    orbit_prefix_repeats σ (zoneMembers Z p z) (iterate σ t0 r0) members
  rw [← iterate_add, ← iterate_add] at same
  have closes : w (t0 + j) = w (t0 + i) := by
    have a := onGrid (t0 + i); have b := onGrid (t0 + j)
    rw [same] at a; rw [a] at b; exact (Option.some.inj b).symm
  have long := girth (fun s => w (t0 + i + s)) (j - i) (by omega)
    (by
      simp only [Nat.add_zero]
      rw [Nat.add_assoc, Nat.add_sub_cancel' (Nat.le_of_lt hij)]
      exact closes)
    (fun s _ => by simpa [Nat.add_assoc] using (inside (i + s)).1)
    (fun s _ => by simp only [Nat.add_zero, Nat.add_assoc]; rw [stay, stay])
  simp only [Nat.add_zero] at long
  rw [stay] at long
  have := cap z
  unfold zonePop at this
  omega

/-- Per-zone caps rule out a stall. -/
theorem noStall_of_zones (F : Fleet cells cars) (Z : Zoning F) (g : Nat → Nat)
    (girth : ZoneGirth F Z g) (p : Pos cells cars) (cap : Capped Z g p) : NoStall F p := by
  rintro ⟨r0, c0, h0⟩
  apply Classical.byContradiction
  intro stuck
  apply zone_chain_absurd F Z g girth p cap _ h0
  intro r c hc
  have hd : 0 < F.dist r c := Nat.pos_of_ne_zero fun z => stuck ⟨r, c, hc, Or.inl z⟩
  obtain ⟨c', ha, hlt⟩ := F.descent r c hd
  have occupied : ∃ r', p r' = some c' :=
    Classical.byContradiction fun none =>
      stuck ⟨r, c, hc, Or.inr ⟨c', ha, hlt, fun r' e => none ⟨r', e⟩⟩⟩
  obtain ⟨r', e⟩ := occupied
  by_cases hz : Z.zone c = Z.zone c'
  · exact ⟨r', c', e, Or.inl ⟨ha, hz⟩⟩
  · exact ⟨r', c', e, Or.inr (Z.cross c c' ha hz)⟩

variable {F : Fleet cells cars} {D : Nat}

/-- **Theorem W, zoned form.** On any layout, if every state of the run is below its
zone caps, every present robot moves within the certified deadline. -/
theorem fleet_wait_zoned (run : Run F D) (Z : Zoning F) (g : Nat → Nat)
    (girth : ZoneGirth F Z g) (capped : ∀ t, Capped Z g (run.pos t))
    (r0 : Fin cars) (start quota : Nat) (c : Fin cells) (present : run.pos start r0 = some c)
    (admitted : count run.ledger.admissions start
      (fleetBound F D (run.pos start) r0 c quota) ≤ quota) :
    ∃ i < fleetBound F D (run.pos start) r0 c quota,
      Moved (run.pos (start + i)) (run.pos (start + i + 1)) r0 :=
  fleet_wait run (fun t => noStall_of_zones F Z g girth _ (capped t)) r0 start quota c present
    admitted

/-! ## The caps can be maintained by gating hops into full zones -/

/-- A present robot that can act without overfilling the zone it enters. -/
def CanActGated (F : Fleet cells cars) (Z : Zoning F) (g : Nat → Nat) (p : Pos cells cars)
    (r : Fin cars) : Prop :=
  ∃ c, p r = some c ∧ (F.dist r c = 0 ∨ ∃ c', F.adj c c' = true ∧ F.dist r c' < F.dist r c ∧
    Vacant p c' ∧ (Z.zone c' = Z.zone c ∨ zonePop Z p (Z.zone c') + 1 < g (Z.zone c')))

/-- Under the caps, some robot can make a gate-respecting move. A robot refused
entry to a full zone points to a robot inside that zone, which is higher. -/
theorem gated_action (F : Fleet cells cars) (Z : Zoning F) (g : Nat → Nat)
    (girth : ZoneGirth F Z g) (two : ∀ z, 2 ≤ g z) (p : Pos cells cars) (cap : Capped Z g p)
    {r0 : Fin cars} {c0 : Fin cells} (h0 : p r0 = some c0) : ∃ r, CanActGated F Z g p r := by
  apply Classical.byContradiction
  intro stuck
  apply zone_chain_absurd F Z g girth p cap _ h0
  intro r c hc
  have hd : 0 < F.dist r c :=
    Nat.pos_of_ne_zero fun z => stuck ⟨r, c, hc, Or.inl z⟩
  obtain ⟨c', ha, hlt⟩ := F.descent r c hd
  by_cases occ : ∃ r', p r' = some c'
  · obtain ⟨r', e⟩ := occ
    by_cases hz : Z.zone c = Z.zone c'
    · exact ⟨r', c', e, Or.inl ⟨ha, hz⟩⟩
    · exact ⟨r', c', e, Or.inr (Z.cross c c' ha hz)⟩
  · have vac : Vacant p c' := fun r' e => occ ⟨r', e⟩
    have hz : Z.zone c' ≠ Z.zone c := fun e => stuck ⟨r, c, hc, Or.inr ⟨c', ha, hlt, vac, Or.inl e⟩⟩
    have full : g (Z.zone c') ≤ zonePop Z p (Z.zone c') + 1 :=
      Nat.le_of_not_gt fun lt => stuck ⟨r, c, hc, Or.inr ⟨c', ha, hlt, vac, Or.inr lt⟩⟩
    have pos : 0 < (zoneMembers Z p (Z.zone c')).length := by
      have := two (Z.zone c'); unfold zonePop at full; omega
    obtain ⟨r', mem⟩ := List.exists_mem_of_length_pos pos
    have inz := (List.mem_filter.mp mem).2
    cases e : p r' with
    | none => simp [inZone, e] at inz
    | some d =>
      simp only [inZone, e, beq_iff_eq] at inz
      exact ⟨r', d, e, Or.inr (inz ▸ Z.cross c c' ha (Ne.symm hz))⟩

private theorem count_indicator {α : Type} [DecidableEq α] (L : List α) (r : α)
    (nodup : L.Nodup) (mem : r ∈ L) : (L.map fun k => if k = r then 1 else 0).sum = 1 := by
  induction L with
  | nil => simp at mem
  | cons x rest ih =>
    have ⟨notin, rest_nodup⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : x = r
    · subst hx
      rw [list_sum_zero rest _ fun k hk => by
        have : k ≠ x := fun e => notin (e ▸ hk)
        simp [this]]
      simp
    · have inRest : r ∈ rest := by
        rcases List.mem_cons.mp mem with e | h
        · exact absurd e.symm hx
        · exact h
      simp [hx, ih rest_nodup inRest]

/-- Moving one robot changes each zone's population by at most its own entry. -/
theorem zonePop_single (Z : Zoning F) (p : Pos cells cars) (r : Fin cars)
    (target : Option (Fin cells)) (z : Nat) :
    zonePop Z (single p r target) z ≤
      zonePop Z p z + (if inZone Z z target = true ∧ inZone Z z (p r) = false then 1 else 0) := by
  let ind : Option (Fin cells) → Nat := fun o => if inZone Z z o = true then 1 else 0
  let e := if inZone Z z target = true ∧ inZone Z z (p r) = false then 1 else 0
  have each : ∀ k ∈ List.finRange cars, ind (single p r target k) + 0 ≤
      ind (p k) + e * (fun k => if k = r then 1 else 0) k := by
    intro k _
    by_cases hk : k = r
    · subst hk
      simp only [single, ite_true, ind, e]
      cases inZone Z z target <;> cases inZone Z z (p k) <;> simp
    · simp [single, hk, ind]
  have sum := list_sum_le (List.finRange cars) (fun k => ind (single p r target k))
    (fun _ => 0) (fun k => ind (p k)) (fun k => if k = r then 1 else 0) e each
  rw [list_sum_zero _ (fun (_ : Fin cars) => 0) (fun _ _ => rfl),
    count_indicator _ r (List.nodup_finRange cars) (List.mem_finRange r)] at sum
  simp only [zonePop, zoneMembers, length_filter_eq]
  simpa using sum

/-- **The caps are maintainable.** From any exclusive capped state with a robot
present, some single-robot step is legal, work-conserving, and leaves every zone
below its cap. -/
theorem exists_gated_step (F : Fleet cells cars) (D : Nat) (Z : Zoning F) (g : Nat → Nat)
    (girth : ZoneGirth F Z g) (two : ∀ z, 2 ≤ g z) (p : Pos cells cars) (excl : Exclusive p)
    (cap : Capped Z g p) {r0 : Fin cars} {c0 : Fin cells} (h0 : p r0 = some c0) :
    ∃ p', Step F D p p' ∧ Capped Z g p' := by
  obtain ⟨r, c, hc, act⟩ := gated_action F Z g girth two p cap h0
  rcases act with z | ⟨c', ha, hlt, vac, ok⟩
  · refine ⟨_, single_exit_step F D p excl hc z, fun y => ?_⟩
    have := zonePop_single Z p r none y
    simp only [inZone, Bool.false_eq_true, false_and, ite_false, Nat.add_zero] at this
    exact Nat.lt_of_le_of_lt this (cap y)
  · refine ⟨_, single_hop_step F D p excl hc ha hlt vac, fun y => ?_⟩
    have bound := zonePop_single Z p r (some c') y
    by_cases enter : inZone Z y (some c') = true ∧ inZone Z y (p r) = false
    · simp only [enter, and_self, ite_true] at bound
      have zy : Z.zone c' = y := by simpa [inZone] using enter.1
      have notc : Z.zone c ≠ y := by simpa [inZone, hc] using enter.2
      rcases ok with same | room
      · exact absurd (same ▸ zy) notc
      · rw [zy] at room; omega
    · simp only [enter, ite_false, Nat.add_zero] at bound
      exact Nat.lt_of_le_of_lt bound (cap y)

end BML.FleetWait
