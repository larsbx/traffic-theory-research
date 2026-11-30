import BML.NetRoundabout

/-!
# Capacity states pulse (Corollary RB-P, first part)

On the roundabout torus without links, a valid free state with `w·h` cars has
every junction occupied at exactly one of any two consecutive ticks.
-/
namespace BML.Net

/-- A duplicate-free list inside `L` that is at least as long as `L` contains all of `L`. -/
theorem covers {α : Type} [DecidableEq α] {l L : List α} (hl : l.Nodup) (hsub : ∀ x, x ∈ l → x ∈ L)
    (hlen : L.length ≤ l.length) : ∀ x, x ∈ L → x ∈ l := by
  intro x hx
  apply Classical.byContradiction
  intro hn
  have hsub' : l ⊆ L.erase x := fun y hy =>
    (List.mem_erase_of_ne (fun h => hn (by rw [← h]; exact hy))).mpr (hsub y hy)
  have := hl.length_le_of_subset hsub'
  rw [List.length_erase_of_mem hx] at this
  have := List.length_pos_of_mem hx
  omega

section

variable {w h : Nat} {hw : 0 < w} {hh : 0 < h} {s : Config (Grid w h) Species}

/-- The car count splits by species. -/
theorem carCount_eq_counts (u : Config (Grid w h) Species) :
    carCount u = count (allSites w h) u .east + count (allSites w h) u .north := by
  rw [carCount, length_filter_split _ _ (fun c => decide (u c = some .east))]
  unfold count
  congr 2 <;> apply List.filter_congr <;> intro c _ <;> cases hc : u c <;>
    (try rename_i k; cases k) <;> simp

theorem carCount_run (hx : Valid (mixed (rtorus hw hh)) s) (t : Nat) :
    carCount (run (mixed (rtorus hw hh)) s t) = carCount s := by
  rw [carCount_eq_counts, carCount_eq_counts, mixed_count_run hx, mixed_count_run hx]

/-- **RB-P.** In a valid free state with one car per roundabout, every junction
is occupied at exactly one of any two consecutive ticks. -/
theorem pulse (hf : Free (mixed (rtorus hw hh)) s) (hx : Valid (mixed (rtorus hw hh)) s)
    (hcap : carCount s = w * h) (t : Nat) (p : Position w h) :
    (run (mixed (rtorus hw hh)) s t (.junction p)).isSome = true ↔
      (run (mixed (rtorus hw hh)) s (t + 1) (.junction p)).isSome = false := by
  let u := run (mixed (rtorus hw hh)) s t
  have hxu : Valid (mixed (rtorus hw hh)) u := valid_run (mixed_routeClosed _) hx t
  have hgate : ∀ k c, (mixed (rtorus hw hh)).gate t k c = (mixed (rtorus hw hh)).gate 0 k c := by
    intro k c; rw [rtorus_gate, rtorus_gate]
  have hu : Undelayed (mixed (rtorus hw hh)) 0 u := (undelayed_congr_gate hgate u).mp (hf t)
  have hstep : run (mixed (rtorus hw hh)) s (t + 1) = step (mixed (rtorus hw hh)) 0 u := by
    rw [run, step_congr_gate hgate]
  rw [hstep]
  have hcov := undelayed_cover hu hxu
  rw [carCount_run hx, hcap] at hcov
  have hall := covers (undelayed_disjoint hu hxu)
    (fun c hc => by rcases List.mem_append.mp hc with hc | hc <;> exact occJ_sub hc)
    (by rw [junctionCells_length, List.length_append]; exact hcov)
  have hin := hall (.junction p) (List.mem_map.mpr ⟨p, mem_positions w h p, rfl⟩)
  constructor
  · intro ho
    rw [undelayed_vacates hu hxu ho]; rfl
  · intro hn
    rcases List.mem_append.mp hin with h1 | h2
    · have := (List.mem_filter.mp h1).2
      simp only [Bool.and_eq_true] at this
      exact this.1
    · have := (List.mem_filter.mp h2).2
      simp only [Bool.and_eq_true] at this
      rw [hn] at this
      cases this.1

end

end BML.Net
