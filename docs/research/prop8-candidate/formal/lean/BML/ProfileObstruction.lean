import BML.Profiles
import Train.Torus

/-! Kernel-facing interface for profile certificates, independent of the pivot generator.
    The geometry constructing these certificates is a prose obligation, not an axiom. -/
namespace BML.ProfileObstruction

theorem verified_profile_rejects_classic_and_train {L : Nat} (hL : 0 < L)
    (r c : Fin L → Nat) (u : Config (Position L L))
    (he : ∀ y, eastRowCount u y = r y)
    (hn : ∀ x, northColumnCount u x = c x)
    (hpos : Nonempty u)
    (hf : Frozen (eastDirection L L hL) (northDirection L L hL) u)
    (hr : ∀ y, r y < L) (hc : ∀ x, c x < L) :
    (Jam (eastDirection L L hL) (northDirection L L hL) u) ∧
    (Train.Jam (Train.eastRing L L hL) (Train.northRing L L hL) u) := by
  refine ⟨⟨hpos,hf⟩, hpos, ?_⟩
  apply (Train.stuck_iff_classic_no_fullRing _ _ u).mpr
  refine ⟨hf, ?_, ?_⟩
  · intro p hp
    have hfull := (Train.east_fullRing_iff_row L hL u p.1 p.2).mp hp
    have hcount := (eastRowCount_eq_width_iff u p.2).mpr hfull
    rw [he] at hcount
    exact (Nat.ne_of_lt (hr p.2)) hcount
  · intro p hp
    have hfull := (Train.north_fullRing_iff_column L hL u p.1 p.2).mp hp
    have hcount := (northColumnCount_eq_height_iff u p.1).mpr hfull
    rw [hn] at hcount
    exact (Nat.ne_of_lt (hc p.1)) hcount

theorem no_profile_certificate_on_shared_jam {L : Nat} (hL : 0 < L)
    (r c : Fin L → Nat) (u : Config (Position L L))
    (he : ∀ y, eastRowCount u y = r y) (hn : ∀ x, northColumnCount u x = c x)
    (hj : Train.Jam (Train.eastRing L L hL) (Train.northRing L L hL) u)
    (cert : (Fin L → Nat) → (Fin L → Nat) → Prop)
    (sound : ∀ v : Config (Position L L), cert (eastRowCount v) (northColumnCount v) →
      ¬ Train.Jam (Train.eastRing L L hL) (Train.northRing L L hL) v) : ¬ cert r c := by
  intro h
  have hcert : cert (eastRowCount u) (northColumnCount u) := by
    rw [show eastRowCount u = r from funext he, show northColumnCount u = c from funext hn]
    exact h
  exact sound u hcert hj

#print axioms verified_profile_rejects_classic_and_train
#print axioms no_profile_certificate_on_shared_jam
end BML.ProfileObstruction
