import BML.Lanes
import Train.Torus
import Train.Conservation

/-! Candidate kernel proofs of the finite temporal counterexamples.
    No native_decide, sorry, or new axioms. Not kernel-replayed in this environment. -/
namespace BML.Prop8Witnesses
abbrev P := Position 4 4
abbrev ce := eastDirection 4 4 (by decide)
abbrev cn := northDirection 4 4 (by decide)
abbrev te := Train.eastRing 4 4 (by decide)
abbrev tn := Train.northRing 4 4 (by decide)
abbrev cf := torusStep 4 4 (by decide) (by decide)
abbrev tf := Train.torusStep 4 4 (by decide) (by decide)

def classicStart : Config P := decode 4 4 41003070
def classic1 : Config P := decode 4 4 30505328
def classic2 : Config P := decode 4 4 34785314
def classic3 : Config P := decode 4 4 6266888
def classicEnd : Config P := decode 4 4 15848846

def trainStart : Config P := decode 4 4 7428499
def train1 : Config P := decode 4 4 21247423
def train2 : Config P := decode 4 4 23373181
def trainEnd : Config P := decode 4 4 23373183

theorem classic_steps : cf classicStart = classic1 ∧ cf classic1 = classic2 ∧
    cf classic2 = classic3 ∧ cf classic3 = classicEnd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext p
    exact (by decide : ∀ x y : Fin 4, cf classicStart (x,y) = classic1 (x,y)) p.1 p.2
  · funext p
    exact (by decide : ∀ x y : Fin 4, cf classic1 (x,y) = classic2 (x,y)) p.1 p.2
  · funext p
    exact (by decide : ∀ x y : Fin 4, cf classic2 (x,y) = classic3 (x,y)) p.1 p.2
  · funext p
    exact (by decide : ∀ x y : Fin 4, cf classic3 (x,y) = classicEnd (x,y)) p.1 p.2

theorem train_steps : tf trainStart = train1 ∧ tf train1 = train2 ∧
    tf train2 = trainEnd := by
  refine ⟨?_, ?_, ?_⟩
  · funext p
    exact (by decide : ∀ x y : Fin 4, tf trainStart (x,y) = train1 (x,y)) p.1 p.2
  · funext p
    exact (by decide : ∀ x y : Fin 4, tf train1 (x,y) = train2 (x,y)) p.1 p.2
  · funext p
    exact (by decide : ∀ x y : Fin 4, tf train2 (x,y) = trainEnd (x,y)) p.1 p.2

theorem classic_missing_transverse :
    (∀ y : Fin 4, classicStart (0,y) ≠ .east) ∧
    (∀ x : Fin 4, classicStart (x,2) ≠ .north) := by decide

theorem train_missing_transverse :
    (∀ y : Fin 4, trainStart (3,y) ≠ .east) ∧
    (∀ x : Fin 4, trainStart (x,3) ≠ .north) := by decide

theorem classic_end_jam : Jam ce cn classicEnd := by
  apply (jam_iff_nonempty_fixed ce cn classicEnd).mpr
  refine ⟨⟨(0,0), by decide⟩, ?_⟩
  funext p
  exact (by decide : ∀ x y : Fin 4, cf classicEnd (x,y) = classicEnd (x,y)) p.1 p.2

theorem train_end_jam : Train.Jam te tn trainEnd := by
  refine ⟨⟨(1,0), by decide⟩, ?_, ?_⟩
  · intro p
    exact (by decide : ∀ x y : Fin 4, ¬ Train.CanMove te .east trainEnd (x,y)) p.1 p.2
  · intro p
    exact (by decide : ∀ x y : Fin 4, ¬ Train.CanMove tn .north trainEnd (x,y)) p.1 p.2

theorem classic_reaches_jam : Jam ce cn (iterate cf 4 classicStart) := by
  rcases classic_steps with ⟨h1,h2,h3,h4⟩
  simp only [iterate, h1, h2, h3, h4]
  exact classic_end_jam

theorem train_reaches_jam : Train.Jam te tn (iterate tf 3 trainStart) := by
  rcases train_steps with ⟨h1,h2,h3⟩
  simp only [iterate, h1, h2, h3]
  exact train_end_jam

#print axioms classic_reaches_jam
#print axioms train_reaches_jam
end BML.Prop8Witnesses
