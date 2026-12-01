import BML.NetRoundabout

/-!
# Ring coordinates on the roundabout torus

Every intersection is a roundabout and there are no links. An east car in row
`y` lives on a ring of `2w` cells (east quadrant at even positions, junction at
odd ones); a north car in column `x` on a ring of `2h` cells (junction at even
positions, north quadrant at odd ones). A lone car advances one position per
tick (`solo_eCell`, `solo_nCell`).
-/
namespace BML.Net

section

variable {w h : Nat}

theorem succ_mod (m q : Nat) (hm : 2 ≤ m) :
    (q + 1) % m = if q % m + 1 < m then q % m + 1 else 0 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega)]
  have := Nat.mod_lt q (by omega : 0 < m)
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [show q % m + 1 = m by omega, Nat.mod_self]

/-- Position `p` of the east ring of row `y`. -/
def eCell (hw : 0 < w) (y : Fin h) (p : Nat) : Grid w h :=
  if p % (2 * w) % 2 = 0 then .quadE (⟨p % (2 * w) / 2, by have := Nat.mod_lt p (by omega : 0 < 2 * w); omega⟩, y)
  else .junction (⟨p % (2 * w) / 2, by have := Nat.mod_lt p (by omega : 0 < 2 * w); omega⟩, y)

/-- Position `r` of the north ring of column `x`. -/
def nCell (hh : 0 < h) (x : Fin w) (r : Nat) : Grid w h :=
  if r % (2 * h) % 2 = 0 then .junction (x, ⟨r % (2 * h) / 2, by have := Nat.mod_lt r (by omega : 0 < 2 * h); omega⟩)
  else .quadN (x, ⟨r % (2 * h) / 2, by have := Nat.mod_lt r (by omega : 0 < 2 * h); omega⟩)

theorem eCell_mod (hw : 0 < w) (y : Fin h) (p : Nat) : eCell hw y (p % (2 * w)) = eCell hw y p := by
  simp [eCell]

theorem nCell_mod (hh : 0 < h) (x : Fin w) (r : Nat) : nCell hh x (r % (2 * h)) = nCell hh x r := by
  simp [nCell]

theorem next_eCell (hw : 0 < w) (hh : 0 < h) (y : Fin h) (q : Nat) :
    (mixed (rtorus hw hh)).next .east (eCell hw y q) = some (eCell hw y (q + 1)) := by
  have hq := Nat.mod_lt q (by omega : 0 < 2 * w)
  have hs := succ_mod (2 * w) q (by omega)
  by_cases he : q % (2 * w) % 2 = 0
  · have hlt : q % (2 * w) + 1 < 2 * w := by omega
    have hodd : ¬ (q % (2 * w) + 1) % 2 = 0 := by omega
    simp only [eCell, he, hs, hlt, hodd, ↓reduceIte, mixed, Layout.next, rtorus, torus]
    congr 3
    exact Fin.ext (by simp; omega)
  · simp only [eCell, he, hs, ↓reduceIte, mixed, Layout.next, rtorus, torus, Bool.false_eq_true,
      Layout.intoE, eastDirection, cyclicNext]
    by_cases hlt : q % (2 * w) + 1 < 2 * w
    · have hx : q % (2 * w) / 2 + 1 < w := by omega
      have hev : (q % (2 * w) + 1) % 2 = 0 := by omega
      simp only [hlt, hx, hev, ↓reduceIte, ↓reduceDIte]
      congr 3
      exact Fin.ext (by simp; omega)
    · have hx : ¬ q % (2 * w) / 2 + 1 < w := by omega
      simp only [hlt, hx, ↓reduceIte, ↓reduceDIte, Nat.zero_mod, Nat.zero_div]

theorem next_nCell (hw : 0 < w) (hh : 0 < h) (x : Fin w) (q : Nat) :
    (mixed (rtorus hw hh)).next .north (nCell hh x q) = some (nCell hh x (q + 1)) := by
  have hq := Nat.mod_lt q (by omega : 0 < 2 * h)
  have hs := succ_mod (2 * h) q (by omega)
  by_cases he : q % (2 * h) % 2 = 0
  · have hlt : q % (2 * h) + 1 < 2 * h := by omega
    have hodd : ¬ (q % (2 * h) + 1) % 2 = 0 := by omega
    simp only [nCell, he, hs, hlt, hodd, ↓reduceIte, mixed, Layout.next, rtorus, torus]
    congr 3
    exact Fin.ext (by simp; omega)
  · simp only [nCell, he, hs, ↓reduceIte, mixed, Layout.next, rtorus, torus, Layout.outN,
      Bool.false_eq_true, northDirection, cyclicNext]
    by_cases hlt : q % (2 * h) + 1 < 2 * h
    · have hy : q % (2 * h) / 2 + 1 < h := by omega
      have hev : (q % (2 * h) + 1) % 2 = 0 := by omega
      simp only [hlt, hy, hev, ↓reduceIte, ↓reduceDIte]
      congr 3
      exact Fin.ext (by simp; omega)
    · have hy : ¬ q % (2 * h) / 2 + 1 < h := by omega
      simp only [hlt, hy, ↓reduceIte, ↓reduceDIte, Nat.zero_mod, Nat.zero_div]

theorem solo_eCell (hw : 0 < w) (hh : 0 < h) (y : Fin h) (p t : Nat) :
    solo (mixed (rtorus hw hh)) .east (eCell hw y p) t = some (eCell hw y (p + t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [solo, ih, Option.bind_some, advance, next_eCell, rtorus_gate, ↓reduceIte]
    rfl

theorem solo_nCell (hw : 0 < w) (hh : 0 < h) (x : Fin w) (r t : Nat) :
    solo (mixed (rtorus hw hh)) .north (nCell hh x r) t = some (nCell hh x (r + t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [solo, ih, Option.bind_some, advance, next_nCell, rtorus_gate, ↓reduceIte]
    rfl

end

end BML.Net
