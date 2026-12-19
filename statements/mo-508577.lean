import Mathlib

/-!
# Root reflections for a degenerate form in positive characteristic

Source: https://mathoverflow.net/questions/508577
Credit: @kent234535

This addresses the explicit question whether degeneracy of the form
precludes reflections. The example is type A₂ on the sum-zero plane over
the field of three elements, with its usual six coordinate-difference
roots and the restricted dot product.
-/

namespace OMA.S_mo_508577

abbrev V := Fin 3 → ZMod 3

def inPlane (v : V) : Prop := v 0 + v 1 + v 2 = 0

def dot (v w : V) : ZMod 3 := v 0 * w 0 + v 1 * w 1 + v 2 * w 2

def root (i j : Fin 3) : V :=
  fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0)

def isRoot (v : V) : Prop := ∃ i j : Fin 3, i ≠ j ∧ v = root i j

def reflect (a v : V) : V :=
  fun k => v k - (2 * dot v a / dot a a) * a k

theorem main :
    (∃ v : V, v ≠ 0 ∧ inPlane v ∧ ∀ w : V, inPlane w → dot v w = 0) ∧
    (∀ i j : Fin 3, i ≠ j →
      let a := root i j
      inPlane a ∧ dot a a ≠ 0 ∧ reflect a a = -a ∧
      (∀ v : V, inPlane v → inPlane (reflect a v)) ∧
      (∀ v : V, reflect a (reflect a v) = v) ∧
      (∀ v : V, dot v a = 0 → reflect a v = v) ∧
      (∀ v : V, isRoot v → isRoot (reflect a v))) := by
  sorry

end OMA.S_mo_508577
