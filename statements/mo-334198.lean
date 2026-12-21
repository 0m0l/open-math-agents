import Mathlib

/-!
# First positive multiples on the fruit cubic

MathOverflow 334198 asks whether the large affine coordinates of the first positive
multiple of a generator are forced. The chart is [a:b:1] and the identity is
[-1:1:0]. Use the rational Weierstrass model Y² = X³ + 109X² + 224X,
with X = -28(a+b+2)/(6(a+b)-1) and Y = 364(a-b)/(6(a+b)-1).
The inverse linear projective map gives [X-56-Y:X-56+Y:12X+56].

The two generators in the question first enter the positive quadrant at 9 and 13.
A translate of the first by the nonzero point of order two represents the same
class modulo torsion. Its first positive multiple has both coordinates less
than one fifth. All sizes refer to the real magnitudes in this affine chart.

Source: https://mathoverflow.net/questions/334198
-/

namespace OMA.S_mo_334198

open WeierstrassCurve

def curve : Affine ℚ := ⟨0, 109, 0, 224, 0⟩

def firstGenerator : curve.Point :=
  .some (-100) 260 (by norm_num [Affine.nonsingular_iff, Affine.equation_iff, curve])

def secondGenerator : curve.Point :=
  .some (-224/9) (5824/27) (by norm_num [Affine.nonsingular_iff, Affine.equation_iff, curve])

def twoTorsion : curve.Point :=
  .some 0 0 (by norm_num [Affine.nonsingular_iff, Affine.equation_iff, curve])

/-- The chart used in the question. The identity and the two other points on z=0
are outside it. -/
def chart : curve.Point → Option (ℚ × ℚ)
  | .zero => none
  | .some x y _ => if 12*x+56 = 0 then none else
      some ((x-56-y)/(12*x+56), (x-56+y)/(12*x+56))

def positive (P : curve.Point) : Bool :=
  match chart P with
  | none => false
  | some (a,b) => decide (0 < a ∧ 0 < b)

def inBox (P : curve.Point) (loA hiA loB hiB : ℚ) : Bool :=
  match chart P with
  | none => false
  | some (a,b) => decide (loA < a ∧ a < hiA ∧ loB < b ∧ b < hiB)

/-- For a positive index n, test precisely the multiples 1 through n-1. -/
def firstPositive (P : curve.Point) (n : ℕ) : Prop :=
  0 < n ∧ positive (n • P) = true ∧
    ∀ i : Fin (n-1), positive ((i.val+1) • P) = false

/-- Away from the denominators, the forward map takes exactly the original
fruit equation to the Weierstrass equation. -/
def chartEquivalence : Prop := ∀ a b : ℚ,
  a+1 ≠ 0 → b+1 ≠ 0 → a+b ≠ 0 → 6*(a+b)-1 ≠ 0 →
  let x := -28*(a+b+2)/(6*(a+b)-1)
  let y := 364*(a-b)/(6*(a+b)-1)
  (a/(b+1) + b/(a+1) + 1/(a+b) = 4 ↔ curve.Equation x y) ∧
    (x-56-y)/(12*x+56) = a ∧ (x-56+y)/(12*x+56) = b

theorem main : chartEquivalence ∧
    chart firstGenerator = some (4/11,-1/11) ∧
    chart secondGenerator = some (11/9,-5/9) ∧
    (∀ i : Fin 8, inBox ((i.val+1) • firstGenerator) (-3) 3 (-3) 3 = true) ∧
    firstPositive firstGenerator 9 ∧ inBox (9 • firstGenerator) 35 36 8 9 = true ∧
    inBox (10 • firstGenerator) (-3) 3 (-3) 3 = true ∧
    inBox (11 • firstGenerator) (-3) 3 (-3) 3 = true ∧
    inBox (3 • secondGenerator) (-3) (-2) (-7) (-6) = true ∧
    firstPositive secondGenerator 13 ∧ inBox (13 • secondGenerator) 0 1 5 6 = true ∧
    twoTorsion ≠ 0 ∧ 2 • twoTorsion = 0 ∧
    2 • (firstGenerator + twoTorsion) = 2 • firstGenerator ∧
    inBox (firstGenerator + twoTorsion) (-3) (-1) (-3) (-1) = true ∧
    firstPositive (firstGenerator + twoTorsion) 13 ∧
    inBox (13 • (firstGenerator + twoTorsion)) 0 (1/5) 0 (1/10) = true := by
  sorry

end OMA.S_mo_334198
