import Mathlib

/-!
# Perpendicular imaginary split octonions over a finite field of odd order
Source: https://mathoverflow.net/questions/270781
The asker studies the finite octonions O(q) (the split octonion algebra over F_q). He calls an
octonion `x` imaginary when `x * conj x = 1`, `conj x = -x` and `x ≠ 1`, and calls two imaginary
octonions perpendicular when their product is again imaginary (that is, `conj (x*u) = -(x*u)`).
By computer experiment he conjectures that, for a fixed imaginary `u`, the number of imaginary
`x` perpendicular to `u` is `q^5 + (-1)^((q+1)/2) q^2` for `q` odd.
We use Zorn's vector-matrix model `(a, u; v, b)` of the split octonions over any finite field `F`,
with product
`(a,u;v,b)(a',u';v',b') = (aa' + u.v', a u' + b' u - v x v'; a' v + b v' + u x u', bb' + v.u')`
and conjugation `(a,u;v,b)* = (b,-u;-v,a)`. The theorem proves the conjectured count for every
finite field of odd order (the characteristic-2 case is not treated here).
-/

namespace OMA.S_mo_270781

/-- Zorn vector-matrix `(a, u; v, b)`, stored as `(a, u, v, b)`. -/
abbrev Oct (F : Type) := F × (Fin 3 → F) × (Fin 3 → F) × F

/-- The product of split octonions in Zorn's model. -/
def mul {F : Type} [Field F] (x y : Oct F) : Oct F :=
  (x.1 * y.1 + dotProduct x.2.1 y.2.2.1,
   x.1 • y.2.1 + y.2.2.2 • x.2.1 - crossProduct x.2.2.1 y.2.2.1,
   y.1 • x.2.2.1 + x.2.2.2 • y.2.2.1 + crossProduct x.2.1 y.2.1,
   x.2.2.2 * y.2.2.2 + dotProduct x.2.2.1 y.2.1)

/-- Octonion conjugation. -/
def conj {F : Type} [Field F] (x : Oct F) : Oct F := (x.2.2.2, -x.2.1, -x.2.2.1, x.1)

/-- The identity element of the octonion algebra. -/
def one (F : Type) [Field F] : Oct F := (1, 0, 0, 1)

/-- Imaginary unit-norm octonions: `conj x = -x`, `x * conj x = 1`, `x ≠ 1`. -/
def IsImag {F : Type} [Field F] (x : Oct F) : Prop :=
  conj x = -x ∧ mul x (conj x) = one F ∧ x ≠ one F

theorem main : ∀ (F : Type) [Field F] [Finite F], ringChar F ≠ 2 →
    ∀ u : Oct F, IsImag u →
      (Nat.card {x : Oct F // IsImag x ∧ conj (mul x u) = -(mul x u)} : ℤ) =
        (Nat.card F : ℤ) ^ 5 + (-1) ^ ((Nat.card F + 1) / 2) * (Nat.card F : ℤ) ^ 2 := by
  sorry

end OMA.S_mo_270781
