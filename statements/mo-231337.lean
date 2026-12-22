import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace OMA.S_mo_231337

open Polynomial

structure Quartic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Quartic.eval (f : Quartic) (x y : ℤ) : ℤ :=
  f.a * x ^ 4 + f.b * x ^ 3 * y + f.c * x ^ 2 * y ^ 2 +
    f.d * x * y ^ 3 + f.e * y ^ 4

noncomputable def Quartic.dehomogenize (f : Quartic) : ℚ[X] :=
  C (f.a : ℚ) * X ^ 4 + C (f.b : ℚ) * X ^ 3 +
    C (f.c : ℚ) * X ^ 2 + C (f.d : ℚ) * X + C (f.e : ℚ)

def Quartic.invariantI (f : Quartic) : ℤ :=
  12 * f.a * f.e - 3 * f.b * f.d + f.c ^ 2

def Quartic.invariantJ (f : Quartic) : ℤ :=
  72 * f.a * f.c * f.e + 9 * f.b * f.c * f.d -
    27 * f.a * f.d ^ 2 - 27 * f.b ^ 2 * f.e - 2 * f.c ^ 3

noncomputable def Quartic.height (f : Quartic) : ℝ :=
  max (|(f.invariantI : ℝ)| ^ 3) ((f.invariantJ : ℝ) ^ 2 / 4)

def Quartic.equivalent (f g : Quartic) : Prop :=
  ∃ a b c d : ℤ, IsUnit (a * d - b * c) ∧
    ∀ x y : ℤ, f.eval (a * x + b * y) (c * x + d * y) = g.eval x y

-- The displayed count includes forms of discriminant zero.
theorem main :
    ∀ Z : ℝ, 0 < Z → ∃ forms : ℕ → Quartic,
      (∀ n, (forms n).dehomogenize.natDegree = 4 ∧ (forms n).height < Z ∧
        ∃ embed : (forms n).dehomogenize.Gal →* DihedralGroup 4, Function.Injective embed) ∧
      ∀ m n, (forms m).equivalent (forms n) → m = n := by
  sorry

end OMA.S_mo_231337
