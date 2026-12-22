import Mathlib

/-!
# Degree bound for Keller maps in dimension three

Source: https://mathoverflow.net/questions/333928
Credit: Sudharsan Rajendiran

Zhang and Katsylo proved: if (p, q) is a polynomial map of the complex plane with constant
nonzero Jacobian, then [ℂ(x, y) : ℂ(p, q)] ≤ min(deg p, deg q). The asker asks whether the
analogous three-dimensional claim holds, and is trying to extend Zhang's proof to it:
if (p, q, r) is a polynomial map of ℂ^3 with constant nonzero Jacobian determinant, then
[ℂ(x, y, z) : ℂ(p, q, r)] ≤ (min(deg p, deg q, deg r))^2.
We formalise this claim, in the direction the asker is trying to prove.

Conventions: the three coordinates are F 0, F 1, F 2 in MvPolynomial (Fin 3) ℂ; the Jacobian
is the determinant of the matrix of partial derivatives ∂ (F i) / ∂ x_j; deg is the total
degree; ℂ(x, y, z) is the fraction field K of MvPolynomial (Fin 3) ℂ and ℂ(p, q, r) is the
intermediate field of K generated over ℂ by the images of F 0, F 1, F 2. We also record that the
extension is finite (true under the hypothesis), so the degree is the genuine field degree.
-/

namespace OMA.S_mo_333928

/-- The rational function field ℂ(x, y, z). -/
abbrev K := FractionRing (MvPolynomial (Fin 3) ℂ)

/-- The Jacobian determinant of a polynomial map F : ℂ^3 → ℂ^3. -/
noncomputable def jac (F : Fin 3 → MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.pderiv j (F i))

/-- The subfield ℂ(F 0, F 1, F 2) of ℂ(x, y, z). -/
noncomputable def sub (F : Fin 3 → MvPolynomial (Fin 3) ℂ) : IntermediateField ℂ K :=
  IntermediateField.adjoin ℂ (Set.range fun i => algebraMap (MvPolynomial (Fin 3) ℂ) K (F i))

theorem main : ∀ F : Fin 3 → MvPolynomial (Fin 3) ℂ,
    (∃ c : ℂ, c ≠ 0 ∧ jac F = MvPolynomial.C c) →
      FiniteDimensional (sub F) K ∧
        Module.finrank (sub F) K ≤
          (min (min (F 0).totalDegree (F 1).totalDegree) (F 2).totalDegree) ^ 2 := by
  sorry

end OMA.S_mo_333928
