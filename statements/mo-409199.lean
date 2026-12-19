import Mathlib

/-!
# Powers of random linear forms form a basis of the homogeneous polynomials
Source: https://mathoverflow.net/questions/409199
For a direction `c` on the unit sphere of `R^d`, `P_c^n(x) = <c, x>^n` is a homogeneous polynomial of
degree `n`.  The asker wants to know whether `D` independent uniform directions `c_1, ..., c_D`,
where `D` is the dimension of the space `Hom_n` of homogeneous polynomials of degree `n` in `d`
variables, give a basis `P_{c_1}^n, ..., P_{c_D}^n` of `Hom_n`.
The claim below: with probability one (for the product of the normalised uniform measures on the
sphere) the `D` polynomials `<c_i, x>^n` are linearly independent, hence (as `D = dim Hom_n`
and each lies in `Hom_n`) form a basis of `Hom_n`.
-/

namespace OMA.S_mo_409199

open MeasureTheory MvPolynomial

/-- The polynomial `x ↦ <c, x>^n` in `d` variables. -/
noncomputable def linPow {d : ℕ} (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) : MvPolynomial (Fin d) ℝ :=
  (∑ j, c j • (X j : MvPolynomial (Fin d) ℝ)) ^ n

/-- The normalised uniform (rotation invariant) probability measure on the unit sphere. -/
noncomputable def unif (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

theorem main : ∀ d n : ℕ,
    ∀ᵐ c ∂(Measure.pi fun _ : Fin (Module.finrank ℝ (homogeneousSubmodule (Fin d) ℝ n)) => unif d),
      LinearIndependent ℝ (fun i => linPow n (c i : EuclideanSpace ℝ (Fin d))) := by
  sorry

end OMA.S_mo_409199
