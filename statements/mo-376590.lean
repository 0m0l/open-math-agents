import Mathlib

/-!
# An asymptotic center of the Banach–Mazur compactum

Source: https://mathoverflow.net/questions/376590

The post asks for the bound in Remark 8 of Bourgain and Szarek, The Banach–Mazur
distance to the cube and the Dvoretzky–Rogers factorization (1988),
https://doi.org/10.1007/BF02787120.

For positive dimension n, the comparison space is the max-norm direct sum of
real ℓ² in dimension floor(n / 2) and real ℓ¹ in the complementary dimension.
Mathlib supplies these norms through EuclideanSpace, PiLp, and the product norm.
The Banach–Mazur bound is expressed by a continuous linear equivalence whose
forward and inverse operator norms have product at most C times √n. Using a
witness in place of the defining infimum gives the same uniform bound up to
enlarging the absolute constant.
-/

namespace OMA.S_mo_376590

abbrev ComparisonSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin (n / 2)) × PiLp 1 (fun _ : Fin (n - n / 2) => ℝ)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n →
        ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
          Module.finrank ℝ X = n →
          ∃ T : X ≃L[ℝ] ComparisonSpace n,
            ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤
              C * Real.sqrt n := by
  sorry

end OMA.S_mo_376590
