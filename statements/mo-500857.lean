import Mathlib

/-!
Source: https://mathoverflow.net/questions/500857
Credit: @Kay0k1

Weight zero finite matrix model: conjugation covariance up to an additive operator defect gives exactly its trace as the modular discrepancy. Applies pointwise to each transformation, without constructing a Maass or heat operator.
-/

namespace OMA.S_mo_500857

theorem main :
  ∀ (n : ℕ) (U V A B D : Matrix (Fin n) (Fin n) ℝ),
    V*U=1 → B=U*A*V+D → Matrix.trace B - Matrix.trace A = Matrix.trace D := by
  sorry

end OMA.S_mo_500857
