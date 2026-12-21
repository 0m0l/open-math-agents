import Mathlib

/-!
# The 1-eigenspace of a unit vector acting on spinors has half the dimension of the spinor space
Source: https://mathoverflow.net/questions/405753
The asker considers the Clifford algebra `Cl_n` of `R^n` with the sign convention `v w + w v = 2 g(v,w)`
(Mathlib: the quadratic form is the sum of squares, `ι v * ι v = Q v`), a matrix representation on a
complex spinor space `S` of dimension `N`, and for a unit vector `v` the 1-eigenspace `Pi_v` of `v` acting
on `S`. He believes that `dim Pi_v = (1/2) dim S`, which is what makes the map `S^(n-1) -> Gr_m(S)`
well defined.  The claim below proves this for every `n >= 3` and every (unital) complex matrix
representation of `Cl_n`: `2 * dim_C Pi_v = N`.
-/

namespace OMA.S_mo_405753

/-- The Euclidean quadratic form `v ↦ ∑ v_i²` on `ℝ^n`, so that `ι v * ι v = ‖v‖²` in the Clifford algebra. -/
noncomputable abbrev Q (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin n => (1 : ℝ))

theorem main : ∀ (n N : ℕ), 3 ≤ n →
    ∀ (ρ : CliffordAlgebra (Q n) →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ) (v : Fin n → ℝ),
      ∑ i, v i ^ 2 = 1 →
      2 * Module.finrank ℂ
          (LinearMap.ker (Matrix.toLin' (ρ (CliffordAlgebra.ι (Q n) v) - 1))) = N := by
  sorry

end OMA.S_mo_405753
