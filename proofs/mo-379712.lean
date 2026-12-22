import OMAStatements.S_mo_379712

/-!
Proof of mo-379712. `f = α P + (z - X) P'` has degree 3 (leading coefficient `α - 3 ≠ 0`), so
`Polynomial.discr_of_degree_eq_three` expresses its discriminant through its coefficients.
Here norm_num reads those coefficients straight off the unfolded definition (no explicit
cubic normal form), ring closes the identity, and compute_degree! plus grind give the degree.
-/

open OMA.S_mo_379712 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_379712.main := by
  intro b c k α z hα
  rw [f, P, discr_of_degree_eq_three] <;> norm_num [coeff_X, R, sub_mul]
  ring
  compute_degree!
  grind
