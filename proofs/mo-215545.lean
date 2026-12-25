import OMAStatements.S_mo_215545

/-!
Source: https://mathoverflow.net/questions/215545
Credit: @Kay0k1

Flat torus lift model only. Among finite polygonal lifts with prescribed starting point and displacement, discrete energy is uniquely minimized by equal steps. Applies coordinatewise to integer winding vectors; no curved manifold claim.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215545.main := by
  intro n x a hx
  have h : (∑ i, (x i - a)^2) = (∑ i, x i ^ 2) - n*a^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hx, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hp : ∀ i ∈ Finset.univ, 0 ≤ (x i - a)^2 := fun i _ => sq_nonneg _
  constructor
  · linarith [Finset.sum_nonneg hp]
  · rw [← sub_eq_zero, ← h, Finset.sum_eq_zero_iff_of_nonneg hp]
    simp [sub_eq_zero]
