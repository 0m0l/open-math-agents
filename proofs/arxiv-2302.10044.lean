import OMAStatements.S_arxiv_2302_10044

open OMA.S_arxiv_2302_10044

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10044.main := by
  intro G _ _ x
  have key : ∀ (g : G) (s : Finset (MulChar G ℂ)) (f : MulChar G ℂ → ℂ),
      MonoidAlgebra.single g⁻¹ (∑ χ ∈ s, f χ) = ∑ χ ∈ s, MonoidAlgebra.single g⁻¹ (f χ) := by
    intro g s f
    exact map_sum (MonoidAlgebra.singleAddHom g⁻¹) f s
  simp only [characterIdempotent, Finset.smul_sum, MonoidAlgebra.smul_single, Finset.mul_sum, key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun χ _ => ?_
  congr 1
  simp only [smul_eq_mul]
  ring
