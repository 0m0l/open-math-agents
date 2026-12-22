import OMAStatements.S_arxiv_2010_13759
import Mathlib

open OMA.S_arxiv_2010_13759 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_13759.main := by
  intro m n ℓ c hℓ
  have hZ : IsClosed (Set.range (Int.cast : ℤ → ℂ)) := by
    have h1 : Set.range (Int.cast : ℤ → ℂ) = Complex.ofReal '' Set.range (Int.cast : ℤ → ℝ) := by
      rw [← Set.range_comp]; ext z; simp
    rw [h1]
    exact Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _
      Int.isClosedEmbedding_coe_real.isClosed_range
  have hne : (ℓ : ℂ) / 2 ≠ 0 := by
    have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    exact div_ne_zero this two_ne_zero
  have hcl : ∀ ij, IsClosed (exceptional m n ℓ c ij) := by
    intro ij
    let h : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ ((ℓ : ℂ) / 2) hne).trans
      (Homeomorph.subRight (rootOffset m n c ij))
    have : exceptional m n ℓ c ij = h '' Set.range (Int.cast : ℤ → ℂ) := by
      unfold exceptional
      rw [← Set.range_comp]
      rfl
    rw [this]
    exact h.isClosedMap _ hZ
  have hcount : (⋃ ij : Fin m × Fin n, exceptional m n ℓ c ij).Countable :=
    Set.countable_iUnion (fun ij => Set.countable_range _)
  refine ⟨(isClosed_iUnion_of_finite hcl).isOpen_compl, ?_⟩
  exact hcount.dense_compl ℝ
