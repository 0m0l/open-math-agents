import OMAReductions.R_arxiv_1908_03647_R1

/-! The eigenvalue incidence set is closed, and its matrix coordinate ranges over a compact set. -/

open OMA.S_arxiv_1908_03647 in
theorem OMA.solution : OMA.R_arxiv_1908_03647_R1.H1 := by
  intro n
  let D : Set (Matrix (Fin n) (Fin n) ℝ) := doublyStochastic ℝ (Fin n)
  have hc : IsCompact D := by
    unfold D
    rw [doublyStochastic_eq_convexHull_permMatrix]
    exact (Set.finite_range fun p : Equiv.Perm (Fin n) => p.permMatrix ℝ).isCompact_convexHull ℝ
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let detAt (az : D × ℂ) : ℂ :=
    (Matrix.scalar (Fin n) az.2 - az.1.val.map Complex.ofReal).det
  have hf : Continuous detAt := by
    apply Continuous.matrix_det
    apply Continuous.sub
    · apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      by_cases h : i = j <;> simp [Matrix.scalar, h, continuous_snd, continuous_const]
    · apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact Complex.continuous_ofReal.comp
        ((continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_subtype_val : Continuous (Subtype.val : D → Matrix (Fin n) (Fin n) ℝ)).comp continuous_fst)))
  have he : eigenvalueRegion n = Prod.snd '' {az : D × ℂ | detAt az = 0} := by
    ext z
    constructor
    · rintro ⟨A, hA, hz⟩
      refine ⟨(⟨A, hA⟩, z), ?_, rfl⟩
      change (Matrix.scalar (Fin n) z - A.map Complex.ofReal).det = 0
      rw [← Matrix.eval_charpoly]
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    · rintro ⟨⟨A, t⟩, ht, rfl⟩
      refine ⟨A.val, A.property, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ?_⟩
      change ((A.val.map Complex.ofReal).charpoly).eval t = 0
      rw [Matrix.eval_charpoly]
      exact ht
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ (isClosed_eq hf continuous_const)
