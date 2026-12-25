import OMAStatements.S_mo_182743

open OMA.S_mo_182743

theorem OMA.solution : type_of% @OMA.S_mo_182743.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ n m A B α β
    constructor
    · exact Matrix.trace_kronecker A B
    · rw [neg_mul, Finset.sum_mul]
      simp only [Finset.mul_sum]
  · intro R _ n m A B
    simpa using Matrix.det_kronecker A B
  · intro g hg
    have hc : ∀ᶠ s : ℂ in nhdsWithin 1 ({1} : Set ℂ)ᶜ, s ∈ ({1} : Set ℂ)ᶜ :=
      self_mem_nhdsWithin
    have he : (fun s : ℂ ↦ (s - 1) * (g s / (s - 1))) =ᶠ[nhdsWithin 1 ({1} : Set ℂ)ᶜ] g := by
      filter_upwards [hc] with s hs
      have hn : s - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
      rw [mul_comm, div_mul_cancel₀ _ hn]
    exact (hg.mono_left nhdsWithin_le_nhds).congr' he.symm
  · intro L h
    have he := h (1 / 2 : ℂ)
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by ring] at he
    linear_combination he / 2
