import OMAStatements.S_mo_231678

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231678.main := by
  intro M N _ _ _ _ _ _ A hnonneg hrow
  refine ⟨fun _ => 0, fun _ => isHermitian_zero, ?_⟩
  intro μ _
  have hbd : blockDiagonal (fun _ : N => (1 : Matrix M M ℂ) - (μ : ℂ) • (0 : Matrix M M ℂ)) = 1 := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    by_cases h : j1 = j2 <;> simp [blockDiagonal_apply, one_apply, h]
  rw [hbd, mul_one]
  have h1 : (1 : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    let v : M × N → ℂ := fun _ => 1
    have hv : (u : Matrix (M × N) (M × N) ℂ) *ᵥ v = 0 := by
      rw [hu]
      ext i
      simp [v, mulVec, dotProduct, one_apply, ← Complex.ofReal_sum, hrow i]
    have hmul := congr_arg (fun x => (↑(u⁻¹) : Matrix (M × N) (M × N) ℂ) *ᵥ x) hv
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at hmul
    obtain ⟨i0⟩ := ‹Nonempty M›
    obtain ⟨j0⟩ := ‹Nonempty N›
    have := congr_fun hmul (i0, j0)
    simp [v] at this
  unfold spectralRadius
  exact le_iSup₂_of_le (1 : ℂ) h1 (by simp)
