import OMAStatements.S_mo_487238

open OMA.S_mo_487238 in
theorem OMA.solution : type_of% @OMA.S_mo_487238.main := by
  intro n k I V _ _ b a D hD p hp μ
  classical
  constructor
  · rintro ⟨f, hf, h⟩
    have hex : ∃ i, f (p.mkQ (b i)) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hf
      have h0 : f ∘ₗ p.mkQ = 0 := b.ext (fun i => by simpa using hcon i)
      ext x
      have := LinearMap.congr_fun h0 x
      simpa using this
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_, ?_⟩
    · by_contra hneg
      apply hi
      have hmem : b i ∈ p := by
        rw [hp]
        exact Submodule.subset_span ⟨i, not_lt.mp hneg, rfl⟩
      have : p.mkQ (b i) = 0 := by simpa using hmem
      rw [this, map_zero]
    · intro H
      have h1 := h H (b i)
      rw [hD, map_smul, map_smul, smul_eq_mul] at h1
      have h2 : (-evalRoot (a i) H) * f (p.mkQ (b i)) = μ H * f (p.mkQ (b i)) := by
        rw [← h1]; ring
      exact (mul_right_cancel₀ hi h2).symm
  · rintro ⟨i, hi, hμ⟩
    have hle : p ≤ LinearMap.ker (b.coord i) := by
      rw [hp, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := by
        rintro rfl
        exact absurd hi (not_lt.mpr hj)
      simp [Finsupp.single_eq_of_ne, hji, Ne.symm hji]
    have hcomp : ∀ H, (b.coord i) ∘ₗ (D H) = evalRoot (a i) H • b.coord i := by
      intro H
      apply b.ext
      intro j
      by_cases hji : j = i
      · subst hji; simp [hD]
      · simp [hD, Finsupp.single_eq_of_ne, hji, Ne.symm hji]
    refine ⟨p.liftQ (b.coord i) hle, ?_, ?_⟩
    · intro h0
      have := LinearMap.congr_fun h0 (p.mkQ (b i))
      simp at this
    · intro H x
      have := LinearMap.congr_fun (hcomp H) x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at this
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply, this, hμ]
      ring
