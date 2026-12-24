import OMAReductions.R_mo_49937_R1_H2_R1

-- Credit: @qtyan0721. AI assistance: OpenAI Codex (GPT-6).
-- Pull back the prime along the conjugator. This works for every power m.
open scoped NumberField

theorem OMA.solution : OMA.R_mo_49937_R1_H2_R1.H2 := by
  intro L fL nL σ τ p m P hP hp hf
  let u := MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ
  refine ⟨P.comap u, hP.comap u, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_natCast]
    exact hp
  intro z
  refine ⟨σ • z - z ^ m, ?_, ?_⟩
  · rw [Ideal.mem_comap, map_sub, map_pow]
    change τ • (σ • z) - (τ • z) ^ m ∈ P
    simpa only [mul_smul, inv_smul_smul] using hf (τ • z)
  · rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sub, map_pow]
    rfl
