import OMAStatements.S_mo_198269
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_198269.main := by
  intro 𝕜 _ X _ _ _ φ ψ hφ _ hψ _
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hφ
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 hψ
  obtain ⟨v, hφv, hψv⟩ : ∃ v, φ v ≠ 0 ∧ ψ v ≠ 0 := by
    by_cases h1 : ψ a = 0
    · by_cases h2 : φ b = 0
      · exact ⟨a + b, by simp_all⟩
      · exact ⟨b, h2, by simpa using hb⟩
    · exact ⟨a, by simpa using ha, h1⟩
  have T (φ ψ : X →L[𝕜] 𝕜) (h : ψ v ≠ 0) : ∃ T : LinearMap.ker (φ : X →ₗ[𝕜] 𝕜) →L[𝕜] LinearMap.ker (ψ : X →ₗ[𝕜] 𝕜), ∀ x, (T x : X) = x - (ψ v)⁻¹ • ψ x • v :=
    ⟨((ContinuousLinearMap.id 𝕜 X - (ψ v)⁻¹ • ψ.smulRight v) ∘L (LinearMap.ker (φ : X →ₗ[𝕜] 𝕜)).subtypeL).codRestrict _ fun x => by simp [mul_left_comm _ (ψ _), h], fun x => by simp⟩
  obtain ⟨S, hS⟩ := T φ ψ hψv
  obtain ⟨U, hU⟩ := T ψ φ hφv
  refine ⟨.equivOfInverse S U (fun x => Subtype.ext ?_) fun x => Subtype.ext ?_⟩ <;> simp [hU, hS, smul_smul] <;> field_simp <;> simp
