import OMAStatements.S_mo_499928

open OMA.S_mo_499928

theorem OMA.solution : type_of% @OMA.S_mo_499928.main := by
  intro V _ _ a b ha hb
  have hbdd : ∀ S : Submodule ℝ V,
      BddBelow {r : ℝ | ∃ v ∈ S, v ≠ 0 ∧ r = a v v / b v v} := by
    intro S
    refine ⟨0, ?_⟩
    rintro r ⟨v, _, hv, rfl⟩
    exact div_nonneg (ha v) (hb v hv).le
  have hmono : ∀ (S₁ S₂ : Submodule ℝ V), S₁ ≤ S₂ → (∃ v ∈ S₁, v ≠ 0) →
      rayleighInf a b S₂ ≤ rayleighInf a b S₁ := by
    intro S₁ S₂ hle ⟨v₀, hv₀S, hv₀⟩
    refine csInf_le_csInf (hbdd S₂) ⟨a v₀ v₀ / b v₀ v₀, v₀, hv₀S, hv₀, rfl⟩ ?_
    rintro r ⟨v, hvS, hv, rfl⟩
    exact ⟨v, hle hvS, hv, rfl⟩
  refine ⟨fun S hS => hmono S ⊤ le_top hS, hmono, fun S u μ huS hu heig => ?_⟩
  have hdiv : μ = a u u / b u u := by
    rw [heig u huS, mul_div_cancel_right₀ μ (hb u hu).ne']
  exact csInf_le (hbdd S) ⟨u, huS, hu, hdiv⟩
