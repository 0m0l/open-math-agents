import OMAStatements.S_mo_215397
import Mathlib.Data.Set.Basic

theorem OMA.solution : type_of% @OMA.S_mo_215397.main := by
  intro Model Sent Sat isFirstOrder T_NBG T_NBG_AC gAC hsub models entails conservative independent
  have hno_single : conservative → independent →
      ¬ ∃ φ ∈ isFirstOrder, ∀ M ∈ models T_NBG, Sat M φ ↔ Sat M gAC := by
    rintro hcons ⟨M, hM_AC, hM_not_gAC⟩ ⟨φ, hφ_FO, hφ_iff⟩
    have hM_NBG : M ∈ models T_NBG := fun θ hθ => hM_AC θ (hsub hθ)
    have hent_gAC : entails (insert gAC T_NBG) φ := by
      intro N hN
      have hN_NBG : N ∈ models T_NBG := fun θ hθ => hN θ (Or.inr hθ)
      have hN_gAC : Sat N gAC := hN gAC (Or.inl rfl)
      exact (hφ_iff N hN_NBG).mpr hN_gAC
    have hent_AC : entails T_NBG_AC φ := hcons φ hφ_FO hent_gAC
    exact hM_not_gAC ((hφ_iff M hM_NBG).mp (hent_AC M hM_AC))
  refine ⟨hno_single, ?_, ?_⟩
  · rintro hcons ⟨M, hM_AC, hM_not_gAC⟩ ⟨Φ, hΦ_FO, hΦ_eq⟩
    have hM_NBG : M ∈ models T_NBG := fun θ hθ => hM_AC θ (hsub hθ)
    have hM_Φ : M ∈ models (T_NBG ∪ Φ) := by
      intro θ hθ
      rcases hθ with hθ_NBG | hθ_Φ
      · exact hM_NBG θ hθ_NBG
      · have hent : entails (insert gAC T_NBG) θ := by
          intro N hN
          have hN' : N ∈ models (T_NBG ∪ Φ) := hΦ_eq.symm ▸ hN
          exact hN' θ (Or.inr hθ_Φ)
        exact hcons θ (hΦ_FO hθ_Φ) hent M hM_AC
    have hM_gAC : M ∈ models (insert gAC T_NBG) := hΦ_eq ▸ hM_Φ
    exact hM_not_gAC (hM_gAC gAC (Or.inl rfl))
  · intro hex hind hcons
    exact hno_single hcons hind hex
