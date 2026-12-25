import OMAStatements.S_mo_208468

open OMA.S_mo_208468

namespace OMA.P_mo_208468

private lemma unique_param (μ lam : Weight) (hμ : IsDominantAlgebraic μ)
    (hcoh : IsCohomological μ lam) (hhol : IsHolomorphicDS lam) :
    lam = Weight.add μ rho := by
  rcases μ with ⟨m1, m2⟩
  rcases lam with ⟨l1, l2⟩
  rcases hμ with ⟨hm12, hm2⟩
  rcases hhol with ⟨⟨_, hl12⟩, hl2⟩
  rcases hcoh with ⟨_, ⟨⟨sw, s1, s2⟩, hact⟩⟩
  dsimp only at hm12 hm2 hl12 hl2
  have h1 := congrArg Weight.w1 hact
  have h2 := congrArg Weight.w2 hact
  cases sw <;> cases s1 <;> cases s2 <;>
    dsimp only [WeylC2.act, Weight.add, rho] at h1 h2
  · congr 1 <;> omega
  all_goals omega

private lemma exists_param (μ : Weight) (hμ : IsDominantAlgebraic μ) :
    IsCohomological μ (Weight.add μ rho) ∧ IsHolomorphicDS (Weight.add μ rho) := by
  rcases μ with ⟨m1, m2⟩
  rcases hμ with ⟨hm12, hm2⟩
  dsimp only at hm12 hm2
  have hds : IsDiscreteSeriesParam (Weight.add ⟨m1, m2⟩ rho) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> dsimp [Weight.add, rho] <;> omega
  refine ⟨⟨hds, ⟨⟨false, false, false⟩, rfl⟩⟩, ⟨hds, ?_⟩⟩
  dsimp [Weight.add, rho]; omega

end OMA.P_mo_208468

theorem OMA.solution : type_of% @OMA.S_mo_208468.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ hμ
    exact ⟨Weight.add μ rho, OMA.P_mo_208468.exists_param μ hμ,
      fun lam' ⟨hcoh, hhol⟩ => OMA.P_mo_208468.unique_param μ lam' hμ hcoh hhol⟩
  · intro μ lam hμ hcoh hhol
    have heq := OMA.P_mo_208468.unique_param μ lam hμ hcoh hhol
    refine ⟨heq, ?_⟩
    rw [heq]
    rcases μ with ⟨m1, m2⟩
    simp only [blattnerParam, Weight.add, rho, rhoNMinusRhoC]
    congr 1 <;> omega
  · intro lam hcoh hhol
    have hμ0 : IsDominantAlgebraic ⟨0, 0⟩ := ⟨by decide, by decide⟩
    have heq := OMA.P_mo_208468.unique_param ⟨0, 0⟩ lam hμ0 hcoh hhol
    refine ⟨?_, ?_⟩
    · rw [heq]; rfl
    · rw [heq]; rfl
