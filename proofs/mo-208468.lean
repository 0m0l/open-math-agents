import OMAStatements.S_mo_208468
import Mathlib

namespace OMA.MO208468

open OMA.S_mo_208468

open OMA.S_mo_208468

theorem main' : 
    (∀ μ : Weight, IsDominantAlgebraic μ →
      ∃ lam : Weight,
        (IsCohomological μ lam ∧ IsHolomorphicDS lam) ∧
        ∀ lam' : Weight, IsCohomological μ lam' ∧ IsHolomorphicDS lam' → lam' = lam) ∧
    (∀ μ lam : Weight, IsDominantAlgebraic μ →
      IsCohomological μ lam → IsHolomorphicDS lam →
      lam = Weight.add μ rho ∧ blattnerParam lam = ⟨μ.w1 + 3, μ.w2 + 3⟩) ∧
    (∀ lam : Weight, IsCohomological ⟨0, 0⟩ lam → IsHolomorphicDS lam →
      lam = ⟨2, 1⟩ ∧ blattnerParam lam = ⟨3, 3⟩)
    := by
  have key : ∀ μ lam : OMA.S_mo_208468.Weight, OMA.S_mo_208468.IsDominantAlgebraic μ →
      OMA.S_mo_208468.IsCohomological μ lam → OMA.S_mo_208468.IsHolomorphicDS lam →
      lam = OMA.S_mo_208468.Weight.add μ OMA.S_mo_208468.rho := by
    intro μ lam hμ hc hh
    obtain ⟨hd1, hd2⟩ := hμ
    obtain ⟨-, w, hw⟩ := hc
    obtain ⟨⟨-, hgt⟩, hpos⟩ := hh
    have e1 := congrArg OMA.S_mo_208468.Weight.w1 hw
    have e2 := congrArg OMA.S_mo_208468.Weight.w2 hw
    obtain ⟨sw, s1, s2⟩ := w
    have g : lam.w1 = μ.w1 + 2 ∧ lam.w2 = μ.w2 + 1 := by
      cases sw <;> cases s1 <;> cases s2 <;>
        simp only [OMA.S_mo_208468.WeylC2.act, OMA.S_mo_208468.Weight.add,
          OMA.S_mo_208468.rho] at e1 e2 <;> omega
    have e : lam = ⟨lam.w1, lam.w2⟩ := rfl
    have e' : (⟨lam.w1, lam.w2⟩ : OMA.S_mo_208468.Weight) = ⟨μ.w1 + 2, μ.w2 + 1⟩ := by
      rw [g.1, g.2]
    exact e.trans e'
  refine ⟨?_, ?_, ?_⟩
  · intro μ hμ
    have hd1 : μ.w1 ≥ μ.w2 := hμ.1
    have hd2 : μ.w2 ≥ 0 := hμ.2
    have r1 : μ.w1 + 2 ≠ μ.w2 + 1 := by omega
    have r2 : μ.w1 + 2 ≠ -(μ.w2 + 1) := by omega
    have r3 : μ.w1 + 2 ≠ 0 := by omega
    have r4 : μ.w2 + 1 ≠ 0 := by omega
    have r5 : μ.w1 + 2 > μ.w2 + 1 := by omega
    have r6 : μ.w2 + 1 > 0 := by omega
    have hds : OMA.S_mo_208468.IsDiscreteSeriesParam
        (OMA.S_mo_208468.Weight.add μ OMA.S_mo_208468.rho) :=
      And.intro (And.intro r1 (And.intro r2 (And.intro r3 r4))) r5
    have hc : OMA.S_mo_208468.IsCohomological μ
        (OMA.S_mo_208468.Weight.add μ OMA.S_mo_208468.rho) :=
      And.intro hds (Exists.intro ⟨false, false, false⟩ rfl)
    have hh : OMA.S_mo_208468.IsHolomorphicDS
        (OMA.S_mo_208468.Weight.add μ OMA.S_mo_208468.rho) :=
      And.intro hds r6
    exact ⟨OMA.S_mo_208468.Weight.add μ OMA.S_mo_208468.rho, ⟨hc, hh⟩,
      fun lam' h => key μ lam' hμ h.1 h.2⟩
  · intro μ lam hμ hc hh
    have h := key μ lam hμ hc hh
    refine ⟨h, ?_⟩
    rw [h]
    show (⟨μ.w1 + 2 + 1, μ.w2 + 1 + 2⟩ : OMA.S_mo_208468.Weight) = ⟨μ.w1 + 3, μ.w2 + 3⟩
    have a1 : μ.w1 + 2 + 1 = μ.w1 + 3 := by omega
    have a2 : μ.w2 + 1 + 2 = μ.w2 + 3 := by omega
    rw [a1, a2]
  · intro lam hc hh
    have hμ : OMA.S_mo_208468.IsDominantAlgebraic ⟨0, 0⟩ := And.intro (le_refl 0) (le_refl 0)
    have h : lam = ⟨2, 1⟩ := key ⟨0, 0⟩ lam hμ hc hh
    refine ⟨h, ?_⟩
    rw [h]
    rfl

end OMA.MO208468

theorem OMA.solution : type_of% @OMA.S_mo_208468.main := by
  exact OMA.MO208468.main'
