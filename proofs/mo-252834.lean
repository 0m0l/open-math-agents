import OMAStatements.S_mo_252834
import Mathlib

open OMA.S_mo_252834

theorem OMA.solution : type_of% @OMA.S_mo_252834.main := by
  intro G A B _ _ _ _ α ρ h1 hm hρ
  refine ⟨?_, ?_, ?_⟩
  · intro M
    constructor
    · intro hM
      refine ⟨fun g => M 1 g, ?_, ?_⟩
      · funext i j
        have := hM i 1 (i⁻¹*j)
        simpa [kernel] using this.symm
      · intro f hf
        funext g
        subst hf
        simp [kernel, h1]
    · rintro ⟨f, rfl, -⟩ g i j
      simp [kernel, hm, mul_assoc]
  · intro f h i j
    refine ⟨by simp [kernel], ?_⟩
    simp only [kernel, OMA.S_mo_252834.conv, map_sum, map_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft i) _ _ (fun k => ?_)
    simp [hm, mul_assoc]
  · intro a b f i j
    simp [kernel, hρ]
