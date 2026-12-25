import OMAStatements.S_mo_484394

/-!
Source: https://mathoverflow.net/questions/484394
Credit: @Kay0k1

Conditional vanishing for Sha modeled as the kernel of localization: an annihilator coprime to p suffices. No arithmetic construction of that annihilator.
-/

open OMA.S_mo_484394

theorem OMA.solution : type_of% @OMA.S_mo_484394.main := by
  intro G H _ _ loc p m h hm x hx hp
  obtain ⟨a,b,hab⟩ := h
  calc
    x = (a*p+b*m) • x := by rw [hab, one_smul]
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, hp, hm x hx, smul_zero, smul_zero, zero_add]
