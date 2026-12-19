import OMAStatements.S_mo_384298
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384298.main := by
  refine ⟨fun G _ _ H A hH hcore hA hcomm => ?_, fun G X _ _ ht hp =>
    MulAction.IsPreprimitive.of_prime_card hp⟩
  by_cases hAH : A ≤ H
  · have : A ≤ H.normalCore := Subgroup.normal_le_normalCore.mpr hAH
    rw [hcore, le_bot_iff] at this
    rw [this, inf_bot_eq]
  · have hsup : H ⊔ A = ⊤ := hH.2 _ (lt_of_le_of_ne le_sup_left (fun h => hAH (h ▸ le_sup_right)))
    have hK : (H ⊓ A).Normal := by
      refine ⟨fun k hk g => ?_⟩
      have hg : g ∈ H ⊔ A := hsup ▸ Subgroup.mem_top g
      obtain ⟨h, hh, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
      have hka : a * k * a⁻¹ = k := by
        rw [hcomm a ha k hk.2, mul_assoc, mul_inv_cancel, mul_one]
      have e : h * a * k * (h * a)⁻¹ = h * k * h⁻¹ := by
        rw [mul_inv_rev, show h * a * k * (a⁻¹ * h⁻¹) = h * (a * k * a⁻¹) * h⁻¹ by group, hka]
      rw [e]
      exact ⟨H.mul_mem (H.mul_mem hh hk.1) (H.inv_mem hh), hA.conj_mem k hk.2 h⟩
    have : H ⊓ A ≤ H.normalCore := Subgroup.normal_le_normalCore.mpr inf_le_left
    rw [hcore, le_bot_iff] at this
    exact this
