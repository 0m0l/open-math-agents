import OMAStatements.S_mo_489780
import Mathlib

-- Credit: @marcusbuffett (#75827), shortened by @V16-git (#178135).
-- Source: https://mathoverflow.net/questions/489780
-- Bounded operators only. The scalar estimate uses both constants equal to one.

theorem OMA.solution : type_of% @OMA.S_mo_489780.main := by
  intro H _ _ _ A s t hA hs hst
  have hsa := IsSelfAdjoint.of_nonneg hA
  have ht := Real.continuous_rpow_const (hs.trans hst)
  have hadd := cfc_add_const (1 : ℝ) (fun x => x ^ t) A ht.continuousOn hsa
  rw [map_one] at hadd
  change A ^ s ≤ A ^ t + 1
  rw [CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real hA, ← hadd]
  apply (cfc_le_iff _ _ A (Real.continuous_rpow_const hs).continuousOn
    (ht.add continuous_const).continuousOn hsa).2
  intro x hx
  have h := spectrum_nonneg_of_nonneg hA hx
  rcases le_total x 1 with h₁ | h₁
  · exact (Real.rpow_le_one h h₁ hs).trans (le_add_of_nonneg_left (Real.rpow_nonneg h t))
  · exact (Real.rpow_le_rpow_of_exponent_le h₁ hst).trans (le_add_of_nonneg_right zero_le_one)
