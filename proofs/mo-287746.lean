import OMAStatements.S_mo_287746
import Mathlib
open OMA.S_mo_287746
theorem L {S : Type*} [Semigroup S] (b : S) : StronglyRegular b ↔ LocalUnit b := by
  refine ⟨fun ⟨x, y, hx, hy⟩ => ?_, fun ⟨e, c, _, eb, be, _, _, bc, cb⟩ => ⟨c, c, by rw [mul_assoc, bc, be], by rw [← mul_assoc, cb, eb]⟩⟩
  have ea : b * x = y * b := by rw [show b * x = y * (b * b) * x by rw [← hy], mul_assoc, ← hx]
  have be : b * (b * x) = b := by rw [← mul_assoc, ← hx]
  have eb : b * x * b = b := by rw [ea, mul_assoc, ← hy]
  have ee : b * x * (b * x) = b * x := by rw [← mul_assoc, eb]
  exact ⟨b * x, b * x * x, ee, eb, be, by rw [← mul_assoc, ee], by rw [show b * x * x = y * (b * x) by rw [← mul_assoc, ← ea], mul_assoc, ee],
    by rw [← mul_assoc, be], by rw [show b * x * x = y * (b * x) by rw [← mul_assoc, ← ea], mul_assoc, eb, ← ea]⟩
theorem OMA.solution : type_of% @OMA.S_mo_287746.main :=
  ⟨fun S _ a => ⟨⟨fun ⟨b, h, k⟩ => ⟨b, h, (L b).1 k⟩, fun ⟨b, h, k⟩ => ⟨b, h, (L b).2 k⟩⟩, fun ⟨b, h, k⟩ => ⟨b, h, (L b).2 ⟨b, b, k, k, k, k, k, k, k⟩⟩⟩,
   ℚ, inferInstance, 2, ⟨1 / 2, by norm_num [MutualInverses], 2, 2, by norm_num, by norm_num⟩, fun ⟨b, hab, hb⟩ => by
    rcases mul_eq_zero.1 (by linear_combination hb : b * (b - 1) = 0) with rfl | h
    · norm_num [MutualInverses] at hab
    · obtain rfl := sub_eq_zero.1 h; norm_num [MutualInverses] at hab⟩
