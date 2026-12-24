import OMAStatements.S_mo_87810
import Mathlib
open OMA.S_mo_87810 TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87810.main) := by
  intro h
  obtain ⟨e⟩ := h ℤ 2 two_ne_zero (by norm_num [Int.isUnit_iff])
  have z (b : zeroExtension ℤ 2 ℤ) : b = 0 := Subtype.ext <| by
    obtain ⟨s, hs, h⟩ := b.2 _ ((Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two) (Ideal.mem_span_singleton_self 2)
    exact (mul_eq_zero.1 h).resolve_left fun h0 => hs (h0 ▸ Ideal.zero_mem _)
  have t x : e.symm x = 0 := by
    generalize e.symm x = y
    induction y using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [z b, tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  have := congrArg Subtype.val (e.symm.injective (by rw [t, map_zero]) : (⟨1, fun p hp h => (hp.ne_top (Ideal.eq_top_of_isUnit_mem p h (IsLocalization.Away.algebraMap_isUnit 2))).elim⟩ : zeroExtension ℤ 2 (Localization.Away (2 : ℤ))) = 0)
  exact one_ne_zero (IsLocalization.injective (Localization.Away (2 : ℤ)) (powers_le_nonZeroDivisors_of_noZeroDivisors (two_ne_zero : (2 : ℤ) ≠ 0)) (by simpa using this))
