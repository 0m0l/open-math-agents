import OMAStatements.S_mo_265567
import Mathlib

open OMA.S_mo_265567

theorem OMA.solution : type_of% @OMA.S_mo_265567.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g n
    have hfac : (g.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero g
    refine ⟨mul_div_cancel_right₀ _ hfac, one_pow g, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [← mul_pow]; norm_num
  · intro g p
    have hsq : (-1 : ℤ) ^ g * (-1 : ℤ) ^ g = 1 := by rw [← mul_pow]; norm_num
    refine ⟨rfl, ?_⟩
    apply Prod.ext
    · change (-1 : ℤ) ^ g * ((-1 : ℤ) ^ g * p.1) = p.1
      rw [← mul_assoc, hsq, one_mul]
    · change (-1 : ℤ) ^ g * ((-1 : ℤ) ^ g * p.2) = p.2
      rw [← mul_assoc, hsq, one_mul]
  · intro g p q; unfold mukaiMat; ring
  · intro g n _ _
    have hsq : (-1 : ℤ) ^ g * (-1 : ℤ) ^ g = 1 := by rw [← mul_pow]; norm_num
    refine ⟨?_, ?_, fun m _ => ?_⟩
    · apply Prod.ext
      · change (-1 : ℤ) ^ g * ((-1 : ℤ) ^ g * (n : ℤ) ^ g) = (n : ℤ) ^ g
        rw [← mul_assoc, hsq, one_mul]
      · change (-1 : ℤ) ^ g * ((-1 : ℤ) ^ g * 1) = 1
        rw [mul_one, hsq]
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_add, two_mul]
    · simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_pow]
  · intro g hg
    have hsplit : g.factorial = g * (g - 1).factorial := by
      have : g = (g - 1) + 1 := by omega
      nth_rw 1 [this]
      rw [Nat.factorial_succ, show g - 1 + 1 = g by omega]
    have hfac : ((g - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (g - 1)
    rw [hsplit]; push_cast
    exact mul_div_cancel_right₀ _ hfac
