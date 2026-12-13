import OMAStatements.S_mo_346997
import Mathlib

open ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_mo_346997.main := by
  have hDa : ∀ (f : ArithmeticFunction ℝ) (n : ℕ), OMA.S_mo_346997.D f n = Real.log n * f n :=
    fun _ _ => rfl
  have hD : ∀ f g : ArithmeticFunction ℝ,
      OMA.S_mo_346997.D (f * g) = OMA.S_mo_346997.D f * g + f * OMA.S_mo_346997.D g := by
    intro f g; ext n
    rw [hDa, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hDa, hDa]
    obtain ⟨hx1, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have ha : x.1 ≠ 0 := fun h => hn (by rw [← hx1, h, zero_mul])
    have hb : x.2 ≠ 0 := fun h => hn (by rw [← hx1, h, mul_zero])
    rw [← hx1, Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
    ring
  refine ⟨hD, ?_⟩
  have hz : OMA.S_mo_346997.D (zeta : ArithmeticFunction ℝ) = log := by
    ext n
    rw [hDa, log_apply, natCoe_apply, zeta_apply]
    split_ifs with h
    · simp [h]
    · simp
  rw [← vonMangoldt_mul_zeta, hD, hz]
  have e : (moebius : ArithmeticFunction ℝ) * (OMA.S_mo_346997.D vonMangoldt * (zeta : ArithmeticFunction ℝ) + vonMangoldt * log) =
      ((zeta : ArithmeticFunction ℝ) * (moebius : ArithmeticFunction ℝ)) * OMA.S_mo_346997.D vonMangoldt + vonMangoldt * (log * (moebius : ArithmeticFunction ℝ)) := by ring
  rw [e, coe_zeta_mul_coe_moebius, log_mul_moebius_eq_vonMangoldt, one_mul]
