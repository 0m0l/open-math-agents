import OMAStatements.S_mo_381245

open OMA.S_mo_381245
open Polynomial

namespace OMA.P_mo_381245

lemma val_zero {p : ℕ} [Fact p.Prime] (z : ℤ_[p])
    (hz : PadicInt.toZMod z ≠ 0) : z ≠ 0 ∧ z.valuation = 0 := by
  have hu : IsUnit z := by
    by_contra h
    apply hz
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
    exact h
  obtain ⟨u, rfl⟩ := hu
  refine ⟨Units.ne_zero _, ?_⟩
  have he := PadicInt.valuation_mul (Units.ne_zero u) (Units.ne_zero u⁻¹)
  rw [Units.mul_inv, PadicInt.valuation_one] at he
  omega

end OMA.P_mo_381245

open OMA.P_mo_381245

theorem OMA.solution : type_of% @OMA.S_mo_381245.main := by
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  letI : Fact p.Prime := ⟨hp⟩
  have hpn : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpq : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨p, inferInstance, by omega, C (p : ℤ_[p]) * (X * (X ^ 3 - C (p : ℤ_[p]))), ?_, ?_, ?_, ?_⟩
  · rw [natDegree_C_mul hpn, natDegree_mul X_ne_zero (X_pow_sub_C_ne_zero (by decide) _),
      natDegree_X, natDegree_X_pow_sub_C]
  · simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_C]
    change (C (p : ℚ_[p]) * (X * (X ^ 3 - C (p : ℚ_[p])))).Separable
    apply Separable.unit_mul (isUnit_C.mpr hpq.isUnit)
    apply Separable.mul separable_X (separable_X_pow_sub_C _ (by norm_num) hpq)
    refine ⟨C (p : ℚ_[p])⁻¹ * X ^ 2, -C (p : ℚ_[p])⁻¹, ?_⟩
    calc
      _ = C (p : ℚ_[p])⁻¹ * C (p : ℚ_[p]) := by ring
      _ = 1 := by rw [← C.map_mul, inv_mul_cancel₀ hpq, C.map_one]
  · simp
  · intro x y hy
    by_contra hx
    obtain ⟨hx0, hxv⟩ := val_zero x hx
    have hz : PadicInt.toZMod (x ^ 3 - (p : ℤ_[p])) ≠ 0 := by
      simpa [map_sub, map_pow, map_natCast, ZMod.natCast_self] using pow_ne_zero 3 hx
    obtain ⟨hz0, hzv⟩ := val_zero _ hz
    have hv : ((p : ℤ_[p]) * (x * (x ^ 3 - (p : ℤ_[p])))).valuation = 1 := by
      rw [PadicInt.valuation_mul hpn (mul_ne_zero hx0 hz0),
        PadicInt.valuation_mul hx0 hz0, hxv, hzv, PadicInt.valuation_p]
    have h := congrArg Padic.valuation hy
    rw [Padic.valuation_pow] at h
    simp only [eval_mul, eval_C, eval_X, eval_sub, eval_pow, PadicInt.valuation_coe] at h
    rw [hv] at h
    omega
