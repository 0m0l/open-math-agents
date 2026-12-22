import OMAStatements.S_oeis_a104007
import Mathlib

open OMA.S_oeis_a104007 PowerSeries

private noncomputable def v : PowerSeries ℚ :=
  mk fun n => (-2 : ℚ) ^ n * bernoulli n / (2 * n.factorial)

private lemma inv_u : u⁻¹ = v := by
  have hu : X * u = 1 - rescale (-2 : ℚ) (exp ℚ) := by
    ext n
    cases n with
    | zero => rw [map_sub, coeff_rescale, coeff_exp]; simp [coeff_mul]
    | succ n => simp [coeff_succ_X_mul, u, coeff_exp, div_eq_mul_inv]
  have hv : rescale (-2 : ℚ) (bernoulliPowerSeries ℚ) = v + v := by
    ext n
    simp [v, bernoulliPowerSeries]
    ring
  have h := congrArg (rescale (-2 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  rw [map_mul, map_sub, map_one, rescale_X, hv] at h
  have hX : (2 * X) * (u * v - 1) = 0 := by
    have hC : (C (-2) : PowerSeries ℚ) = -2 := by rw [map_neg]; rfl
    rw [hC] at h
    linear_combination (v + v) * hu - h
  have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
    rw [show (2 : PowerSeries ℚ) = C 2 by rfl]
    simpa only [map_zero] using C_injective.ne (by decide : (2 : ℚ) ≠ 0)
  have huv := sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left (mul_ne_zero htwo X_ne_zero))
  have hi := PowerSeries.mul_inv_cancel u (by norm_num [u])
  linear_combination v * hi - u⁻¹ * huv

private lemma odd_coeff (n : ℕ) : coeff (2 * n + 1) (v ^ 2) = coeff (2 * n) v := by
  have hv : rescale (-1 : ℚ) v = v - X := by
    ext k
    by_cases h : k = 1
    · subst k
      norm_num [v, bernoulli_one]
    · rcases Nat.even_or_odd k with he | ho
      · simp [coeff_X, h, he.neg_one_pow]
      · simp [coeff_X, h, v, bernoulli_eq_zero_of_odd ho (by obtain ⟨j, hj⟩ := ho; omega)]
  have hs : rescale (-1 : ℚ) (v ^ 2) = v ^ 2 - (X * v + X * v) + X * X := by
    rw [map_pow, hv]
    ring
  have h := congrArg (coeff (2 * n + 1)) hs
  have ho : Odd (2 * n + 1) := ⟨n, rfl⟩
  simp only [coeff_rescale, ho.neg_one_pow, neg_one_mul, map_add, map_sub, coeff_succ_X_mul,
    coeff_X, if_neg (show 2 * n ≠ 1 by omega)] at h
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a104007.main := by
  intro n
  rw [a, A002432, inv_u, odd_coeff, v, coeff_mk]
  cases n with
  | zero => norm_num [zetaRatio]
  | succ n =>
    have hpow : (-2 : ℚ) ^ (2 * (n + 1)) = 2 * 2 ^ (2 * (n + 1) - 1) := by
      rw [(even_two_mul _).neg_pow, ← pow_succ']
      congr 1
    simp only [zetaRatio, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hpow]
    have sign (q : ℚ) : ((-1) ^ n * q).den = q.den := by
      rcases Nat.even_or_odd n with he | ho
      · simp [he.neg_one_pow]
      · simp [ho.neg_one_pow]
    rw [← sign]
    congr 1
    ring
