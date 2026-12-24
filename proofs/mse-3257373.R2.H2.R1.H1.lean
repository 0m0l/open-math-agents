import OMAReductions.R_mse_3257373_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mse_3257373_R2_H2_R1.H1 := by
  intro n hodd h23 hmod4 ⟨p, hp, heq⟩
  let k := (n + 1) / 2
  have hk_eq : n + 1 = 2 * k := by omega
  have hk_ne : k ≠ 0 := by omega
  have hk_odd : Odd k := ⟨n / 4, by omega⟩
  have hre_pos : 0 < (riemannZeta (((2 * k : ℕ) : ℝ) : ℂ)).re :=
    riemannZeta_re_pos_of_one_lt (by exact_mod_cast (by omega : 1 < 2 * k))
  have hzeta2k : riemannZeta (((2 * k : ℕ) : ℝ) : ℂ) =
      ((((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * ((bernoulli (2 * k) : ℚ) : ℝ)) /
        ((Nat.factorial (2 * k) : ℕ) : ℝ) : ℝ) : ℂ) := by
    have hz := riemannZeta_two_mul_nat hk_ne
    rw [Even.neg_one_pow (hk_odd.add_one), one_mul] at hz
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hz
  rw [hzeta2k, Complex.ofReal_re] at hre_pos
  have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * k) : ℕ) : ℝ) := by positivity
  have hnum_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) := by positivity
  have hprod_pos :
      0 < (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * ((bernoulli (2 * k) : ℚ) : ℝ) :=
    (div_pos_iff_of_pos_right hfac_pos).mp hre_pos
  have hbern_pos : 0 < ((bernoulli (n + 1) : ℚ) : ℝ) := by
    rw [hk_eq]
    exact (mul_pos_iff_of_pos_left hnum_pos).mp hprod_pos
  have hzetaneg : riemannZeta (-(n : ℂ)) =
      (((-((bernoulli (n + 1) : ℚ) : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    have hzn := riemannZeta_neg_nat_eq_bernoulli n
    rw [hodd.neg_one_pow] at hzn
    simpa [neg_div] using hzn
  have hre_neg : (riemannZeta (-(n : ℂ))).re < 0 := by
    rw [hzetaneg, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hbern_pos) (by positivity)
  have hfl_neg : OMA.S_mse_3257373.floorZetaNeg n < 0 := by
    dsimp [OMA.S_mse_3257373.floorZetaNeg]
    exact Int.floor_lt.mpr (by simpa using hre_neg)
  rw [heq] at hfl_neg
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  omega
