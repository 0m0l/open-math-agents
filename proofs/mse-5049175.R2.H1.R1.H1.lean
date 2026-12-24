import OMAReductions.R_mse_5049175_R2_H1_R1

open Polynomial OMA.S_mse_5049175 OMA.R_mse_5049175_R2

private lemma linear_dvd {p : ℚ[X]} {a : ℚ} (h : p.eval a = 0) : X - C a ∣ p :=
  Polynomial.dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr h)

private lemma linear_coprime {a b : ℚ} (h : a ≠ b) :
    IsCoprime (X - C a) (X - C b) :=
  Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))

theorem OMA.solution : OMA.R_mse_5049175_R2_H1_R1.H1 := by
  intro n hn he
  have hpos : 0 < n := by omega
  have hzero : (f n).eval 0 = 0 := by
    simpa [Finset.sum_range_succ, hpos.ne'] using value_nat n 0
  have hone : (f n).eval (-1 : ℚ) = 0 := by
    simp [f]
  have ho : Odd (n + 1) := he.add_odd odd_one
  have bzero : (Polynomial.bernoulli (n + 1)).eval 0 = 0 := by
    rw [Polynomial.bernoulli_eval_zero]
    exact bernoulli_eq_zero_of_odd ho (by omega)
  have bhalf : (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) = 0 := by
    have h := Polynomial.bernoulli_eval_one_sub (n + 1) (1 / 2 : ℚ)
    rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, ho.neg_one_pow] at h
    linarith
  have hhalf : (f n).eval (-(1 / 2 : ℚ)) = 0 := by
    simp only [f, eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C,
      show -(1 / 2 : ℚ) + 1 = 1 / 2 by norm_num, bhalf, bzero, sub_self, smul_zero]
  have c01 := linear_coprime (a := 0) (b := -1) (by norm_num)
  have c02 := linear_coprime (a := 0) (b := -(1 / 2)) (by norm_num)
  have c12 := linear_coprime (a := -1) (b := -(1 / 2)) (by norm_num)
  have hd := (c02.mul_left c12).mul_dvd
    (c01.mul_dvd (linear_dvd hzero) (linear_dvd hone)) (linear_dvd hhalf)
  have hf2 : f 2 = C (1 / 3 : ℚ) *
      (((X - C 0) * (X - C (-1))) * (X - C (-(1 / 2)))) := by
    apply Polynomial.funext
    intro x
    simp only [form_2, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  rw [hf2]
  have hu : IsUnit (C (1 / 3 : ℚ) : ℚ[X]) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  exact hu.mul_left_dvd.mpr hd
