import OMAReductions.R_mse_5049175_R2_H1_R1

open Polynomial OMA.S_mse_5049175 OMA.R_mse_5049175_R2

private lemma eval_zero_of_pos {number : ℕ} (hpos : 0 < number) : (f number).eval 0 = 0 := by
  simpa [Finset.sum_range_succ, hpos.ne'] using value_nat number 0

private lemma eval_neg_one (number : ℕ) : (f number).eval (-1 : ℚ) = 0 := by
  simp [f]

private lemma eval_neg_half_of_even {number : ℕ} (hpos : 0 < number) (heven : Even number) :
    (f number).eval (-(1 / 2 : ℚ)) = 0 := by
  have hodd : Odd (number + 1) := heven.add_odd odd_one
  have hgt1 : 1 < number + 1 := by omega
  have hhalf : (Polynomial.bernoulli (number + 1)).eval (1 / 2 : ℚ) = 0 := by
    have hsym := Polynomial.bernoulli_eval_one_sub (number + 1) (1 / 2 : ℚ)
    have hpow : (-1 : ℚ) ^ (number + 1) = -1 := Odd.neg_one_pow hodd
    have heq : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
    rw [heq, hpow] at hsym
    linarith
  have hzero : (Polynomial.bernoulli (number + 1)).eval 0 = 0 := by
    rw [Polynomial.bernoulli_eval_zero]
    exact bernoulli_eq_zero_of_odd hodd hgt1
  have harg : (-(1 / 2 : ℚ)) + 1 = 1 / 2 := by norm_num
  simp [f, harg, hhalf, hzero]

theorem OMA.solution : OMA.R_mse_5049175_R2_H1_R1.H1 := by
  intro number hgt heven
  have hpos : 0 < number := by omega
  have h0 : X ∣ f number := by
    simpa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def] using eval_zero_of_pos hpos
  have h1 : (X + 1 : ℚ[X]) ∣ f number := by
    have h := Polynomial.dvd_iff_isRoot.mpr (eval_neg_one number)
    simpa [sub_neg_eq_add] using h
  have h2 : (X + C (1 / 2 : ℚ)) ∣ f number := by
    have h := Polynomial.dvd_iff_isRoot.mpr (eval_neg_half_of_even hpos heven)
    simpa [sub_neg_eq_add] using h
  have hc01 : IsCoprime (X : ℚ[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hc02 : IsCoprime (X : ℚ[X]) (X + C (1 / 2 : ℚ)) := ⟨C (-2 : ℚ), C (2 : ℚ), by apply Polynomial.funext; intro p; simp; ring⟩
  have hc12 : IsCoprime (X + 1 : ℚ[X]) (X + C (1 / 2 : ℚ)) := ⟨C (2 : ℚ), C (-2 : ℚ), by apply Polynomial.funext; intro p; simp; ring⟩
  have h01 : X * (X + 1 : ℚ[X]) ∣ f number := hc01.mul_dvd h0 h1
  have h012 : (X * (X + 1 : ℚ[X])) * (X + C (1 / 2 : ℚ)) ∣ f number :=
    (hc02.mul_left hc12).mul_dvd h01 h2
  have hf2 : f 2 = C (1 / 3 : ℚ) * ((X * (X + 1 : ℚ[X])) * (X + C (1 / 2 : ℚ))) := by
    apply Polynomial.funext
    intro point
    simp [form_2]
    ring
  rw [hf2]
  have hunit : IsUnit (C (1 / 3 : ℚ) : ℚ[X]) := by
    rw [Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact hunit.mul_left_dvd.mpr h012
