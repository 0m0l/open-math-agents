import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R2_H2_R1

-- Credit: @chaselario

section

open Polynomial

private noncomputable def G (n : ℕ) : ℚ[X] :=
  (Polynomial.bernoulli (n + 1)).comp (X + 1) -
    C ((Polynomial.bernoulli (n + 1)).eval 0)

private lemma bEnds (k : ℕ) (hk : 1 < k) :
    (Polynomial.bernoulli k).eval 1 = (Polynomial.bernoulli k).eval 0 := by
  rw [Polynomial.bernoulli_eval_one, Polynomial.bernoulli_eval_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by omega : k ≠ 1)]

private lemma bOddZero (k : ℕ) (hk : 1 < k) (ho : Odd k) :
    (Polynomial.bernoulli k).eval 0 = 0 := by
  rw [Polynomial.bernoulli_eval_zero, bernoulli_eq_zero_of_odd ho hk]

private lemma bHalf (k : ℕ) (ho : Odd k) :
    (Polynomial.bernoulli k).eval (1 / 2 : ℚ) = 0 := by
  have hh := Polynomial.bernoulli_eval_one_sub k (1 / 2 : ℚ)
  rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num,
    (ho.neg_one_pow : (-1 : ℚ) ^ k = -1)] at hh
  linarith

private lemma gEval (n : ℕ) (t : ℚ) :
    eval t (G n) = (Polynomial.bernoulli (n + 1)).eval (t + 1) -
      (Polynomial.bernoulli (n + 1)).eval 0 := by
  simp only [G, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C]

private lemma gDerivEval (n : ℕ) (t : ℚ) :
    eval t (derivative (G n)) =
      ((n : ℚ) + 1) * (Polynomial.bernoulli n).eval (t + 1) := by
  simp only [G, derivative_sub, derivative_C, sub_zero, derivative_comp,
    derivative_add, derivative_X, derivative_one, add_zero, one_mul,
    derivative_bernoulli_add_one, eval_comp, eval_mul, eval_add,
    eval_X, eval_one, eval_natCast]

private lemma linDvd {p : ℚ[X]} {a : ℚ} (h : eval a p = 0) :
    X - C a ∣ p :=
  Polynomial.dvd_iff_isRoot.mpr h

private lemma sqDvd {p : ℚ[X]} {a : ℚ}
    (h : eval a p = 0) (hd : eval a (derivative p) = 0) :
    (X - C a) ^ 2 ∣ p := by
  obtain ⟨q, hq⟩ := linDvd h
  have hq0 : eval a q = 0 := by
    rw [hq, derivative_mul, derivative_X_sub_C] at hd
    simpa only [eval_add, eval_mul, eval_one, one_mul, eval_sub, eval_X,
      eval_C, sub_self, zero_mul, add_zero] using hd
  obtain ⟨r, hr⟩ := linDvd hq0
  refine ⟨r, ?_⟩
  rw [hq, hr, pow_two, mul_assoc]

private lemma rightEval {p q : ℚ[X]} {a : ℚ}
    (hp : eval a p ≠ 0) (h : eval a (p * q) = 0) :
    eval a q = 0 := by
  rw [eval_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hp

private lemma rightDerivEval {p q : ℚ[X]} {a : ℚ}
    (hp : eval a p ≠ 0) (hq : eval a q = 0)
    (h : eval a (derivative (p * q)) = 0) :
    eval a (derivative q) = 0 := by
  rw [derivative_mul, eval_add, eval_mul, eval_mul, hq, mul_zero, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hp

private lemma smulDvd {p q : ℚ[X]} (s : ℚ) (h : p ∣ q) : p ∣ s • q := by
  obtain ⟨r, hr⟩ := h
  refine ⟨s • r, ?_⟩
  rw [hr, Algebra.mul_smul_comm]

theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n hn
  change (if n % 2 = 1 then (X * (X + 1)) ^ 2
    else X * (X + 1) * (X + C (1 / 2)) : ℚ[X]) ∣
      (1 / ((n : ℚ) + 1)) • G n
  apply smulDvd
  have h0 : eval 0 (G n) = 0 := by
    rw [gEval, zero_add, bEnds (n+1) (by omega), sub_self]
  have hm : eval (-1) (G n) = 0 := by
    rw [gEval, show (-1 : ℚ) + 1 = 0 by norm_num, sub_self]
  by_cases ho : n % 2 = 1
  · rw [if_pos ho]
    have hBn : (Polynomial.bernoulli n).eval 0 = 0 :=
      bOddZero n (by omega) (Nat.odd_iff.mpr ho)
    have hd0 : eval 0 (derivative (G n)) = 0 := by
      rw [gDerivEval, zero_add, bEnds n (by omega), hBn, mul_zero]
    have hdm : eval (-1) (derivative (G n)) = 0 := by
      rw [gDerivEval, show (-1 : ℚ) + 1 = 0 by norm_num, hBn, mul_zero]
    have hsq : (X : ℚ[X]) ^ 2 ∣ G n := by
      simpa using sqDvd h0 hd0
    obtain ⟨q, hq⟩ := hsq
    have hne : eval (-1) ((X : ℚ[X]) ^ 2) ≠ 0 := by norm_num
    have hqm : eval (-1) q = 0 :=
      rightEval hne (by rw [← hq]; exact hm)
    have hqdm : eval (-1) (derivative q) = 0 :=
      rightDerivEval hne hqm (by rw [← hq]; exact hdm)
    have hqsq : ((X : ℚ[X]) + 1)^2 ∣ q := by
      simpa using sqDvd hqm hqdm
    obtain ⟨r, hr⟩ := hqsq
    exact ⟨r, by rw [hq, hr, mul_pow, mul_assoc]⟩
  · rw [if_neg ho]
    have hodd : Odd (n+1) := Nat.odd_iff.mpr (by omega)
    have hh : eval (-(1/2 : ℚ)) (G n) = 0 := by
      rw [gEval, show -(1/2 : ℚ) + 1 = 1/2 by norm_num,
        bHalf (n+1) hodd, bOddZero (n+1) (by omega) hodd, sub_self]
    have hx : (X : ℚ[X]) ∣ G n := by simpa using linDvd h0
    obtain ⟨q, hq⟩ := hx
    have hne1 : eval (-1) (X : ℚ[X]) ≠ 0 := by norm_num
    have hqm : eval (-1) q = 0 :=
      rightEval hne1 (by rw [← hq]; exact hm)
    have hne2 : eval (-(1/2 : ℚ)) (X : ℚ[X]) ≠ 0 := by norm_num
    have hqh : eval (-(1/2 : ℚ)) q = 0 :=
      rightEval hne2 (by rw [← hq]; exact hh)
    have hqx : (X : ℚ[X]) + 1 ∣ q := by simpa using linDvd hqm
    obtain ⟨r, hr⟩ := hqx
    have hne3 : eval (-(1/2 : ℚ)) ((X : ℚ[X]) + 1) ≠ 0 := by norm_num
    have hrh : eval (-(1/2 : ℚ)) r = 0 :=
      rightEval hne3 (by rw [← hr]; exact hqh)
    have hrx : (X : ℚ[X]) + C (1/2) ∣ r := by
      simpa using linDvd hrh
    obtain ⟨s, hs⟩ := hrx
    exact ⟨s, by rw [hq, hr, hs]; ring⟩

end
