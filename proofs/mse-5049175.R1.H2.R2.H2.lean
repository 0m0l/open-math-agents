import OMAReductions.R_mse_5049175_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_5049175_R1_H2_R2_H2

open Polynomial OMA.S_mse_5049175

theorem f_eval_one (p : ℕ) (hp : 0 < p) : (f p).eval 1 = 1 := by
  have h : (Polynomial.bernoulli (p + 1)).eval ((2 : ℕ) : ℚ) =
      _root_.bernoulli (p + 1) + ((p : ℚ) + 1) * ∑ k ∈ Finset.range 2, (k : ℚ) ^ p :=
    Polynomial.bernoulli_succ_eval 2 p
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, Nat.cast_one, one_pow, zero_pow hp.ne', zero_add, mul_one] at h
  have h2 : (1 : ℚ) + 1 = ((2 : ℕ) : ℚ) := by norm_num
  have hp1 : (p : ℚ) + 1 ≠ 0 := by positivity
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_C, eval_add, eval_X, eval_one,
    Polynomial.bernoulli_eval_zero, h2, h, add_sub_cancel_left, smul_eq_mul, one_div,
    inv_mul_cancel₀ hp1]

theorem f_ne_zero (n : ℕ) (hn : 0 < n) : f n ≠ 0 := by
  intro h
  have e := f_eval_one n hn
  rw [h, Polynomial.eval_zero] at e
  exact zero_ne_one e

theorem eval_zero_f {n : ℕ} (hn : 1 ≤ n) : (f n).eval 0 = 0 := by
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, zero_add, eval_C,
    Polynomial.bernoulli_eval_one, Polynomial.bernoulli_eval_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by omega), sub_self, smul_zero]

theorem eval_neg_one_f (n : ℕ) : (f n).eval (-1) = 0 := by
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, neg_add_cancel, eval_C,
    sub_self, smul_zero]

theorem eval_neg_half_f {n : ℕ} (hn : 2 ≤ n) (heven : Even n) : (f n).eval (-1 / 2) = 0 := by
  unfold f
  rw [eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C]
  have hhalf : (-1 / 2 : ℚ) + 1 = 1 / 2 := by norm_num
  rw [hhalf]
  have hodd : Odd (n + 1) := heven.add_one
  have hsym := Polynomial.bernoulli_eval_one_sub (n + 1) (1 / 2 : ℚ)
  rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, hodd.neg_one_pow] at hsym
  have hval_half : (Polynomial.bernoulli (n + 1)).eval (1 / 2 : ℚ) = 0 := by linarith
  have hval_zero : (Polynomial.bernoulli (n + 1)).eval 0 = 0 := by
    rw [Polynomial.bernoulli_eval_zero]
    exact bernoulli_eq_zero_of_odd hodd (by omega)
  rw [hval_half, hval_zero, sub_self, smul_zero]

theorem derivative_f (n : ℕ) :
    Polynomial.derivative (f n) = (Polynomial.bernoulli n).comp (X + 1) := by
  unfold f
  rw [derivative_smul, derivative_sub, derivative_C, sub_zero, derivative_comp,
    Polynomial.derivative_bernoulli_add_one, derivative_add, derivative_X, derivative_one,
    add_zero, one_mul, mul_comp]
  have hC : ((n : ℚ[X]) + 1).comp (X + 1) = C ((n : ℚ) + 1) := by
    rw [show (n : ℚ[X]) + 1 = C ((n : ℚ) + 1) by simp, C_comp]
  rw [hC, smul_eq_C_mul, ← mul_assoc, ← C_mul]
  have hne : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [one_div_mul_cancel hne, map_one, one_mul]

theorem bern_nonzero {n : ℕ} (h : Even n) (hn : 0 < n) : _root_.bernoulli n ≠ 0 := by
  obtain ⟨k, hk⟩ := h
  have he : n = 2 * k := by omega
  rw [he]; intro hb
  have hs := hasSum_zeta_nat (k := k) (by omega)
  have hp := hs.summable.tsum_pos (fun i => by positivity) 1 (by norm_num)
  rw [hs.tsum_eq, hb] at hp
  norm_num at hp

theorem noHalf {n : ℕ} (h : Odd n) (hn : 1 < n) : (f n).eval (-1/2) ≠ 0 := by
  have hb := bern_nonzero (n := n+1) (by obtain ⟨k, hk⟩ := h; exact ⟨k+1, by omega⟩) (by omega)
  intro hz
  have hh : (Polynomial.bernoulli (n+1)).eval (2:ℚ)⁻¹ = _root_.bernoulli (n+1) := by
    simpa [f, eval_comp, show (-1/2:ℚ)+1 = 2⁻¹ by norm_num, sub_eq_zero, Nat.cast_add_one,
      show (n:ℚ)+1 ≠ 0 by positivity] using hz
  have hr := bernoulliFun_eval_half (n+1)
  rw [bernoulliFun, show (2:ℝ)⁻¹ = (algebraMap ℚ ℝ) (2:ℚ)⁻¹ by norm_num, eval_map_apply, hh] at hr
  change (_root_.bernoulli (n+1) : ℝ) = _ at hr
  have hb' : (_root_.bernoulli (n+1) : ℝ) ≠ 0 := by exact_mod_cast hb
  have hp : (1:ℝ) < 2^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
  have hfactor : 2/(2:ℝ)^(n+1)-1 = 1 := (mul_right_cancel₀ hb' (by linarith [hr] :
    (2/(2:ℝ)^(n+1)-1)*(_root_.bernoulli (n+1):ℝ) = 1*(_root_.bernoulli (n+1):ℝ)))
  field_simp at hfactor; linarith

theorem bern_half_ne {n : ℕ} (he : Even n) (hn : 1 < n) :
    (Polynomial.bernoulli n).eval (2:ℚ)⁻¹ ≠ 0 := by
  intro hz
  have hb := bern_nonzero he (by omega)
  have hr := bernoulliFun_eval_half n
  rw [bernoulliFun, show (2:ℝ)⁻¹ = (algebraMap ℚ ℝ) (2:ℚ)⁻¹ by norm_num, eval_map_apply, hz,
    map_zero] at hr
  have hb' : (_root_.bernoulli n : ℝ) ≠ 0 := by exact_mod_cast hb
  have hpow : (2:ℝ)^n = 2^2 * 2^(n-2) := by rw [← pow_add]; congr 1; omega
  have h1 : (1:ℝ) ≤ 2^(n-2) := one_le_pow₀ (by norm_num)
  have h4 : (4:ℝ) ≤ 2^n := by rw [hpow]; nlinarith
  have hne : (2:ℝ) / 2^n - 1 ≠ 0 := by
    have hle : (2:ℝ) / 2^n ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    intro h; linarith
  exact mul_ne_zero hne hb' hr.symm

theorem deriv_eval (n : ℕ) (a : ℚ) :
    (derivative (f n)).eval a = (Polynomial.bernoulli n).eval (a + 1) := by
  rw [derivative_f, eval_comp]; simp

theorem deriv2_eval (n : ℕ) (a : ℚ) :
    (derivative (derivative (f n))).eval a = (n : ℚ) * (Polynomial.bernoulli (n-1)).eval (a + 1) := by
  rw [derivative_f, derivative_comp, Polynomial.derivative_bernoulli]
  simp [eval_comp]

theorem mult_le {p : ℚ[X]} {a : ℚ} (hp : p ≠ 0) (k : ℕ)
    (h : ¬ (derivative^[k] p).IsRoot a) : p.rootMultiplicity a ≤ k := by
  by_contra hc
  push_neg at hc
  exact h ((lt_rootMultiplicity_iff_isRoot_iterate_derivative hp).1 hc k le_rfl)

theorem evenLe (n : ℕ) (he : Even n) (hn : 1 < n) (a : ℚ) (ha : a = 0 ∨ a = -1 ∨ a = -1/2) :
    (f n).rootMultiplicity a ≤ 1 := by
  apply mult_le (f_ne_zero n (by omega)) 1
  show ¬ (derivative (f n)).eval a = 0
  rw [deriv_eval]
  rcases ha with rfl | rfl | rfl
  · rw [zero_add, Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    exact bern_nonzero he (by omega)
  · rw [neg_add_cancel, Polynomial.bernoulli_eval_zero]
    exact bern_nonzero he (by omega)
  · rw [show (-1/2 : ℚ) + 1 = (2:ℚ)⁻¹ by norm_num]
    exact bern_half_ne he hn

theorem oddLe (n : ℕ) (ho : Odd n) (hn : 1 < n) (a : ℚ) (ha : a = 0 ∨ a = -1) :
    (f n).rootMultiplicity a ≤ 2 := by
  have he : Even (n - 1) := by obtain ⟨k, hk⟩ := ho; exact ⟨k, by omega⟩
  have hb := bern_nonzero he (by obtain ⟨k, hk⟩ := ho; omega)
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  apply mult_le (f_ne_zero n (by omega)) 2
  show ¬ (derivative (derivative (f n))).eval a = 0
  rw [deriv2_eval]
  rcases ha with rfl | rfl
  · rw [zero_add, Polynomial.bernoulli_eval_one,
      ← bernoulli_eq_bernoulli'_of_ne_one (by obtain ⟨k, hk⟩ := ho; omega)]
    exact mul_ne_zero hn0 hb
  · rw [neg_add_cancel, Polynomial.bernoulli_eval_zero]
    exact mul_ne_zero hn0 hb

theorem oddHalf (n : ℕ) (ho : Odd n) (hn : 1 < n) : (f n).rootMultiplicity (-1/2) = 0 :=
  Polynomial.rootMultiplicity_eq_zero (noHalf ho hn)

theorem T1 (a : ℚ) (ha : a = 0 ∨ a = -1) : 1 ≤ (f 1).rootMultiplicity a := by
  apply (lt_rootMultiplicity_iff_isRoot_iterate_derivative (f_ne_zero 1 (by norm_num))).2
  intro j hj
  obtain rfl : j = 0 := by omega
  show (f 1).eval a = 0
  rcases ha with rfl | rfl
  · exact eval_zero_f le_rfl
  · exact eval_neg_one_f 1

theorem T2 (a : ℚ) (ha : a = 0 ∨ a = -1 ∨ a = -1/2) : 1 ≤ (f 2).rootMultiplicity a := by
  apply (lt_rootMultiplicity_iff_isRoot_iterate_derivative (f_ne_zero 2 (by norm_num))).2
  intro j hj
  obtain rfl : j = 0 := by omega
  show (f 2).eval a = 0
  rcases ha with rfl | rfl | rfl
  · exact eval_zero_f (by norm_num)
  · exact eval_neg_one_f 2
  · exact eval_neg_half_f le_rfl (by decide)

theorem T3 (a : ℚ) (ha : a = 0 ∨ a = -1) : 2 ≤ (f 3).rootMultiplicity a := by
  apply (lt_rootMultiplicity_iff_isRoot_iterate_derivative (f_ne_zero 3 (by norm_num))).2
  intro j hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · show (f 3).eval a = 0
    rcases ha with rfl | rfl
    · exact eval_zero_f (by norm_num)
    · exact eval_neg_one_f 3
  · show (derivative (f 3)).eval a = 0
    rw [deriv_eval]
    rcases ha with rfl | rfl
    · rw [zero_add, Polynomial.bernoulli_eval_one, bernoulli'_three]
    · rw [neg_add_cancel, Polynomial.bernoulli_eval_zero,
        bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_three]

theorem ratq (n m : ℕ) (hn : 1 < n) (hm : 1 < m) (a : ℚ) (ha : a = 0 ∨ a = -1 ∨ a = -1/2) :
    min ((f n).rootMultiplicity a) ((f m).rootMultiplicity a) ≤
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1).rootMultiplicity a := by
  rcases Nat.even_or_odd n with en | on <;> rcases Nat.even_or_odd m with em | om
  · rw [if_neg (fun h => (Nat.not_odd_iff_even.2 en) h.1), if_pos ⟨en, em⟩]
    exact le_trans (min_le_left _ _) (le_trans (evenLe n en hn a ha) (T2 a ha))
  · rw [if_neg (fun h => (Nat.not_odd_iff_even.2 en) h.1),
      if_neg (fun h => (Nat.not_even_iff_odd.2 om) h.2)]
    rcases ha with h | h | h
    · exact le_trans (min_le_left _ _)
        (le_trans (evenLe n en hn a (Or.inl h)) (T1 a (Or.inl h)))
    · exact le_trans (min_le_left _ _)
        (le_trans (evenLe n en hn a (Or.inr (Or.inl h))) (T1 a (Or.inr h)))
    · subst h; rw [oddHalf m om hm]; simp
  · rw [if_neg (fun h => (Nat.not_odd_iff_even.2 em) h.2),
      if_neg (fun h => (Nat.not_even_iff_odd.2 on) h.1)]
    rcases ha with h | h | h
    · exact le_trans (min_le_right _ _)
        (le_trans (evenLe m em hm a (Or.inl h)) (T1 a (Or.inl h)))
    · exact le_trans (min_le_right _ _)
        (le_trans (evenLe m em hm a (Or.inr (Or.inl h))) (T1 a (Or.inr h)))
    · subst h; rw [oddHalf n on hn]; simp
  · rw [if_pos ⟨on, om⟩]
    rcases ha with h | h | h
    · exact le_trans (min_le_left _ _) (le_trans (oddLe n on hn a (Or.inl h)) (T3 a (Or.inl h)))
    · exact le_trans (min_le_left _ _) (le_trans (oddLe n on hn a (Or.inr h)) (T3 a (Or.inr h)))
    · subst h; rw [oddHalf n on hn]; simp

end OMA.P_mse_5049175_R1_H2_R2_H2

theorem OMA.solution : OMA.R_mse_5049175_R1_H2_R2.H2 := by
  intro n m hn hm z hz
  have key : ∀ (p : Polynomial ℚ) (a : ℚ),
      (p.map (algebraMap ℚ ℂ)).rootMultiplicity ((algebraMap ℚ ℂ) a) = p.rootMultiplicity a :=
    fun p a => (Polynomial.eq_rootMultiplicity_map (algebraMap ℚ ℂ).injective a).symm
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℚ, (a = 0 ∨ a = -1 ∨ a = -1/2) ∧ algebraMap ℚ ℂ a = z := by
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨-1/2, Or.inr (Or.inr rfl), by norm_num⟩
  rw [key, key, key]
  exact OMA.P_mse_5049175_R1_H2_R2_H2.ratq n m hn hm a ha
