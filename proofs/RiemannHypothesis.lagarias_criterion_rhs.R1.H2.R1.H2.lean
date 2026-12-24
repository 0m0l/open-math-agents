import OMAReductions.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1
-- Adapted from proofs/RiemannHypothesis.robin_criterion_rhs.R1.H2.lean (original credit: upstream contributor).
import Mathlib
open ArithmeticFunction Finset Real
open ArithmeticFunction.sigma ArithmeticFunction.omega

def B := [(5041, 7560, 210, 850), (7560, 10080, 217, 893), (10080, 15120, 222, 921), (15120, 27720, 226, 962), (27720, 55440, 231, 1022), (55440, 110880, 238, 1092), (110880, 131072, 242, 1161)]

def F : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], m, s, w => decide (∀ b ∈ B, ∀ j ∈ List.range 5, 4 ≤ w + j → m * 13 ^ j < b.2.1 → (j = 0 → b.1 ≤ m) → 625 * s * 13 ^ j ≤ 11 * b.2.2.1 * m * 12 ^ j)
  | p :: l, m, s, w => decide (∀ e ∈ List.range 17, m * p ^ e < 131072 → F l (m * p ^ e) (s * ∑ i ∈ range (e + 1), p ^ i) (w + min 1 e))

lemma rough (t : ℕ) : t ≠ 0 → (∀ p, p.Prime → p ∣ t → 13 ≤ p) → 13 ^ ω t ≤ t ∧ σ 1 t * 12 ^ ω t ≤ t * 13 ^ ω t ∧ (ω t = 0 → t = 1) := by
  induction t using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p n hp hn =>
    intro z h
    have k := h p hp (dvd_pow_self p hn.ne')
    rw [cardDistinctFactors_apply_prime_pow hp hn.ne', sigma_one_apply_prime_pow hp]
    refine ⟨by simpa using k.trans (Nat.le_self_pow hn.ne' p), ?_, by simp⟩
    clear hn h z
    induction n with
    | zero => simp
    | succ n i =>
      rw [sum_range_succ]
      nlinarith [pow_succ p n, Nat.mul_le_mul_left (p ^ n) k]
  | coprime a b _ _ c i j =>
    intro z h
    obtain ⟨x, y⟩ := mul_ne_zero_iff.1 z
    obtain ⟨i, k, _⟩ := i x fun p q d => h p q (d.mul_right _)
    obtain ⟨j, l, _⟩ := j y fun p q d => h p q (d.mul_left _)
    rw [cardDistinctFactors_mul c, isMultiplicative_sigma.map_mul_of_coprime c, pow_add, pow_add]
    refine ⟨Nat.mul_le_mul i j, by convert Nat.mul_le_mul k l using 1 <;> ring, by simp_all⟩

lemma main (l : List ℕ) : ∀ m s w t, (∀ p ∈ l, p.Prime) → m * t ≠ 0 → (∀ p, p.Prime → p ∣ t → p ∈ l ∨ 13 ≤ p) → F l m s w → m * t < 131072 → ∀ b ∈ B, b.1 ≤ m * t → m * t < b.2.1 → 4 ≤ w + ω t → 625 * (s * σ 1 t) ≤ 11 * b.2.2.1 * (m * t) := by
  induction l with
  | nil =>
    intro m s w t _ z h f g b hb x y k
    obtain ⟨m0, t0⟩ := mul_ne_zero_iff.1 z
    obtain ⟨u, v, o⟩ := rough t t0 (by simpa using h)
    simp only [F, decide_eq_true_eq] at f
    have := f b hb (ω t) (List.mem_range.2 (by
      by_contra! q
      have := Nat.pow_le_pow_right (show 0 < 13 by simp) q
      nlinarith [Nat.pos_of_ne_zero m0])) k ((Nat.mul_le_mul_left m u).trans_lt y) (fun q => by simpa [o q] using x)
    refine Nat.le_of_mul_le_mul_right (c := 12 ^ ω t) ?_ (by positivity)
    nlinarith [Nat.mul_le_mul_left (625 * s) v, Nat.mul_le_mul_right t this]
  | cons p l i =>
    intro m s w t q z h f g b hb x y k
    obtain ⟨m0, t0⟩ := mul_ne_zero_iff.1 z
    have pp := q p (by simp)
    obtain ⟨e, u, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd t0 p pp.ne_one
    have c := ((Nat.Prime.coprime_iff_not_dvd pp).2 d).pow_left e
    rw [cardDistinctFactors_mul c, ← add_assoc] at k
    rw [isMultiplicative_sigma.map_mul_of_coprime c, sigma_one_apply_prime_pow pp, ← mul_assoc s]
    simp only [F, decide_eq_true_eq] at f
    rw [← mul_assoc] at z g x y
    have lt : m * p ^ e < 131072 := by nlinarith [Nat.pos_of_ne_zero (mul_ne_zero_iff.1 z).2]
    have e17 : e < 17 := (Nat.pow_lt_pow_iff_right (a := 2) (by simp)).1 ((Nat.pow_le_pow_left pp.two_le e).trans_lt (lt.trans_le' (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero m0))))
    have := i _ _ _ u (fun p h => q p (by simp [h])) z (fun r a b => by
      have := h r a (b.mul_left _)
      grind) (f e (List.mem_range.2 e17) lt) g b hb x y (by
      rcases e with _ | e
      · simpa using k
      · rwa [cardDistinctFactors_apply_prime_pow pp (by simp)] at k)
    linarith

lemma g {k a : ℕ} (h : 27183 ^ k * 100 ^ 100 < 10000 ^ k * a ^ 100) : 0 < a ∧ (k / 100 : ℝ) < Real.log (a / 100) := by
  have ha : 0 < a := by
    rcases a with _ | a
    · simp at h
    · simp
  have h : (27183 ^ k * 100 ^ 100 : ℝ) < 10000 ^ k * a ^ 100 := by exact_mod_cast h
  use ha
  rw [div_lt_iff₀ (by simp), mul_comm, ← Nat.cast_ofNat, ← log_pow, lt_log_iff_exp_lt (by positivity)]
  have : exp k ≤ (27183 / 10000) ^ k := by
    rw [← mul_one (k : ℝ), exp_nat_mul]
    gcongr
    linarith [exp_one_lt_d9]
  refine this.trans_lt ?_
  rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_rhs_R1_H2_R1.H2 := by
  intro n x y z
  have e : (44 / 25 : ℝ) < exp eulerMascheroniConstant := by
    have h := eulerMascheroniSeq_lt_eulerMascheroniConstant 83
    have r : ((5 : ℚ) : ℝ) < harmonic 83 := by exact_mod_cast (by norm_num : (5 : ℚ) < harmonic 83)
    have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5
    rw [← exp_nat_mul] at this
    rw [eulerMascheroniSeq] at h
    have := exp_lt_exp.2 ((sub_lt_sub_right r _).trans h)
    rw [exp_sub, exp_log (by norm_num)] at this
    norm_num at *
    linarith
  have ⟨b, hb, h, i⟩ : ∃ b ∈ B, b.1 ≤ n ∧ n < b.2.1 := by simp [B]; omega
  have s := main [11, 7, 5, 3, 2] 1 1 0 n (by decide) (by omega) (fun p h _ => or_iff_not_imp_right.2 fun q => (by decide : ∀ p < 13, p.Prime → p ∈ [11, 7, 5, 3, 2]) p (by omega) h) (by decide +kernel) (by omega) _ hb (by omega) (by omega) (by simpa [cardDistinctFactors_eq_card_primeFactors] using z)
  obtain ⟨u, v⟩ := (by decide +kernel : ∀ b ∈ B, 27183 ^ b.2.2.1 * 100 ^ 100 < 10000 ^ b.2.2.1 * b.2.2.2 ^ 100 ∧ 27183 ^ b.2.2.2 * 100 ^ 100 < 10000 ^ b.2.2.2 * (100 * b.1) ^ 100) _ hb
  have ⟨p, u⟩ := g u
  have ⟨q, v⟩ := g v
  have o : (0 : ℝ) < n := by simp; omega
  have v : (b.2.2.2 / 100 : ℝ) < Real.log n := v.trans_le (Real.log_le_log (by positivity) (by push_cast; rw [mul_div_cancel_left₀ _ (by simp)]; exact_mod_cast h))
  have := mul_lt_mul_of_pos_right (mul_lt_mul'' e (u.trans (Real.log_lt_log (by positivity) v)) (by norm_num) (by positivity)) o
  have s : (625 * σ 1 n : ℝ) ≤ 11 * b.2.2.1 * n := by exact_mod_cast (by linarith : 625 * σ 1 n ≤ 11 * b.2.2.1 * n)
  linarith
