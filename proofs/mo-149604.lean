import OMAStatements.S_mo_149604

namespace Proof_S_mo_149604

open OMA.S_mo_149604
open scoped BigOperators Interval

noncomputable def term (t : ℝ) (j : ℕ) : ℝ :=
  t ^ j / (j.factorial : ℝ)

noncomputable def trunc (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, term t j

lemma trunc_succ (k : ℕ) (t : ℝ) :
    trunc (k + 1) t = trunc k t + term t k :=
  Finset.sum_range_succ _ _

lemma trunc_succ_zero (k : ℕ) : trunc (k + 1) 0 = 1 := by
  induction k with
  | zero => simp [trunc, term]
  | succ k ih => rw [trunc_succ, ih]; simp [term]

lemma deriv_term_succ (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => term x (k + 1)) (term t k) t := by
  unfold term
  convert (hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ) using 1 <;>
    try rfl
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hs : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma deriv_trunc (k : ℕ) (t : ℝ) :
    HasDerivAt (trunc (k + 1)) (trunc k t) t := by
  induction k with
  | zero =>
    have h : trunc 1 = fun _ => 1 := funext fun x => by simp [trunc, term]
    rw [h]
    simpa [trunc] using (hasDerivAt_const t (1 : ℝ))
  | succ k ih =>
    have h : trunc (k + 1 + 1) = fun x => trunc (k + 1) x + term x (k + 1) :=
      funext (trunc_succ (k + 1))
    rw [show k.succ + 1 = k + 1 + 1 from rfl, h, trunc_succ k t]
    exact ih.add (deriv_term_succ k t)

lemma deriv_antiderivative (k : ℕ) (t : ℝ) :
    HasDerivAt (fun x => -(Real.exp (-x) * trunc (k + 1) x))
      (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) t := by
  have he := (hasDerivAt_neg' (x := t)).exp
  convert (he.mul (deriv_trunc k t)).neg using 1 <;> try rfl
  simp only [trunc_succ k t, term]
  ring

lemma p_formula (k : ℕ) (t : ℝ) :
    P k t = 1 - Real.exp (-t) * trunc k t := by
  cases k with
  | zero => simp [P, trunc]
  | succ k =>
    have hc : Continuous (fun x : ℝ => Real.exp (-x) * x ^ k / (k.factorial : ℝ)) :=
      ((Real.continuous_exp.comp continuous_neg).mul (continuous_id.pow k)).div_const _
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => deriv_antiderivative k x) (hc.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_div, trunc_succ_zero] at hi
    simpa [P, Real.Gamma_nat_eq_factorial, sub_eq_add_neg, add_comm] using hi

lemma exact_sum (n : ℕ) (a t : ℝ) :
    S n a t = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k *
      (1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)) := by
  simp only [S, p_formula, trunc, term]

lemma cutoff_counterexamples :
    S 2 1 1 < binomCut 2 1 1 ∧ binomCut 2 1 10 < S 2 10 1 := by
  have hexp : (5 : ℝ) / 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlo : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith [Real.exp_one_lt_three]
  have hup : Real.exp (-1) < (2 : ℝ) / 5 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  constructor <;>
    norm_num [exact_sum, binomCut, Finset.sum_filter, Finset.sum_range_succ,
      Nat.choose] <;> linarith

lemma term_nonneg {t : ℝ} (ht : 0 ≤ t) (j : ℕ) : 0 ≤ term t j := by
  unfold term
  positivity

lemma exp_series (t : ℝ) : (∑' j, term t j) = Real.exp t := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rfl

lemma trunc_le_exp {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : trunc k t ≤ Real.exp t := by
  rw [← exp_series]
  exact (Real.summable_pow_div_factorial t).sum_le_tsum _ (fun j _ => term_nonneg ht j)

lemma exp_tilt (t u : ℝ) : Real.exp (-t) * Real.exp (u * t) = Real.exp (t * (u - 1)) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma p_bounds {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ P k t ∧ P k t ≤ 1 := by
  rw [p_formula]
  have htrunc : 0 ≤ trunc k t := Finset.sum_nonneg fun j _ => term_nonneg ht j
  constructor
  · apply sub_nonneg.mpr
    calc
      Real.exp (-t) * trunc k t ≤ Real.exp (-t) * Real.exp t :=
        mul_le_mul_of_nonneg_left (trunc_le_exp ht k) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · exact sub_le_self _ (mul_nonneg (Real.exp_pos _).le htrunc)

lemma tilt_term (t u : ℝ) (j : ℕ) :
    u ^ j * term t j = term (u * t) j := by
  simp [term, mul_pow, mul_div_assoc]

lemma p_lower {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (hr₁ : r ≤ 1)
    {k m : ℕ} (hk : k ≤ m) :
    1 - Real.exp (t * (r - 1)) / r ^ m ≤ P k t := by
  have h : r ^ m * trunc k t ≤ Real.exp (r * t) := by
    calc
      r ^ m * trunc k t ≤ trunc k (r * t) := by
        unfold trunc
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        rw [← tilt_term]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hr.le hr₁ ((Finset.mem_range.mp hj).le.trans hk))
          (term_nonneg ht j)
      _ ≤ Real.exp (r * t) := trunc_le_exp (mul_nonneg hr.le ht) k
  rw [p_formula]
  apply sub_le_sub_left
  apply (le_div_iff₀ (pow_pos hr m)).mpr
  calc
    Real.exp (-t) * trunc k t * r ^ m = Real.exp (-t) * (r ^ m * trunc k t) := by ring
    _ ≤ Real.exp (-t) * Real.exp (r * t) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := exp_tilt t r

lemma exp_series_tail (t : ℝ) (k : ℕ) :
    (∑' j, term t (j + k)) = Real.exp t - trunc k t := by
  have h := (Real.summable_pow_div_factorial t).sum_add_tsum_nat_add k
  change trunc k t + (∑' j, term t (j + k)) = ∑' j, term t j at h
  rw [exp_series] at h
  linarith

lemma p_upper {t s : ℝ} (ht : 0 ≤ t) (hs : 1 ≤ s)
    {k m : ℕ} (hk : m < k) :
    P k t ≤ Real.exp (t * (s - 1)) / s ^ (m + 1) := by
  have hs₀ : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hsum : Summable (fun j => term t (j + k)) :=
    (summable_nat_add_iff k).mpr (Real.summable_pow_div_factorial t)
  have hsum' : Summable (fun j => term (s * t) (j + k)) :=
    (summable_nat_add_iff k).mpr (Real.summable_pow_div_factorial (s * t))
  have h : s ^ (m + 1) * (∑' j, term t (j + k)) ≤ Real.exp (s * t) := by
    rw [← hsum.tsum_mul_left]
    calc
      (∑' j, s ^ (m + 1) * term t (j + k)) ≤ ∑' j, term (s * t) (j + k) := by
        refine (hsum.mul_left _).tsum_le_tsum (fun j => ?_) hsum'
        rw [← tilt_term]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hs (by omega)) (term_nonneg ht _)
      _ ≤ Real.exp (s * t) := by
        rw [exp_series_tail]
        exact sub_le_self _ (Finset.sum_nonneg fun j _ => term_nonneg (mul_nonneg hs₀.le ht) j)
  have he : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hp : P k t = Real.exp (-t) * (∑' j, term t (j + k)) := by
    rw [p_formula, exp_series_tail, mul_sub, he]
  rw [hp]
  apply (le_div_iff₀ (pow_pos hs₀ _)).mpr
  calc
    Real.exp (-t) * (∑' j, term t (j + k)) * s ^ (m + 1) =
        Real.exp (-t) * (s ^ (m + 1) * ∑' j, term t (j + k)) := by ring
    _ ≤ Real.exp (-t) * Real.exp (s * t) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := exp_tilt t s

lemma weighted_bounds (n m : ℕ) (a t r s : ℝ) (ha : 0 ≤ a) (ht : 0 < t)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hs : 1 ≤ s) :
    (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤ S n a t ∧
    S n a t ≤ binomCut n m a + Real.exp (t * (s - 1)) / s ^ (m + 1) *
      ((1 + a) ^ n - binomCut n m a) := by
  let w : ℕ → ℝ := fun k => (n.choose k : ℝ) * a ^ k
  let l := 1 - Real.exp (t * (r - 1)) / r ^ m
  let u := Real.exp (t * (s - 1)) / s ^ (m + 1)
  let low := (Finset.range (n + 1)).filter (fun k => k ≤ m)
  let high := (Finset.range (n + 1)).filter (fun k => ¬ k ≤ m)
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hsplit {f : ℕ → ℝ} :
      ∑ k ∈ low, f k + ∑ k ∈ high, f k = ∑ k ∈ Finset.range (n + 1), f k :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hsum : (∑ k ∈ Finset.range (n + 1), w k) = (1 + a) ^ n := by
    rw [add_comm (1 : ℝ) a, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    simp [w, mul_comm]
  have hhigh : ∑ k ∈ high, w k = (1 + a) ^ n - binomCut n m a := by
    rw [← hsum, ← hsplit]
    change ∑ k ∈ high, w k = (∑ k ∈ low, w k) + (∑ k ∈ high, w k) - ∑ k ∈ low, w k
    ring
  change l * (∑ k ∈ low, w k) ≤ (∑ k ∈ Finset.range (n + 1), w k * P k t) ∧
    (∑ k ∈ Finset.range (n + 1), w k * P k t) ≤ (∑ k ∈ low, w k) +
      u * ((1 + a) ^ n - binomCut n m a)
  rw [← hhigh, ← hsplit, Finset.mul_sum, Finset.mul_sum]
  constructor
  · calc
      (∑ k ∈ low, l * w k) ≤ ∑ k ∈ low, w k * P k t := by
        apply Finset.sum_le_sum
        intro k hk
        rw [mul_comm l]
        exact mul_le_mul_of_nonneg_left (p_lower ht.le hr hr₁ (Finset.mem_filter.mp hk).2) (hw k)
      _ ≤ _ := le_add_of_nonneg_right
        (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (p_bounds ht.le k).1)
  · apply add_le_add
    · exact Finset.sum_le_sum fun k _ =>
        mul_le_of_le_one_right (hw k) (p_bounds ht.le k).2
    · apply Finset.sum_le_sum
      intro k hk
      rw [mul_comm u]
      exact mul_le_mul_of_nonneg_left
        (p_upper ht.le hs (Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2)) (hw k)

end Proof_S_mo_149604

theorem OMA.solution : type_of% @OMA.S_mo_149604.main := by
  refine ⟨?_, Proof_S_mo_149604.cutoff_counterexamples, Proof_S_mo_149604.weighted_bounds⟩
  intro n a t _
  exact Proof_S_mo_149604.exact_sum n a t
