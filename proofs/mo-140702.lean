import OMAStatements.S_mo_140702
import Mathlib

namespace OMA.MO140702

open OMA.S_mo_140702

open OMA.S_mo_140702

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

theorem beta_nat (m : ℕ) : ∀ k : ℕ,
    ∫ x in (0:ℝ)..1, x ^ k * (1 - x) ^ m =
      ((k.factorial : ℝ) * (m.factorial : ℝ)) / ((k + m + 1).factorial : ℝ) := by
  induction m with
  | zero =>
    intro k
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    have h0 : (0:ℝ) ^ (k + 1) = 0 := by simp
    rw [integral_pow, h0, one_pow, sub_zero, Nat.factorial_succ]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  | succ m ih =>
    intro k
    have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun y : ℝ => y ^ (k + 1) * (1 - y) ^ (m + 1))
          (((k : ℝ) + 1) * (x ^ k * (1 - x) ^ (m + 1)) -
            ((m : ℝ) + 1) * (x ^ (k + 1) * (1 - x) ^ m)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => y ^ (k + 1)) (((k : ℝ) + 1) * x ^ k) x := by
        have h := hasDerivAt_pow (k + 1) x
        simpa using h
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
      have hb : HasDerivAt (fun y : ℝ => (1 - y) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (1 - x) ^ (m + 1 - 1) * -1) x :=
        (hasDerivAt_pow (m + 1) (1 - x)).comp x ha
      have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (m + 1))
          (-(((m : ℝ) + 1) * (1 - x) ^ m)) x :=
        hb.congr_deriv (by rw [Nat.add_sub_cancel]; push_cast; ring)
      have h3 : HasDerivAt (fun y : ℝ => y ^ (k + 1) * (1 - y) ^ (m + 1))
          ((((k : ℝ) + 1) * x ^ k) * (1 - x) ^ (m + 1) +
            x ^ (k + 1) * (-(((m : ℝ) + 1) * (1 - x) ^ m))) x := h1.mul h2
      exact h3.congr_deriv (by ring)
    have hint : ∫ x in (0:ℝ)..1, (((k : ℝ) + 1) * (x ^ k * (1 - x) ^ (m + 1)) -
        ((m : ℝ) + 1) * (x ^ (k + 1) * (1 - x) ^ m)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ih (k + 1)] at hint
    have e1 : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
    rw [e1] at hint
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have key : ((k : ℝ) + 1) * (∫ x in (0:ℝ)..1, x ^ k * (1 - x) ^ (m + 1)) =
        ((k : ℝ) + 1) * (((k.factorial : ℝ) * ((m + 1).factorial : ℝ)) /
          ((k + (m + 1) + 1).factorial : ℝ)) := by
      rw [Nat.factorial_succ m]
      rw [Nat.factorial_succ k] at hint
      push_cast at hint ⊢
      linear_combination hint
    exact mul_left_cancel₀ hk1 key

theorem lint_G (k m : ℕ) :
    ∫⁻ p in Ioc (0:ℝ) 1, ENNReal.ofReal (p ^ k * (1 - p) ^ m) =
      ENNReal.ofReal (((k.factorial : ℝ) * (m.factorial : ℝ)) / ((k + m + 1).factorial : ℝ)) := by
  have hc : Continuous (fun p : ℝ => p ^ k * (1 - p) ^ m) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, beta_nat m k]
  show ∀ᵐ p ∂(volume.restrict (Ioc (0:ℝ) 1)), (0:ℝ) ≤ p ^ k * (1 - p) ^ m
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall
    (fun p hp => mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg (by linarith [hp.2]) _))

theorem coef_eq (n k : ℕ) (hk : k ≤ n) :
    ENNReal.ofReal (((k.factorial : ℝ) * ((n - k + 1).factorial : ℝ)) /
        ((k + (n - k + 1) + 1).factorial : ℝ)) =
      ((↑(n + 2) : ℝ≥0∞) * ↑((n + 1).choose k))⁻¹ := by
  have hc : 0 < (((n + 1).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n + 1)
  have hn2 : 0 < (((n + 2 : ℕ)) : ℝ) := by positivity
  have h1 : ((↑(n + 2) : ℝ≥0∞) * ↑((n + 1).choose k)) =
      ENNReal.ofReal (((n + 2 : ℕ) : ℝ) * (((n + 1).choose k : ℕ) : ℝ)) := by
    rw [ENNReal.ofReal_mul hn2.le, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [h1, ← ENNReal.ofReal_inv_of_pos (mul_pos hn2 hc)]
  congr 1
  have e1 : k + (n - k + 1) + 1 = n + 1 + 1 := by omega
  have e2 : n - k + 1 = n + 1 - k := by omega
  have hf : (((n + 1).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((n + 1 - k).factorial : ℝ) =
      ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1)
  rw [e1, e2, Nat.factorial_succ (n + 1)]
  push_cast
  rw [← hf]
  have ha : (k.factorial : ℝ) ≠ 0 := by positivity
  have hb : ((n + 1 - k).factorial : ℝ) ≠ 0 := by positivity
  have hc' : (((n + 1).choose k : ℕ) : ℝ) ≠ 0 := hc.ne'
  have hn : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
  have hn' : ((n : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

def cyl (w : ℕ → Bool) (n : ℕ) : Set (ℕ → Bool) :=
  {v | v n = false ∧ ∀ j < n, v j = w j}

theorem cyl_eq_pi (w : ℕ → Bool) (n : ℕ) :
    cyl w n = Set.pi (↑(Finset.range (n + 1)))
      (fun j => if j = n then ({false} : Set Bool) else {w j}) := by
  ext v
  constructor
  · intro hv
    have h : v n = false ∧ ∀ j < n, v j = w j := hv
    intro j hj
    have hj' : j < n + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    by_cases hjn : j = n
    · rw [hjn]
      show v n ∈ (if n = n then ({false} : Set Bool) else {w n})
      rw [if_pos rfl]
      exact h.1
    · show v j ∈ (if j = n then ({false} : Set Bool) else {w j})
      rw [if_neg hjn]
      exact h.2 j (by omega)
  · intro hv
    have h : ∀ j ∈ (↑(Finset.range (n + 1)) : Set ℕ),
        v j ∈ (if j = n then ({false} : Set Bool) else {w j}) := hv
    refine ⟨?_, fun j hj => ?_⟩
    · have h1 := h n (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      rw [if_pos rfl] at h1
      exact h1
    · have h1 := h j (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      rw [if_neg (by omega)] at h1
      exact h1

theorem earlierOnes_le (w : ℕ → Bool) (n : ℕ) : earlierOnes w n ≤ n := by
  have h := Finset.card_filter_le (Finset.range n) (fun i => w i = true)
  rw [Finset.card_range] at h
  exact h

theorem prod_bits (a b : ℝ≥0∞) (w : ℕ → Bool) (n : ℕ) :
    ∏ j ∈ Finset.range n, (if w j = true then a else b) =
      a ^ (earlierOnes w n) * b ^ (n - earlierOnes w n) := by
  induction n with
  | zero => simp [earlierOnes]
  | succ n ih =>
    have hle := earlierOnes_le w n
    rw [Finset.prod_range_succ, ih]
    by_cases h : w n = true
    · have e : earlierOnes w (n + 1) = earlierOnes w n + 1 := by
        unfold earlierOnes
        rw [Finset.range_add_one, Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem]
        simp
      have e2 : n + 1 - (earlierOnes w n + 1) = n - earlierOnes w n := by omega
      rw [if_pos h, e, pow_succ, e2]
      ring
    · have e : earlierOnes w (n + 1) = earlierOnes w n := by
        unfold earlierOnes
        rw [Finset.range_add_one, Finset.filter_insert, if_neg h]
      have e2 : n + 1 - earlierOnes w n = (n - earlierOnes w n) + 1 := by omega
      rw [if_neg h, e, e2, pow_succ]
      ring

theorem ber_true (q : unitInterval) :
    bernoulliMeasure true false q ({true} : Set Bool) = ENNReal.ofReal (q : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem q MeasurableSet.of_discrete (by simp) (by simp)]
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

theorem ber_false (q : unitInterval) :
    bernoulliMeasure true false q ({false} : Set Bool) = ENNReal.ofReal (1 - (q : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem q MeasurableSet.of_discrete (by simp) (by simp)]
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]

theorem biased_cyl (p : ℝ) (hp : p ∈ Ioc (0:ℝ) 1) (w : ℕ → Bool) (n : ℕ) :
    biasedDigits p (cyl w n) =
      ENNReal.ofReal (p ^ (earlierOnes w n) * (1 - p) ^ (n - earlierOnes w n + 1)) := by
  have hp0 : (0:ℝ) ≤ p := hp.1.le
  have h1p : (0:ℝ) ≤ 1 - p := by linarith [hp.2]
  have hq : ((Set.projIcc (0:ℝ) 1 zero_le_one p : unitInterval) : ℝ) = p := by
    rw [Set.projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2⟩]
  unfold biasedDigits
  rw [cyl_eq_pi, Measure.infinitePi_pi, Finset.prod_range_succ]
  swap
  · intro i _
    exact MeasurableSet.of_discrete
  have h1 : ∀ j ∈ Finset.range n,
      bernoulliMeasure true false (Set.projIcc (0:ℝ) 1 zero_le_one p)
          (if j = n then ({false} : Set Bool) else {w j}) =
        (if w j = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) := by
    intro j hj
    rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
    by_cases hw : w j = true
    · rw [if_pos hw, hw, ber_true, hq]
    · have hw' : w j = false := by simpa using hw
      rw [if_neg hw, hw', ber_false, hq]
  rw [Finset.prod_congr rfl h1, prod_bits, if_pos rfl, ber_false, hq]
  rw [ENNReal.ofReal_mul (pow_nonneg hp0 _), ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow h1p,
    pow_succ]
  ring

theorem biased_lex (p : ℝ) (hp : p ∈ Ioc (0:ℝ) 1) (w : ℕ → Bool) :
    biasedDigits p (lexBelow w) =
      ∑' n : ℕ, if w n = true then
        ENNReal.ofReal (p ^ (earlierOnes w n) * (1 - p) ^ (n - earlierOnes w n + 1)) else 0 := by
  have hU : lexBelow w = ⋃ n : ℕ, (if w n = true then cyl w n else ∅) := by
    ext v
    constructor
    · intro hv
      have h : ∃ n, v n = false ∧ w n = true ∧ ∀ j < n, v j = w j := hv
      obtain ⟨n, h0, h1, h2⟩ := h
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      rw [if_pos h1]
      exact ⟨h0, h2⟩
    · intro hv
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
      by_cases h1 : w n = true
      · rw [if_pos h1] at hn
        have h : v n = false ∧ ∀ j < n, v j = w j := hn
        exact ⟨n, h.1, h1, h.2⟩
      · rw [if_neg h1] at hn
        exact absurd hn (Set.notMem_empty v)
  rw [hU, measure_iUnion]
  · congr 1
    funext n
    by_cases h1 : w n = true
    · rw [if_pos h1, if_pos h1, biased_cyl p hp w n]
    · rw [if_neg h1, if_neg h1, measure_empty]
  · intro n m hnm
    show Disjoint (if w n = true then cyl w n else ∅) (if w m = true then cyl w m else ∅)
    rw [Set.disjoint_left]
    intro v hvn hvm
    by_cases hn : w n = true
    · by_cases hm : w m = true
      · rw [if_pos hn] at hvn
        rw [if_pos hm] at hvm
        have an : v n = false ∧ ∀ j < n, v j = w j := hvn
        have am : v m = false ∧ ∀ j < m, v j = w j := hvm
        rcases Nat.lt_or_gt_of_ne hnm with h | h
        · have h3 := am.2 n h
          rw [an.1, hn] at h3
          exact Bool.false_ne_true h3
        · have h3 := an.2 m h
          rw [am.1, hm] at h3
          exact Bool.false_ne_true h3
      · rw [if_neg hm] at hvm
        exact hvm
    · rw [if_neg hn] at hvn
      exact hvn
  · intro n
    by_cases h1 : w n = true
    · rw [if_pos h1, cyl_eq_pi]
      exact MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => MeasurableSet.of_discrete)
    · rw [if_neg h1]
      exact MeasurableSet.empty

theorem main' : 
    ∀ w : ℕ → Bool,
    (∑' n : ℕ, if w n = true then
      ((↑(n + 2) : ℝ≥0∞) * ↑((n + 1).choose (earlierOnes w n)))⁻¹ else 0) =
    ∫⁻ p in Ioc (0 : ℝ) 1, biasedDigits p (lexBelow w)
    := by
  intro w
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun p hp => biased_lex p hp w)]
  rw [lintegral_tsum]
  · congr 1
    funext n
    by_cases h1 : w n = true
    · simp only [if_pos h1]
      rw [lint_G, coef_eq n _ (earlierOnes_le w n)]
    · simp only [if_neg h1]
      rw [lintegral_zero]
  · intro n
    by_cases h1 : w n = true
    · simp only [if_pos h1]
      exact (ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))).aemeasurable
    · simp only [if_neg h1]
      exact aemeasurable_const

end OMA.MO140702

theorem OMA.solution : type_of% @OMA.S_mo_140702.main := by
  exact OMA.MO140702.main'
