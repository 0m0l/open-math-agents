import OMAStatements.S_mo_332174
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_mo_332174

open scoped BigOperators
open OMA.S_mo_332174

section Helpers

/-! ### 1. Part (1): Exact `L²(𝕋^n)` Characterization -/

private lemma l2_multiplier_iff {n : ℕ} (m : (Fin n → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M) :
    (∀ (S : Finset (Fin n → ℤ)) (u : (Fin n → ℤ) → ℂ),
      ∑ k ∈ S, ‖m k * u k‖ ^ 2 ≤ M ^ 2 * ∑ k ∈ S, ‖u k‖ ^ 2) ↔
    ∀ k : Fin n → ℤ, ‖m k‖ ≤ M := by
  constructor
  · intro h k
    have hk := h {k} (fun _ => 1)
    simp only [Finset.sum_singleton, mul_one, norm_one, one_pow] at hk
    have hnn : 0 ≤ ‖m k‖ := norm_nonneg _
    nlinarith
  · intro h S u
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [norm_mul, mul_pow]
    have hsq : ‖m k‖ ^ 2 ≤ M ^ 2 := by
      have h1 := h k
      have hnn : 0 ≤ ‖m k‖ := norm_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-! ### 2. Torus Characters and Discrete Summation by Parts -/

private lemma torusChar_add (k j : ℤ) (x : ℝ) :
    torusChar (k + j) x = torusChar k x * torusChar j x := by
  unfold torusChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma torusChar_norm (k : ℤ) (x : ℝ) : ‖torusChar k x‖ = 1 := by
  unfold torusChar
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
      (((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma exp_sub_exp_neg_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
  have hneg : -((θ : ℂ) * Complex.I) = (-(θ : ℂ)) * Complex.I := by ring
  rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin]
  ring

private lemma torusChar_one_sub_one (x : ℝ) :
    torusChar 1 x - 1 =
      Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * ((Real.sin (Real.pi * x) : ℝ) : ℂ)) := by
  rw [← exp_sub_exp_neg_I (Real.pi * x), mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  have h1 : (((Real.pi * x : ℝ) : ℂ) * Complex.I + ((Real.pi * x : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) := by
    push_cast; ring
  have h2 : (((Real.pi * x : ℝ) : ℂ) * Complex.I + -(((Real.pi * x : ℝ) : ℂ) * Complex.I)) = 0 := by
    ring
  rw [h1, h2, Complex.exp_zero]
  rfl

private lemma torusChar_one_sub_one_norm (x : ℝ) :
    ‖torusChar 1 x - 1‖ = |2 * Real.sin (Real.pi * x)| := by
  rw [torusChar_one_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma sum_Icc_int_succ_right {α : Type*} [AddCommMonoid α] (f : ℤ → α)
    {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have hmem : b + 1 ∉ Finset.Icc a b := by
    simp only [Finset.mem_Icc]; omega
  have hset : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert hmem, add_comm]

private lemma card_Icc_int_le {a b : ℤ} (hab : a ≤ b) :
    ((Finset.Icc a b).card : ℤ) = b + 1 - a := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + (n : ℤ) := ⟨(b - a).toNat, by omega⟩
  subst hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
    have hmem : (a + (n : ℤ)) + 1 ∉ Finset.Icc a (a + (n : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    have hset : Finset.Icc a ((a + (n : ℤ)) + 1) =
        insert ((a + (n : ℤ)) + 1) (Finset.Icc a (a + (n : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, hset, Finset.card_insert_of_notMem hmem]
    push_cast
    linarith [ih (by omega)]

private lemma summation_by_parts (m : ℤ → ℂ) (a b : ℤ) (hab : a ≤ b) (x : ℝ) :
    (torusChar 1 x - 1) * ∑ k ∈ Finset.Icc a b, m k * torusChar k x =
      m b * torusChar (b + 1) x - m a * torusChar a x -
        ∑ k ∈ Finset.Icc a (b - 1), fwdDiff1 m k * torusChar (k + 1) x := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b = a + (n : ℤ) := ⟨(b - a).toNat, by omega⟩
  subst hn
  induction n with
  | zero =>
    have hempty : Finset.Icc a (a - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton, hempty,
      Finset.sum_empty, sub_zero]
    rw [sub_mul, one_mul]
    have hmul : torusChar 1 x * (m a * torusChar a x) = m a * torusChar (a + 1) x := by
      rw [torusChar_add a 1 x]; ring
    rw [hmul]
  | succ n ih =>
    have hle1 : a ≤ a + (n : ℤ) := by omega
    have hih := ih hle1
    have hstep1 : a + ((n + 1 : ℕ) : ℤ) = (a + (n : ℤ)) + 1 := by push_cast; ring
    rw [hstep1, sum_Icc_int_succ_right (fun k => m k * torusChar k x) (by omega),
      mul_add, hih]
    have hright :
        ∑ k ∈ Finset.Icc a (a + (n : ℤ) + 1 - 1), fwdDiff1 m k * torusChar (k + 1) x =
          (∑ k ∈ Finset.Icc a (a + (n : ℤ) - 1), fwdDiff1 m k * torusChar (k + 1) x) +
            fwdDiff1 m (a + (n : ℤ)) * torusChar (a + (n : ℤ) + 1) x := by
      have heq : a + (n : ℤ) + 1 - 1 = (a + (n : ℤ) - 1) + 1 := by omega
      rw [heq, sum_Icc_int_succ_right (fun k => fwdDiff1 m k * torusChar (k + 1) x) (by omega)]
      have heq2 : a + (n : ℤ) - 1 + 1 = a + (n : ℤ) := by omega
      rw [heq2]
    rw [hright]
    have hmul : (torusChar 1 x - 1) * (m (a + (n : ℤ) + 1) * torusChar (a + (n : ℤ) + 1) x) =
        m (a + (n : ℤ) + 1) * torusChar (a + (n : ℤ) + 1 + 1) x -
          m (a + (n : ℤ) + 1) * torusChar (a + (n : ℤ) + 1) x := by
      rw [sub_mul, one_mul, torusChar_add (a + (n : ℤ) + 1) 1 x]
      ring
    rw [hmul]
    unfold fwdDiff1
    ring

/-! ### 3. Dyadic Littlewood–Paley Tent Partition and Order-2 Kernel Decay -/

private lemma dyadicTent_zero_of_le {j : ℕ} (hj : 1 ≤ j) {k : ℤ}
    (hk : k ≤ (2 : ℤ) ^ (j - 1)) : dyadicTent j k = 0 := by
  have hj0 : j ≠ 0 := by omega
  unfold dyadicTent
  rw [if_neg hj0]
  by_cases hlt : k < (2 : ℤ) ^ (j - 1)
  · have h1 : ¬((2 : ℤ) ^ (j - 1) ≤ k ∧ k ≤ (2 : ℤ) ^ j) := by omega
    have h2 : ¬((2 : ℤ) ^ j < k ∧ k ≤ (2 : ℤ) ^ (j + 1)) := by
      have : (2 : ℤ) ^ (j - 1) ≤ (2 : ℤ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    rw [if_neg h1, if_neg h2]
  · have heq : k = (2 : ℤ) ^ (j - 1) := by omega
    subst heq
    have hle : (2 : ℤ) ^ (j - 1) ≤ (2 : ℤ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [if_pos ⟨le_rfl, hle⟩]
    push_cast
    simp

private lemma dyadicTent_zero_of_ge {j : ℕ} (hj : 1 ≤ j) {k : ℤ}
    (hk : (2 : ℤ) ^ (j + 1) ≤ k) : dyadicTent j k = 0 := by
  have hj0 : j ≠ 0 := by omega
  unfold dyadicTent
  rw [if_neg hj0]
  have hlt : (2 : ℤ) ^ j < (2 : ℤ) ^ (j + 1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  by_cases heq : k = (2 : ℤ) ^ (j + 1)
  · subst heq
    have h1 : ¬((2 : ℤ) ^ (j - 1) ≤ (2 : ℤ) ^ (j + 1) ∧ (2 : ℤ) ^ (j + 1) ≤ (2 : ℤ) ^ j) := by
      omega
    rw [if_neg h1, if_pos ⟨hlt, le_rfl⟩]
    push_cast
    simp
  · have h1 : ¬((2 : ℤ) ^ (j - 1) ≤ k ∧ k ≤ (2 : ℤ) ^ j) := by omega
    have h2 : ¬((2 : ℤ) ^ j < k ∧ k ≤ (2 : ℤ) ^ (j + 1)) := by omega
    rw [if_neg h1, if_neg h2]

private lemma dyadicTent_partition (M : ℕ) (hM : 1 ≤ M) (k : ℤ) (hk1 : 1 ≤ k)
    (hkM : k ≤ (2 : ℤ) ^ M) :
    ∑ j ∈ Finset.range (M + 1), dyadicTent j k = 1 := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hk12 : k = 1 ∨ k = 2 := by omega
      rcases hk12 with rfl | rfl
      · simp [dyadicTent]
      · simp [dyadicTent]; norm_num
    · have hM1 : 1 ≤ M := by omega
      by_cases hk_le : k ≤ (2 : ℤ) ^ M
      · rw [Finset.sum_range_succ, ih hM1 hk_le, dyadicTent_zero_of_le (by omega) (by simpa using hk_le),
          add_zero]
      · have hk_gt : (2 : ℤ) ^ M < k := by omega
        have hzero_lt : ∀ j ∈ Finset.range M, dyadicTent j k = 0 := by
          intro j hj
          have hjM : j < M := Finset.mem_range.mp hj
          by_cases hj0 : j = 0
          · subst hj0
            have hk_ne1 : k ≠ 1 := by
              have : (1 : ℤ) ≤ (2 : ℤ) ^ M := one_le_pow₀ (by norm_num)
              omega
            simp [dyadicTent, hk_ne1]
          · apply dyadicTent_zero_of_ge (by omega)
            have hpow : (2 : ℤ) ^ (j + 1) ≤ (2 : ℤ) ^ M :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            omega
        rw [Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_eq_zero hzero_lt, zero_add]
        have hM_val : dyadicTent M k = ((2 : ℝ) ^ (M + 1) - (k : ℝ)) / (2 : ℝ) ^ M := by
          unfold dyadicTent
          rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hk_gt, hkM⟩]
        have hM1_val : dyadicTent (M + 1) k = ((k : ℝ) - (2 : ℝ) ^ M) / (2 : ℝ) ^ M := by
          unfold dyadicTent
          rw [if_neg (by omega)]
          simp only [Nat.add_sub_cancel]
          rw [if_pos ⟨by omega, hkM⟩]
        rw [hM_val, hM1_val]
        have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
        field_simp [hpos]
        ring

private lemma dyadicTent_nonneg (j : ℕ) (k : ℤ) : 0 ≤ dyadicTent j k := by
  unfold dyadicTent
  split_ifs with h0 h1 h2 h3
  · norm_num
  · norm_num
  · have hk : ((2 : ℝ) ^ (j - 1)) ≤ (k : ℝ) := by exact_mod_cast h2.1
    exact div_nonneg (by linarith) (by positivity)
  · have hk : (k : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast h3.2
    exact div_nonneg (by linarith) (by positivity)
  · exact le_rfl

private lemma dyadicTent_le_one (j : ℕ) (k : ℤ) : dyadicTent j k ≤ 1 := by
  unfold dyadicTent
  split_ifs with h0 h1 h2 h3
  · norm_num
  · norm_num
  · have hk : (k : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast h2.2
    have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
    rw [div_le_one hpos]
    linarith
  · have hk : (2 : ℝ) ^ j < (k : ℝ) := by exact_mod_cast h3.1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [div_le_one hpos]
    have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
    linarith
  · norm_num

private lemma dyadicTent_diff1 {j : ℕ} (hj : 1 ≤ j) (k : ℤ) :
    dyadicTent j (k + 1) - dyadicTent j k =
      if (2 : ℤ) ^ (j - 1) ≤ k ∧ k < (2 : ℤ) ^ j then 2 / (2 : ℝ) ^ j
      else if (2 : ℤ) ^ j ≤ k ∧ k < (2 : ℤ) ^ (j + 1) then -(1 / (2 : ℝ) ^ j)
      else 0 := by
  have hj0 : j ≠ 0 := by omega
  have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hpos' : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
  have hp1 : (2 : ℤ) ^ (j - 1) < (2 : ℤ) ^ j := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hp2 : (2 : ℤ) ^ j < (2 : ℤ) ^ (j + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  by_cases h1 : (2 : ℤ) ^ (j - 1) ≤ k ∧ k < (2 : ℤ) ^ j
  · rw [if_pos h1]
    have ha : dyadicTent j k = ((k : ℝ) - (2 : ℝ) ^ (j - 1)) / (2 : ℝ) ^ (j - 1) := by
      unfold dyadicTent; rw [if_neg hj0, if_pos ⟨h1.1, by omega⟩]
    have hb : dyadicTent j (k + 1) = (((k + 1 : ℤ) : ℝ) - (2 : ℝ) ^ (j - 1)) / (2 : ℝ) ^ (j - 1) := by
      unfold dyadicTent; rw [if_neg hj0, if_pos ⟨by omega, by omega⟩]
    rw [ha, hb]
    push_cast
    field_simp [hpos.ne', hpos'.ne']
    linarith
  · rw [if_neg h1]
    by_cases h2 : (2 : ℤ) ^ j ≤ k ∧ k < (2 : ℤ) ^ (j + 1)
    · rw [if_pos h2]
      have hb : dyadicTent j (k + 1) = ((2 : ℝ) ^ (j + 1) - ((k + 1 : ℤ) : ℝ)) / (2 : ℝ) ^ j := by
        unfold dyadicTent; rw [if_neg hj0, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
      have ha : dyadicTent j k = ((2 : ℝ) ^ (j + 1) - (k : ℝ)) / (2 : ℝ) ^ j := by
        by_cases hkj : k = (2 : ℤ) ^ j
        · subst hkj
          unfold dyadicTent; rw [if_neg hj0, if_pos ⟨by omega, le_rfl⟩]
          push_cast
          field_simp [hpos.ne', hpos'.ne']
          rw [h2j1, h2j]; ring
        · unfold dyadicTent; rw [if_neg hj0, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
      rw [ha, hb]
      push_cast
      field_simp [hpos.ne']
      ring
    · rw [if_neg h2]
      have hcases : k + 1 ≤ (2 : ℤ) ^ (j - 1) ∨ (2 : ℤ) ^ (j + 1) ≤ k := by omega
      rcases hcases with hlt | hgt
      · rw [dyadicTent_zero_of_le hj hlt, dyadicTent_zero_of_le hj (by omega), sub_self]
      · rw [dyadicTent_zero_of_ge hj (by omega), dyadicTent_zero_of_ge hj hgt, sub_self]

private lemma dyadicTent_diff1_abs_le {j : ℕ} (hj : 1 ≤ j) (k : ℤ) :
    |dyadicTent j (k + 1) - dyadicTent j k| ≤ 2 / (2 : ℝ) ^ j := by
  rw [dyadicTent_diff1 hj k]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) hpos.le
  · rw [abs_zero]; positivity

private lemma dyadicTent_diff2_sum {j : ℕ} (hj : 2 ≤ j) :
    ∑ k ∈ Finset.Icc ((2 : ℤ) ^ (j - 1) - 1) ((2 : ℤ) ^ (j + 1) - 1),
      |(dyadicTent j (k + 2) - dyadicTent j (k + 1)) -
        (dyadicTent j (k + 1) - dyadicTent j k)| = 6 / (2 : ℝ) ^ j := by
  have hj1 : 1 ≤ j := by omega
  set a : ℤ := (2 : ℤ) ^ (j - 1) - 1
  set b : ℤ := (2 : ℤ) ^ j - 1
  set c : ℤ := (2 : ℤ) ^ (j + 1) - 1
  have hab : a < b := by
    have : (2 : ℤ) ^ (j - 1) < (2 : ℤ) ^ j := pow_lt_pow_right₀ (by norm_num) (by omega)
    omega
  have hbc : b < c := by
    have : (2 : ℤ) ^ j < (2 : ℤ) ^ (j + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    omega
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  set f : ℤ → ℝ := fun k =>
    |(dyadicTent j (k + 2) - dyadicTent j (k + 1)) - (dyadicTent j (k + 1) - dyadicTent j k)|
  have hf_val : ∀ k : ℤ, f k =
      if k = a then 2 / (2 : ℝ) ^ j
      else if k = b then 3 / (2 : ℝ) ^ j
      else if k = c then 1 / (2 : ℝ) ^ j
      else 0 := by
    intro k
    have h1 := dyadicTent_diff1 hj1 (k + 1)
    have h2 := dyadicTent_diff1 hj1 k
    have hk2 : k + 1 + 1 = k + 2 := by omega
    rw [hk2] at h1
    dsimp only [f]
    rw [h1, h2]
    by_cases hka : k = a
    · subst hka
      rw [if_pos rfl]
      have h1a : (2 : ℤ) ^ (j - 1) ≤ a + 1 ∧ a + 1 < (2 : ℤ) ^ j := by omega
      have h2a : ¬((2 : ℤ) ^ (j - 1) ≤ a ∧ a < (2 : ℤ) ^ j) := by omega
      have h3a : ¬((2 : ℤ) ^ j ≤ a ∧ a < (2 : ℤ) ^ (j + 1)) := by omega
      rw [if_pos h1a, if_neg h2a, if_neg h3a, sub_zero, abs_of_nonneg (by positivity)]
    · rw [if_neg hka]
      by_cases hkb : k = b
      · subst hkb
        rw [if_pos rfl]
        have h1b : ¬((2 : ℤ) ^ (j - 1) ≤ b + 1 ∧ b + 1 < (2 : ℤ) ^ j) := by omega
        have h2b : (2 : ℤ) ^ j ≤ b + 1 ∧ b + 1 < (2 : ℤ) ^ (j + 1) := by omega
        have h3b : (2 : ℤ) ^ (j - 1) ≤ b ∧ b < (2 : ℤ) ^ j := by omega
        rw [if_neg h1b, if_pos h2b, if_pos h3b]
        have hsub : -(1 / (2 : ℝ) ^ j) - 2 / (2 : ℝ) ^ j = -(3 / (2 : ℝ) ^ j) := by ring
        rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
      · rw [if_neg hkb]
        by_cases hkc : k = c
        · subst hkc
          rw [if_pos rfl]
          have h1c : ¬((2 : ℤ) ^ (j - 1) ≤ c + 1 ∧ c + 1 < (2 : ℤ) ^ j) := by omega
          have h2c : ¬((2 : ℤ) ^ j ≤ c + 1 ∧ c + 1 < (2 : ℤ) ^ (j + 1)) := by omega
          have h3c : ¬((2 : ℤ) ^ (j - 1) ≤ c ∧ c < (2 : ℤ) ^ j) := by omega
          have h4c : (2 : ℤ) ^ j ≤ c ∧ c < (2 : ℤ) ^ (j + 1) := by omega
          rw [if_neg h1c, if_neg h2c, if_neg h3c, if_pos h4c, zero_sub, neg_neg,
            abs_of_nonneg (by positivity)]
        · rw [if_neg hkc]
          split_ifs <;> first | (simp; done) | omega
  have hsub : ({a, b, c} : Finset ℤ) ⊆ Finset.Icc a c := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_Icc]
    rcases hk with rfl | rfl | rfl <;> omega
  rw [← Finset.sum_subset hsub]
  · have hna : a ∉ ({b, c} : Finset ℤ) := by simp [hab.ne, (lt_trans hab hbc).ne]
    have hnb : b ∉ ({c} : Finset ℤ) := by simp [hbc.ne]
    rw [Finset.sum_insert hna, Finset.sum_insert hnb, Finset.sum_singleton]
    change f a + (f b + f c) = 6 / (2 : ℝ) ^ j
    rw [hf_val a, hf_val b, hf_val c]
    rw [if_pos rfl, if_neg hab.ne', if_pos rfl, if_neg (lt_trans hab hbc).ne',
      if_neg hbc.ne', if_pos rfl]
    ring
  · intro k _ hnot
    change f k = 0
    rw [hf_val k]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [if_neg hnot.1, if_neg hnot.2.1, if_neg hnot.2.2]

private lemma fwdDiff2_mul_tent (m : ℤ → ℂ) (j : ℕ) (k : ℤ) :
    fwdDiff2 (fun t => ((dyadicTent j t : ℝ) : ℂ) * m t) k =
      ((dyadicTent j (k + 2) : ℝ) : ℂ) * fwdDiff2 m k +
      2 * (((dyadicTent j (k + 2) - dyadicTent j (k + 1) : ℝ) : ℂ)) * fwdDiff1 m k +
      (((dyadicTent j (k + 2) - dyadicTent j (k + 1)) -
        (dyadicTent j (k + 1) - dyadicTent j k) : ℝ) : ℂ) * m k := by
  unfold fwdDiff2 fwdDiff1
  have hk2 : k + 1 + 1 = k + 2 := by omega
  rw [hk2]
  push_cast
  ring

private lemma dyadicKernel_trivial_bound {m : ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : IsDiscreteMikhlin1 m B) {j : ℕ} (hj : 2 ≤ j) (x : ℝ) :
    ‖dyadicKernel m j x‖ ≤ (2 : ℝ) ^ (j + 1) * B := by
  unfold dyadicKernel
  have h1 : ‖∑ k ∈ Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1)),
      ((dyadicTent j k : ℝ) : ℂ) * m k * torusChar k x‖ ≤
      ∑ k ∈ Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1)),
        ‖((dyadicTent j k : ℝ) : ℂ) * m k * torusChar k x‖ :=
    norm_sum_le _ _
  have h2 : ∑ k ∈ Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1)),
      ‖((dyadicTent j k : ℝ) : ℂ) * m k * torusChar k x‖ ≤
      ∑ _k ∈ Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1)), B := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [norm_mul, norm_mul, torusChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (dyadicTent_nonneg j k)]
    calc dyadicTent j k * ‖m k‖ ≤ 1 * B :=
          mul_le_mul (dyadicTent_le_one j k) (hm.1 k) (norm_nonneg _) (by norm_num)
      _ = B := one_mul B
  have hcard : ((Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1))).card : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    have hpow : (2 : ℤ) ^ (j - 1) ≤ (2 : ℤ) ^ (j + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (j - 1) := by
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have hc : ((Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1))).card : ℤ) ≤ (2 : ℤ) ^ (j + 1) := by
      rw [card_Icc_int_le hpow]
      omega
    exact_mod_cast hc
  calc ‖dyadicKernel m j x‖
      ≤ ∑ _k ∈ Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1)), B := le_trans h1 h2
    _ = ((Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1))).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (j + 1) * B := mul_le_mul_of_nonneg_right hcard hB

private lemma dyadicKernel_order2_bound {m : ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : IsDiscreteMikhlin1 m B) {j : ℕ} (hj : 2 ≤ j) (x : ℝ) :
    (2 * Real.sin (Real.pi * x)) ^ 2 * ‖dyadicKernel m j x‖ ≤ 30 * B / (2 : ℝ) ^ j := by
  have hj1 : 1 ≤ j := by omega
  set a : ℤ := (2 : ℤ) ^ (j - 1) - 1
  set c : ℤ := (2 : ℤ) ^ (j + 1) - 1
  set g : ℤ → ℂ := fun k => ((dyadicTent j k : ℝ) : ℂ) * m k
  have hga : g a = 0 := by
    simp [g, dyadicTent_zero_of_le hj1 (by omega : a ≤ (2 : ℤ) ^ (j - 1))]
  have hga1 : g (a + 1) = 0 := by
    simp [g, dyadicTent_zero_of_le hj1 (by omega : a + 1 ≤ (2 : ℤ) ^ (j - 1))]
  have hgc1 : g (c + 1) = 0 := by
    simp [g, dyadicTent_zero_of_ge hj1 (by omega : (2 : ℤ) ^ (j + 1) ≤ c + 1)]
  have hgc2 : g (c + 2) = 0 := by
    simp [g, dyadicTent_zero_of_ge hj1 (by omega : (2 : ℤ) ^ (j + 1) ≤ c + 2)]
  have hKeq : dyadicKernel m j x = ∑ k ∈ Finset.Icc a (c + 2), g k * torusChar k x := by
    unfold dyadicKernel
    have hsub : Finset.Icc ((2 : ℤ) ^ (j - 1)) ((2 : ℤ) ^ (j + 1)) ⊆ Finset.Icc a (c + 2) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    rw [Finset.sum_subset hsub]
    intro k hk hnot
    simp only [Finset.mem_Icc] at hk hnot
    have hcases : k = a ∨ k = c + 2 := by omega
    rcases hcases with rfl | rfl
    · change g a * torusChar a x = 0; rw [hga, zero_mul]
    · change g (c + 2) * torusChar (c + 2) x = 0; rw [hgc2, zero_mul]
  have hac : a ≤ c := by
    have : (2 : ℤ) ^ (j - 1) < (2 : ℤ) ^ (j + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    omega
  have hsbp1 : (torusChar 1 x - 1) * dyadicKernel m j x =
      -∑ k ∈ Finset.Icc a (c + 1), fwdDiff1 g k * torusChar (k + 1) x := by
    rw [hKeq]
    have h1 := summation_by_parts g a (c + 2) (by omega) x
    have hc21 : c + 2 - 1 = c + 1 := by omega
    rw [hc21, hga, hgc2, zero_mul, zero_mul, sub_self, zero_sub] at h1
    exact h1
  have hsbp2 : (torusChar 1 x - 1) ^ 2 * dyadicKernel m j x =
      ∑ k ∈ Finset.Icc a c, fwdDiff2 g k * torusChar (k + 2) x := by
    have h1 : (torusChar 1 x - 1) ^ 2 * dyadicKernel m j x =
        -((torusChar 1 x - 1) * ∑ k ∈ Finset.Icc a (c + 1), fwdDiff1 g k * torusChar (k + 1) x) := by
      rw [sq, mul_assoc, hsbp1]; ring
    rw [h1]
    have hshift : ∑ k ∈ Finset.Icc a (c + 1), fwdDiff1 g k * torusChar (k + 1) x =
        torusChar 1 x * ∑ k ∈ Finset.Icc a (c + 1), fwdDiff1 g k * torusChar k x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [torusChar_add k 1 x]; ring
    rw [hshift]
    have hmul : (torusChar 1 x - 1) * (torusChar 1 x * ∑ k ∈ Finset.Icc a (c + 1), fwdDiff1 g k * torusChar k x) =
        torusChar 1 x * ((torusChar 1 x - 1) * ∑ k ∈ Finset.Icc a (c + 1), fwdDiff1 g k * torusChar k x) := by
      ring
    rw [hmul, summation_by_parts (fwdDiff1 g) a (c + 1) (by omega) x]
    have hdga : fwdDiff1 g a = 0 := by simp [fwdDiff1, hga, hga1]
    have hdgc : fwdDiff1 g (c + 1) = 0 := by
      have hc11 : c + 1 + 1 = c + 2 := by omega
      simp [fwdDiff1, hc11, hgc1, hgc2]
    have hc1 : c + 1 - 1 = c := by omega
    rw [hdga, hdgc, hc1, zero_mul, zero_mul, sub_self, zero_sub, mul_neg, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hk2 : k + 2 = (k + 1) + 1 := by omega
    rw [hk2, torusChar_add (k + 1) 1 x]
    unfold fwdDiff2
    ring
  have hnorm_lhs : ‖(torusChar 1 x - 1) ^ 2 * dyadicKernel m j x‖ =
      (2 * Real.sin (Real.pi * x)) ^ 2 * ‖dyadicKernel m j x‖ := by
    rw [norm_mul, norm_pow, torusChar_one_sub_one_norm, sq_abs]
  rw [← hnorm_lhs, hsbp2]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h2j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hcard : ((Finset.Icc a c).card : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    have hge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (j - 1) := by
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (j - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have hc : ((Finset.Icc a c).card : ℤ) ≤ (2 : ℤ) ^ (j + 1) := by
      rw [card_Icc_int_le hac]
      omega
    exact_mod_cast hc
  have hsum_le :
      ‖∑ k ∈ Finset.Icc a c, fwdDiff2 g k * torusChar (k + 2) x‖ ≤
        ∑ k ∈ Finset.Icc a c,
          (4 * B / ((2 : ℝ) ^ j) ^ 2 + 8 * B / ((2 : ℝ) ^ j) ^ 2 +
            |(dyadicTent j (k + 2) - dyadicTent j (k + 1)) -
              (dyadicTent j (k + 1) - dyadicTent j k)| * B) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k hk => ?_))
    rw [norm_mul, torusChar_norm, mul_one]
    have hka : (2 : ℤ) ^ (j - 1) - 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_nonneg : (0 : ℤ) ≤ k := by
      have : (1 : ℤ) ≤ (2 : ℤ) ^ (j - 1) := one_le_pow₀ (by norm_num)
      omega
    have hk_lb : (2 : ℝ) ^ (j - 1) ≤ 1 + |(k : ℝ)| := by
      have hk1 : (2 : ℝ) ^ (j - 1) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : (2 : ℤ) ^ (j - 1) ≤ k + 1)
      have habs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (by exact_mod_cast hk_nonneg)
      linarith
    have h2jm1_pos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
    have hdm1 : ‖fwdDiff1 m k‖ ≤ 2 * B / (2 : ℝ) ^ j := by
      have h1 := hm.2.1 k
      have h2 : (2 : ℝ) ^ (j - 1) * ‖fwdDiff1 m k‖ ≤ B :=
        le_trans (mul_le_mul_of_nonneg_right hk_lb (norm_nonneg _)) h1
      rw [le_div_iff₀ hpos, h2j]
      linarith
    have hdm2 : ‖fwdDiff2 m k‖ ≤ 4 * B / ((2 : ℝ) ^ j) ^ 2 := by
      have h1 := hm.2.2 k
      have hsq : ((2 : ℝ) ^ (j - 1)) ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith
      have h2 : ((2 : ℝ) ^ (j - 1)) ^ 2 * ‖fwdDiff2 m k‖ ≤ B :=
        le_trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)) h1
      rw [le_div_iff₀ (sq_pos_of_pos hpos)]
      have hsq2 : ((2 : ℝ) ^ j) ^ 2 = 4 * ((2 : ℝ) ^ (j - 1)) ^ 2 := by rw [h2j]; ring
      rw [hsq2]
      linarith
    change ‖fwdDiff2 (fun t => ((dyadicTent j t : ℝ) : ℂ) * m t) k‖ ≤ _
    rw [fwdDiff2_mul_tent]
    have htri1 := norm_add_le
      (((dyadicTent j (k + 2) : ℝ) : ℂ) * fwdDiff2 m k +
        2 * (((dyadicTent j (k + 2) - dyadicTent j (k + 1) : ℝ) : ℂ)) * fwdDiff1 m k)
      ((((dyadicTent j (k + 2) - dyadicTent j (k + 1)) -
        (dyadicTent j (k + 1) - dyadicTent j k) : ℝ) : ℂ) * m k)
    have htri2 := norm_add_le
      (((dyadicTent j (k + 2) : ℝ) : ℂ) * fwdDiff2 m k)
      (2 * (((dyadicTent j (k + 2) - dyadicTent j (k + 1) : ℝ) : ℂ)) * fwdDiff1 m k)
    have ht1 : ‖((dyadicTent j (k + 2) : ℝ) : ℂ) * fwdDiff2 m k‖ ≤ 4 * B / ((2 : ℝ) ^ j) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (dyadicTent_nonneg _ _)]
      calc dyadicTent j (k + 2) * ‖fwdDiff2 m k‖
          ≤ 1 * (4 * B / ((2 : ℝ) ^ j) ^ 2) :=
            mul_le_mul (dyadicTent_le_one _ _) hdm2 (norm_nonneg _) (by norm_num)
        _ = 4 * B / ((2 : ℝ) ^ j) ^ 2 := one_mul _
    have ht2 : ‖2 * (((dyadicTent j (k + 2) - dyadicTent j (k + 1) : ℝ) : ℂ)) * fwdDiff1 m k‖ ≤
        8 * B / ((2 : ℝ) ^ j) ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n]
      have hd1 := dyadicTent_diff1_abs_le hj1 (k + 1)
      have hk11 : k + 1 + 1 = k + 2 := by omega
      rw [hk11] at hd1
      calc 2 * |dyadicTent j (k + 2) - dyadicTent j (k + 1)| * ‖fwdDiff1 m k‖
          ≤ 2 * (2 / (2 : ℝ) ^ j) * (2 * B / (2 : ℝ) ^ j) := by
            have h1 := mul_le_mul_of_nonneg_left hd1 (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul h1 hdm1 (norm_nonneg _) (by positivity)
        _ = 8 * B / ((2 : ℝ) ^ j) ^ 2 := by ring
    have ht3 : ‖((((dyadicTent j (k + 2) - dyadicTent j (k + 1)) -
        (dyadicTent j (k + 1) - dyadicTent j k) : ℝ) : ℂ)) * m k‖ ≤
        |(dyadicTent j (k + 2) - dyadicTent j (k + 1)) -
          (dyadicTent j (k + 1) - dyadicTent j k)| * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hm.1 k) (abs_nonneg _)
    linarith
  refine le_trans hsum_le ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    dyadicTent_diff2_sum hj, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hpart1 : ((Finset.Icc a c).card : ℝ) * (4 * B / ((2 : ℝ) ^ j) ^ 2) ≤ 8 * B / (2 : ℝ) ^ j := by
    calc ((Finset.Icc a c).card : ℝ) * (4 * B / ((2 : ℝ) ^ j) ^ 2)
        ≤ (2 : ℝ) ^ (j + 1) * (4 * B / ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 * B / (2 : ℝ) ^ j := by
          rw [pow_succ]; field_simp [hpos.ne']; ring
  have hpart2 : ((Finset.Icc a c).card : ℝ) * (8 * B / ((2 : ℝ) ^ j) ^ 2) ≤ 16 * B / (2 : ℝ) ^ j := by
    calc ((Finset.Icc a c).card : ℝ) * (8 * B / ((2 : ℝ) ^ j) ^ 2)
        ≤ (2 : ℝ) ^ (j + 1) * (8 * B / ((2 : ℝ) ^ j) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 16 * B / (2 : ℝ) ^ j := by
          rw [pow_succ]; field_simp [hpos.ne']; ring
  have hsum30 : 8 * B / (2 : ℝ) ^ j + 16 * B / (2 : ℝ) ^ j + 6 / (2 : ℝ) ^ j * B =
      30 * B / (2 : ℝ) ^ j := by ring
  linarith

private lemma geom_sum_two_pow (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (N + 1) - 1 := by
  induction N with
  | zero => simp; norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have : (2 : ℝ) ^ (N + 1 + 1) = 2 * (2 : ℝ) ^ (N + 1) := by rw [pow_succ]; ring
    linarith

private lemma geom_sum_half_pow (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / 2) ^ k ≤ 2 := by
  have h : ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) / 2) ^ k = 2 - ((1 : ℝ) / 2) ^ N := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ N := by positivity
  linarith

private lemma dyadic_cz_uniform_bound {m : ℤ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : IsDiscreteMikhlin1 m B) (M : ℕ) {x : ℝ} (hs : Real.sin (Real.pi * x) ≠ 0) :
    ‖∑ j ∈ Finset.Icc 2 M, dyadicKernel m j x‖ ≤ 19 * B / |Real.sin (Real.pi * x)| := by
  set s : ℝ := |Real.sin (Real.pi * x)|
  have hspos : 0 < s := abs_pos.mpr hs
  set S : Finset ℕ := Finset.Icc 2 M
  set S₁ : Finset ℕ := S.filter (fun j => (2 : ℝ) ^ j * s ≤ 1)
  set S₂ : Finset ℕ := S.filter (fun j => ¬((2 : ℝ) ^ j * s ≤ 1))
  have hsplit : ∑ j ∈ S, ‖dyadicKernel m j x‖ =
      (∑ j ∈ S₁, ‖dyadicKernel m j x‖) + (∑ j ∈ S₂, ‖dyadicKernel m j x‖) :=
    (Finset.sum_filter_add_sum_filter_not S (fun j => (2 : ℝ) ^ j * s ≤ 1) _).symm
  have hbound1 : ∑ j ∈ S₁, ‖dyadicKernel m j x‖ ≤ 4 * B / s := by
    by_cases hne : S₁.Nonempty
    · set J := S₁.max' hne
      have hJmem : J ∈ S₁ := Finset.max'_mem S₁ hne
      have hJle : (2 : ℝ) ^ J * s ≤ 1 := (Finset.mem_filter.mp hJmem).2
      have hsub : S₁ ⊆ Finset.range (J + 1) := by
        intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S₁ j hj))
      have h1 : ∑ j ∈ S₁, ‖dyadicKernel m j x‖ ≤ ∑ j ∈ S₁, (2 : ℝ) ^ (j + 1) * B := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        exact dyadicKernel_trivial_bound hB hm hj2 x
      have h2 : ∑ j ∈ S₁, (2 : ℝ) ^ (j + 1) * B ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (j + 1) * B :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
      have h3 : ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (j + 1) * B =
          (2 * ((2 : ℝ) ^ (J + 1) - 1)) * B := by
        rw [← Finset.sum_mul]
        congr 1
        have : ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (j + 1) =
            2 * ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
        rw [this, geom_sum_two_pow]
      have h4 : 2 * ((2 : ℝ) ^ (J + 1) - 1) ≤ 4 * (2 : ℝ) ^ J := by
        rw [pow_succ]; linarith
      have h5 : 4 * (2 : ℝ) ^ J ≤ 4 / s := by
        rw [le_div_iff₀ hspos]; linarith
      calc ∑ j ∈ S₁, ‖dyadicKernel m j x‖
          ≤ (2 * ((2 : ℝ) ^ (J + 1) - 1)) * B := by rw [← h3]; exact le_trans h1 h2
        _ ≤ (4 / s) * B := mul_le_mul_of_nonneg_right (le_trans h4 h5) hB
        _ = 4 * B / s := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hbound2 : ∑ j ∈ S₂, ‖dyadicKernel m j x‖ ≤ 15 * B / s := by
    by_cases hne : S₂.Nonempty
    · set J := S₂.min' hne
      have hJmem : J ∈ S₂ := Finset.min'_mem S₂ hne
      have hJgt : 1 < (2 : ℝ) ^ J * s := lt_of_not_ge (Finset.mem_filter.mp hJmem).2
      have h1 : ∑ j ∈ S₂, ‖dyadicKernel m j x‖ ≤
          ∑ j ∈ S₂, (30 * B / (4 * s ^ 2)) * ((1 : ℝ) / 2) ^ j := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        have ho2 := dyadicKernel_order2_bound hB hm hj2 x
        have hsin_sq : (2 * Real.sin (Real.pi * x)) ^ 2 = 4 * s ^ 2 := by
          simp only [s, sq_abs]; ring
        rw [hsin_sq] at ho2
        have h4s : 0 < 4 * s ^ 2 := by positivity
        have hle : ‖dyadicKernel m j x‖ ≤ (30 * B / (2 : ℝ) ^ j) / (4 * s ^ 2) :=
          (le_div_iff₀' h4s).mpr ho2
        refine le_trans hle (le_of_eq ?_)
        rw [one_div_pow]
        field_simp [h4s.ne', (show (2 : ℝ) ^ j ≠ 0 by positivity)]
      have h2 : ∑ j ∈ S₂, ((1 : ℝ) / 2) ^ j ≤ 2 * ((1 : ℝ) / 2) ^ J := by
        have hsub : S₂ ⊆ (Finset.range (M + 1)).image (fun k => J + k) := by
          intro j hj
          have hJj : J ≤ j := Finset.min'_le S₂ j hj
          have hjM : j ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
          exact Finset.mem_image.mpr ⟨j - J, Finset.mem_range.mpr (by omega), by omega⟩
        have ha : ∑ j ∈ S₂, ((1 : ℝ) / 2) ^ j ≤
            ∑ j ∈ (Finset.range (M + 1)).image (fun k => J + k), ((1 : ℝ) / 2) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        have hb : ∑ j ∈ (Finset.range (M + 1)).image (fun k => J + k), ((1 : ℝ) / 2) ^ j =
            ((1 : ℝ) / 2) ^ J * ∑ k ∈ Finset.range (M + 1), ((1 : ℝ) / 2) ^ k := by
          rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h), Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by rw [pow_add])
        rw [hb] at ha
        have hc := mul_le_mul_of_nonneg_left (geom_sum_half_pow M) (by positivity : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ J)
        linarith
      have hinv : ((1 : ℝ) / 2) ^ J ≤ s := by
        rw [one_div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ J)]
        linarith
      calc ∑ j ∈ S₂, ‖dyadicKernel m j x‖
          ≤ (30 * B / (4 * s ^ 2)) * ∑ j ∈ S₂, ((1 : ℝ) / 2) ^ j := by
            rw [Finset.mul_sum]; exact h1
        _ ≤ (30 * B / (4 * s ^ 2)) * (2 * s) :=
            mul_le_mul_of_nonneg_left (le_trans h2 (by linarith)) (by positivity)
        _ = 15 * B / s := by field_simp [hspos.ne']; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  calc ‖∑ j ∈ S, dyadicKernel m j x‖
      ≤ ∑ j ∈ S, ‖dyadicKernel m j x‖ := norm_sum_le _ _
    _ = (∑ j ∈ S₁, ‖dyadicKernel m j x‖) + (∑ j ∈ S₂, ‖dyadicKernel m j x‖) := hsplit
    _ ≤ 4 * B / s + 15 * B / s := add_le_add hbound1 hbound2
    _ = 19 * B / s := by ring

/-! ### 4. Part (3): Continuous-to-Discrete Hörmander–Mikhlin Transference on `ℝ^n → ℤ^n` -/

private lemma euclidNormN_update_lower {n : ℕ} (k : Fin n → ℤ) (i : Fin n)
    (hk : 2 ≤ euclidNormN (intToRealN k)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    euclidNormN (intToRealN k) / 2 ≤
      euclidNormN (Function.update (intToRealN k) i ((k i : ℝ) + t)) := by
  set R := euclidNormN (intToRealN k)
  have hRnn : 0 ≤ euclidNormSqN (intToRealN k) :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hRsq : R ^ 2 = euclidNormSqN (intToRealN k) := Real.sq_sqrt hRnn
  have hki_sq : ((k i : ℝ)) ^ 2 ≤ R ^ 2 := by
    rw [hRsq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ((intToRealN k) j)) (Finset.mem_univ i)
  have hki_abs : -(R) ≤ (k i : ℝ) := by nlinarith
  have hupd_sq : euclidNormSqN (Function.update (intToRealN k) i ((k i : ℝ) + t)) =
      euclidNormSqN (intToRealN k) + 2 * t * (k i : ℝ) + t ^ 2 := by
    unfold euclidNormSqN
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun j => (intToRealN k j) ^ 2) (Finset.mem_univ i)]
    have hrest :
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
          (Function.update (intToRealN k) i ((k i : ℝ) + t) j) ^ 2 =
        ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, (intToRealN k j) ^ 2 := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest, Function.update_self]
    simp only [intToRealN]
    ring
  have hge : (R / 2) ^ 2 ≤ euclidNormSqN (Function.update (intToRealN k) i ((k i : ℝ) + t)) := by
    rw [hupd_sq, ← hRsq]
    have h1 : (R - t) ^ 2 ≤ R ^ 2 + 2 * t * (k i : ℝ) + t ^ 2 := by nlinarith
    have h2 : (R / 2) ^ 2 ≤ (R - t) ^ 2 := by nlinarith
    linarith
  unfold euclidNormN
  rw [← Real.sqrt_sq (by linarith : 0 ≤ R / 2)]
  exact Real.sqrt_le_sqrt hge

private lemma continuous_to_discrete_mikhlin {n : ℕ} (m : (Fin n → ℝ) → ℝ) {B : ℝ}
    (hderiv : ∀ (k : Fin n → ℤ) (i : Fin n),
      2 ≤ euclidNormN (intToRealN k) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ∃ d : ℝ,
          HasDerivAt (fun s : ℝ => m (Function.update (intToRealN k) i ((k i : ℝ) + s))) d t ∧
          euclidNormN (Function.update (intToRealN k) i ((k i : ℝ) + t)) * |d| ≤ B)
    (k : Fin n → ℤ) (i : Fin n) (hk : 2 ≤ euclidNormN (intToRealN k)) :
    euclidNormN (intToRealN k) * |fwdDiffN i (fun z => m (intToRealN z)) k| ≤ 2 * B := by
  set f : ℝ → ℝ := fun s => m (Function.update (intToRealN k) i ((k i : ℝ) + s))
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    intro t ht
    rcases hderiv k i hk t ht.1 ht.2 with ⟨d, hd, _⟩
    exact hd.continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt f d t := by
    intro t ht
    rcases hderiv k i hk t ht.1.le ht.2.le with ⟨d, hd, _⟩
    exact ⟨d, hd⟩
  have hhasDeriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (deriv f t) t := fun t ht => by
    have hd := (hdiff t ht).choose_spec
    rwa [hd.deriv]
  rcases exists_hasDerivAt_eq_slope f (deriv f) (by norm_num : (0 : ℝ) < 1) hcont hhasDeriv with
    ⟨c, hc, hslope⟩
  rcases hderiv k i hk c hc.1.le hc.2.le with ⟨d, hd, hbd⟩
  have hdeq : d = (f 1 - f 0) / (1 - 0) := by
    rw [← hslope, hd.deriv]
  have hf0 : f 0 = m (intToRealN k) := by
    simp only [f, add_zero]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji; simp [intToRealN]
    · simp [Function.update_of_ne hji]
  have hf1 : f 1 = m (intToRealN (Function.update k i (k i + 1))) := by
    simp only [f]
    congr 1
    funext j
    by_cases hji : j = i
    · subst hji; simp [intToRealN]
    · simp [intToRealN, Function.update_of_ne hji]
  have hd_eq_fwd : d = fwdDiffN i (fun z => m (intToRealN z)) k := by
    rw [hdeq, sub_zero, div_one, hf1, hf0]
    rfl
  rw [hd_eq_fwd] at hbd
  have hlb := euclidNormN_update_lower k i hk hc.1.le hc.2.le
  have hmul := mul_le_mul_of_nonneg_right hlb (abs_nonneg (fwdDiffN i (fun z => m (intToRealN z)) k))
  linarith

/-! ### 5. Part (4): Exact Dirichlet Kernel Formula and `L¹` Riemann Blow-Up -/

private lemma dirichletKernel_closed_form (N : ℕ) {x : ℝ} (hs : Real.sin (Real.pi * x) ≠ 0) :
    dirichletKernel N x =
      ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ) := by
  have hsbp := summation_by_parts (fun _ => (1 : ℂ)) (-(N : ℤ)) (N : ℤ) (by omega) x
  have hdiff0 : ∀ k : ℤ, fwdDiff1 (fun _ => (1 : ℂ)) k = 0 := fun _ => sub_self 1
  simp only [one_mul, hdiff0, zero_mul, Finset.sum_const_zero, sub_zero] at hsbp
  change (torusChar 1 x - 1) * dirichletKernel N x =
      torusChar ((N : ℤ) + 1) x - torusChar (-(N : ℤ)) x at hsbp
  set e : ℂ := Complex.exp (-(((Real.pi * x : ℝ) : ℂ) * Complex.I))
  have hmul := congrArg (fun z : ℂ => e * z) hsbp
  have hlhs : e * ((torusChar 1 x - 1) * dirichletKernel N x) =
      (2 * Complex.I * ((Real.sin (Real.pi * x) : ℝ) : ℂ)) * dirichletKernel N x := by
    rw [← mul_assoc]
    congr 1
    rw [torusChar_one_sub_one, ← mul_assoc, ← Complex.exp_add]
    have h0 : -(((Real.pi * x : ℝ) : ℂ) * Complex.I) + (((Real.pi * x : ℝ) : ℂ) * Complex.I) = 0 := by
      ring
    rw [h0, Complex.exp_zero, one_mul]
  have hrhs : e * (torusChar ((N : ℤ) + 1) x - torusChar (-(N : ℤ)) x) =
      2 * Complex.I * ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * x) : ℝ) : ℂ) := by
    rw [← exp_sub_exp_neg_I ((2 * (N : ℝ) + 1) * Real.pi * x), mul_sub]
    unfold torusChar e
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hlhs, hrhs] at hmul
  have h2I : (2 : ℂ) * Complex.I * ((Real.sin (Real.pi * x) : ℝ) : ℂ) ≠ 0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
    · exact Complex.ofReal_ne_zero.mpr hs
  have hdiv : dirichletKernel N x =
      (2 * Complex.I * ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * x) : ℝ) : ℂ)) /
      (2 * Complex.I * ((Real.sin (Real.pi * x) : ℝ) : ℂ)) :=
    eq_div_of_mul_eq h2I (by rw [mul_comm]; exact hmul)
  rw [hdiv, mul_div_mul_left _ _ (mul_ne_zero (by norm_num) Complex.I_ne_zero),
    Complex.ofReal_div]

private lemma odd_harmonic_dyadic_lower (m : ℕ) :
    (m : ℝ) / 4 ≤ ∑ j ∈ Finset.range (2 ^ m), (1 : ℝ) / (2 * (j : ℝ) + 1) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_div, pow_zero, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, mul_zero, zero_add, div_one]
    norm_num
  | succ m ih =>
    have hsplit : Finset.range (2 ^ (m + 1)) =
        Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have hlt : 2 ^ m < 2 ^ (m + 1) := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self m)
      omega
    have hdisj : Disjoint (Finset.range (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 : ℝ) / 4 ≤ ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (2 * (j : ℝ) + 1) := by
      have hterm : ∀ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
          (1 : ℝ) / (4 * (2 : ℝ) ^ m) ≤ (1 : ℝ) / (2 * (j : ℝ) + 1) := by
        intro j hj
        have hjlt : j < 2 ^ (m + 1) := (Finset.mem_Ico.mp hj).2
        have hjle : 2 * j + 1 ≤ 4 * 2 ^ m := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
          omega
        have hle_r : 2 * (j : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ m := by exact_mod_cast hjle
        exact one_div_le_one_div_of_le (by positivity) hle_r
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
      have hcard : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        omega
      rw [hcard] at hsum
      have hsimp : ((2 ^ m : ℕ) : ℝ) * (1 / (4 * (2 : ℝ) ^ m)) = 1 / 4 := by
        push_cast
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpos]
      linarith
    push_cast
    linarith

private lemma dirichlet_riemann_unbounded (C : ℝ) :
    ∃ N : ℕ,
      C < (1 / (2 * (N : ℝ) + 1)) *
        ∑ j ∈ Finset.range N,
          ‖dirichletKernel N ((2 * (j : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1))‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * Real.pi * max C 0)
  refine ⟨2 ^ m, ?_⟩
  set N : ℕ := 2 ^ m
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hterm : ∀ j ∈ Finset.range N,
      (2 * (N : ℝ) + 1) / (Real.pi * (2 * (j : ℝ) + 1)) ≤
        ‖dirichletKernel N ((2 * (j : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1))‖ := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    set x : ℝ := (2 * (j : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1)
    have hx_pos : 0 < x := by positivity
    have hx_lt1 : x < 1 := by
      simp only [x]
      rw [div_lt_one hNpos]
      have : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hjN
      linarith
    have hpix_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx_pos
    have hpix_lt : Real.pi * x < Real.pi := by nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi * x) := Real.sin_pos_of_pos_of_lt_pi hpix_pos hpix_lt
    have hsin_le : Real.sin (Real.pi * x) ≤ Real.pi * x := Real.sin_le hpix_pos.le
    have hnum_arg : (2 * (N : ℝ) + 1) * Real.pi * x = Real.pi / 2 + (j : ℝ) * (2 * Real.pi) := by
      simp only [x]
      field_simp [hNpos.ne']
      ring
    have hnum_sin : Real.sin ((2 * (N : ℝ) + 1) * Real.pi * x) = 1 := by
      rw [hnum_arg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [dirichletKernel_closed_form N hsin_pos.ne', hnum_sin,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hsin_pos)]
    have h1 : 1 / (Real.pi * x) ≤ 1 / Real.sin (Real.pi * x) :=
      one_div_le_one_div_of_le hsin_pos hsin_le
    have h2 : (2 * (N : ℝ) + 1) / (Real.pi * (2 * (j : ℝ) + 1)) ≤ 1 / (Real.pi * x) := by
      have hEq : 1 / (Real.pi * x) = (2 * (N : ℝ) + 1) / (Real.pi * (2 * (j : ℝ) + 1 / 2)) := by
        simp only [x]
        field_simp [hNpos.ne', Real.pi_pos.ne']
      rw [hEq]
      exact div_le_div_of_nonneg_left hNpos.le (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
    exact le_trans h2 h1
  have hsum_ge :
      (1 / Real.pi) * ∑ j ∈ Finset.range N, (1 : ℝ) / (2 * (j : ℝ) + 1) ≤
      (1 / (2 * (N : ℝ) + 1)) *
        ∑ j ∈ Finset.range N,
          ‖dirichletKernel N ((2 * (j : ℝ) + 1 / 2) / (2 * (N : ℝ) + 1))‖ := by
    have h1 := Finset.sum_le_sum hterm
    have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hNpos.le)
    refine le_trans (le_of_eq ?_) h2
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    field_simp [hNpos.ne', Real.pi_pos.ne']
  have hharm := odd_harmonic_dyadic_lower m
  have hbound : max C 0 < (1 / Real.pi) * ((m : ℝ) / 4) := by
    have h4pi : 0 < 4 * Real.pi := by positivity
    have h1 : max C 0 < (m : ℝ) / (4 * Real.pi) := (lt_div_iff₀' h4pi).mpr hm
    have h2 : (1 / Real.pi) * ((m : ℝ) / 4) = (m : ℝ) / (4 * Real.pi) := by ring
    linarith
  have hge : (1 / Real.pi) * ((m : ℝ) / 4) ≤
      (1 / Real.pi) * ∑ j ∈ Finset.range N, (1 : ℝ) / (2 * (j : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hharm (one_div_nonneg.mpr Real.pi_pos.le)
  have hC : C ≤ max C 0 := le_max_left C 0
  linarith

end Helpers

end OMA.P_mo_332174

open OMA.S_mo_332174 OMA.P_mo_332174 in
theorem OMA.solution : type_of% @OMA.S_mo_332174.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · -- Part (1): Exact `L²(𝕋^n)` characterization
    intro n m M hM
    exact l2_multiplier_iff m hM
  · -- Part (2a): Discrete summation by parts
    intro m a b hab x
    exact summation_by_parts m a b hab x
  · -- Part (2b): Dyadic tent partition of unity
    intro M k hM hk1 hkM
    exact dyadicTent_partition M hM k hk1 hkM
  · -- Part (2c-d): Order-2 dyadic kernel decay and uniform Calderón–Zygmund bound
    intro m B hB hm
    refine ⟨?_, ?_⟩
    · intro j x hj
      exact ⟨dyadicKernel_trivial_bound hB hm hj x, dyadicKernel_order2_bound hB hm hj x⟩
    · intro M x hs
      exact dyadic_cz_uniform_bound hB hm M hs
  · -- Part (3): Continuous-to-discrete Hörmander–Mikhlin transference
    intro n m B _hB hderiv k i hk
    exact continuous_to_discrete_mikhlin m hderiv k i hk
  · -- Part (4a): Exact Dirichlet kernel closed form
    intro N x hs
    exact dirichletKernel_closed_form N hs
  · -- Part (4b): Unboundedness of `L¹` Riemann averages
    intro C
    exact dirichlet_riemann_unbounded C
