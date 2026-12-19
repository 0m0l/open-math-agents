import OMAReductions.R_OeisA212496_conjecture_6_R1

-- Reduction OeisA212496.conjecture_6.R1.H2.R1 of step OeisA212496.conjecture_6.R1.H2
-- Credit: @Alewawa

/-! Bounds on the finite range and at checkpoints with increasing spacing. -/

namespace OMA.R_OeisA212496_conjecture_6_R1_H2_R1

/-- A constant lower bound for the normalized sum on the finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 625000000000000 →
    -(7 / 3 : ℝ) ≤ (OeisA212496.b n : ℝ) * Real.sqrt (n : ℝ)

/-- On the interval from `10000 * j²` to `10000 * (j+1)²`, check only the
right endpoints of cells of length `j`, allowing for the variation within a cell. -/
def H2 : Prop :=
  ∀ j i : ℕ, 250000 ≤ j → i < 20001 →
    let a := 10000 * j ^ 2 + i * j
    let m := a + j;
    -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
      (OeisA212496.b m : ℝ)

private theorem log_lower {x : ℝ} (hx : 1000000 ≤ x) : 12 < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  calc
    Real.exp 12 = Real.exp 1 ^ 12 := by simp [← Real.exp_nat_mul]
    _ < (3 : ℝ) ^ 12 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
    _ < x := lt_of_lt_of_le (by norm_num) hx

private theorem log_log_lower {x : ℝ} (hx : 1000000 ≤ x) :
    (7 / 3 : ℝ) < Real.log (Real.log x) := by
  have hlog := log_lower hx
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  refine lt_trans ?_ hlog
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  calc
    Real.exp (7 / 3 : ℝ) ^ 3 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    _ < (11 / 4 : ℝ) ^ 7 :=
      pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by decide)
    _ < (12 : ℝ) ^ 3 := by norm_num

open scoped ArithmeticFunction.Omega in
private theorem increment_bound {a n m : ℕ} (ha : 0 < a) (han : a ≤ n) (hnm : n ≤ m) :
    OeisA212496.b m - OeisA212496.b n ≤ ((m - n : ℕ) : ℚ) / (a : ℚ) := by
  let term (k : ℕ) : ℚ := (if (k + Ω k) % 2 = 0 then 1 else -1) / (k : ℚ)
  have hu : Finset.Icc 1 n ∪ Finset.Ioc n m = Finset.Icc 1 m := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 1 n) (Finset.Ioc n m) := by
    refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
    exact (Nat.not_lt_of_ge (Finset.mem_Icc.mp hk₁).2) (Finset.mem_Ioc.mp hk₂).1
  change (∑ k ∈ Finset.Icc 1 m, term k) - (∑ k ∈ Finset.Icc 1 n, term k) ≤ _
  rw [← hu, Finset.sum_union hd, add_sub_cancel_left]
  calc
    ∑ k ∈ Finset.Ioc n m, term k ≤ ∑ _k ∈ Finset.Ioc n m, (1 : ℚ) / (a : ℚ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hak : a ≤ k := han.trans (Finset.mem_Ioc.mp hk).1.le
      have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
      have hkQ : (0 : ℚ) ≤ (k : ℚ) := by positivity
      calc
        term k ≤ (1 : ℚ) / (k : ℚ) := by
          apply div_le_div_of_nonneg_right _ hkQ
          split <;> norm_num
        _ ≤ 1 / (a : ℚ) := one_div_le_one_div_of_le haQ (by exact_mod_cast hak)
    _ = ((m - n : ℕ) : ℚ) / (a : ℚ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      ring

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_6_R1.H2 := by
  intro hfinite hgrid n hn
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by linarith)
  by_cases hnsmall : n ≤ 625000000000000
  · apply (div_lt_iff₀ hs).2
    exact lt_of_lt_of_le (neg_lt_neg (log_log_lower hnR)) (hfinite n hn hnsmall)
  · let j := Nat.sqrt (n / 10000)
    let base := 10000 * j ^ 2
    have hj : 250000 ≤ j := by
      apply Nat.le_sqrt.mpr
      omega
    have hjpos : 0 < j := by omega
    have hbase : base ≤ n := by
      have h := Nat.sqrt_le (n / 10000)
      change j * j ≤ n / 10000 at h
      dsimp only [base]
      rw [pow_two]
      omega
    have hnext : n < 10000 * (j + 1) ^ 2 := by
      have h := Nat.lt_succ_sqrt (n / 10000)
      change n / 10000 < (j + 1) * (j + 1) at h
      rw [pow_two]
      omega
    have hspan : n - base < 20001 * j := by
      have heq : 10000 * (j + 1) ^ 2 = base + 20000 * j + 10000 := by
        dsimp only [base]
        ring
      omega
    let i := (n - base) / j
    have hi : i < 20001 := (Nat.div_lt_iff_lt_mul hjpos).2 hspan
    let a := base + i * j
    let m := a + j
    have han : a ≤ n := by
      have h := Nat.div_mul_le_self (n - base) j
      change i * j ≤ n - base at h
      dsimp only [a]
      omega
    have hnm : n ≤ m := by
      have h := Nat.lt_mul_div_succ (n - base) hjpos
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm j i] at h
      dsimp only [m, a]
      omega
    have ha : 1000000 ≤ a := by
      have h : 250000 * 250000 ≤ j * j := Nat.mul_le_mul hj hj
      dsimp only [a, base]
      rw [pow_two]
      omega
    have haR : (1000000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hapos : (0 : ℝ) < (a : ℝ) := by linarith
    have hlog : Real.log (Real.log (a : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by linarith [log_lower haR])
        (Real.log_le_log hapos (by exact_mod_cast han))
    have hlogs : 0 ≤ Real.log (Real.log (a : ℝ)) :=
      le_of_lt (lt_trans (by norm_num) (log_log_lower haR))
    have hden : Real.sqrt (n : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hnm)
    have hthreshold :
        -Real.log (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤
          -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact (div_le_div_of_nonneg_left hlogs hs hden).trans
        (div_le_div_of_nonneg_right hlog hs.le)
    have hdiff : ((m - n : ℕ) : ℝ) ≤ (j : ℝ) := by
      have h : m - n ≤ j := by dsimp only [m]; omega
      exact_mod_cast h
    have hinc : (OeisA212496.b m : ℝ) - (OeisA212496.b n : ℝ) ≤ (j : ℝ) / (a : ℝ) := by
      have h : (OeisA212496.b m : ℝ) - (OeisA212496.b n : ℝ) ≤
          ((m - n : ℕ) : ℝ) / (a : ℝ) := by
        have hQ := increment_bound (a := a) (by omega) han hnm
        simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast] using
          (Rat.cast_le (K := ℝ)).2 hQ
      exact h.trans (div_le_div_of_nonneg_right hdiff hapos.le)
    have hc := hgrid j i hj hi
    change -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
      (OeisA212496.b m : ℝ) at hc
    linarith

end OMA.R_OeisA212496_conjecture_6_R1_H2_R1
