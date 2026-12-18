import OMAStatements.S_mo_514194
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Reduction of mo-514194 to integer values

The first hypothesis groups the 1920 and 360 evaluations. The last three
hypotheses each ask for an integer, without specifying its value. The factors
8 and 16 are the normalizations from the five-angle and reciprocal-pair
constructions. For the binomial series the scaling uses 13851 = 19 * 729.

We prove convergence independently of all hypotheses. Exact rational
prefixes of lengths 10, 6 and 22, with tails bounded by 36, 9 and 17,
place the three quantities in (7,9), (15,17), (18,20), respectively.
Only the integer values 8, 16 and 19 remain possible.
-/
namespace OMA.R_mo_514194_R2
open OMA.S_mo_514194
open scoped BigOperators

/-- The first two evaluations in the question. -/
def H1 : Prop :=
  SeriesEquals (fun n =>
    ((3 * n).factorial : ℝ) * (5 * n).factorial /
      (2 ^ (15 * n) * (2 * n).factorial * (n.factorial : ℝ) ^ 6) *
      (6671 * (n : ℝ) ^ 3 + 5278 * (n : ℝ) ^ 2 + 1185 * n + 90) / (2 * n + 1))
    (1920 / Real.pi ^ 2) ∧
  SeriesEquals (fun n =>
    ((4 * n).factorial : ℝ) * (5 * n).factorial /
      (2 ^ (10 * n) * 3 ^ (5 * n) * ((2 * n).factorial : ℝ) ^ 2 *
        (n.factorial : ℝ) ^ 5) *
      (2924 * (n : ℝ) ^ 3 + 2247 * (n : ℝ) ^ 2 + 445 * n + 30) / (2 * n + 1))
    (360 / Real.pi ^ 2)

/-- Integrality for the 16807 series. -/
def H2 : Prop :=
  ∃ k : ℤ, 8 * Real.pi ^ 2 * (∑' n : ℕ,
    ((8 * n).factorial : ℝ) /
        (7 ^ (8 * n) * ((2 * n).factorial : ℝ) ^ 2 * (n.factorial : ℝ) ^ 4) *
        (209610 * (n : ℝ) ^ 3 + 149637 * (n : ℝ) ^ 2 + 25824 * n + 1440) / (2 * n + 1)) / 16807 = (k : ℝ)

/-- Integrality for the square-root series. -/
def H3 : Prop :=
  ∃ k : ℤ, 16 * Real.pi ^ 2 * (∑' n : ℕ,
    ((12 * n).factorial : ℝ) /
        (33 ^ (6 * n) * (6 * n).factorial * (2 * n).factorial * (n.factorial : ℝ) ^ 4) *
        (534060 * (n : ℝ) ^ 3 + 363222 * (n : ℝ) ^ 2 + 51776 * n + 2240) / (2 * n + 1)) / (3993 * Real.sqrt 33) = (k : ℝ)

/-- Integrality for the alternating binomial series. -/
def H4 : Prop :=
  ∃ k : ℤ, 2 * Real.pi ^ 2 * (∑' n : ℕ,
    b n * (8210 * (n : ℝ) ^ 2 + 5095 * n + 1014) * (-1 / 243 : ℝ) ^ n) / 729 = (k : ℝ)

section

theorem summable_cubic_mul_geometric {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (c : ℝ) :
    Summable (fun n : ℕ => c * ((n : ℝ) + 1) ^ 3 * r ^ n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 3
    (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr])
  have hs := ((summable_nat_add_iff 1).2 h).mul_left (c / r)
  apply hs.congr
  intro n
  push_cast
  rw [pow_succ r n]
  field_simp [hr.ne']

private theorem splitFac (n k m : ℕ) (h : n = k + m) :
    (n.factorial : ℝ) = (n.choose k : ℝ) * k.factorial * m.factorial := by
  have he := Nat.choose_mul_factorial_mul_factorial (n := n) (k := k) (by omega)
  rw [show n - k = m by omega] at he
  exact_mod_cast he.symm

private theorem boundChoose (n k : ℕ) : (n.choose k : ℝ) ≤ 2 ^ n := by
  exact_mod_cast Nat.choose_le_two_pow n k

theorem coef16807 (n : ℕ) :
    ((8 * n).factorial : ℝ) /
      (7 ^ (8 * n) * ((2 * n).factorial : ℝ) ^ 2 * (n.factorial : ℝ) ^ 4)
      ≤ ((2 : ℝ)^20 / 7^8) ^ n := by
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2*n).factorial : ℝ) ≠ 0 := by positivity
  calc
    _ = ((8*n).choose (4*n) : ℝ) * ((4*n).choose (2*n) : ℝ)^2 *
        ((2*n).choose n : ℝ)^2 / 7^(8*n) := by
      rw [splitFac (8*n) (4*n) (4*n) (by omega), splitFac (4*n) (2*n) (2*n) (by omega)]
      field_simp
      rw [splitFac (2*n) n n (by omega)]
      ring
    _ ≤ 2^(8*n) * ((2:ℝ)^(4*n))^2 * (2^(2*n))^2 / 7^(8*n) := by
      gcongr <;> apply boundChoose
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul, ← pow_mul]
                ring_nf

theorem coef3993 (n : ℕ) :
    ((12 * n).factorial : ℝ) /
      (33 ^ (6 * n) * (6 * n).factorial * (2 * n).factorial * (n.factorial : ℝ)^4)
      ≤ ((2 : ℝ)^26 / 33^6) ^ n := by
  have h : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2*n).factorial : ℝ) ≠ 0 := by positivity
  have h6 : ((6*n).factorial : ℝ) ≠ 0 := by positivity
  calc
    _ = ((12*n).choose (6*n) : ℝ) * ((6*n).choose (2*n) : ℝ) *
        ((4*n).choose (2*n) : ℝ) * ((2*n).choose n : ℝ)^2 / 33^(6*n) := by
      rw [splitFac (12*n) (6*n) (6*n) (by omega)]
      field_simp
      rw [splitFac (6*n) (2*n) (4*n) (by omega), splitFac (4*n) (2*n) (2*n) (by omega),
        splitFac (2*n) n n (by omega)]
      ring
    _ ≤ 2^(12*n) * ((2:ℝ)^(6*n)) * 2^(4*n) * (2^(2*n))^2 / 33^(6*n) := by
      gcongr <;> apply boundChoose
    _ = _ := by rw [div_pow, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_mul, ← pow_mul]
                ring_nf

private theorem weightedChoose (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) * 2 ^ (n - k) ≤ 3 ^ n := by
  have h := Finset.single_le_sum (f := fun i => (1 : ℝ)^i * 2^(n-i) * (n.choose i : ℝ))
    (s := Finset.range (n + 1)) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [← add_pow, one_pow, one_mul, mul_comm, show (1 : ℝ) + 2 = 3 by norm_num] at h
  exact h

theorem binomialEnvelope (n k : ℕ) (hk : 3 * k ≤ n) :
    (n.choose k : ℝ)^3 * ((n+k).choose n : ℝ) * ((2*n-k).choose n : ℝ) *
      ((2*n-3*k).choose n : ℝ) ≤ (108:ℝ)^n := by
  calc
    _ ≤ (n.choose k : ℝ)^3 * 2^(n+k) * 2^(2*n-k) * 2^(2*n-3*k) := by
      gcongr <;> apply boundChoose
    _ = ((n.choose k : ℝ) * 2^(n-k))^3 * 2^(2*n) := by
      rw [mul_pow, ← pow_mul, mul_assoc, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
        ← pow_add]
      congr 2
      omega
    _ ≤ ((3 : ℝ)^n)^3 * 2^(2*n) := by
      gcongr
      exact weightedChoose n k (by omega)
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm n 3, pow_mul, pow_mul, ← mul_pow]
      norm_num

theorem b_bound (n : ℕ) : |b n| ≤ 3 * ((n : ℝ) + 1) * 108^n := by
  by_cases hn : n = 0
  · norm_num [hn,b]
  rw [b, if_neg hn, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _k ∈ Finset.range (n / 3 + 1), (108:ℝ)^n)
  · refine Finset.sum_le_sum fun k hk => ?_
    have hkn : 3 * k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hkn' : 3 * (k:ℝ) ≤ n := by exact_mod_cast hkn
    have hn' : (0:ℝ) < n := by positivity
    have hnum : 0 ≤ (n:ℝ) - 2*k := by linarith
    have hden : 0 < 2*(n:ℝ) - 3*k := by linarith
    rw [abs_div, abs_mul, abs_of_nonneg hnum, abs_of_pos hden, div_le_iff₀ hden]
    simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
    exact mul_le_mul (binomialEnvelope n k hkn) (by linarith) hnum (by positivity)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show n / 3 + 1 ≤ n + 1 by omega)

private theorem lift_bounds {q : ℕ → ℚ} {f : ℕ → ℝ} (hq : ∀ n, (q n : ℝ) = f n)
    {N a b : ℕ} (h : (a:ℚ) < ∑ n ∈ Finset.range N, q n ∧
      ∑ n ∈ Finset.range N, q n < (b:ℚ)) :
    (a:ℝ) < ∑ n ∈ Finset.range N, f n ∧ ∑ n ∈ Finset.range N, f n < (b:ℝ) := by
  simp_rw [← hq]
  exact_mod_cast h

private theorem cubic_growth (N m : ℕ) (hm : N ≤ m) (r R : ℝ) (hr : 0 ≤ r)
    (hd : ((N:ℝ)+2)^3 * r ≤ ((N:ℝ)+1)^3 * R) :
    ((m:ℝ)+2)^3 * r ≤ ((m:ℝ)+1)^3 * R := by
  have h : (((m:ℝ)+2)*((N:ℝ)+1)) ≤ ((m:ℝ)+1)*((N:ℝ)+2) := by
    nlinarith [show (N:ℝ) ≤ m by exact_mod_cast hm]
  apply le_of_mul_le_mul_left _ (show 0 < ((N:ℝ)+1)^3 by positivity)
  calc
    _ = (((m:ℝ)+2)*((N:ℝ)+1))^3*r := by ring
    _ ≤ (((m:ℝ)+1)*((N:ℝ)+2))^3*r := by gcongr
    _ = ((m:ℝ)+1)^3 * (((N:ℝ)+2)^3*r) := by ring
    _ ≤ ((m:ℝ)+1)^3 * (((N:ℝ)+1)^3*R) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

private theorem tail_le {f : ℕ → ℝ} (hf : Summable f) (N : ℕ)
    (C r R : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) (hR : 0 ≤ R) (hlt : R < 1)
    (hd : ((N:ℝ)+2)^3 * r ≤ ((N:ℝ)+1)^3 * R)
    (he : ∀ n : ℕ, ‖f n‖ ≤ C * ((n:ℝ)+1)^3 * r^n) :
    |(∑' n, f n) - ∑ n ∈ Finset.range N, f n| ≤
      C * ((N:ℝ)+1)^3 * r^N / (1-R) := by
  let g (n : ℕ) := C * ((n:ℝ)+1)^3 * r^n
  have step (m : ℕ) (hm : N ≤ m) : g (m+1) ≤ g m * R := by
    unfold g
    push_cast
    rw [pow_succ]
    convert! mul_le_mul_of_nonneg_left (cubic_growth N m hm r R hr hd)
      (show 0 ≤ C*r^m by positivity) using 1 <;> ring
  have grow (n : ℕ) : g (n+N) ≤ g N * R^n := by
    induction n with
    | zero => rw [Nat.zero_add, pow_zero, mul_one]
    | succ n ih =>
      rw [Nat.succ_add, pow_succ, ← mul_assoc]
      exact (step (n+N) (by omega)).trans (mul_le_mul_of_nonneg_right ih hR)
  have hg := (summable_geometric_of_lt_one hR hlt).mul_left (g N)
  have hs : Summable (fun n : ℕ => ‖f (n+N)‖) :=
    hg.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (he (n+N)).trans (grow n))
  have hh := (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun n => (he (n+N)).trans (grow n)) hg)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hR hlt, ← div_eq_mul_inv,
    Real.norm_eq_abs] at hh
  rw [← hf.sum_add_tsum_nat_add N, add_sub_cancel_left]
  exact hh

private theorem pi_sq : 9.85 < Real.pi^2 ∧ Real.pi^2 < 9.93 := by
  constructor <;> nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]

private theorem integer_iff (x : ℝ) (m : ℤ)
    (h : (m:ℝ)-1 < x ∧ x < (m:ℝ)+1) : (∃ k : ℤ, x = k) ↔ x = m := by
  constructor
  · rintro ⟨k,rfl⟩
    have hk : m-1 < k ∧ k < m+1 := by exact_mod_cast h
    rw [show k = m by omega]
  · exact fun hx => ⟨m,hx⟩

private theorem eval_iff {f : ℕ → ℝ} (hf : Summable f) (a : ℝ) :
    OMA.S_mo_514194.SeriesEquals f a ↔ ∑' n, f n = a := by
  constructor
  · exact fun h => tendsto_nhds_unique hf.hasSum.tendsto_sum_nat h
  · intro h
    rw [← h]
    exact hf.hasSum.tendsto_sum_nat

end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_514194.main := by
  intro hab h₃ h₄ h₅
  let term16807 (n : ℕ) : ℝ :=
    ((8 * n).factorial : ℝ) /
      (7 ^ (8 * n) * ((2 * n).factorial : ℝ) ^ 2 * (n.factorial : ℝ) ^ 4) *
      (209610 * (n : ℝ) ^ 3 + 149637 * (n : ℝ) ^ 2 + 25824 * n + 1440) / (2 * n + 1)

  let term3993 (n : ℕ) : ℝ :=
    ((12 * n).factorial : ℝ) /
      (33 ^ (6 * n) * (6 * n).factorial * (2 * n).factorial * (n.factorial : ℝ) ^ 4) *
      (534060 * (n : ℝ) ^ 3 + 363222 * (n : ℝ) ^ 2 + 51776 * n + 2240) / (2 * n + 1)

  let termB (n : ℕ) : ℝ :=
    b n * (8210 * (n : ℝ) ^ 2 + 5095 * n + 1014) * (-1 / 243 : ℝ) ^ n

  have estimate16807 (n : ℕ) :
      ‖term16807 n‖ ≤ 400000 * ((n : ℝ)+1)^3 * (2^20 / 7^8)^n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold term16807; positivity)]
    unfold term16807
    have hw : 209610 * (n : ℝ)^3 + 149637 * (n : ℝ)^2 + 25824 * n + 1440 ≤
        400000 * ((n : ℝ) + 1)^3 := by
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3, sq_nonneg (n : ℝ)]
    apply le_trans (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [mul_comm (400000 * _)]
    exact mul_le_mul (coef16807 n) hw (by positivity) (by positivity)

  have summable16807 : Summable term16807 :=
    (summable_cubic_mul_geometric (r := 2^20 / 7^8) (by norm_num) (by norm_num)
      400000).of_norm_bounded estimate16807

  have estimate3993 (n : ℕ) :
      ‖term3993 n‖ ≤ 1000000 * ((n : ℝ)+1)^3 * (2^26 / 33^6)^n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold term3993; positivity)]
    unfold term3993
    have hw : 534060 * (n : ℝ)^3 + 363222 * (n : ℝ)^2 + 51776 * n + 2240 ≤
        1000000 * ((n : ℝ) + 1)^3 := by
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3, sq_nonneg (n : ℝ)]
    apply le_trans (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    rw [mul_comm (1000000 * _)]
    exact mul_le_mul (coef3993 n) hw (by positivity) (by positivity)

  have summable3993 : Summable term3993 :=
    (summable_cubic_mul_geometric (r := 2^26 / 33^6) (by norm_num) (by norm_num)
      1000000).of_norm_bounded estimate3993

  have estimateB (n : ℕ) :
      ‖termB n‖ ≤ 30000 * ((n : ℝ)+1)^3 * (108 / 243)^n := by
    unfold termB
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity :
      0 ≤ 8210 * (n : ℝ)^2 + 5095 * n + 1014)]
    have hw : 8210 * (n:ℝ)^2 + 5095 * n + 1014 ≤ 10000 * ((n:ℝ)+1)^2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ (3 * ((n : ℝ)+1) * 108^n) * (10000 * ((n:ℝ)+1)^2) * |(-1/243 : ℝ)|^n :=
        mul_le_mul_of_nonneg_right (mul_le_mul (b_bound n) hw (by positivity) (by positivity))
          (by positivity)
      _ = _ := by
        rw [show |(-1/243 : ℝ)| = 1/243 by norm_num, div_pow, div_pow, one_pow]
        ring

  have summableB : Summable termB :=
    (summable_cubic_mul_geometric (r := 108 / 243) (by norm_num) (by norm_num)
      30000).of_norm_bounded estimateB

  -- Cast the finite prefixes from exact rational arithmetic.
  let binom (n k : ℕ) : ℕ :=
    if k ≤ n then n.factorial / (k.factorial * (n-k).factorial) else 0

  have binom_eq (n k : ℕ) : binom n k = n.choose k := by
    unfold binom
    split
    · exact (Nat.choose_eq_factorial_div_factorial ‹_›).symm
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

  let rationalB (n : ℕ) : ℚ :=
    if n = 0 then 1 else
      3 * ∑ k ∈ Finset.range (n / 3 + 1),
        (-1 : ℚ) ^ k * (binom n k : ℚ) ^ 3 *
          (binom (n + k) n : ℚ) * (binom (2 * n - k) n : ℚ) *
          (binom (2 * n - 3 * k) n : ℚ) *
          ((n : ℚ) - 2 * k) / (2 * (n : ℚ) - 3 * k)

  let qb (n : ℕ) : ℚ :=
    rationalB n * (8210 * (n : ℚ)^2 + 5095*n + 1014) * (-1 / 243 : ℚ)^n

  let q3 (n : ℕ) : ℚ :=
    ((8 * n).factorial : ℚ) /
      (7 ^ (8 * n) * ((2 * n).factorial : ℚ) ^ 2 * (n.factorial : ℚ) ^ 4) *
      (209610 * (n : ℚ)^3 + 149637 * (n : ℚ)^2 + 25824*n + 1440) / (2*n+1)

  let q4 (n : ℕ) : ℚ :=
    ((12*n).factorial : ℚ) /
      (33 ^ (6*n) * (6*n).factorial * (2*n).factorial * (n.factorial : ℚ)^4) *
      (534060 * (n : ℚ)^3 + 363222 * (n : ℚ)^2 + 51776*n + 2240) / (2*n+1)

  have qb_cast (n : ℕ) : (qb n : ℝ) = termB n := by
    unfold qb rationalB termB OMA.S_mo_514194.b
    by_cases h : n = 0
    · norm_num [h]
    · simp only [binom_eq, if_neg h]
      push_cast
      rfl

  have q3_cast (n : ℕ) : (q3 n : ℝ) = term16807 n := by
    unfold q3 term16807
    push_cast
    rfl

  have q4_cast (n : ℕ) : (q4 n : ℝ) = term3993 n := by
    unfold q4 term3993
    push_cast
    rfl

  have prefix16807 : 1702 < ∑ n ∈ Finset.range 10, term16807 n ∧
      ∑ n ∈ Finset.range 10, term16807 n < 1703 := by
    have h : (1702:ℚ) < ∑ n ∈ Finset.range 10, q3 n ∧
        ∑ n ∈ Finset.range 10, q3 n < 1703 := by
      unfold q3
      decide +kernel
    exact_mod_cast lift_bounds (a := 1702) (b := 1703) (N := 10) q3_cast (by exact_mod_cast h)

  have prefix3993 : 2324 < ∑ n ∈ Finset.range 6, term3993 n ∧
      ∑ n ∈ Finset.range 6, term3993 n < 2325 := by
    have h : (2324:ℚ) < ∑ n ∈ Finset.range 6, q4 n ∧
        ∑ n ∈ Finset.range 6, q4 n < 2325 := by
      unfold q4
      decide +kernel
    exact_mod_cast lift_bounds (a := 2324) (b := 2325) (N := 6) q4_cast (by exact_mod_cast h)

  have prefixB : 701 < ∑ n ∈ Finset.range 22, termB n ∧
      ∑ n ∈ Finset.range 22, termB n < 702 := by
    have h : (701:ℚ) < ∑ n ∈ Finset.range 22, qb n ∧
        ∑ n ∈ Finset.range 22, qb n < 702 := by
      unfold qb rationalB binom
      decide +kernel
    exact_mod_cast lift_bounds (a := 701) (b := 702) (N := 22) qb_cast (by exact_mod_cast h)

  have interval16807 : 1666 < ∑' n, term16807 n ∧ ∑' n, term16807 n < 1739 := by
    have h : |(∑' n, term16807 n) - ∑ n ∈ Finset.range 10, term16807 n| ≤ 36 :=
      (tail_le summable16807 10 400000 (2^20/7^8) (2/5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        estimate16807).trans (by norm_num)
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> linarith [prefix16807.1,prefix16807.2]

  have interval3993 : 2315 < ∑' n, term3993 n ∧ ∑' n, term3993 n < 2334 := by
    have h : |(∑' n, term3993 n) - ∑ n ∈ Finset.range 6, term3993 n| ≤ 9 :=
      (tail_le summable3993 6 1000000 (2^26/33^6) (1/5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        estimate3993).trans (by norm_num)
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> linarith [prefix3993.1,prefix3993.2]

  have intervalB : 684 < ∑' n, termB n ∧ ∑' n, termB n < 719 := by
    have h : |(∑' n, termB n) - ∑ n ∈ Finset.range 22, termB n| ≤ 17 :=
      (tail_le summableB 22 30000 (108/243) (3/5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        estimateB).trans (by norm_num)
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    constructor <;> linarith [prefixB.1,prefixB.2]

  let d₃ : ℝ := 8 * Real.pi^2 * (∑' n, term16807 n) / 16807
  let d₄ : ℝ := 16 * Real.pi^2 * (∑' n, term3993 n) / (3993 * Real.sqrt 33)
  let d₅ : ℝ := 2 * Real.pi^2 * (∑' n, termB n) / 729

  have degree3_interval : 7 < d₃ ∧ d₃ < 9 := by
    obtain ⟨a,b⟩ := interval16807
    obtain ⟨p,q⟩ := pi_sq
    unfold d₃
    constructor <;> nlinarith

  have degree4_interval : 15 < d₄ ∧ d₄ < 17 := by
    obtain ⟨a,b⟩ := interval3993
    obtain ⟨p,q⟩ := pi_sq
    have h : (5.7:ℝ) < Real.sqrt 33 ∧ Real.sqrt 33 < 5.8 := by
      constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 33 by norm_num), Real.sqrt_nonneg 33]
    unfold d₄
    have hd : 0 < 3993 * Real.sqrt 33 := by positivity
    rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> nlinarith [h.1,h.2]

  have degree5_interval : 18 < d₅ ∧ d₅ < 20 := by
    obtain ⟨a,b⟩ := intervalB
    obtain ⟨p,q⟩ := pi_sq
    unfold d₅
    constructor <;> nlinarith

  have eq₃ : d₃ = (8 : ℤ) :=
    (integer_iff d₃ 8 (by norm_num; exact degree3_interval)).mp h₃
  have eq₄ : d₄ = (16 : ℤ) :=
    (integer_iff d₄ 16 (by norm_num; exact degree4_interval)).mp h₄
  have eq₅ : d₅ = (19 : ℤ) :=
    (integer_iff d₅ 19 (by norm_num; exact degree5_interval)).mp h₅
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h33 : Real.sqrt 33 ≠ 0 := by positivity
  refine ⟨hab.1, hab.2, ?_, ?_, ?_⟩
  · apply (eval_iff summable16807 _).mpr
    unfold d₃ at eq₃
    push_cast at eq₃
    field_simp at eq₃ ⊢
    linarith only [eq₃]
  · apply (eval_iff summable3993 _).mpr
    unfold d₄ at eq₄
    push_cast at eq₄
    field_simp at eq₄ ⊢
    linarith only [eq₄]
  · apply (eval_iff summableB _).mpr
    unfold d₅ at eq₅
    push_cast at eq₅
    field_simp at eq₅ ⊢
    linarith only [eq₅]

end OMA.R_mo_514194_R2
