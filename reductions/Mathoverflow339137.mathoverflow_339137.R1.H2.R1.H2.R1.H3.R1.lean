-- Credit: @devallibus
import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1 of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Further reduction of the gap case: complete reduction of degree 8

The step asks: for normalized monic non-palindromic factors `P`, `Q` (nonnegative coefficients,
constant terms `1`, `8 ≤ deg P < deg Q`, `P` not a divisible trinomial) whose product is a `0, 1`
polynomial with a zero coefficient below its degree, `P` is a `0, 1` polynomial.

`main` proves, with no hypothesis beyond `H1`, `H2`, `H3`:

* **`P_1, P_7 ∈ {0, 1}`**: coefficient algebra on `R_1..R_9` with `(P ↔ Q)` symmetry closes all 32
  support branches (18 surviving `R_2, R_3`) using exact 1D and 2D Bernstein positivity identities;
* **`P_2, P_6 ∈ {0, 1}`**: coefficient algebra on `R_1..R_9` closes all cases unconditionally;
* **`P_3, P_5 ∈ {0, 1}`** modulo `H1` and `H2`: closes all branches including `1 + b x^3 + x^7 + x^8`
  (at degree `17`) and `1 + x + b x^3 + b x^4 + x^8` (at degree `14`), leaving only the two
  1-parameter degree-8 families `H1` (`1 + b x^3 + x^8`) and `H2` (`1 + b x^3 + x^4 + x^8`);
* **`P_4 ∈ {0, 1}`**: immediate from `even_middle_zo` (`m = 4`) once `P_1, P_2, P_3 ∈ {0, 1}`.

What is left:

* `H1`: the degree-8 trinomial `1 + b x^3 + x^8` (`0 < b < 1`);
* `H2`: the degree-8 quadrinomial `1 + b x^3 + x^4 + x^8` (`0 < b < 1`);
* `H3`: non-palindromic pairs with `9 ≤ deg P < deg Q` where `P` is not a divisible trinomial.
-/

open Polynomial Finset

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1

open Mathoverflow339137

/-- The degree-8 trinomial family `1 + b x^3 + x^8`, `0 < b < 1`: with a monic nonnegative
cofactor (constant term `1`, degree above `8`) the product is never a `0, 1` polynomial with a
zero coefficient below its degree. -/
def H1 : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ Q : ℝ[X], Q.Monic → (∀ n, 0 ≤ Q.coeff n) → Q.coeff 0 = 1 →
    8 < Q.natDegree → IsZeroOne ((1 + C b * X ^ 3 + X ^ 8) * Q) →
    (∃ k < ((1 + C b * X ^ 3 + X ^ 8) * Q).natDegree,
      ((1 + C b * X ^ 3 + X ^ 8) * Q).coeff k = 0) → False

/-- The degree-8 quadrinomial family `1 + b x^3 + x^4 + x^8`, `0 < b < 1`: with a monic
nonnegative cofactor (constant term `1`, degree above `8`) the product is never a `0, 1`
polynomial with a zero coefficient below its degree. -/
def H2 : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ Q : ℝ[X], Q.Monic → (∀ n, 0 ≤ Q.coeff n) → Q.coeff 0 = 1 →
    8 < Q.natDegree → IsZeroOne ((1 + C b * X ^ 3 + X ^ 4 + X ^ 8) * Q) →
    (∃ k < ((1 + C b * X ^ 3 + X ^ 4 + X ^ 8) * Q).natDegree,
      ((1 + C b * X ^ 3 + X ^ 4 + X ^ 8) * Q).coeff k = 0) → False

/-- The remaining open core: non-palindromic normalized pairs with `9 ≤ deg P < deg Q` whose
smaller factor is not a divisible trinomial `1 + b x^k + x^d` (`k ∣ d` or `d - k ∣ d`). -/
def H3 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 9 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ k, 1 ≤ k → k < P.natDegree → (k ∣ P.natDegree ∨ P.natDegree - k ∣ P.natDegree) →
      ∀ b : ℝ, 0 < b → b < 1 → P ≠ 1 + C b * X ^ k + X ^ P.natDegree) →
    IsZeroOne P

-- Degree 8: polynomial form helpers

lemma eq_eight_trinom {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 8) (hp0 : P.coeff 0 = 1)
    (e1 : P.coeff 1 = 0) (e2 : P.coeff 2 = 0) (e4 : P.coeff 4 = 0) (e5 : P.coeff 5 = 0)
    (e6 : P.coeff 6 = 0) (e7 : P.coeff 7 = 0) :
    P = 1 + C (P.coeff 3) * X ^ 3 + X ^ 8 := by
  have hp8 : P.coeff 8 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  ext n
  rcases Nat.lt_or_ge 8 n with hn | hn
  · have h0 : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    have a0 : n ≠ 0 := by omega
    have a3 : n ≠ 3 := by omega
    have a8 : n ≠ 8 := by omega
    simp [coeff_one, coeff_X_pow, a0, a3, a8]
  · interval_cases n <;> simp [coeff_one, coeff_X_pow, hp0, e1, e2, e4, e5, e6, e7, hp8]

lemma eq_eight_quad {P : ℝ[X]} (hP : P.Monic) (hd : P.natDegree = 8) (hp0 : P.coeff 0 = 1)
    (e1 : P.coeff 1 = 0) (e2 : P.coeff 2 = 0) (e4 : P.coeff 4 = 1) (e5 : P.coeff 5 = 0)
    (e6 : P.coeff 6 = 0) (e7 : P.coeff 7 = 0) :
    P = 1 + C (P.coeff 3) * X ^ 3 + X ^ 4 + X ^ 8 := by
  have hp8 : P.coeff 8 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  ext n
  rcases Nat.lt_or_ge 8 n with hn | hn
  · have h0 : P.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    have a0 : n ≠ 0 := by omega
    have a3 : n ≠ 3 := by omega
    have a4 : n ≠ 4 := by omega
    have a8 : n ≠ 8 := by omega
    simp [coeff_one, coeff_X_pow, a0, a3, a4, a8]
  · interval_cases n <;> simp [coeff_one, coeff_X_pow, hp0, e1, e2, e4, e5, e6, e7, hp8]

-- Degree 8: coefficient equations for R_1..R_9

lemma eight_eqs {P Q : ℝ[X]} (hP : P.Monic) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hd : P.natDegree = 8) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) :
    let p := P.coeff; let q := Q.coeff
    (q 1 + p 1 = 0 ∨ q 1 + p 1 = 1) ∧
    (q 2 + p 1 * q 1 + p 2 = 0 ∨ q 2 + p 1 * q 1 + p 2 = 1) ∧
    (q 3 + p 1 * q 2 + p 2 * q 1 + p 3 = 0 ∨ q 3 + p 1 * q 2 + p 2 * q 1 + p 3 = 1) ∧
    (q 4 + p 1 * q 3 + p 2 * q 2 + p 3 * q 1 + p 4 = 0 ∨
      q 4 + p 1 * q 3 + p 2 * q 2 + p 3 * q 1 + p 4 = 1) ∧
    (q 5 + p 1 * q 4 + p 2 * q 3 + p 3 * q 2 + p 4 * q 1 + p 5 = 0 ∨
      q 5 + p 1 * q 4 + p 2 * q 3 + p 3 * q 2 + p 4 * q 1 + p 5 = 1) ∧
    (q 6 + p 1 * q 5 + p 2 * q 4 + p 3 * q 3 + p 4 * q 2 + p 5 * q 1 + p 6 = 0 ∨
      q 6 + p 1 * q 5 + p 2 * q 4 + p 3 * q 3 + p 4 * q 2 + p 5 * q 1 + p 6 = 1) ∧
    (q 7 + p 1 * q 6 + p 2 * q 5 + p 3 * q 4 + p 4 * q 3 + p 5 * q 2 + p 6 * q 1 + p 7 = 0 ∨
      q 7 + p 1 * q 6 + p 2 * q 5 + p 3 * q 4 + p 4 * q 3 + p 5 * q 2 + p 6 * q 1 + p 7 = 1) ∧
    (q 8 + p 1 * q 7 + p 2 * q 6 + p 3 * q 5 + p 4 * q 4 + p 5 * q 3 + p 6 * q 2 + p 7 * q 1 + 1 = 0 ∨
      q 8 + p 1 * q 7 + p 2 * q 6 + p 3 * q 5 + p 4 * q 4 + p 5 * q 3 + p 6 * q 2 + p 7 * q 1 + 1 = 1) ∧
    (q 9 + p 1 * q 8 + p 2 * q 7 + p 3 * q 6 + p 4 * q 5 + p 5 * q 4 + p 6 * q 3 + p 7 * q 2 + q 1 = 0 ∨
      q 9 + p 1 * q 8 + p 2 * q 7 + p 3 * q 6 + p 4 * q 5 + p 5 * q 4 + p 6 * q 3 + p 7 * q 2 + q 1 = 1) := by
  have hp8 : P.coeff 8 = 1 := by rw [← hd]; exact hP.coeff_natDegree
  have hp9 : P.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := hR 1; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c1, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 2; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c2, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 3; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c3, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 4; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.c4, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 5; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c5, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 6; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c6, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 7; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c7, hp0, hq0] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 8; rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.c8, hp0, hq0, hp8] at e
    simpa only [one_mul, mul_one] using e
  · have e := hR 9
    rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.c9, hp0, hq0, hp8, hp9] at e
    simpa only [one_mul, mul_one, zero_mul, add_zero] using e

-- =============================================================================
-- Part 1: P_1 ∈ {0, 1} (and P_7 ∈ {0, 1} by reversal)
-- =============================================================================

/-- Helper: if `0 < a < 1`, `0 ≤ x`, `x + a * y ∈ {0, 1}`, and `0 < y < 1`, then `x = 1 - a * y`
and `0 < x < 1`. -/
lemma step_lin {a x y : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 ≤ x) (hy0 : 0 < y) (hy1 : y < 1)
    (hr : x + a * y = 0 ∨ x + a * y = 1) : x = 1 - a * y ∧ 0 < x ∧ x < 1 := by
  have h1 : 0 < a * y := mul_pos ha0 hy0
  have h2 : a * y < 1 := by nlinarith
  have heq : x + a * y = 1 := by rcases hr with h | h <;> linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Case 0 (and Case 17 by `p ↔ q` symmetry): `p2 = p3 = p4 = p5 = p6 = 0` contradicts `R_7`. -/
lemma eight_p1_trinom {a q1 q2 q3 q4 q5 q6 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6)
    (eq1 : q1 = 1 - a)
    (r2 : q2 + a * q1 = 0 ∨ q2 + a * q1 = 1)
    (r3 : q3 + a * q2 = 0 ∨ q3 + a * q2 = 1)
    (r4 : q4 + a * q3 = 0 ∨ q4 + a * q3 = 1)
    (r5 : q5 + a * q4 = 0 ∨ q5 + a * q4 = 1)
    (r6 : q6 + a * q5 = 0 ∨ q6 + a * q5 = 1)
    (r7 : a * q6 = 0 ∨ a * q6 = 1) : False := by
  have hq1_0 : 0 < q1 := by linarith
  have hq1_1 : q1 < 1 := by linarith
  obtain ⟨_, hq2_0, hq2_1⟩ := step_lin ha0 ha1 hq2 hq1_0 hq1_1 r2
  obtain ⟨_, hq3_0, hq3_1⟩ := step_lin ha0 ha1 hq3 hq2_0 hq2_1 r3
  obtain ⟨_, hq4_0, hq4_1⟩ := step_lin ha0 ha1 hq4 hq3_0 hq3_1 r4
  obtain ⟨_, hq5_0, hq5_1⟩ := step_lin ha0 ha1 hq5 hq4_0 hq4_1 r5
  obtain ⟨_, hq6_0, hq6_1⟩ := step_lin ha0 ha1 hq6 hq5_0 hq5_1 r6
  have h1 : 0 < a * q6 := mul_pos ha0 hq6_0
  have h2 : a * q6 < 1 := by nlinarith
  rcases r7 with h | h <;> linarith

/-- Branch B0 (and B12 by `p ↔ q` symmetry): `p2 = p3 = p5 = p6 = 0, q4 = 0`. -/
lemma eight_p1_B0 {a q1 q2 q3 p4 q5 q6 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hp4 : 0 ≤ p4) (hq5 : 0 ≤ q5) (hq6 : 0 ≤ q6)
    (eq1 : q1 = 1 - a)
    (r2 : q2 + a * q1 = 0 ∨ q2 + a * q1 = 1)
    (r3 : q3 + a * q2 = 0 ∨ q3 + a * q2 = 1)
    (r4 : a * q3 + p4 = 0 ∨ a * q3 + p4 = 1)
    (r5 : q5 + p4 * q1 = 0 ∨ q5 + p4 * q1 = 1)
    (r6 : q6 + a * q5 + p4 * q2 = 0 ∨ q6 + a * q5 + p4 * q2 = 1)
    (r7 : a * q6 + p4 * q3 = 0 ∨ a * q6 + p4 * q3 = 1) : False := by
  have hq1_0 : 0 < q1 := by linarith
  have hq1_1 : q1 < 1 := by linarith
  obtain ⟨eq2, hq2_0, hq2_1⟩ := step_lin ha0 ha1 hq2 hq1_0 hq1_1 r2
  obtain ⟨eq3, hq3_0, hq3_1⟩ := step_lin ha0 ha1 hq3 hq2_0 hq2_1 r3
  have r4' : p4 + a * q3 = 0 ∨ p4 + a * q3 = 1 := by
    rcases r4 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith)
  obtain ⟨ep4, hp4_0, hp4_1⟩ := step_lin ha0 ha1 hp4 hq3_0 hq3_1 r4'
  have eq5 : q5 = 1 - p4 * q1 := by
    have h1 : 0 < p4 * q1 := mul_pos hp4_0 hq1_0
    have h2 : p4 * q1 < 1 := by nlinarith
    rcases r5 with h | h <;> linarith
  have eq6 : q6 = 1 - a * q5 - p4 * q2 := by
    have h1 : 0 < p4 * q2 := mul_pos hp4_0 hq2_0
    have h2 : 0 ≤ a * q5 := mul_nonneg ha0.le hq5
    rcases r6 with h | h <;> linarith
  have hr7_pos : 0 < a * q6 + p4 * q3 := by
    have h1 : 0 ≤ a * q6 := mul_nonneg ha0.le hq6
    have h2 : 0 < p4 * q3 := mul_pos hp4_0 hq3_0
    linarith
  have hr7_lt : a * q6 + p4 * q3 < 1 := by
    subst eq6; subst eq5; subst ep4; subst eq3; subst eq2; subst eq1
    have hid : 1 - (a * (1 - a * (1 - (1 - a * (1 - a * (1 - a * (1 - a)))) * (1 - a)) -
        (1 - a * (1 - a * (1 - a * (1 - a)))) * (1 - a * (1 - a))) +
        (1 - a * (1 - a * (1 - a * (1 - a)))) * (1 - a * (1 - a * (1 - a)))) =
        2 * a * (1 - a) ^ 6 + 7 * a ^ 2 * (1 - a) ^ 5 + 14 * a ^ 3 * (1 - a) ^ 4 +
        17 * a ^ 4 * (1 - a) ^ 3 + 15 * a ^ 5 * (1 - a) ^ 2 + 6 * a ^ 6 * (1 - a) +
        2 * a ^ 7 := by ring
    have hpos : 0 < 2 * a * (1 - a) ^ 6 + 7 * a ^ 2 * (1 - a) ^ 5 + 14 * a ^ 3 * (1 - a) ^ 4 +
        17 * a ^ 4 * (1 - a) ^ 3 + 15 * a ^ 5 * (1 - a) ^ 2 + 6 * a ^ 6 * (1 - a) +
        2 * a ^ 7 := by
      have : 0 < 1 - a := by linarith
      positivity
    linarith
  rcases r7 with h | h <;> linarith

/-- Branch B1 (and B13 by `p ↔ q` symmetry): `p2 = p4 = p5 = p6 = 0, q5 = 0`. -/
lemma eight_p1_B1 {a q1 q2 p3 q3 q4 q6 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq2 : 0 ≤ q2) (hp3 : 0 ≤ p3) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq6 : 0 ≤ q6)
    (eq1 : q1 = 1 - a)
    (r2 : q2 + a * q1 = 0 ∨ q2 + a * q1 = 1)
    (r3 : q3 + a * q2 + p3 = 0 ∨ q3 + a * q2 + p3 = 1)
    (r4 : q4 + a * q3 + p3 * q1 = 0 ∨ q4 + a * q3 + p3 * q1 = 1)
    (r5 : a * q4 + p3 * q2 = 0 ∨ a * q4 + p3 * q2 = 1)
    (r6 : q6 + p3 * q3 = 0 ∨ q6 + p3 * q3 = 1)
    (r7 : a * q6 + p3 * q4 = 0 ∨ a * q6 + p3 * q4 = 1) : False := by
  have hq1_0 : 0 < q1 := by linarith
  have hq1_1 : q1 < 1 := by linarith
  obtain ⟨eq2, hq2_0, hq2_1⟩ := step_lin ha0 ha1 hq2 hq1_0 hq1_1 r2
  have er3 : q3 + a * q2 + p3 = 1 := by
    have h1 : 0 < a * q2 := mul_pos ha0 hq2_0
    rcases r3 with h | h <;> linarith
  have er4 : q4 + a * q3 + p3 * q1 = 1 := by
    rcases r4 with h | h
    · exfalso
      have h1 : 0 ≤ a * q3 := mul_nonneg ha0.le hq3
      have h2 : 0 ≤ p3 * q1 := mul_nonneg hp3 hq1_0.le
      have hq3_0 : q3 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha0.ne'
      have hp3_0 : p3 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hq1_0.ne'
      have : a * q2 < 1 := by nlinarith
      linarith
    · exact h
  have er5 : a * q4 + p3 * q2 = 1 := by
    rcases r5 with h | h
    · exfalso
      have h1 : 0 ≤ a * q4 := mul_nonneg ha0.le hq4
      have h2 : 0 ≤ p3 * q2 := mul_nonneg hp3 hq2_0.le
      have hq4_0 : q4 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha0.ne'
      have hp3_0 : p3 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hq2_0.ne'
      have hq3_le : q3 ≤ 1 := by
        have := mul_pos ha0 hq2_0; linarith
      have : a * q3 < 1 := by nlinarith
      rw [hq4_0, hp3_0, zero_mul, zero_add, add_zero] at er4
      linarith
    · exact h
  -- Solve for p3, q3, q4 in terms of `den = 1 - 2a + 3a^2 > 0`
  have hden_pos : 0 < 1 - 2 * a + 3 * a ^ 2 := by nlinarith [sq_nonneg (a - 1 / 3)]
  have hp3_eq : p3 * (1 - 2 * a + 3 * a ^ 2) = 1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2) := by
    have hq3_eq : q3 = 1 - a * q2 - p3 := by linarith
    have hq4_eq : q4 = 1 - a * q3 - p3 * q1 := by linarith
    rw [hq4_eq, hq3_eq, eq2, eq1] at er5
    linarith
  have hq3_eq : q3 * (1 - 2 * a + 3 * a ^ 2) =
      (1 - a * (1 - a + a ^ 2)) * (1 - 2 * a + 3 * a ^ 2) -
        (1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2)) := by
    have h1 : q3 = 1 - a * (1 - a + a ^ 2) - p3 := by rw [eq2, eq1] at er3; linarith
    calc q3 * (1 - 2 * a + 3 * a ^ 2)
        = (1 - a * (1 - a + a ^ 2) - p3) * (1 - 2 * a + 3 * a ^ 2) := by rw [h1]
      _ = (1 - a * (1 - a + a ^ 2)) * (1 - 2 * a + 3 * a ^ 2) -
            p3 * (1 - 2 * a + 3 * a ^ 2) := by ring
      _ = _ := by rw [hp3_eq]
  rcases le_or_gt a (1 / 2) with ha_le | ha_gt
  · -- For a ≤ 1/2, q3 * den < 0 contradicting 0 ≤ q3!
    have hneg : q3 * (1 - 2 * a + 3 * a ^ 2) < 0 := by
      rw [hq3_eq]
      have hid : -((1 - a * (1 - a + a ^ 2)) * (1 - 2 * a + 3 * a ^ 2) -
          (1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2))) =
          32 * a * (1 / 2 - a) ^ 4 + 88 * a ^ 2 * (1 / 2 - a) ^ 3 +
          92 * a ^ 3 * (1 / 2 - a) ^ 2 + 40 * a ^ 4 * (1 / 2 - a) + 6 * a ^ 5 := by ring
      have hpos : 0 < 32 * a * (1 / 2 - a) ^ 4 + 88 * a ^ 2 * (1 / 2 - a) ^ 3 +
          92 * a ^ 3 * (1 / 2 - a) ^ 2 + 40 * a ^ 4 * (1 / 2 - a) + 6 * a ^ 5 := by
        have : 0 ≤ 1 / 2 - a := by linarith
        positivity
      linarith
    have hnn : 0 ≤ q3 * (1 - 2 * a + 3 * a ^ 2) := mul_nonneg hq3 hden_pos.le
    linarith
  · -- For a > 1/2, we show R_7 > 1!
    have hq4_eq : q4 * (1 - 2 * a + 3 * a ^ 2) =
        (1 - 2 * a + 3 * a ^ 2) - a * (q3 * (1 - 2 * a + 3 * a ^ 2)) -
          (1 - a) * (p3 * (1 - 2 * a + 3 * a ^ 2)) := by
      have h1 : q4 = 1 - a * q3 - p3 * (1 - a) := by rw [eq1] at er4; linarith
      calc q4 * (1 - 2 * a + 3 * a ^ 2)
          = (1 - a * q3 - p3 * (1 - a)) * (1 - 2 * a + 3 * a ^ 2) := by rw [h1]
        _ = _ := by ring
    have hp3_pos : 0 < p3 := by
      have hnum : 0 < 1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2) := by
        have h1 : 1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2) = (1 - a ^ 3) * (1 - a + a ^ 2) := by ring
        have h2 : 0 < 1 - a ^ 3 := by nlinarith [sq_nonneg a]
        have h3 : 0 < 1 - a + a ^ 2 := by nlinarith [sq_nonneg (a - 1 / 2)]
        rw [h1]; positivity
      nlinarith
    have er6 : q6 = 1 - p3 * q3 := by
      rcases r6 with h | h
      · exfalso
        have hq3_0 : q3 = 0 := by
          have : 0 ≤ p3 * q3 := mul_nonneg hp3 hq3
          exact (mul_eq_zero.mp (by linarith)).resolve_left hp3_pos.ne'
        have hq6_0 : q6 = 0 := by
          have : 0 ≤ p3 * q3 := mul_nonneg hp3 hq3; linarith
        have hr7_eq : p3 * q4 = 0 ∨ p3 * q4 = 1 := by simpa [hq6_0] using r7
        have hq4_le : q4 < 1 := by
          rw [hq3_0, mul_zero, add_zero] at er4
          have := mul_pos hp3_pos hq1_0; linarith
        have hp3_le : p3 ≤ 1 := by
          have := mul_pos ha0 hq2_0; linarith
        have : p3 * q4 < 1 := by nlinarith
        have hq4_0 : q4 = 0 := by
          rcases hr7_eq with h0 | h1
          · exact (mul_eq_zero.mp h0).resolve_left hp3_pos.ne'
          · linarith
        have : p3 * q2 < 1 := by nlinarith
        rw [hq4_0, mul_zero, zero_add] at er5
        linarith
      · linarith
    have hgt1 : 1 < a * q6 + p3 * q4 := by
      have hd2 : 0 < (1 - 2 * a + 3 * a ^ 2) ^ 2 := sq_pos_of_pos hden_pos
      suffices h : 0 < (a * q6 + p3 * q4 - 1) * (1 - 2 * a + 3 * a ^ 2) ^ 2 by nlinarith
      have hstep : (a * q6 + p3 * q4 - 1) * (1 - 2 * a + 3 * a ^ 2) ^ 2 =
          a * ((1 - 2 * a + 3 * a ^ 2) ^ 2 - (p3 * (1 - 2 * a + 3 * a ^ 2)) *
            (q3 * (1 - 2 * a + 3 * a ^ 2))) +
          (p3 * (1 - 2 * a + 3 * a ^ 2)) * (q4 * (1 - 2 * a + 3 * a ^ 2)) -
          (1 - 2 * a + 3 * a ^ 2) ^ 2 := by rw [er6]; ring
      rw [hstep, hq4_eq, hq3_eq, hp3_eq]
      have hid :
          a * ((1 - 2 * a + 3 * a ^ 2) ^ 2 -
            (1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2)) *
              ((1 - a * (1 - a + a ^ 2)) * (1 - 2 * a + 3 * a ^ 2) -
                (1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2)))) +
          (1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2)) *
            ((1 - 2 * a + 3 * a ^ 2) -
              a * ((1 - a * (1 - a + a ^ 2)) * (1 - 2 * a + 3 * a ^ 2) -
                (1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2))) -
              (1 - a) * (1 - a + a ^ 2 - a ^ 3 * (1 - a + a ^ 2))) -
          (1 - 2 * a + 3 * a ^ 2) ^ 2 =
          243 * (1 - a) ^ 11 + 3264 * (a - 1 / 2) * (1 - a) ^ 10 +
          18176 * (a - 1 / 2) ^ 2 * (1 - a) ^ 9 + 57136 * (a - 1 / 2) ^ 3 * (1 - a) ^ 8 +
          114304 * (a - 1 / 2) ^ 4 * (1 - a) ^ 7 + 154240 * (a - 1 / 2) ^ 5 * (1 - a) ^ 6 +
          144640 * (a - 1 / 2) ^ 6 * (1 - a) ^ 5 + 95488 * (a - 1 / 2) ^ 7 * (1 - a) ^ 4 +
          44032 * (a - 1 / 2) ^ 8 * (1 - a) ^ 3 + 13312 * (a - 1 / 2) ^ 9 * (1 - a) ^ 2 +
          2048 * (a - 1 / 2) ^ 10 * (1 - a) := by ring
      rw [hid]
      have : 0 < 1 - a := by linarith
      have : 0 < a - 1 / 2 := by linarith
      positivity
    rcases r7 with h | h <;> linarith

/-- Branch B3 (and B10 by `p ↔ q` symmetry): `p2 = p5 = p6 = 0, q4 = q5 = 0`. -/
lemma eight_p1_B3 {a q1 q2 p3 q3 p4 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq2 : 0 ≤ q2) (hp3 : 0 ≤ p3) (hq3 : 0 ≤ q3) (hp4 : 0 ≤ p4)
    (eq1 : q1 = 1 - a)
    (r2 : q2 + a * q1 = 0 ∨ q2 + a * q1 = 1)
    (r3 : q3 + a * q2 + p3 = 0 ∨ q3 + a * q2 + p3 = 1)
    (r4 : a * q3 + p3 * q1 + p4 = 0 ∨ a * q3 + p3 * q1 + p4 = 1)
    (r5 : p3 * q2 + p4 * q1 = 0 ∨ p3 * q2 + p4 * q1 = 1) : False := by
  have hq1_0 : 0 < q1 := by linarith
  have hq1_1 : q1 < 1 := by linarith
  obtain ⟨eq2, hq2_0, hq2_1⟩ := step_lin ha0 ha1 hq2 hq1_0 hq1_1 r2
  have er3 : q3 + a * q2 + p3 = 1 := by
    have := mul_pos ha0 hq2_0; rcases r3 with h | h <;> linarith
  have hp3_lt : p3 < 1 := by have := mul_pos ha0 hq2_0; linarith
  have hq3_le : q3 ≤ 1 := by have := mul_pos ha0 hq2_0; linarith
  have er4 : a * q3 + p3 * q1 + p4 = 1 := by
    rcases r4 with h | h
    · exfalso
      have h1 : 0 ≤ a * q3 := mul_nonneg ha0.le hq3
      have h2 : 0 ≤ p3 * q1 := mul_nonneg hp3 hq1_0.le
      have hq3_0 : q3 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha0.ne'
      have hp3_0 : p3 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hq1_0.ne'
      have : a * q2 < 1 := by nlinarith
      linarith
    · exact h
  have er5 : p3 * q2 + p4 * q1 = 1 := by
    rcases r5 with h | h
    · exfalso
      have h1 : 0 ≤ p3 * q2 := mul_nonneg hp3 hq2_0.le
      have h2 : 0 ≤ p4 * q1 := mul_nonneg hp4 hq1_0.le
      have hp3_0 : p3 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hq2_0.ne'
      have hp4_0 : p4 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hq1_0.ne'
      have : a * q3 < 1 := by nlinarith
      rw [hp3_0, hp4_0, zero_mul, add_zero, add_zero] at er4
      linarith
    · exact h
  have ep4 : p4 = 1 - a * q3 - p3 * q1 := by linarith
  have hid : p3 * q2 + p4 * q1 = 1 - a + a * (p3 - (1 - a) * q3) := by
    rw [ep4, eq2, eq1]; ring
  have hge1 : 1 ≤ p3 := by
    have : a * (p3 - (1 - a) * q3) = a := by linarith
    have : p3 - (1 - a) * q3 = 1 := by nlinarith
    have : 0 ≤ (1 - a) * q3 := mul_nonneg (by linarith) hq3
    linarith
  linarith

/-- Branch B4 (and B5 by `p ↔ q` symmetry): `p2 = p6 = 0, q3 = q4 = q5 = 0`. -/
lemma eight_p1_B4 {a q1 q2 p3 p4 p5 q6 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq2 : 0 ≤ q2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hq6 : 0 ≤ q6)
    (eq1 : q1 = 1 - a)
    (r2 : q2 + a * q1 = 0 ∨ q2 + a * q1 = 1)
    (r3 : a * q2 + p3 = 0 ∨ a * q2 + p3 = 1)
    (r4 : p3 * q1 + p4 = 0 ∨ p3 * q1 + p4 = 1)
    (r5 : p3 * q2 + p4 * q1 + p5 = 0 ∨ p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p4 * q2 + p5 * q1 = 0 ∨ q6 + p4 * q2 + p5 * q1 = 1)
    (r7 : a * q6 + p5 * q2 = 0 ∨ a * q6 + p5 * q2 = 1) : False := by
  have hq1_0 : 0 < q1 := by linarith
  have hq1_1 : q1 < 1 := by linarith
  obtain ⟨eq2, hq2_0, hq2_1⟩ := step_lin ha0 ha1 hq2 hq1_0 hq1_1 r2
  have r3' : p3 + a * q2 = 0 ∨ p3 + a * q2 = 1 := by
    rcases r3 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith)
  obtain ⟨ep3, hp3_0, hp3_1⟩ := step_lin ha0 ha1 hp3 hq2_0 hq2_1 r3'
  have ep4 : p4 = 1 - p3 * q1 := by
    have h1 : 0 < p3 * q1 := mul_pos hp3_0 hq1_0
    have h2 : p3 * q1 < 1 := by nlinarith
    rcases r4 with h | h <;> linarith
  have hp4_0 : 0 < p4 := by
    have : p3 * q1 < 1 := by nlinarith
    linarith
  have ep5 : p5 = 1 - p3 * q2 - p4 * q1 := by
    have h1 : 0 < p3 * q2 := mul_pos hp3_0 hq2_0
    have h2 : 0 ≤ p4 * q1 := mul_nonneg hp4 hq1_0.le
    rcases r5 with h | h <;> linarith
  have eq6 : q6 = 1 - p4 * q2 - p5 * q1 := by
    have h1 : 0 < p4 * q2 := mul_pos hp4_0 hq2_0
    have h2 : 0 ≤ p5 * q1 := mul_nonneg hp5 hq1_0.le
    rcases r6 with h | h <;> linarith
  have hr7_lt : a * q6 + p5 * q2 < 1 := by
    subst eq6; subst ep5; subst ep4; subst ep3; subst eq2; subst eq1
    have hid : 1 - (a * (1 - (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) * (1 - a * (1 - a)) -
        (1 - (1 - a * (1 - a * (1 - a))) * (1 - a * (1 - a)) -
          (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) * (1 - a)) * (1 - a)) +
        (1 - (1 - a * (1 - a * (1 - a))) * (1 - a * (1 - a)) -
          (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) * (1 - a)) * (1 - a * (1 - a))) =
        (1 - a) ^ 7 + 6 * a * (1 - a) ^ 6 + 16 * a ^ 2 * (1 - a) ^ 5 + 24 * a ^ 3 * (1 - a) ^ 4 +
        22 * a ^ 4 * (1 - a) ^ 3 + 12 * a ^ 5 * (1 - a) ^ 2 + 4 * a ^ 6 * (1 - a) := by ring
    have hpos : 0 < (1 - a) ^ 7 + 6 * a * (1 - a) ^ 6 + 16 * a ^ 2 * (1 - a) ^ 5 +
        24 * a ^ 3 * (1 - a) ^ 4 + 22 * a ^ 4 * (1 - a) ^ 3 + 12 * a ^ 5 * (1 - a) ^ 2 +
        4 * a ^ 6 * (1 - a) := by
      have : 0 < 1 - a := by linarith
      positivity
    linarith
  have hr7_0 : a * q6 + p5 * q2 = 0 := by rcases r7 with h | h <;> linarith
  have hq6_0 : q6 = 0 := by
    have := mul_nonneg ha0.le hq6; have := mul_nonneg hp5 hq2_0.le
    exact (mul_eq_zero.mp (by linarith)).resolve_left ha0.ne'
  have hp5_0 : p5 = 0 := by
    have := mul_nonneg ha0.le hq6; have := mul_nonneg hp5 hq2_0.le
    exact (mul_eq_zero.mp (by linarith)).resolve_right hq2_0.ne'
  -- Then p4 * q2 = 1 (from r6), impossible since p4 < 1 and q2 < 1!
  have hp4_lt : p4 < 1 := by have := mul_pos hp3_0 hq1_0; linarith
  have : p4 * q2 < 1 := by nlinarith
  rw [hq6_0, hp5_0] at eq6
  linarith

/-- Branch B7 (and B11 by `p ↔ q` symmetry): `p3 = p5 = p6 = 0, q4 = q6 = 0`, `0 < p2`, `0 < q2`. -/
lemma eight_p1_B7 {a q1 p2 q2 q3 p4 q5 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp2_0 : 0 < p2) (hq2_0 : 0 < q2) (hq3 : 0 ≤ q3) (hp4 : 0 ≤ p4) (hq5 : 0 ≤ q5)
    (eq1 : q1 = 1 - a)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 = 0 ∨ q3 + a * q2 + p2 * q1 = 1)
    (r4 : a * q3 + p2 * q2 + p4 = 0 ∨ a * q3 + p2 * q2 + p4 = 1)
    (r5 : q5 + p2 * q3 + p4 * q1 = 0 ∨ q5 + p2 * q3 + p4 * q1 = 1)
    (r6 : a * q5 + p4 * q2 = 0 ∨ a * q5 + p4 * q2 = 1)
    (r7 : p2 * q5 + p4 * q3 = 0 ∨ p2 * q5 + p4 * q3 = 1) : False := by
  have hq1_0 : 0 < q1 := by linarith
  have er2 : q2 + a * q1 + p2 = 1 := by
    have := mul_pos ha0 hq1_0; rcases r2 with h | h <;> linarith
  have hp2_lt : p2 < 1 := by have := mul_pos ha0 hq1_0; linarith
  have hq2_lt : q2 < 1 := by have := mul_pos ha0 hq1_0; linarith
  have er3 : q3 + a * q2 + p2 * q1 = 1 := by
    have := mul_pos ha0 hq2_0; have := mul_pos hp2_0 hq1_0; rcases r3 with h | h <;> linarith
  have hq3_0 : 0 < q3 := by
    by_contra hle
    push Not at hle
    have hq3z : q3 = 0 := le_antisymm hle hq3
    have hsum : q2 + p2 < 1 := by have := mul_pos ha0 hq1_0; linarith
    have hr3' : a * q2 + p2 * (1 - a) = 0 ∨ a * q2 + p2 * (1 - a) = 1 :=
      Or.inr (by rw [← eq1]; linarith)
    have ⟨hq2z, _⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.weighted_pair_zero
      ha0 ha1 hq2_0.le hp2_0.le hsum hr3'
    linarith
  have hq3_lt : q3 < 1 := by have := mul_pos ha0 hq2_0; have := mul_pos hp2_0 hq1_0; linarith
  have er4 : a * q3 + p2 * q2 + p4 = 1 := by
    have := mul_pos ha0 hq3_0; have := mul_pos hp2_0 hq2_0; rcases r4 with h | h <;> linarith
  have er5 : q5 + p2 * q3 + p4 * q1 = 1 := by
    have := mul_pos hp2_0 hq3_0; have := mul_nonneg hp4 hq1_0.le; rcases r5 with h | h <;> linarith
  have er6 : a * q5 + p4 * q2 = 1 := by
    rcases r6 with h | h
    · exfalso
      have h1 : 0 ≤ a * q5 := mul_nonneg ha0.le hq5
      have h2 : 0 ≤ p4 * q2 := mul_nonneg hp4 hq2_0.le
      have hq5z : q5 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha0.ne'
      have hp4z : p4 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hq2_0.ne'
      have : p2 * q3 < 1 := by nlinarith
      rw [hq5z, hp4z, zero_mul, zero_add, add_zero] at er5
      linarith
    · exact h
  -- Express p2 = u * (1 - a + a^2) with u ∈ (0, 1) and apply 2D Bernstein identity for 1 - R_7 > 0!
  set D : ℝ := 1 - a + a ^ 2
  have hD_pos : 0 < D := by dsimp [D]; nlinarith [sq_nonneg (a - 1 / 2)]
  set u : ℝ := p2 / D
  have hp2_eq : p2 = u * D := by dsimp [u]; field_simp [hD_pos.ne']
  have hq2_eq : q2 = (1 - u) * D := by
    have : q2 + p2 = D := by dsimp [D]; rw [eq1] at er2; linarith
    linarith
  have hu0 : 0 < u := div_pos hp2_0 hD_pos
  have hu1 : u < 1 := by
    have : 0 < (1 - u) * D := by linarith
    nlinarith
  have eq3 : q3 = 1 - a * q2 - p2 * q1 := by linarith
  have ep4 : p4 = 1 - a * q3 - p2 * q2 := by linarith
  have eq5 : q5 = 1 - p2 * q3 - p4 * q1 := by linarith
  have hr7_lt : p2 * q5 + p4 * q3 < 1 := by
    rw [eq5, ep4, eq3, hp2_eq, hq2_eq, eq1]
    dsimp [D]
    have hid : 1 - (u * (1 - a + a ^ 2) * (1 - u * (1 - a + a ^ 2) *
          (1 - a * ((1 - u) * (1 - a + a ^ 2)) - u * (1 - a + a ^ 2) * (1 - a)) -
          (1 - a * (1 - a * ((1 - u) * (1 - a + a ^ 2)) - u * (1 - a + a ^ 2) * (1 - a)) -
            u * (1 - a + a ^ 2) * ((1 - u) * (1 - a + a ^ 2))) * (1 - a)) +
        (1 - a * (1 - a * ((1 - u) * (1 - a + a ^ 2)) - u * (1 - a + a ^ 2) * (1 - a)) -
          u * (1 - a + a ^ 2) * ((1 - u) * (1 - a + a ^ 2))) *
          (1 - a * ((1 - u) * (1 - a + a ^ 2)) - u * (1 - a + a ^ 2) * (1 - a))) =
        (1 - a) ^ 7 * (2 * u * (1 - u) ^ 2 + 2 * u ^ 2 * (1 - u) + u ^ 3) +
        a * (1 - a) ^ 6 * (2 * (1 - u) ^ 3 + 10 * u * (1 - u) ^ 2 + 11 * u ^ 2 * (1 - u) + 6 * u ^ 3) +
        a ^ 2 * (1 - a) ^ 5 * (9 * (1 - u) ^ 3 + 30 * u * (1 - u) ^ 2 + 25 * u ^ 2 * (1 - u) + 10 * u ^ 3) +
        a ^ 3 * (1 - a) ^ 4 * (19 * (1 - u) ^ 3 + 52 * u * (1 - u) ^ 2 + 40 * u ^ 2 * (1 - u) + 14 * u ^ 3) +
        a ^ 4 * (1 - a) ^ 3 * (22 * (1 - u) ^ 3 + 58 * u * (1 - u) ^ 2 + 42 * u ^ 2 * (1 - u) + 12 * u ^ 3) +
        a ^ 5 * (1 - a) ^ 2 * (15 * (1 - u) ^ 3 + 36 * u * (1 - u) ^ 2 + 26 * u ^ 2 * (1 - u) + 8 * u ^ 3) +
        a ^ 6 * (1 - a) * (5 * (1 - u) ^ 3 + 12 * u * (1 - u) ^ 2 + 9 * u ^ 2 * (1 - u) + 3 * u ^ 3) +
        a ^ 7 * ((1 - u) ^ 3 + u * (1 - u) ^ 2 + u ^ 2 * (1 - u) + u ^ 3) := by ring
    have hpos : 0 <
        (1 - a) ^ 7 * (2 * u * (1 - u) ^ 2 + 2 * u ^ 2 * (1 - u) + u ^ 3) +
        a * (1 - a) ^ 6 * (2 * (1 - u) ^ 3 + 10 * u * (1 - u) ^ 2 + 11 * u ^ 2 * (1 - u) + 6 * u ^ 3) +
        a ^ 2 * (1 - a) ^ 5 * (9 * (1 - u) ^ 3 + 30 * u * (1 - u) ^ 2 + 25 * u ^ 2 * (1 - u) + 10 * u ^ 3) +
        a ^ 3 * (1 - a) ^ 4 * (19 * (1 - u) ^ 3 + 52 * u * (1 - u) ^ 2 + 40 * u ^ 2 * (1 - u) + 14 * u ^ 3) +
        a ^ 4 * (1 - a) ^ 3 * (22 * (1 - u) ^ 3 + 58 * u * (1 - u) ^ 2 + 42 * u ^ 2 * (1 - u) + 12 * u ^ 3) +
        a ^ 5 * (1 - a) ^ 2 * (15 * (1 - u) ^ 3 + 36 * u * (1 - u) ^ 2 + 26 * u ^ 2 * (1 - u) + 8 * u ^ 3) +
        a ^ 6 * (1 - a) * (5 * (1 - u) ^ 3 + 12 * u * (1 - u) ^ 2 + 9 * u ^ 2 * (1 - u) + 3 * u ^ 3) +
        a ^ 7 * ((1 - u) ^ 3 + u * (1 - u) ^ 2 + u ^ 2 * (1 - u) + u ^ 3) := by
      have : 0 < 1 - a := by linarith
      have : 0 < 1 - u := by linarith
      positivity
    linarith
  have hr7_0 : p2 * q5 + p4 * q3 = 0 := by rcases r7 with h | h <;> linarith
  have hq5_0 : q5 = 0 := by
    have := mul_nonneg hp2_0.le hq5; have := mul_nonneg hp4 hq3_0.le
    exact (mul_eq_zero.mp (by linarith)).resolve_left hp2_0.ne'
  have hp4_0 : p4 = 0 := by
    have := mul_nonneg hp2_0.le hq5; have := mul_nonneg hp4 hq3_0.le
    exact (mul_eq_zero.mp (by linarith)).resolve_right hq3_0.ne'
  rw [hq5_0, hp4_0] at er6
  linarith

/-- Middle collapse (`p4 = p5 = p6 = 0` and `q4 = q5 = q6 = 0`): kills Cases 6, 8, 9, 11. -/
lemma eight_p1_mid {a q1 p2 q2 p3 q3 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hq2 : 0 ≤ q2) (hp3 : 0 ≤ p3) (hq3 : 0 ≤ q3)
    (eq1 : q1 = 1 - a)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : a * q3 + p2 * q2 + p3 * q1 = 0 ∨ a * q3 + p2 * q2 + p3 * q1 = 1)
    (r5 : p2 * q3 + p3 * q2 = 0 ∨ p2 * q3 + p3 * q2 = 1)
    (r6 : p3 * q3 = 0 ∨ p3 * q3 = 1) : False := by
  have hq1_0 : 0 < q1 := by linarith
  have er2 : q2 + a * q1 + p2 = 1 := by
    have := mul_pos ha0 hq1_0; rcases r2 with h | h <;> linarith
  have hsum2 : q2 + p2 < 1 := by have := mul_pos ha0 hq1_0; linarith
  have hp2_lt : p2 < 1 := by linarith
  have hq2_lt : q2 < 1 := by linarith
  have hpos_r3 : 0 < a * q2 + p2 * q1 := by
    rcases eq_or_lt_of_le hq2 with hq2z | hq2p
    · have hp2p : 0 < p2 := by
        have : a * q1 < 1 := by nlinarith
        linarith
      rw [← hq2z, mul_zero, zero_add]
      exact mul_pos hp2p hq1_0
    · have := mul_pos ha0 hq2p; have := mul_nonneg hp2 hq1_0.le; linarith
  have er3 : q3 + a * q2 + p2 * q1 + p3 = 1 := by rcases r3 with h | h <;> linarith
  have hp3_lt : p3 < 1 := by linarith
  have hq3_lt : q3 < 1 := by linarith
  have hr6_0 : p3 * q3 = 0 := by
    have : p3 * q3 < 1 := by nlinarith
    rcases r6 with h | h <;> linarith
  rcases mul_eq_zero.mp hr6_0 with hp3z | hq3z
  · -- p3 = 0 => R5 = p2 * q3 < 1 => p2 = 0 or q3 = 0
    have hr5_0 : p2 * q3 = 0 := by
      rw [hp3z, zero_mul, add_zero] at r5
      have : p2 * q3 < 1 := by nlinarith
      rcases r5 with h | h <;> linarith
    rcases mul_eq_zero.mp hr5_0 with hp2z | hq3z'
    · -- p2 = 0, p3 = 0 => R4 = a * q3 < 1 => q3 = 0 => R3 = a * q2 < 1!
      have hr4_0 : a * q3 = 0 := by
        rw [hp2z, hp3z] at r4; simp only [zero_mul, add_zero] at r4
        have : a * q3 < 1 := by nlinarith
        rcases r4 with h | h <;> linarith
      have hq3z' : q3 = 0 := (mul_eq_zero.mp hr4_0).resolve_left ha0.ne'
      have : a * q2 < 1 := by nlinarith
      rw [hq3z', hp2z, hp3z] at er3; linarith
    · -- p3 = 0, q3 = 0 => weighted_pair_zero at R3!
      have hr3' : a * q2 + p2 * (1 - a) = 0 ∨ a * q2 + p2 * (1 - a) = 1 :=
        Or.inr (by rw [← eq1]; linarith)
      have ⟨hq2z, hp2z⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.weighted_pair_zero
        ha0 ha1 hq2 hp2 hsum2 hr3'
      rw [hq2z, hp2z, mul_zero, zero_mul, add_zero] at hpos_r3; linarith
  · -- q3 = 0 => R5 = p3 * q2 < 1 => p3 = 0 or q2 = 0
    have hr5_0 : p3 * q2 = 0 := by
      rw [hq3z, mul_zero, zero_add] at r5
      have : p3 * q2 < 1 := by nlinarith
      rcases r5 with h | h <;> linarith
    rcases mul_eq_zero.mp hr5_0 with hp3z' | hq2z
    · have hr3' : a * q2 + p2 * (1 - a) = 0 ∨ a * q2 + p2 * (1 - a) = 1 :=
        Or.inr (by rw [← eq1]; linarith)
      have ⟨hq2z, hp2z⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.weighted_pair_zero
        ha0 ha1 hq2 hp2 hsum2 hr3'
      rw [hq2z, hp2z, mul_zero, zero_mul, add_zero] at hpos_r3; linarith
    · have hr4_0 : p3 * q1 = 0 := by
        rw [hq3z, hq2z] at r4; simp only [mul_zero, zero_add] at r4
        have : p3 * q1 < 1 := by nlinarith
        rcases r4 with h | h <;> linarith
      have hp3z' : p3 = 0 := (mul_eq_zero.mp hr4_0).resolve_right hq1_0.ne'
      have : p2 * q1 < 1 := by nlinarith
      rw [hq3z, hq2z, hp3z'] at er3; linarith

/-- Branch B2: `p2 = p4 = p6 = 0, q3 = q5 = 0` (uses `R_9`). -/
lemma eight_p1_B2 {a q1 q2 p3 q4 p5 q6 q9 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hq2 : 0 ≤ q2) (hp3 : 0 ≤ p3) (hq4 : 0 ≤ q4) (hp5 : 0 ≤ p5) (hq6 : 0 ≤ q6) (hq9 : 0 ≤ q9)
    (eq1 : q1 = 1 - a)
    (r2 : q2 + a * q1 = 0 ∨ q2 + a * q1 = 1)
    (r3 : a * q2 + p3 = 0 ∨ a * q2 + p3 = 1)
    (r4 : q4 + p3 * q1 = 0 ∨ q4 + p3 * q1 = 1)
    (r5 : a * q4 + p3 * q2 + p5 = 0 ∨ a * q4 + p3 * q2 + p5 = 1)
    (r6 : q6 + p5 * q1 = 0 ∨ q6 + p5 * q1 = 1)
    (r7 : a * q6 + p3 * q4 + p5 * q2 = 0 ∨ a * q6 + p3 * q4 + p5 * q2 = 1)
    (r9 : q9 + p3 * q6 + p5 * q4 + q1 = 0 ∨ q9 + p3 * q6 + p5 * q4 + q1 = 1) : False := by
  have hq1_0 : 0 < q1 := by linarith
  have hq1_1 : q1 < 1 := by linarith
  obtain ⟨eq2, hq2_0, hq2_1⟩ := step_lin ha0 ha1 hq2 hq1_0 hq1_1 r2
  have r3' : p3 + a * q2 = 0 ∨ p3 + a * q2 = 1 := by
    rcases r3 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith)
  obtain ⟨ep3, hp3_0, hp3_1⟩ := step_lin ha0 ha1 hp3 hq2_0 hq2_1 r3'
  have eq4 : q4 = 1 - p3 * q1 := by
    have h1 : 0 < p3 * q1 := mul_pos hp3_0 hq1_0
    have h2 : p3 * q1 < 1 := by nlinarith
    rcases r4 with h | h <;> linarith
  have hq4_0 : 0 < q4 := by
    have : p3 * q1 < 1 := by nlinarith
    linarith
  have ep5 : p5 = 1 - a * q4 - p3 * q2 := by
    have h1 : 0 < p3 * q2 := mul_pos hp3_0 hq2_0
    have h2 : 0 ≤ a * q4 := mul_nonneg ha0.le hq4
    rcases r5 with h | h <;> linarith
  have eq6 : q6 = 1 - p5 * q1 := by
    rcases r6 with h | h
    · exfalso
      have hp5_0 : p5 = 0 := by
        have := mul_nonneg hp5 hq1_0.le; exact (mul_eq_zero.mp (by linarith)).resolve_right hq1_0.ne'
      have hq6_0 : q6 = 0 := by have := mul_nonneg hp5 hq1_0.le; linarith
      have hr7' : p3 * q4 = 0 ∨ p3 * q4 = 1 := by simpa [hq6_0, hp5_0] using r7
      have hq4_lt : q4 < 1 := by have := mul_pos hp3_0 hq1_0; linarith
      have : 0 < p3 * q4 := mul_pos hp3_0 hq4_0
      have : p3 * q4 < 1 := by nlinarith
      rcases hr7' with h0 | h1 <;> linarith
    · linarith
  rcases le_or_gt a (1 / 2) with ha_le | ha_gt
  · -- For a ≤ 1/2, S_9 > 1!
    have hs9_gt : 1 < p3 * q6 + p5 * q4 + q1 := by
      subst eq6; subst ep5; subst eq4; subst ep3; subst eq2; subst eq1
      have hid :
          (1 - a * (1 - a * (1 - a))) * (1 - (1 - a * (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) -
            (1 - a * (1 - a * (1 - a))) * (1 - a * (1 - a))) * (1 - a)) +
          (1 - a * (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) -
            (1 - a * (1 - a * (1 - a))) * (1 - a * (1 - a))) *
            (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) + (1 - a) - 1 =
          512 * (1 / 2 - a) ^ 9 + 3584 * a * (1 / 2 - a) ^ 8 + 12032 * a ^ 2 * (1 / 2 - a) ^ 7 +
          24704 * a ^ 3 * (1 / 2 - a) ^ 6 + 33408 * a ^ 4 * (1 / 2 - a) ^ 5 +
          30240 * a ^ 5 * (1 / 2 - a) ^ 4 + 17968 * a ^ 6 * (1 / 2 - a) ^ 3 +
          6600 * a ^ 7 * (1 / 2 - a) ^ 2 + 1312 * a ^ 8 * (1 / 2 - a) + 100 * a ^ 9 := by ring
      have hpos : 0 <
          512 * (1 / 2 - a) ^ 9 + 3584 * a * (1 / 2 - a) ^ 8 + 12032 * a ^ 2 * (1 / 2 - a) ^ 7 +
          24704 * a ^ 3 * (1 / 2 - a) ^ 6 + 33408 * a ^ 4 * (1 / 2 - a) ^ 5 +
          30240 * a ^ 5 * (1 / 2 - a) ^ 4 + 17968 * a ^ 6 * (1 / 2 - a) ^ 3 +
          6600 * a ^ 7 * (1 / 2 - a) ^ 2 + 1312 * a ^ 8 * (1 / 2 - a) + 100 * a ^ 9 := by
        have : 0 ≤ 1 / 2 - a := by linarith
        positivity
      linarith
    rcases r9 with h | h <;> linarith
  · -- For a > 1/2, R_7 > 1!
    have hr7_gt : 1 < a * q6 + p3 * q4 + p5 * q2 := by
      subst eq6; subst ep5; subst eq4; subst ep3; subst eq2; subst eq1
      have hid :
          a * (1 - (1 - a * (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) -
            (1 - a * (1 - a * (1 - a))) * (1 - a * (1 - a))) * (1 - a)) +
          (1 - a * (1 - a * (1 - a))) * (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) +
          (1 - a * (1 - (1 - a * (1 - a * (1 - a))) * (1 - a)) -
            (1 - a * (1 - a * (1 - a))) * (1 - a * (1 - a))) * (1 - a * (1 - a)) - 1 =
          3 * (1 - a) ^ 7 + 72 * (a - 1 / 2) * (1 - a) ^ 6 + 320 * (a - 1 / 2) ^ 2 * (1 - a) ^ 5 +
          608 * (a - 1 / 2) ^ 3 * (1 - a) ^ 4 + 544 * (a - 1 / 2) ^ 4 * (1 - a) ^ 3 +
          192 * (a - 1 / 2) ^ 5 * (1 - a) ^ 2 := by ring
      have hpos : 0 <
          3 * (1 - a) ^ 7 + 72 * (a - 1 / 2) * (1 - a) ^ 6 + 320 * (a - 1 / 2) ^ 2 * (1 - a) ^ 5 +
          608 * (a - 1 / 2) ^ 3 * (1 - a) ^ 4 + 544 * (a - 1 / 2) ^ 4 * (1 - a) ^ 3 +
          192 * (a - 1 / 2) ^ 5 * (1 - a) ^ 2 := by
        have : 0 < 1 - a := by linarith
        have : 0 < a - 1 / 2 := by linarith
        positivity
      linarith
    rcases r7 with h | h <;> linarith

/-- Branch B8: `p3 = p5 = 0, q2 = q4 = q6 = 0` (uses `R_9`). -/
lemma eight_p1_B8 {a q1 p2 q3 p4 q5 p6 q9 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hp2 : 0 ≤ p2) (hq3 : 0 ≤ q3) (hp4 : 0 ≤ p4) (hq5 : 0 ≤ q5) (hp6 : 0 ≤ p6) (hq9 : 0 ≤ q9)
    (eq1 : q1 = 1 - a)
    (r2 : a * q1 + p2 = 0 ∨ a * q1 + p2 = 1)
    (r3 : q3 + p2 * q1 = 0 ∨ q3 + p2 * q1 = 1)
    (r4 : a * q3 + p4 = 0 ∨ a * q3 + p4 = 1)
    (r5 : q5 + p2 * q3 + p4 * q1 = 0 ∨ q5 + p2 * q3 + p4 * q1 = 1)
    (r6 : a * q5 + p6 = 0 ∨ a * q5 + p6 = 1)
    (r7 : p2 * q5 + p4 * q3 + p6 * q1 = 0 ∨ p2 * q5 + p4 * q3 + p6 * q1 = 1)
    (r9 : q9 + p4 * q5 + p6 * q3 + q1 = 0 ∨ q9 + p4 * q5 + p6 * q3 + q1 = 1) : False := by
  have hq1_0 : 0 < q1 := by linarith
  have hq1_1 : q1 < 1 := by linarith
  have r2' : p2 + a * q1 = 0 ∨ p2 + a * q1 = 1 := by
    rcases r2 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith)
  obtain ⟨ep2, hp2_0, hp2_1⟩ := step_lin ha0 ha1 hp2 hq1_0 hq1_1 r2'
  have eq3 : q3 = 1 - p2 * q1 := by
    have h1 : 0 < p2 * q1 := mul_pos hp2_0 hq1_0
    have h2 : p2 * q1 < 1 := by nlinarith
    rcases r3 with h | h <;> linarith
  have hq3_0 : 0 < q3 := by
    have : p2 * q1 < 1 := by nlinarith
    linarith
  have hq3_1 : q3 < 1 := by have := mul_pos hp2_0 hq1_0; linarith
  have r4' : p4 + a * q3 = 0 ∨ p4 + a * q3 = 1 := by
    rcases r4 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith)
  obtain ⟨ep4, hp4_0, hp4_1⟩ := step_lin ha0 ha1 hp4 hq3_0 hq3_1 r4'
  have eq5 : q5 = 1 - p2 * q3 - p4 * q1 := by
    have h1 : 0 < p2 * q3 := mul_pos hp2_0 hq3_0
    have h2 : 0 ≤ p4 * q1 := mul_nonneg hp4 hq1_0.le
    rcases r5 with h | h <;> linarith
  have ep6 : p6 = 1 - a * q5 := by
    rcases r6 with h | h
    · exfalso
      have hq5_0 : q5 = 0 := by
        have := mul_nonneg ha0.le hq5; exact (mul_eq_zero.mp (by linarith)).resolve_left ha0.ne'
      have hp6_0 : p6 = 0 := by have := mul_nonneg ha0.le hq5; linarith
      have hr7' : p4 * q3 = 0 ∨ p4 * q3 = 1 := by simpa [hq5_0, hp6_0] using r7
      have : 0 < p4 * q3 := mul_pos hp4_0 hq3_0
      have : p4 * q3 < 1 := by nlinarith
      rcases hr7' with h0 | h1 <;> linarith
    · linarith
  rcases le_or_gt a (1 / 2) with ha_le | ha_gt
  · -- a ≤ 1/2 => R_7 > 1!
    have hr7_gt : 1 < p2 * q5 + p4 * q3 + p6 * q1 := by
      subst ep6; subst eq5; subst ep4; subst eq3; subst ep2; subst eq1
      have hid :
          (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - a)) -
            (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) * (1 - a)) +
          (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) * (1 - (1 - a * (1 - a)) * (1 - a)) +
          (1 - a * (1 - (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - a)) -
            (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) * (1 - a))) * (1 - a) - 1 =
          192 * a ^ 2 * (1 / 2 - a) ^ 5 + 544 * a ^ 3 * (1 / 2 - a) ^ 4 +
          608 * a ^ 4 * (1 / 2 - a) ^ 3 + 320 * a ^ 5 * (1 / 2 - a) ^ 2 +
          72 * a ^ 6 * (1 / 2 - a) + 3 * a ^ 7 := by ring
      have hpos : 0 <
          192 * a ^ 2 * (1 / 2 - a) ^ 5 + 544 * a ^ 3 * (1 / 2 - a) ^ 4 +
          608 * a ^ 4 * (1 / 2 - a) ^ 3 + 320 * a ^ 5 * (1 / 2 - a) ^ 2 +
          72 * a ^ 6 * (1 / 2 - a) + 3 * a ^ 7 := by
        have : 0 ≤ 1 / 2 - a := by linarith
        positivity
      linarith
    rcases r7 with h | h <;> linarith
  · rcases le_or_gt a (5 / 8) with ha_mid | ha_hi
    · -- 1/2 < a ≤ 5/8 => S_9 > 1!
      have hs9_gt : 1 < p4 * q5 + p6 * q3 + q1 := by
        subst ep6; subst eq5; subst ep4; subst eq3; subst ep2; subst eq1
        have hid :
            (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) *
              (1 - (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - a)) -
                (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) * (1 - a)) +
            (1 - a * (1 - (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - a)) -
              (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) * (1 - a))) *
              (1 - (1 - a * (1 - a)) * (1 - a)) + (1 - a) - 1 =
            26214400 * (5 / 8 - a) ^ 9 + 229376000 * (a - 1 / 2) * (5 / 8 - a) ^ 8 +
            886439936 * (a - 1 / 2) ^ 2 * (5 / 8 - a) ^ 7 +
            1984987136 * (a - 1 / 2) ^ 3 * (5 / 8 - a) ^ 6 +
            2836889600 * (a - 1 / 2) ^ 4 * (5 / 8 - a) ^ 5 +
            2681724928 * (a - 1 / 2) ^ 5 * (5 / 8 - a) ^ 4 +
            1675397632 * (a - 1 / 2) ^ 6 * (5 / 8 - a) ^ 3 +
            666361728 * (a - 1 / 2) ^ 7 * (5 / 8 - a) ^ 2 +
            152903920 * (a - 1 / 2) ^ 8 * (5 / 8 - a) + 15395700 * (a - 1 / 2) ^ 9 := by ring
        have hpos : 0 <
            26214400 * (5 / 8 - a) ^ 9 + 229376000 * (a - 1 / 2) * (5 / 8 - a) ^ 8 +
            886439936 * (a - 1 / 2) ^ 2 * (5 / 8 - a) ^ 7 +
            1984987136 * (a - 1 / 2) ^ 3 * (5 / 8 - a) ^ 6 +
            2836889600 * (a - 1 / 2) ^ 4 * (5 / 8 - a) ^ 5 +
            2681724928 * (a - 1 / 2) ^ 5 * (5 / 8 - a) ^ 4 +
            1675397632 * (a - 1 / 2) ^ 6 * (5 / 8 - a) ^ 3 +
            666361728 * (a - 1 / 2) ^ 7 * (5 / 8 - a) ^ 2 +
            152903920 * (a - 1 / 2) ^ 8 * (5 / 8 - a) + 15395700 * (a - 1 / 2) ^ 9 := by
          have : 0 ≤ 5 / 8 - a := by linarith
          have : 0 < a - 1 / 2 := by linarith
          positivity
        linarith
      rcases r9 with h | h <;> linarith
    · -- a > 5/8 => 0 < R_7 < 1!
      have hr7_pos : 0 < p2 * q5 + p4 * q3 + p6 * q1 := by
        have h1 : 0 ≤ p2 * q5 := mul_nonneg hp2 hq5
        have h2 : 0 < p4 * q3 := mul_pos hp4_0 hq3_0
        have h3 : 0 ≤ p6 * q1 := mul_nonneg hp6 hq1_0.le
        linarith
      have hr7_lt : p2 * q5 + p4 * q3 + p6 * q1 < 1 := by
        subst ep6; subst eq5; subst ep4; subst eq3; subst ep2; subst eq1
        have hid : 1 - (
            (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - a)) -
              (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) * (1 - a)) +
            (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) * (1 - (1 - a * (1 - a)) * (1 - a)) +
            (1 - a * (1 - (1 - a * (1 - a)) * (1 - (1 - a * (1 - a)) * (1 - a)) -
              (1 - a * (1 - (1 - a * (1 - a)) * (1 - a))) * (1 - a))) * (1 - a)) =
            (207425 / 2187 : ℝ) * (1 - a) ^ 7 + (2363960 / 2187 : ℝ) * (a - 5 / 8) * (1 - a) ^ 6 +
            (3425216 / 729 : ℝ) * (a - 5 / 8) ^ 2 * (1 - a) ^ 5 +
            (23322112 / 2187 : ℝ) * (a - 5 / 8) ^ 3 * (1 - a) ^ 4 +
            (30822400 / 2187 : ℝ) * (a - 5 / 8) ^ 4 * (1 - a) ^ 3 +
            (8093696 / 729 : ℝ) * (a - 5 / 8) ^ 5 * (1 - a) ^ 2 +
            (10747904 / 2187 : ℝ) * (a - 5 / 8) ^ 6 * (1 - a) +
            (2097152 / 2187 : ℝ) * (a - 5 / 8) ^ 7 := by ring
        have hpos : 0 <
            (207425 / 2187 : ℝ) * (1 - a) ^ 7 + (2363960 / 2187 : ℝ) * (a - 5 / 8) * (1 - a) ^ 6 +
            (3425216 / 729 : ℝ) * (a - 5 / 8) ^ 2 * (1 - a) ^ 5 +
            (23322112 / 2187 : ℝ) * (a - 5 / 8) ^ 3 * (1 - a) ^ 4 +
            (30822400 / 2187 : ℝ) * (a - 5 / 8) ^ 4 * (1 - a) ^ 3 +
            (8093696 / 729 : ℝ) * (a - 5 / 8) ^ 5 * (1 - a) ^ 2 +
            (10747904 / 2187 : ℝ) * (a - 5 / 8) ^ 6 * (1 - a) +
            (2097152 / 2187 : ℝ) * (a - 5 / 8) ^ 7 := by
          have : 0 < 1 - a := by linarith
          have : 0 < a - 5 / 8 := by linarith
          positivity
        linarith
      rcases r7 with h | h <;> linarith

set_option maxHeartbeats 800000 in
/-- Complete elimination of `0 < P_1 < 1` in degree 8 (all 32 support branches). -/
lemma eight_p1 {a p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6) (hp7 : 0 ≤ p7)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9)
    (hP3_1 : p3 ≤ 1) (hP4_1 : p4 ≤ 1) (hP5_1 : p5 ≤ 1)
    (hQ3_1 : q3 ≤ 1) (hQ4_1 : q4 ≤ 1) (hQ5_1 : q5 ≤ 1)
    (r1 : q1 + a = 0 ∨ q1 + a = 1)
    (r2 : q2 + a * q1 + p2 = 0 ∨ q2 + a * q1 + p2 = 1)
    (r3 : q3 + a * q2 + p2 * q1 + p3 = 0 ∨ q3 + a * q2 + p2 * q1 + p3 = 1)
    (r4 : q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 0 ∨ q4 + a * q3 + p2 * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨
      q5 + a * q4 + p2 * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨
      q6 + a * q5 + p2 * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨
      q7 + a * q6 + p2 * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + 1 = 0 ∨
      q8 + a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + 1 = 1)
    (r9 : q9 + a * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + q1 = 0 ∨
      q9 + a * q8 + p2 * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + q1 = 1) :
    a = 0 ∨ a = 1 := by
  by_contra hne
  push Not at hne
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hne.1)
  have ha_lt : a < 1 := lt_of_le_of_ne ha1 hne.2
  have eq1 : q1 = 1 - a := by rcases r1 with h | h <;> linarith
  have hq1_pos : 0 < q1 := by linarith
  have hq1_lt : q1 < 1 := by linarith
  -- Extract zero products from R_8 = 1
  have h8sum : q8 + a * q7 + p2 * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 := by
    have := mul_nonneg ha_pos.le hq7; have := mul_nonneg hp2 hq6; have := mul_nonneg hp3 hq5
    have := mul_nonneg hp4 hq4; have := mul_nonneg hp5 hq3; have := mul_nonneg hp6 hq2
    have := mul_nonneg hp7 hq1_pos.le
    rcases r8 with h | h <;> linarith
  have hz_all : q8 = 0 ∧ q7 = 0 ∧ p7 = 0 ∧ p2 * q6 = 0 ∧ p3 * q5 = 0 ∧ p4 * q4 = 0 ∧
      p5 * q3 = 0 ∧ p6 * q2 = 0 := by
    have t1 : 0 ≤ a * q7 := mul_nonneg ha_pos.le hq7
    have t2 : 0 ≤ p2 * q6 := mul_nonneg hp2 hq6
    have t3 : 0 ≤ p3 * q5 := mul_nonneg hp3 hq5
    have t4 : 0 ≤ p4 * q4 := mul_nonneg hp4 hq4
    have t5 : 0 ≤ p5 * q3 := mul_nonneg hp5 hq3
    have t6 : 0 ≤ p6 * q2 := mul_nonneg hp6 hq2
    have t7 : 0 ≤ p7 * q1 := mul_nonneg hp7 hq1_pos.le
    exact ⟨by linarith, (mul_eq_zero.mp (by linarith)).resolve_left ha_pos.ne',
      (mul_eq_zero.mp (by linarith)).resolve_right hq1_pos.ne',
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hq8z, hq7z, hp7z, h26, h35, h44, h53, h62⟩ := hz_all
  rw [hq7z, hp7z, zero_add, add_zero] at r7
  rw [hq8z, hq7z, hp7z, mul_zero, mul_zero, zero_mul, add_zero, add_zero, add_zero] at r9
  -- Basic facts from R_2
  have er2 : q2 + a * q1 + p2 = 1 := by
    have := mul_pos ha_pos hq1_pos; rcases r2 with h | h <;> linarith
  have hsum2 : q2 + p2 < 1 := by have := mul_pos ha_pos hq1_pos; linarith
  have hp2_lt : p2 < 1 := by linarith
  have hq2_lt : q2 < 1 := by linarith
  have hnot_both2 : ¬(p2 = 0 ∧ q2 = 0) := by
    rintro ⟨hp2z, hq2z⟩
    have : a * q1 < 1 := by nlinarith
    linarith
  -- Basic fact from R_3: p3 = 0 ∧ q3 = 0 is impossible by weighted_pair_zero
  have hnot_both3 : ¬(p3 = 0 ∧ q3 = 0) := by
    rintro ⟨hp3z, hq3z⟩
    have hr3' : a * q2 + p2 * (1 - a) = 0 ∨ a * q2 + p2 * (1 - a) = 1 := by
      rw [hq3z, hp3z, zero_add, add_zero, eq1] at r3; exact r3
    have ⟨hq2z, hp2z⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.weighted_pair_zero
      ha_pos ha_lt hq2 hp2 hsum2 hr3'
    exact hnot_both2 ⟨hp2z, hq2z⟩
  -- Helper: (p4 = p5 = p6 = 0 ∧ q4 = q5 = q6 = 0) → False
  have hmid : p4 = 0 → p5 = 0 → p6 = 0 → q4 = 0 → q5 = 0 → q6 = 0 → False := by
    intro e4 e5 e6 f4 f5 f6
    simp only [e4, e5, e6, f4, f5, f6, zero_mul, mul_zero, zero_add, add_zero] at r4 r5 r6
    exact eight_p1_mid ha_pos ha_lt hp2 hq2 hp3 hq3 eq1 r2 r3 r4 r5 r6
  -- Helper: (p3 = p4 = p5 = p6 = 0 ∧ q5 = q6 = 0) → False
  have hmid3 : p3 = 0 → p4 = 0 → p5 = 0 → p6 = 0 → q5 = 0 → q6 = 0 → False := by
    intro e3 e4 e5 e6 f5 f6
    simp only [e3, e4, e5, e6, f5, f6, zero_mul, mul_zero, zero_add, add_zero] at r6
    have hr6z : p2 * q4 = 0 := by
      have : p2 * q4 < 1 := by nlinarith
      rcases r6 with h | h <;> linarith
    rcases mul_eq_zero.mp hr6z with e2 | f4
    · simp only [e2, e3, e4, e5, e6, f5, f6, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r7
      exact eight_p1_trinom ha_pos ha_lt hq2 hq3 hq4 le_rfl le_rfl eq1 r2 r3 r4
        (by simpa using r5) (Or.inl (by ring)) (Or.inl (mul_zero a))
    · exact hmid e4 e5 e6 f4 f5 f6
  -- Helper: symmetric dual of eight_p1_trinom
  have htrinom_q : q2 = 0 → q3 = 0 → q4 = 0 → q5 = 0 → q6 = 0 → False := by
    intro f2 f3 f4 f5 f6
    simp only [f2, f3, f4, f5, f6, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
    exact eight_p1_trinom (q1 := a) hq1_pos hq1_lt hp2 hp3 hp4 hp5 hp6 (by linarith)
      (by rcases r2 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
      (by rcases r3 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
      (by rcases r4 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
      (by rcases r5 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
      (by rcases r6 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
      (by rcases r7 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
  -- Split on p2 = 0 vs p2 > 0, and q2 = 0 vs q2 > 0!
  rcases eq_or_lt_of_le hp2 with hp2z | hp2_pos
  · -- p2 = 0 => q2 > 0 => p6 = 0
    have hq2_pos : 0 < q2 := by
      rcases eq_or_lt_of_le hq2 with h | h
      · exact (hnot_both2 ⟨hp2z.symm, h.symm⟩).elim
      · exact h
    have hp6z : p6 = 0 := (mul_eq_zero.mp h62).resolve_right hq2_pos.ne'
    have ep2 : p2 = 0 := hp2z.symm
    rcases mul_eq_zero.mp h35 with hp3z | hq5z
    · -- p2 = p3 = p6 = 0 => q3 > 0 => p5 = 0
      have hq3_pos : 0 < q3 := by
        rcases eq_or_lt_of_le hq3 with h | h
        · exact (hnot_both3 ⟨hp3z, h.symm⟩).elim
        · exact h
      have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right hq3_pos.ne'
      rcases mul_eq_zero.mp h44 with hp4z | hq4z
      · -- Case 0: trinomial
        simp only [ep2, hp3z, hp4z, hp5z, hp6z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
        exact eight_p1_trinom ha_pos ha_lt hq2 hq3 hq4 hq5 hq6 eq1 r2 r3 r4 r5 r6 r7
      · -- Case 1: B0
        simp only [ep2, hp3z, hp5z, hp6z, hq4z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
        exact eight_p1_B0 ha_pos ha_lt hq2 hq3 hp4 hq5 hq6 eq1 r2 r3 r4 r5 r6 r7
    · -- p2 = p6 = 0, q5 = 0
      rcases mul_eq_zero.mp h53 with hp5z | hq3z
      · rcases mul_eq_zero.mp h44 with hp4z | hq4z
        · -- Case 2: B1
          simp only [ep2, hp4z, hp5z, hp6z, hq5z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
          exact eight_p1_B1 ha_pos ha_lt hq2 hp3 hq3 hq4 hq6 eq1 r2 r3 r4 r5 r6 r7
        · -- Case 3: B3
          simp only [ep2, hp5z, hp6z, hq4z, hq5z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5
          exact eight_p1_B3 ha_pos ha_lt hq2 hp3 hq3 hp4 eq1 r2 r3 r4 r5
      · rcases mul_eq_zero.mp h44 with hp4z | hq4z
        · -- Case 4: B2
          simp only [ep2, hp4z, hp6z, hq3z, hq5z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7 r9
          exact eight_p1_B2 ha_pos ha_lt hq2 hp3 hq4 hp5 hq6 hq9 eq1 r2 r3 r4 r5 r6 r7 r9
        · -- Case 5: B4
          simp only [ep2, hp6z, hq3z, hq4z, hq5z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
          exact eight_p1_B4 ha_pos ha_lt hq2 hp3 hp4 hp5 hq6 eq1 r2 r3 r4 r5 r6 r7
  · -- p2 > 0 => q6 = 0!
    have hq6z : q6 = 0 := (mul_eq_zero.mp h26).resolve_left hp2_pos.ne'
    rcases eq_or_lt_of_le hq2 with hq2z | hq2_pos
    · -- q2 = 0, q6 = 0 (exact P ↔ Q duals of the p2 = 0 cases, plus B8!)
      have eq2z : q2 = 0 := hq2z.symm
      rcases mul_eq_zero.mp h53 with hp5z | hq3z
      · rcases mul_eq_zero.mp h35 with hp3z | hq5z
        · rcases mul_eq_zero.mp h44 with hp4z | hq4z
          · -- Case 12: B5 = dual of B4 (q2 = q6 = 0, p3 = p4 = p5 = 0)
            simp only [eq2z, hq6z, hp3z, hp4z, hp5z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
            exact eight_p1_B4 (q1 := a) hq1_pos hq1_lt hp2 hq3 hq4 hq5 hp6 (by linarith)
              (by rcases r2 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r3 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r4 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r5 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r6 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r7 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
          · -- Case 13: B8 (p3 = p5 = 0, q2 = q4 = q6 = 0)
            simp only [eq2z, hq4z, hq6z, hp3z, hp5z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7 r9
            exact eight_p1_B8 ha_pos ha_lt hp2 hq3 hp4 hq5 hp6 hq9 eq1 r2 r3 r4 r5 r6 r7 r9
        · rcases mul_eq_zero.mp h44 with hp4z | hq4z
          · -- Case 14: B10 = dual of B3 (q2 = q5 = q6 = 0, p4 = p5 = 0)
            simp only [eq2z, hq5z, hq6z, hp4z, hp5z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5
            exact eight_p1_B3 (q1 := a) hq1_pos hq1_lt hp2 hq3 hp3 hq4 (by linarith)
              (by rcases r2 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r3 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r4 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r5 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
          · -- Case 15: B13 = dual of B1 (q2 = q4 = q5 = q6 = 0, p5 = 0)
            simp only [eq2z, hq4z, hq5z, hq6z, hp5z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
            exact eight_p1_B1 (q1 := a) hq1_pos hq1_lt hp2 hq3 hp3 hp4 hp6 (by linarith)
              (by rcases r2 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r3 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r4 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r5 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r6 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r7 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
      · -- q2 = q3 = q6 = 0 => p3 > 0 => q5 = 0!
        have hp3_pos : 0 < p3 := by
          rcases eq_or_lt_of_le hp3 with h | h
          · exact (hnot_both3 ⟨h.symm, hq3z⟩).elim
          · exact h
        have hq5z : q5 = 0 := (mul_eq_zero.mp h35).resolve_left hp3_pos.ne'
        rcases mul_eq_zero.mp h44 with hp4z | hq4z
        · -- Case 16: B12 = dual of B0 (q2 = q3 = q5 = q6 = 0, p4 = 0)
          simp only [eq2z, hq3z, hq5z, hq6z, hp4z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
          exact eight_p1_B0 (q1 := a) hq1_pos hq1_lt hp2 hp3 hq4 hp5 hp6 (by linarith)
            (by rcases r2 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
            (by rcases r3 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
            (by rcases r4 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
            (by rcases r5 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
            (by rcases r6 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
            (by rcases r7 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
        · -- Case 17: dual trinomial
          exact htrinom_q eq2z hq3z hq4z hq5z hq6z
    · -- p2 > 0 ∧ q2 > 0 => p6 = 0 ∧ q6 = 0 (Cases 6, 7, 8, 9, 10, 11)!
      have hp6z : p6 = 0 := (mul_eq_zero.mp h62).resolve_right hq2_pos.ne'
      rcases mul_eq_zero.mp h35 with hp3z | hq5z
      · -- p3 = 0 => q3 > 0 => p5 = 0
        have hq3_pos : 0 < q3 := by
          rcases eq_or_lt_of_le hq3 with h | h
          · exact (hnot_both3 ⟨hp3z, h.symm⟩).elim
          · exact h
        have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right hq3_pos.ne'
        rcases mul_eq_zero.mp h44 with hp4z | hq4z
        · -- Case 6: p3 = p4 = p5 = p6 = 0, q6 = 0 => R_7 = p2 * q5 < 1 => q5 = 0 => hmid3!
          simp only [hp3z, hp4z, hp5z, hp6z, hq6z, zero_mul, mul_zero, zero_add, add_zero] at r7
          have hq5z : q5 = 0 := by
            have : p2 * q5 < 1 := by nlinarith
            have h0 : p2 * q5 = 0 := by rcases r7 with h | h <;> linarith
            exact (mul_eq_zero.mp h0).resolve_left hp2_pos.ne'
          exact hmid3 hp3z hp4z hp5z hp6z hq5z hq6z
        · -- Case 7: B7!
          simp only [hp3z, hp5z, hp6z, hq4z, hq6z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
          exact eight_p1_B7 ha_pos ha_lt hp2_pos hq2_pos hq3 hp4 hq5 eq1 r2 r3 r4 r5 r6 r7
      · -- q5 = 0, p6 = 0, q6 = 0
        rcases mul_eq_zero.mp h53 with hp5z | hq3z
        · rcases mul_eq_zero.mp h44 with hp4z | hq4z
          · -- Case 8: p4 = p5 = p6 = 0, q5 = q6 = 0 => R_7 = p3 * q4 < 1 => p3 = 0 or q4 = 0!
            have hp3_lt : p3 < 1 := by
              have hpos : 0 < a * q2 + p2 * q1 := add_pos (mul_pos ha_pos hq2_pos) (mul_pos hp2_pos hq1_pos)
              rcases r3 with h | h <;> linarith
            simp only [hp4z, hp5z, hp6z, hq5z, hq6z, zero_mul, mul_zero, zero_add, add_zero] at r7
            have hr7z : p3 * q4 = 0 := by
              have : p3 * q4 < 1 := by nlinarith
              rcases r7 with h | h <;> linarith
            rcases mul_eq_zero.mp hr7z with hp3z | hq4z
            · exact hmid3 hp3z hp4z hp5z hp6z hq5z hq6z
            · exact hmid hp4z hp5z hp6z hq4z hq5z hq6z
          · -- Case 9: p5 = p6 = 0, q4 = q5 = q6 = 0 => R_7 = p4 * q3 < 1 => p4 = 0 or q3 = 0!
            have hq3_lt : q3 < 1 := by
              have hpos : 0 < a * q2 + p2 * q1 := add_pos (mul_pos ha_pos hq2_pos) (mul_pos hp2_pos hq1_pos)
              rcases r3 with h | h <;> linarith
            simp only [hp5z, hp6z, hq4z, hq5z, hq6z, zero_mul, mul_zero, zero_add, add_zero] at r7
            have hr7z : p4 * q3 = 0 := by
              have : p4 * q3 < 1 := by nlinarith
              rcases r7 with h | h <;> linarith
            rcases mul_eq_zero.mp hr7z with hp4z | hq3z
            · exact hmid hp4z hp5z hp6z hq4z hq5z hq6z
            · -- q3 = q4 = q5 = q6 = 0, p5 = p6 = 0 => R_6 = p4 * q2 < 1 => p4 = 0!
              simp only [hp5z, hp6z, hq3z, hq4z, hq5z, hq6z, zero_mul, mul_zero, zero_add, add_zero] at r6
              have hp4z : p4 = 0 := by
                have : p4 * q2 < 1 := by nlinarith
                have h0 : p4 * q2 = 0 := by rcases r6 with h | h <;> linarith
                exact (mul_eq_zero.mp h0).resolve_right hq2_pos.ne'
              exact hmid hp4z hp5z hp6z hq4z hq5z hq6z
        · rcases mul_eq_zero.mp h44 with hp4z | hq4z
          · -- Case 10: B11 = dual of B7 (p4 = p6 = 0, q3 = q5 = q6 = 0, p2 > 0, q2 > 0)!
            simp only [hp4z, hp6z, hq3z, hq5z, hq6z, zero_mul, mul_zero, zero_add, add_zero] at r2 r3 r4 r5 r6 r7
            exact eight_p1_B7 (q1 := a) hq1_pos hq1_lt hq2_pos hp2_pos hp3 hq4 hp5 (by linarith)
              (by rcases r2 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r3 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r4 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r5 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r6 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
              (by rcases r7 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
          · -- Case 11: p6 = 0, q3 = q4 = q5 = q6 = 0 => R_7 = p5 * q2 < 1 => p5 = 0!
            simp only [hp6z, hq3z, hq4z, hq5z, hq6z, zero_mul, mul_zero, zero_add, add_zero] at r7
            have hp5z : p5 = 0 := by
              have : p5 * q2 < 1 := by nlinarith
              have h0 : p5 * q2 = 0 := by rcases r7 with h | h <;> linarith
              exact (mul_eq_zero.mp h0).resolve_right hq2_pos.ne'
            simp only [hp5z, hp6z, hq3z, hq4z, hq5z, hq6z, zero_mul, mul_zero, zero_add, add_zero] at r6
            have hp4z : p4 = 0 := by
              have : p4 * q2 < 1 := by nlinarith
              have h0 : p4 * q2 = 0 := by rcases r6 with h | h <;> linarith
              exact (mul_eq_zero.mp h0).resolve_right hq2_pos.ne'
            exact hmid hp4z hp5z hp6z hq4z hq5z hq6z

-- =============================================================================
-- Part 2: P_2 ∈ {0, 1} (and P_6 ∈ {0, 1} by reversal)
-- =============================================================================

/-- Helper for `eight_p2`: `b ∈ (0, 1)` implies `b(1 - b + b^2) ∈ (0, 1)` and
`(1 - b)(1 - b + b^2) ∈ (0, 1)`. -/
lemma p2_r6_contradiction {b p4 q4 : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hp4 : 0 ≤ p4) (hq4 : 0 ≤ q4)
    (h44 : p4 * q4 = 0) (hsum : q4 + b * (1 - b) + p4 = 1)
    (hr6 : b * q4 + p4 * (1 - b) = 0 ∨ b * q4 + p4 * (1 - b) = 1) : False := by
  have hb2 : 0 < 1 - b + b ^ 2 := by nlinarith [sq_nonneg (b - 1 / 2)]
  rcases mul_eq_zero.mp h44 with hp4z | hq4z
  · have eq4 : q4 = 1 - b + b ^ 2 := by linarith
    have h1 : 0 < b * q4 := by rw [eq4]; exact mul_pos hb0 hb2
    have h2 : b * q4 < 1 := by
      rw [eq4]
      have : 1 - b * (1 - b + b ^ 2) = (1 - b) * (1 + b ^ 2) := by ring
      have : 0 < (1 - b) * (1 + b ^ 2) := mul_pos (by linarith) (by positivity)
      linarith
    rw [hp4z, zero_mul, add_zero] at hr6
    rcases hr6 with h | h <;> linarith
  · have ep4 : p4 = 1 - b + b ^ 2 := by linarith
    have h1 : 0 < p4 * (1 - b) := by rw [ep4]; exact mul_pos hb2 (by linarith)
    have h2 : p4 * (1 - b) < 1 := by
      rw [ep4]
      have : 1 - (1 - b + b ^ 2) * (1 - b) = b * (2 - 2 * b + b ^ 2) := by ring
      have : 0 < b * (2 - 2 * b + b ^ 2) := mul_pos hb0 (by nlinarith [sq_nonneg (1 - b)])
      linarith
    rw [hq4z, mul_zero, zero_add] at hr6
    rcases hr6 with h | h <;> linarith

/-- Shared core of Case B (`p1 = 1, q1 = 0`) and Case C (`p1 = 0, q1 = 1`) in `eight_p2`:
closes every subcase by `R_6` except `(p3 = 0, q3 = b, q4 = 0, p4 = (1-b)^2, p5 = 0, q5 = 1-b^2)`. -/
lemma eight_p2_one_core {b p3 q3 p4 q4 p5 q5 : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (hp3 : 0 ≤ p3) (hq3 : 0 ≤ q3) (hp4 : 0 ≤ p4) (hq4 : 0 ≤ q4) (hp5 : 0 ≤ p5) (hq5 : 0 ≤ q5)
    (h35 : p3 * q5 = 0) (h44 : p4 * q4 = 0) (h53 : p5 * q3 = 0)
    (r3 : q3 + (1 - b) + p3 = 0 ∨ q3 + (1 - b) + p3 = 1)
    (r4 : q4 + q3 + b * (1 - b) + p4 = 0 ∨ q4 + q3 + b * (1 - b) + p4 = 1)
    (r5 : q5 + q4 + b * q3 + p3 * (1 - b) + p5 = 0 ∨ q5 + q4 + b * q3 + p3 * (1 - b) + p5 = 1)
    (r6 : q5 + b * q4 + p3 * q3 + p4 * (1 - b) = 0 ∨ q5 + b * q4 + p3 * q3 + p4 * (1 - b) = 1) :
    p3 = 0 ∧ q3 = b ∧ q4 = 0 ∧ p4 = (1 - b) ^ 2 ∧ p5 = 0 ∧ q5 = 1 - b ^ 2 := by
  have er3 : q3 + p3 = b := by rcases r3 with h | h <;> linarith
  have er4 : q4 + q3 + b * (1 - b) + p4 = 1 := by
    have := mul_pos hb0 (sub_pos.mpr hb1); rcases r4 with h | h <;> linarith
  rcases eq_or_lt_of_le hq3 with hq3z | hq3_pos
  · -- q3 = 0 => p3 = b > 0 => q5 = 0 => p2_r6_contradiction at R_6!
    exfalso
    have eq3z : q3 = 0 := hq3z.symm
    have ep3 : p3 = b := by linarith
    have hq5z : q5 = 0 := (mul_eq_zero.mp h35).resolve_left (by linarith)
    rw [eq3z, hq5z, mul_zero, zero_add, add_zero] at r6
    exact p2_r6_contradiction hb0 hb1 hp4 hq4 h44 (by linarith) r6
  · -- q3 > 0 => p5 = 0
    have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right hq3_pos.ne'
    rcases eq_or_lt_of_le hp3 with hp3z | hp3_pos
    · -- p3 = 0, q3 = b, p5 = 0
      have ep3z : p3 = 0 := hp3z.symm
      have eq3 : q3 = b := by linarith
      rcases mul_eq_zero.mp h44 with hp4z | hq4z
      · -- p4 = 0 => q4 = (1-b)^2, q5 = 2b(1-b), R6 = b(1-b)(3-b) ∈ (0, 1)!
        exfalso
        have eq4 : q4 = (1 - b) ^ 2 := by rw [hp4z, eq3] at er4; linarith
        have eq5 : q5 = 2 * b * (1 - b) := by
          rw [eq4, eq3, ep3z, hp5z] at r5
          have hpos : 0 < (1 - b) ^ 2 + b * b := by positivity
          rcases r5 with h | h <;> linarith
        rw [eq5, eq4, ep3z, hp4z] at r6
        have h1 : 0 < 2 * b * (1 - b) + b * (1 - b) ^ 2 := by
          have : 0 < 1 - b := by linarith
          positivity
        have h2 : 2 * b * (1 - b) + b * (1 - b) ^ 2 < 1 := by
          have hid : 1 - (2 * b * (1 - b) + b * (1 - b) ^ 2) = (1 - b) ^ 3 + b ^ 2 := by ring
          have : 0 < (1 - b) ^ 3 + b ^ 2 := by
            have : 0 < 1 - b := by linarith
            positivity
          linarith
        rcases r6 with h | h <;> linarith
      · -- q4 = 0 => p4 = (1-b)^2, q5 = 1 - b^2!
        have ep4 : p4 = (1 - b) ^ 2 := by rw [hq4z, eq3] at er4; linarith
        have eq5 : q5 = 1 - b ^ 2 := by
          rw [hq4z, eq3, ep3z, hp5z] at r5
          have : 0 < b * b := mul_pos hb0 hb0
          rcases r5 with h | h <;> linarith
        exact ⟨ep3z, eq3, hq4z, ep4, hp5z, eq5⟩
    · -- q3 > 0 ∧ p3 > 0 => p5 = 0 ∧ q5 = 0
      exfalso
      have hq5z : q5 = 0 := (mul_eq_zero.mp h35).resolve_left hp3_pos.ne'
      rcases eq_or_lt_of_le hq4 with hq4z | hq4_pos
      · -- q4 = 0 => R5 = b * q3 + p3 * (1 - b) ∈ (0, b) ⊂ (0, 1)!
        rw [hq5z, hq4z.symm, hp5z] at r5
        have h1 : 0 < b * q3 + p3 * (1 - b) :=
          add_pos (mul_pos hb0 hq3_pos) (mul_pos hp3_pos (by linarith))
        have h2 : b * q3 + p3 * (1 - b) < 1 := by nlinarith
        rcases r5 with h | h <;> linarith
      · -- q4 > 0 => p4 = 0 => R5 = 1 - 2*q3*(1-b) ∈ (1/2, 1)!
        have hp4z : p4 = 0 := (mul_eq_zero.mp h44).resolve_right hq4_pos.ne'
        have eq4 : q4 = 1 - q3 - b + b ^ 2 := by rw [hp4z] at er4; linarith
        have ep3 : p3 = b - q3 := by linarith
        rw [hq5z, hp5z, eq4, ep3] at r5
        have hid : 0 + (1 - q3 - b + b ^ 2) + b * q3 + (b - q3) * (1 - b) + 0 =
            1 - 2 * q3 * (1 - b) := by ring
        have h1 : 0 < 2 * q3 * (1 - b) := by
          have : 0 < 1 - b := by linarith
          positivity
        have h2 : 2 * q3 * (1 - b) < 1 := by
          have hqb : q3 < b := by linarith
          have : 2 * b * (1 - b) ≤ 1 / 2 := by nlinarith [sq_nonneg (b - 1 / 2)]
          nlinarith
        rcases r5 with h | h <;> linarith

/-- Complete elimination of `0 < P_2 < 1` in degree 8 when `P_1, P_7 ∈ {0, 1}`. -/
lemma eight_p2 {p1 b p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℝ}
    (hp1z : p1 = 0 ∨ p1 = 1) (hp7z : p7 = 0 ∨ p7 = 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp3 : 0 ≤ p3) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5) (hp6 : 0 ≤ p6)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + b = 0 ∨ q2 + p1 * q1 + b = 1)
    (r3 : q3 + p1 * q2 + b * q1 + p3 = 0 ∨ q3 + p1 * q2 + b * q1 + p3 = 1)
    (r4 : q4 + p1 * q3 + b * q2 + p3 * q1 + p4 = 0 ∨ q4 + p1 * q3 + b * q2 + p3 * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + b * q3 + p3 * q2 + p4 * q1 + p5 = 0 ∨
      q5 + p1 * q4 + b * q3 + p3 * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + b * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨
      q6 + p1 * q5 + b * q4 + p3 * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + b * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨
      q7 + p1 * q6 + b * q5 + p3 * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + b * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + 1 = 0 ∨
      q8 + p1 * q7 + b * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + 1 = 1)
    (r9 : q9 + p1 * q8 + b * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + q1 = 0 ∨
      q9 + p1 * q8 + b * q7 + p3 * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + q1 = 1) :
    b = 0 ∨ b = 1 := by
  by_contra hne
  push Not at hne
  have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hne.1)
  have hb_lt : b < 1 := lt_of_le_of_ne hb1 hne.2
  have hp1_nn : 0 ≤ p1 := by rcases hp1z with rfl | rfl <;> norm_num
  have hp7_nn : 0 ≤ p7 := by rcases hp7z with rfl | rfl <;> norm_num
  have h8sum : q8 + p1 * q7 + b * q6 + p3 * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 := by
    have := mul_nonneg hp1_nn hq7; have := mul_nonneg hb_pos.le hq6; have := mul_nonneg hp3 hq5
    have := mul_nonneg hp4 hq4; have := mul_nonneg hp5 hq3; have := mul_nonneg hp6 hq2
    have := mul_nonneg hp7_nn hq1
    rcases r8 with h | h <;> linarith
  have hz_all : q8 = 0 ∧ p1 * q7 = 0 ∧ q6 = 0 ∧ p3 * q5 = 0 ∧ p4 * q4 = 0 ∧
      p5 * q3 = 0 ∧ p6 * q2 = 0 ∧ p7 * q1 = 0 := by
    have := mul_nonneg hp1_nn hq7; have := mul_nonneg hb_pos.le hq6; have := mul_nonneg hp3 hq5
    have := mul_nonneg hp4 hq4; have := mul_nonneg hp5 hq3; have := mul_nonneg hp6 hq2
    have := mul_nonneg hp7_nn hq1
    exact ⟨by linarith, by linarith, (mul_eq_zero.mp (by linarith)).resolve_left hb_pos.ne',
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hq8z, h17, hq6z, h35, h44, h53, h62, h71⟩ := hz_all
  rcases hp1z with rfl | rfl
  · -- p1 = 0 => q1 ∈ {0, 1}, q2 = 1 - b > 0 => p6 = 0
    have hq2_eq : q2 = 1 - b := by
      simp only [zero_mul, add_zero] at r2; rcases r2 with h | h <;> linarith
    have hq2_pos : 0 < q2 := by linarith
    have hp6z : p6 = 0 := (mul_eq_zero.mp h62).resolve_right hq2_pos.ne'
    have hq1_zo : q1 = 0 ∨ q1 = 1 := by simpa using r1
    rcases hq1_zo with rfl | rfl
    · -- Case A: p1 = 0, q1 = 0
      simp only [hq6z, hp6z, hq2_eq, zero_mul, mul_zero, zero_add, add_zero] at r3 r4 r5 r6
      have er4 : q4 + b * (1 - b) + p4 = 1 := by
        have := mul_pos hb_pos (sub_pos.mpr hb_lt); rcases r4 with h | h <;> linarith
      rcases r3 with h3z | h3o
      · have hq3z : q3 = 0 := by linarith
        have hp3z : p3 = 0 := by linarith
        rw [hp3z, hq3z, zero_mul, add_zero] at r6
        exact p2_r6_contradiction hb_pos hb_lt hp4 hq4 h44 er4 r6
      · rcases eq_or_lt_of_le hp3 with hp3z | hp3_pos
        · rw [hp3z.symm, zero_mul, add_zero] at r6
          exact p2_r6_contradiction hb_pos hb_lt hp4 hq4 h44 er4 r6
        · rcases eq_or_lt_of_le hq3 with hq3z | hq3_pos
          · rw [hq3z.symm, mul_zero, add_zero] at r6
            exact p2_r6_contradiction hb_pos hb_lt hp4 hq4 h44 er4 r6
          · have hq5z : q5 = 0 := (mul_eq_zero.mp h35).resolve_left hp3_pos.ne'
            have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right hq3_pos.ne'
            rw [hq5z, hp5z, zero_add, add_zero] at r5
            have h1 : 0 < b * q3 + p3 * (1 - b) :=
              add_pos (mul_pos hb_pos hq3_pos) (mul_pos hp3_pos (by linarith))
            have h2 : b * q3 + p3 * (1 - b) < 1 := by nlinarith
            rcases r5 with h | h <;> linarith
    · -- Case C: p1 = 0, q1 = 1 (dual of Case B + R_9!)
      have hp7z' : p7 = 0 := by simpa using h71
      simp only [hq6z, hp6z, hq2_eq, zero_mul, mul_zero, mul_one, zero_add, add_zero] at r3 r4 r5 r6
      obtain ⟨_, _, _, ep4, _, ep5⟩ := eight_p2_one_core (b := 1 - b) (p3 := q3) (q3 := p3)
        (p4 := q4) (q4 := p4) (p5 := q5) (q5 := p5)
        (by linarith) (by linarith) hq3 hp3 hq4 hp4 hq5 hp5
        (by linarith) (by linarith) (by linarith)
        (by rcases r3 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
        (by rcases r4 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
        (by rcases r5 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
        (by rcases r6 with h | h; exact Or.inl (by linarith); exact Or.inr (by linarith))
      -- Now q4 = b^2 > 0, p5 = 1 - (1 - b)^2 = b(2 - b) > 0, so R_9 ≥ 1 + p5 * q4 > 1!
      have hpos : 0 < p5 * q4 := by
        rw [ep4, ep5]
        have : 1 - (1 - b) ^ 2 = b * (2 - b) := by ring
        have : 0 < b * (2 - b) := mul_pos hb_pos (by linarith)
        have : 0 < (1 - (1 - b)) ^ 2 := by rw [sub_sub_cancel]; positivity
        nlinarith
      have h1 : 0 ≤ b * q7 := mul_nonneg hb_pos.le hq7
      have h2 : 0 ≤ p4 * q5 := mul_nonneg hp4 hq5
      simp only [hq8z, hq6z, hp6z, hp7z', zero_mul, mul_zero, add_zero] at r9
      rcases r9 with h | h <;> linarith
  · -- Case B: p1 = 1 => q1 = 0, q7 = 0, q2 = 1 - b > 0 => p6 = 0
    have hq1z : q1 = 0 := by rcases r1 with h | h <;> linarith
    have hq7z : q7 = 0 := by simpa using h17
    have hq2_eq : q2 = 1 - b := by
      rw [hq1z, mul_zero, add_zero] at r2; rcases r2 with h | h <;> linarith
    have hp6z : p6 = 0 := (mul_eq_zero.mp h62).resolve_right (by linarith)
    simp only [hq1z, hq6z, hp6z, hq2_eq, one_mul, mul_zero, zero_mul, zero_add, add_zero] at r3 r4 r5 r6
    obtain ⟨ep3, eq3, hq4z, ep4, hp5z, eq5⟩ := eight_p2_one_core hb_pos hb_lt
      hp3 hq3 hp4 hq4 hp5 hq5 h35 h44 h53 r3 r4 r5 r6
    -- R_7 = 2*b*(1 - b) + p7, impossible for both p7 = 0 and p7 = 1!
    simp only [hq7z, hq6z, ep3, hq4z, ep4, eq3, hp5z, hp6z, eq5, one_mul, mul_zero, zero_mul, zero_add, add_zero] at r7
    have hid : b * (1 - b ^ 2) + (1 - b) ^ 2 * b = 2 * b * (1 - b) := by ring
    have hpos : 0 < 2 * b * (1 - b) := by
      have : 0 < 1 - b := by linarith
      positivity
    have hle : 2 * b * (1 - b) ≤ 1 / 2 := by nlinarith [sq_nonneg (b - 1 / 2)]
    rcases hp7z with rfl | rfl <;> rcases r7 with h | h <;> linarith

-- =============================================================================
-- Part 3: P_3 ∈ {0, 1} modulo H1 (`1 + b x^3 + x^8`) and H2 (`1 + b x^3 + x^4 + x^8`)
-- =============================================================================

/-- Elimination of `1 + b x^3 + x^7 + x^8` (`0 < b < 1`): `R_13` gives `b ≤ 1/2`, then
`R_17 = q_17 + 1 + b^2 (2 - 3 b) > 1`. -/
lemma deg8_1378_false {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {Q : ℝ[X]}
    (hq : ∀ n, 0 ≤ Q.coeff n) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, ((1 + C b * X ^ 3 + X ^ 7 + X ^ 8) * Q).coeff n = 0 ∨
      ((1 + C b * X ^ 3 + X ^ 7 + X ^ 8) * Q).coeff n = 1) : False := by
  have hcf : ∀ n, ((1 + C b * X ^ 3 + X ^ 7 + X ^ 8) * Q).coeff n =
      Q.coeff n + (if 3 ≤ n then b * Q.coeff (n - 3) else 0) +
        (if 7 ≤ n then Q.coeff (n - 7) else 0) + (if 8 ≤ n then Q.coeff (n - 8) else 0) := by
    intro n; simp [add_mul, mul_assoc, coeff_X_pow_mul']
  let q := Q.coeff
  have hq0' : q 0 = 1 := hq0
  have hq' : ∀ n, 0 ≤ q n := hq
  have step : ∀ n, q n + (if 3 ≤ n then b * q (n - 3) else 0) +
      (if 7 ≤ n then q (n - 7) else 0) + (if 8 ≤ n then q (n - 8) else 0) = 0 ∨
      q n + (if 3 ≤ n then b * q (n - 3) else 0) +
      (if 7 ≤ n then q (n - 7) else 0) + (if 8 ≤ n then q (n - 8) else 0) = 1 :=
    fun n => by simpa only [hcf n] using hR n
  have h8 := step 8; simp only [show (3:ℕ) ≤ 8 by omega, show (7:ℕ) ≤ 8 by omega,
    show (8:ℕ) ≤ 8 by omega, ↓reduceIte, show 8 - 3 = 5 by rfl, show 8 - 7 = 1 by rfl,
    show 8 - 8 = 0 by rfl, hq0'] at h8
  have hq8 : q 8 = 0 := by have := hq' 8; have := mul_nonneg hb0.le (hq' 5); have := hq' 1; rcases h8 with h | h <;> linarith
  have hq5 : q 5 = 0 := by
    have := hq' 8; have := mul_nonneg hb0.le (hq' 5); have := hq' 1
    exact (mul_eq_zero.mp (by rcases h8 with h | h <;> linarith)).resolve_left hb0.ne'
  have hq1 : q 1 = 0 := by have := hq' 8; have := mul_nonneg hb0.le (hq' 5); have := hq' 1; rcases h8 with h | h <;> linarith
  have h5 := step 5; simp only [show (3:ℕ) ≤ 5 by omega, show ¬((7:ℕ) ≤ 5) by omega,
    show ¬((8:ℕ) ≤ 5) by omega, ↓reduceIte, show 5 - 3 = 2 by rfl, hq5, zero_add, add_zero] at h5
  have hq2 : q 2 = 0 := by
    have hq2_le : q 2 ≤ 1 := by
      have h2 := step 2; simp only [show ¬((3:ℕ) ≤ 2) by omega, show ¬((7:ℕ) ≤ 2) by omega,
        show ¬((8:ℕ) ≤ 2) by omega, ↓reduceIte, add_zero] at h2
      rcases h2 with h | h <;> linarith
    have : b * q 2 < 1 := by nlinarith
    exact (mul_eq_zero.mp (by rcases h5 with h | h <;> linarith)).resolve_left hb0.ne'
  have h7 := step 7; simp only [show (3:ℕ) ≤ 7 by omega, show (7:ℕ) ≤ 7 by omega,
    show ¬((8:ℕ) ≤ 7) by omega, ↓reduceIte, show 7 - 3 = 4 by rfl, show 7 - 7 = 0 by rfl,
    hq0', add_zero] at h7
  have hq7 : q 7 = 0 := by have := hq' 7; have := mul_nonneg hb0.le (hq' 4); rcases h7 with h | h <;> linarith
  have hq4 : q 4 = 0 := by
    have := hq' 7; have := mul_nonneg hb0.le (hq' 4)
    exact (mul_eq_zero.mp (by rcases h7 with h | h <;> linarith)).resolve_left hb0.ne'
  have hq3 : q 3 = 1 - b := by
    have h3 := step 3; simp only [show (3:ℕ) ≤ 3 by omega, show ¬((7:ℕ) ≤ 3) by omega,
      show ¬((8:ℕ) ≤ 3) by omega, ↓reduceIte, show 3 - 3 = 0 by rfl, hq0', mul_one, add_zero] at h3
    have := hq' 3; rcases h3 with h | h <;> linarith
  have hq6 : q 6 = 1 - b + b ^ 2 := by
    have h6 := step 6; simp only [show (3:ℕ) ≤ 6 by omega, show ¬((7:ℕ) ≤ 6) by omega,
      show ¬((8:ℕ) ≤ 6) by omega, ↓reduceIte, show 6 - 3 = 3 by rfl, hq3, add_zero] at h6
    have := hq' 6; have := mul_pos hb0 (sub_pos.mpr hb1); rcases h6 with h | h <;> nlinarith
  have hq9 : q 9 = 1 - b + b ^ 2 - b ^ 3 := by
    have h9 := step 9; simp only [show (3:ℕ) ≤ 9 by omega, show (7:ℕ) ≤ 9 by omega,
      show (8:ℕ) ≤ 9 by omega, ↓reduceIte, show 9 - 3 = 6 by rfl, show 9 - 7 = 2 by rfl,
      show 9 - 8 = 1 by rfl, hq6, hq2, hq1, add_zero] at h9
    have := hq' 9; have : 0 < b * (1 - b + b ^ 2) := mul_pos hb0 (by nlinarith [sq_nonneg (b - 1 / 2)])
    rcases h9 with h | h <;> nlinarith
  have hq10 : q 10 = b := by
    have h10 := step 10; simp only [show (3:ℕ) ≤ 10 by omega, show (7:ℕ) ≤ 10 by omega,
      show (8:ℕ) ≤ 10 by omega, ↓reduceIte, show 10 - 3 = 7 by rfl, show 10 - 7 = 3 by rfl,
      show 10 - 8 = 2 by rfl, hq7, hq3, hq2, mul_zero, add_zero] at h10
    have := hq' 10; rcases h10 with h | h <;> linarith
  have hq11 : q 11 = b := by
    have h11 := step 11; simp only [show (3:ℕ) ≤ 11 by omega, show (7:ℕ) ≤ 11 by omega,
      show (8:ℕ) ≤ 11 by omega, ↓reduceIte, show 11 - 3 = 8 by rfl, show 11 - 7 = 4 by rfl,
      show 11 - 8 = 3 by rfl, hq8, hq4, hq3, mul_zero, add_zero] at h11
    have := hq' 11; rcases h11 with h | h <;> linarith
  have hq14 : q 14 = b - 2 * b ^ 2 := by
    have h14 := step 14; simp only [show (3:ℕ) ≤ 14 by omega, show (7:ℕ) ≤ 14 by omega,
      show (8:ℕ) ≤ 14 by omega, ↓reduceIte, show 14 - 3 = 11 by rfl, show 14 - 7 = 7 by rfl,
      show 14 - 8 = 6 by rfl, hq11, hq7, hq6, add_zero] at h14
    have := hq' 14; have : 0 < b * b + (1 - b + b ^ 2) := by nlinarith [sq_nonneg (b - 1 / 2)]
    rcases h14 with h | h <;> nlinarith
  have hb_half : b ≤ 1 / 2 := by have := hq' 14; rw [hq14] at this; nlinarith
  have h17 := step 17; simp only [show (3:ℕ) ≤ 17 by omega, show (7:ℕ) ≤ 17 by omega,
    show (8:ℕ) ≤ 17 by omega, ↓reduceIte, show 17 - 3 = 14 by rfl, show 17 - 7 = 10 by rfl,
    show 17 - 8 = 9 by rfl, hq14, hq10, hq9] at h17
  have hid : b * (b - 2 * b ^ 2) + b + (1 - b + b ^ 2 - b ^ 3) = 1 + b ^ 2 * (2 - 3 * b) := by ring
  have hpos : 0 < b ^ 2 * (2 - 3 * b) := by
    have : 0 < 2 - 3 * b := by linarith
    positivity
  have := hq' 17
  rcases h17 with h | h <;> linarith

/-- Elimination of `1 + x + b x^3 + b x^4 + x^8` (`0 < b < 1`): closes at degree `14`
(`S_14 = 1 + 2 b^2 > 1`). -/
lemma deg8_11348_false {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {Q : ℝ[X]}
    (hq : ∀ n, 0 ≤ Q.coeff n) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, ((1 + X + C b * X ^ 3 + C b * X ^ 4 + X ^ 8) * Q).coeff n = 0 ∨
      ((1 + X + C b * X ^ 3 + C b * X ^ 4 + X ^ 8) * Q).coeff n = 1) : False := by
  have hcf : ∀ n, ((1 + X + C b * X ^ 3 + C b * X ^ 4 + X ^ 8) * Q).coeff n =
      Q.coeff n + (if 1 ≤ n then Q.coeff (n - 1) else 0) +
        (if 3 ≤ n then b * Q.coeff (n - 3) else 0) +
        (if 4 ≤ n then b * Q.coeff (n - 4) else 0) +
        (if 8 ≤ n then Q.coeff (n - 8) else 0) := by
    intro n
    have h1 : (1 + X + C b * X ^ 3 + C b * X ^ 4 + X ^ 8) * Q =
        Q + X ^ 1 * Q + C b * (X ^ 3 * Q) + C b * (X ^ 4 * Q) + X ^ 8 * Q := by ring
    rw [h1]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]
  let q := Q.coeff
  have hq0' : q 0 = 1 := hq0
  have hq' : ∀ n, 0 ≤ q n := hq
  have step : ∀ n, q n + (if 1 ≤ n then q (n - 1) else 0) +
      (if 3 ≤ n then b * q (n - 3) else 0) + (if 4 ≤ n then b * q (n - 4) else 0) +
      (if 8 ≤ n then q (n - 8) else 0) = 0 ∨
      q n + (if 1 ≤ n then q (n - 1) else 0) +
      (if 3 ≤ n then b * q (n - 3) else 0) + (if 4 ≤ n then b * q (n - 4) else 0) +
      (if 8 ≤ n then q (n - 8) else 0) = 1 :=
    fun n => by simpa only [hcf n] using hR n
  have h8 := step 8; simp only [show (1:ℕ) ≤ 8 by omega, show (3:ℕ) ≤ 8 by omega,
    show (4:ℕ) ≤ 8 by omega, show (8:ℕ) ≤ 8 by omega, ↓reduceIte, show 8 - 1 = 7 by rfl,
    show 8 - 3 = 5 by rfl, show 8 - 4 = 4 by rfl, show 8 - 8 = 0 by rfl, hq0'] at h8
  have hq8 : q 8 = 0 := by
    have := hq' 8; have := hq' 7; have := mul_nonneg hb0.le (hq' 5); have := mul_nonneg hb0.le (hq' 4)
    rcases h8 with h | h <;> linarith
  have hq7 : q 7 = 0 := by
    have := hq' 8; have := hq' 7; have := mul_nonneg hb0.le (hq' 5); have := mul_nonneg hb0.le (hq' 4)
    rcases h8 with h | h <;> linarith
  have hq5 : q 5 = 0 := by
    have := hq' 8; have := hq' 7; have := mul_nonneg hb0.le (hq' 5); have := mul_nonneg hb0.le (hq' 4)
    exact (mul_eq_zero.mp (by rcases h8 with h | h <;> linarith)).resolve_left hb0.ne'
  have hq4 : q 4 = 0 := by
    have := hq' 8; have := hq' 7; have := mul_nonneg hb0.le (hq' 5); have := mul_nonneg hb0.le (hq' 4)
    exact (mul_eq_zero.mp (by rcases h8 with h | h <;> linarith)).resolve_left hb0.ne'
  have hq1 : q 1 = 0 := by
    have h1 := step 1; simp only [show (1:ℕ) ≤ 1 by omega, show ¬((3:ℕ) ≤ 1) by omega,
      show ¬((4:ℕ) ≤ 1) by omega, show ¬((8:ℕ) ≤ 1) by omega, ↓reduceIte, show 1 - 1 = 0 by rfl,
      hq0', add_zero] at h1
    have := hq' 1; rcases h1 with h | h <;> linarith
  have hq2 : q 2 = 0 := by
    have h2 := step 2; simp only [show (1:ℕ) ≤ 2 by omega, show ¬((3:ℕ) ≤ 2) by omega,
      show ¬((4:ℕ) ≤ 2) by omega, show ¬((8:ℕ) ≤ 2) by omega, ↓reduceIte, show 2 - 1 = 1 by rfl,
      hq1, add_zero] at h2
    rcases h2 with h | h
    · exact h
    · exfalso
      have h3 := step 3; simp only [show (1:ℕ) ≤ 3 by omega, show (3:ℕ) ≤ 3 by omega,
        show ¬((4:ℕ) ≤ 3) by omega, show ¬((8:ℕ) ≤ 3) by omega, ↓reduceIte, show 3 - 1 = 2 by rfl,
        show 3 - 3 = 0 by rfl, hq0', h, mul_one, add_zero] at h3
      have := hq' 3; rcases h3 with h' | h' <;> linarith
  have hq3 : q 3 = 1 - b := by
    have h3 := step 3; simp only [show (1:ℕ) ≤ 3 by omega, show (3:ℕ) ≤ 3 by omega,
      show ¬((4:ℕ) ≤ 3) by omega, show ¬((8:ℕ) ≤ 3) by omega, ↓reduceIte, show 3 - 1 = 2 by rfl,
      show 3 - 3 = 0 by rfl, hq2, hq0', mul_one, add_zero] at h3
    have := hq' 3; rcases h3 with h | h <;> linarith
  have hq6 : q 6 = 1 - b + b ^ 2 := by
    have h6 := step 6; simp only [show (1:ℕ) ≤ 6 by omega, show (3:ℕ) ≤ 6 by omega,
      show (4:ℕ) ≤ 6 by omega, show ¬((8:ℕ) ≤ 6) by omega, ↓reduceIte, show 6 - 1 = 5 by rfl,
      show 6 - 3 = 3 by rfl, show 6 - 4 = 2 by rfl, hq5, hq3, hq2, mul_zero, add_zero] at h6
    have := hq' 6; have := mul_pos hb0 (sub_pos.mpr hb1); rcases h6 with h | h <;> nlinarith
  have hq9 : q 9 = 1 - b + b ^ 2 - b ^ 3 := by
    have h9 := step 9; simp only [show (1:ℕ) ≤ 9 by omega, show (3:ℕ) ≤ 9 by omega,
      show (4:ℕ) ≤ 9 by omega, show (8:ℕ) ≤ 9 by omega, ↓reduceIte, show 9 - 1 = 8 by rfl,
      show 9 - 3 = 6 by rfl, show 9 - 4 = 5 by rfl, show 9 - 8 = 1 by rfl,
      hq8, hq6, hq5, hq1, mul_zero, add_zero] at h9
    have := hq' 9; have : 0 < b * (1 - b + b ^ 2) := mul_pos hb0 (by nlinarith [sq_nonneg (b - 1 / 2)])
    rcases h9 with h | h <;> nlinarith
  have hq10 : q 10 = 0 := by
    have h10 := step 10; simp only [show (1:ℕ) ≤ 10 by omega, show (3:ℕ) ≤ 10 by omega,
      show (4:ℕ) ≤ 10 by omega, show (8:ℕ) ≤ 10 by omega, ↓reduceIte, show 10 - 1 = 9 by rfl,
      show 10 - 3 = 7 by rfl, show 10 - 4 = 6 by rfl, show 10 - 8 = 2 by rfl,
      hq9, hq7, hq6, hq2, mul_zero, add_zero] at h10
    have := hq' 10; rcases h10 with h | h <;> linarith
  have hq11 : q 11 = b := by
    have h11 := step 11; simp only [show (1:ℕ) ≤ 11 by omega, show (3:ℕ) ≤ 11 by omega,
      show (4:ℕ) ≤ 11 by omega, show (8:ℕ) ≤ 11 by omega, ↓reduceIte, show 11 - 1 = 10 by rfl,
      show 11 - 3 = 8 by rfl, show 11 - 4 = 7 by rfl, show 11 - 8 = 3 by rfl,
      hq10, hq8, hq7, hq3, mul_zero, add_zero] at h11
    have := hq' 11; rcases h11 with h | h <;> linarith
  have hq13 : q 13 = b := by
    have h12 := step 12; simp only [show (1:ℕ) ≤ 12 by omega, show (3:ℕ) ≤ 12 by omega,
      show (4:ℕ) ≤ 12 by omega, show (8:ℕ) ≤ 12 by omega, ↓reduceIte, show 12 - 1 = 11 by rfl,
      show 12 - 3 = 9 by rfl, show 12 - 4 = 8 by rfl, show 12 - 8 = 4 by rfl,
      hq11, hq9, hq8, hq4, mul_zero, add_zero] at h12
    have hq12 : q 12 = 1 - b - b * (1 - b + b ^ 2 - b ^ 3) := by
      have := hq' 12
      have hpos : 0 < b + b * (1 - b + b ^ 2 - b ^ 3) := by
        have : 1 - b + b ^ 2 - b ^ 3 = (1 - b) * (1 + b ^ 2) := by ring
        have : 0 < (1 - b) * (1 + b ^ 2) := mul_pos (by linarith) (by positivity)
        nlinarith
      rcases h12 with h | h <;> linarith
    have h13 := step 13; simp only [show (1:ℕ) ≤ 13 by omega, show (3:ℕ) ≤ 13 by omega,
      show (4:ℕ) ≤ 13 by omega, show (8:ℕ) ≤ 13 by omega, ↓reduceIte, show 13 - 1 = 12 by rfl,
      show 13 - 3 = 10 by rfl, show 13 - 4 = 9 by rfl, show 13 - 8 = 5 by rfl,
      hq12, hq10, hq9, hq5, mul_zero, add_zero] at h13
    have := hq' 13; rcases h13 with h | h <;> linarith
  have h14 := step 14; simp only [show (1:ℕ) ≤ 14 by omega, show (3:ℕ) ≤ 14 by omega,
    show (4:ℕ) ≤ 14 by omega, show (8:ℕ) ≤ 14 by omega, ↓reduceIte, show 14 - 1 = 13 by rfl,
    show 14 - 3 = 11 by rfl, show 14 - 4 = 10 by rfl, show 14 - 8 = 6 by rfl,
    hq13, hq11, hq10, hq6, mul_zero, add_zero] at h14
  have hid : b + b * b + (1 - b + b ^ 2) = 1 + 2 * b ^ 2 := by ring
  have hpos : 0 < 2 * b ^ 2 := by positivity
  have := hq' 14
  rcases h14 with h | h <;> linarith

/-- Complete classification of `0 < P_3 < 1` in degree 8 when `P_1, P_2, P_6, P_7 ∈ {0, 1}`:
either `P` has the `1 + x + b x^3 + b x^4 + x^8` or `1 + b x^3 + x^7 + x^8` form (killed), or
`P` belongs to `H1` (`1 + b x^3 + x^8`) or `H2` (`1 + b x^3 + x^4 + x^8`). -/
lemma eight_p3 {p1 p2 b p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 q8 q9 : ℝ}
    (hp1z : p1 = 0 ∨ p1 = 1) (hp2z : p2 = 0 ∨ p2 = 1)
    (hp6z : p6 = 0 ∨ p6 = 1) (hp7z : p7 = 0 ∨ p7 = 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hp4 : 0 ≤ p4) (hp5 : 0 ≤ p5)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hq3 : 0 ≤ q3) (hq4 : 0 ≤ q4) (hq5 : 0 ≤ q5)
    (hq6 : 0 ≤ q6) (hq7 : 0 ≤ q7) (hq8 : 0 ≤ q8) (hq9 : 0 ≤ q9)
    (r1 : q1 + p1 = 0 ∨ q1 + p1 = 1)
    (r2 : q2 + p1 * q1 + p2 = 0 ∨ q2 + p1 * q1 + p2 = 1)
    (r3 : q3 + p1 * q2 + p2 * q1 + b = 0 ∨ q3 + p1 * q2 + p2 * q1 + b = 1)
    (r4 : q4 + p1 * q3 + p2 * q2 + b * q1 + p4 = 0 ∨ q4 + p1 * q3 + p2 * q2 + b * q1 + p4 = 1)
    (r5 : q5 + p1 * q4 + p2 * q3 + b * q2 + p4 * q1 + p5 = 0 ∨
      q5 + p1 * q4 + p2 * q3 + b * q2 + p4 * q1 + p5 = 1)
    (r6 : q6 + p1 * q5 + p2 * q4 + b * q3 + p4 * q2 + p5 * q1 + p6 = 0 ∨
      q6 + p1 * q5 + p2 * q4 + b * q3 + p4 * q2 + p5 * q1 + p6 = 1)
    (r7 : q7 + p1 * q6 + p2 * q5 + b * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 0 ∨
      q7 + p1 * q6 + p2 * q5 + b * q4 + p4 * q3 + p5 * q2 + p6 * q1 + p7 = 1)
    (r8 : q8 + p1 * q7 + p2 * q6 + b * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + 1 = 0 ∨
      q8 + p1 * q7 + p2 * q6 + b * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 + 1 = 1)
    (r9 : q9 + p1 * q8 + p2 * q7 + b * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + q1 = 0 ∨
      q9 + p1 * q8 + p2 * q7 + b * q6 + p4 * q5 + p5 * q4 + p6 * q3 + p7 * q2 + q1 = 1) :
    (p1 = 0 ∧ p2 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0) ∨
    (p1 = 0 ∧ p2 = 0 ∧ p4 = 1 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0) ∨
    (p1 = 0 ∧ p2 = 0 ∧ p4 = 0 ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 1) ∨
    (p1 = 1 ∧ p2 = 0 ∧ p4 = b ∧ p5 = 0 ∧ p6 = 0 ∧ p7 = 0) := by
  have hp1_nn : 0 ≤ p1 := by rcases hp1z with rfl | rfl <;> norm_num
  have hp2_nn : 0 ≤ p2 := by rcases hp2z with rfl | rfl <;> norm_num
  have hp6_nn : 0 ≤ p6 := by rcases hp6z with rfl | rfl <;> norm_num
  have hp7_nn : 0 ≤ p7 := by rcases hp7z with rfl | rfl <;> norm_num
  have h8sum : q8 + p1 * q7 + p2 * q6 + b * q5 + p4 * q4 + p5 * q3 + p6 * q2 + p7 * q1 = 0 := by
    have := mul_nonneg hp1_nn hq7; have := mul_nonneg hp2_nn hq6; have := mul_nonneg hb0.le hq5
    have := mul_nonneg hp4 hq4; have := mul_nonneg hp5 hq3; have := mul_nonneg hp6_nn hq2
    have := mul_nonneg hp7_nn hq1
    rcases r8 with h | h <;> linarith
  have hz_all : q8 = 0 ∧ p1 * q7 = 0 ∧ p2 * q6 = 0 ∧ q5 = 0 ∧ p4 * q4 = 0 ∧
      p5 * q3 = 0 ∧ p6 * q2 = 0 ∧ p7 * q1 = 0 := by
    have := mul_nonneg hp1_nn hq7; have := mul_nonneg hp2_nn hq6; have := mul_nonneg hb0.le hq5
    have := mul_nonneg hp4 hq4; have := mul_nonneg hp5 hq3; have := mul_nonneg hp6_nn hq2
    have := mul_nonneg hp7_nn hq1
    exact ⟨by linarith, by linarith, by linarith,
      (mul_eq_zero.mp (by linarith)).resolve_left hb0.ne',
      by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hq8z, h17, h26, hq5z, h44, h53, h62, h71⟩ := hz_all
  rcases hp1z with rfl | rfl
  · -- p1 = 0
    have hq1_zo : q1 = 0 ∨ q1 = 1 := by simpa using r1
    rcases hq1_zo with rfl | rfl
    · -- p1 = 0, q1 = 0
      rcases hp2z with rfl | rfl
      · -- p1 = 0, q1 = 0, p2 = 0
        have hq2_zo : q2 = 0 ∨ q2 = 1 := by simpa using r2
        rcases hq2_zo with rfl | rfl
        · -- p1 = q1 = p2 = q2 = 0
          have eq3 : q3 = 1 - b := by
            simp only [zero_mul, add_zero] at r3; rcases r3 with h | h <;> linarith
          have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right (by linarith)
          have hp6z' : p6 = 0 := by
            simp only [hq5z, eq3, hp5z, zero_mul, mul_zero, zero_add, add_zero] at r6
            have h1 : 0 < b * (1 - b) := mul_pos hb0 (by linarith)
            rcases hp6z with rfl | rfl
            · rfl
            · rcases r6 with h | h <;> linarith
          have hr4' : q4 + p4 = 0 ∨ q4 + p4 = 1 := by
            simpa only [zero_mul, mul_zero, zero_add, add_zero] using r4
          rcases mul_eq_zero.mp h44 with hp4z | hq4z
          · -- p4 = 0 => either p7 = 0 (H1) or p7 = 1 (1378)!
            rcases hp7z with rfl | rfl
            · exact Or.inl ⟨rfl, rfl, hp4z, hp5z, hp6z', rfl⟩
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hp4z, hp5z, hp6z', rfl⟩))
          · -- q4 = 0 => p4 ∈ {0, 1}
            have hp4_zo : p4 = 0 ∨ p4 = 1 := by simpa [hq4z] using hr4'
            rcases hp4_zo with hp4z | hp4o
            · rcases hp7z with rfl | rfl
              · exact Or.inl ⟨rfl, rfl, hp4z, hp5z, hp6z', rfl⟩
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hp4z, hp5z, hp6z', rfl⟩))
            · -- p4 = 1 => R_7 = q7 + (1 - b) + p7 forces p7 = 0 (H2)!
              have hp7z' : p7 = 0 := by
                simp only [hq5z, hq4z, hp4o, eq3, hp5z, hp6z', zero_mul, mul_zero, one_mul, zero_add, add_zero] at r7
                rcases hp7z with rfl | rfl
                · rfl
                · rcases r7 with h | h <;> linarith
              exact Or.inr (Or.inl ⟨rfl, rfl, hp4o, hp5z, hp6z', hp7z'⟩)
        · -- p1 = 0, q1 = 0, p2 = 0, q2 = 1 => R_5 = b + p5? Wait: p5 = 0 from R_3! So R_5 = b ∈ (0, 1)!
          exfalso
          have eq3 : q3 = 1 - b := by
            simp only [zero_mul, add_zero] at r3; rcases r3 with h | h <;> linarith
          have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right (by linarith)
          simp only [hq5z, hp5z, zero_mul, mul_zero, mul_one, zero_add, add_zero] at r5
          rcases r5 with h | h <;> linarith
      · -- p1 = 0, q1 = 0, p2 = 1 => q2 = 0, q3 = 1 - b, p5 = 0 => R_5 = 1 - b ∈ (0, 1)!
        exfalso
        have hq2z : q2 = 0 := by
          simp only [zero_mul, add_zero] at r2; rcases r2 with h | h <;> linarith
        have eq3 : q3 = 1 - b := by
          simp only [zero_mul, mul_zero, add_zero] at r3; rcases r3 with h | h <;> linarith
        have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right (by linarith)
        simp only [hq5z, hq2z, eq3, hp5z, zero_mul, mul_zero, one_mul, zero_add, add_zero] at r5
        rcases r5 with h | h <;> linarith
    · -- p1 = 0, q1 = 1 => p7 = 0
      exfalso
      have hp7z' : p7 = 0 := by simpa using h71
      rcases hp2z with rfl | rfl
      · -- p2 = 0, q2 ∈ {0, 1}
        have hq2_zo : q2 = 0 ∨ q2 = 1 := by simpa using r2
        have eq3 : q3 = 1 - b := by
          simp only [zero_mul, add_zero] at r3; rcases r3 with h | h <;> linarith
        have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right (by linarith)
        rcases hq2_zo with rfl | rfl
        · -- q2 = 0: R_4 gives q4 + p4 = 1 - b < 1, R_5 gives p4 ∈ {0, 1} => p4 = 0, q6 = 1-b+b^2 => R_9 > 1!
          have hp4_lt : p4 < 1 := by
            simp only [zero_mul, mul_zero, mul_one, add_zero] at r4
            rcases r4 with h | h <;> linarith
          have hp4z : p4 = 0 := by
            simp only [hq5z, hp5z, zero_mul, mul_zero, mul_one, zero_add, add_zero] at r5
            rcases r5 with h | h <;> linarith
          have hp6z' : p6 = 0 := by
            simp only [hq5z, eq3, hp4z, hp5z, zero_mul, mul_zero, zero_add, add_zero] at r6
            have : 0 < b * (1 - b) := mul_pos hb0 (by linarith)
            rcases hp6z with rfl | rfl
            · rfl
            · rcases r6 with h | h <;> linarith
          have eq6 : q6 = 1 - b + b ^ 2 := by
            simp only [hq5z, eq3, hp4z, hp5z, hp6z', zero_mul, mul_zero, zero_add, add_zero] at r6
            have : 0 < b * (1 - b) := mul_pos hb0 (by linarith)
            rcases r6 with h | h <;> nlinarith
          simp only [hq8z, eq6, hq5z, hp4z, hp5z, hp6z', hp7z', zero_mul, mul_zero, zero_add, add_zero] at r9
          have : 0 < b * (1 - b + b ^ 2) := mul_pos hb0 (by nlinarith [sq_nonneg (b - 1 / 2)])
          rcases r9 with h | h <;> linarith
        · -- q2 = 1: p6 = 0, R_5 gives p4 = 1 - b, R_6 gives q6 = b^2 => R_9 = q9 + b^3 + 1 > 1!
          have hp6z' : p6 = 0 := by simpa using h62
          have ep4 : p4 = 1 - b := by
            simp only [hq5z, hp5z, zero_mul, mul_one, zero_add, add_zero] at r5
            rcases r5 with h | h <;> linarith
          have eq6 : q6 = b ^ 2 := by
            simp only [hq5z, eq3, ep4, hp5z, hp6z', zero_mul, mul_one, zero_add, add_zero] at r6
            have : 0 < b * (1 - b) + (1 - b) := by
              have := mul_pos hb0 (sub_pos.mpr hb1); linarith
            rcases r6 with h | h <;> nlinarith
          simp only [hq8z, eq6, hq5z, hp5z, hp6z', hp7z', zero_mul, mul_zero, add_zero] at r9
          have : 0 < b * b ^ 2 := by positivity
          rcases r9 with h | h <;> linarith
      · -- p1 = 0, q1 = 1, p2 = 1 => R_3 = q3 + 1 + b > 1!
        simp only [zero_mul, one_mul, add_zero] at r3
        rcases r3 with h | h <;> linarith
  · -- p1 = 1 => q1 = 0, q7 = 0
    have hq1z : q1 = 0 := by rcases r1 with h | h <;> linarith
    have hq7z : q7 = 0 := by simpa using h17
    rcases hp2z with rfl | rfl
    · -- p1 = 1, q1 = 0, p2 = 0 => q2 ∈ {0, 1}
      have hq2_zo : q2 = 0 ∨ q2 = 1 := by
        rw [hq1z, mul_zero, add_zero, add_zero] at r2; exact r2
      rcases hq2_zo with rfl | rfl
      · -- p1 = 1, q1 = 0, p2 = 0, q2 = 0 => q3 = 1-b, p5 = 0, q4 = 0, p4 = b, p6 = 0, p7 = 0!
        have eq3 : q3 = 1 - b := by
          rw [hq1z] at r3; simp only [mul_zero, zero_mul, add_zero] at r3
          rcases r3 with h | h <;> linarith
        have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right (by linarith)
        have hq4_lt : q4 < 1 := by
          rw [hq1z, eq3] at r4; simp only [one_mul, zero_mul, mul_zero, add_zero] at r4
          rcases r4 with h | h <;> linarith
        have hq4z : q4 = 0 := by
          simp only [hq5z, hq1z, hp5z, one_mul, zero_mul, mul_zero, zero_add, add_zero] at r5
          rcases r5 with h | h <;> linarith
        have ep4 : p4 = b := by
          simp only [hq4z, hq1z, eq3, one_mul, zero_mul, mul_zero, zero_add, add_zero] at r4
          rcases r4 with h | h <;> linarith
        have hp6z' : p6 = 0 := by
          simp only [hq5z, hq1z, eq3, hp5z, one_mul, zero_mul, mul_zero, zero_add, add_zero] at r6
          have : 0 < b * (1 - b) := mul_pos hb0 (by linarith)
          rcases hp6z with rfl | rfl
          · rfl
          · rcases r6 with h | h <;> linarith
        have eq6 : q6 = 1 - b + b ^ 2 := by
          simp only [hq5z, hq1z, eq3, hp5z, hp6z', one_mul, zero_mul, mul_zero, zero_add, add_zero] at r6
          have : 0 < b * (1 - b) := mul_pos hb0 (by linarith)
          rcases r6 with h | h <;> nlinarith
        have hp7z' : p7 = 0 := by
          simp only [hq7z, eq6, hq5z, hq4z, ep4, eq3, hp5z, hp6z', hq1z, one_mul, mul_zero, zero_mul, zero_add, add_zero] at r7
          have hid : 1 - b + b ^ 2 + b * (1 - b) = 1 := by ring
          rcases hp7z with rfl | rfl
          · rfl
          · rcases r7 with h | h <;> linarith
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ep4, hp5z, hp6z', hp7z'⟩))
      · -- p1 = 1, q1 = 0, p2 = 0, q2 = 1 => R_3 = q3 + 1 + b > 1!
        exfalso
        rw [hq1z] at r3; simp only [one_mul, zero_mul, add_zero] at r3
        rcases r3 with h | h <;> linarith
    · -- p1 = 1, q1 = 0, p2 = 1 => q2 = 0, q6 = 0, q3 = 1 - b, p5 = 0, q4 = b, R_6 = b(2-b) + p6!
      exfalso
      have hq2z : q2 = 0 := by
        rw [hq1z, mul_zero, add_zero] at r2; rcases r2 with h | h <;> linarith
      have hq6z : q6 = 0 := by simpa using h26
      have eq3 : q3 = 1 - b := by
        rw [hq1z, hq2z] at r3; simp only [mul_zero, add_zero] at r3
        rcases r3 with h | h <;> linarith
      have hp5z : p5 = 0 := (mul_eq_zero.mp h53).resolve_right (by linarith)
      have eq4 : q4 = b := by
        simp only [hq5z, eq3, hq2z, hq1z, hp5z, one_mul, mul_zero, zero_add, add_zero] at r5
        rcases r5 with h | h <;> linarith
      simp only [hq6z, hq5z, eq4, eq3, hq2z, hq1z, hp5z, one_mul, mul_zero, zero_mul, zero_add, add_zero] at r6
      have h1 : 0 < b + b * (1 - b) := add_pos hb0 (mul_pos hb0 (by linarith))
      have h2 : b + b * (1 - b) < 1 := by
        have : 1 - (b + b * (1 - b)) = (1 - b) ^ 2 := by ring
        have : 0 < (1 - b) ^ 2 := by
          have : 0 < 1 - b := by linarith
          positivity
        linarith
      rcases hp6z with rfl | rfl <;> rcases r6 with h | h <;> linarith

-- =============================================================================
-- Part 4: Full Degree 8 Assembly and Main Reduction Theorem
-- =============================================================================

/-- Degree 8 with only `H1` (`1 + b x^3 + x^8`) and `H2` (`1 + b x^3 + x^4 + x^8`) assumed. -/
lemma deg_eight (h1 : H1) (h2 : H2) {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n) (hp0 : P.coeff 0 = 1)
    (hq0 : Q.coeff 0 = 1) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hd : P.natDegree = 8) (hdQ : 8 < Q.natDegree)
    (hgap : ∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) :
    ∀ n, P.coeff n = 0 ∨ P.coeff n = 1 := by
  have hRQ : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm]; exact hR
  have hPQ0 : (P * Q).coeff 0 = 1 := by rw [mul_coeff_zero, hp0, hq0, one_mul]
  obtain ⟨-, -, hdPQ, hcPQ⟩ :=
    OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts (hP.mul hQ) hPQ0
  have hgapr : ∃ k < (P.reverse * Q.reverse).natDegree,
      (P.reverse * Q.reverse).coeff k = 0 := by
    obtain ⟨k, hk, hk0⟩ := hgap
    have hkpos : k ≠ 0 := by intro h; rw [h, hPQ0] at hk0; exact one_ne_zero hk0
    refine ⟨(P * Q).natDegree - k, ?_, ?_⟩
    · rw [← reverse_mul_of_domain, hdPQ]; omega
    · rw [← reverse_mul_of_domain, hcPQ _ (by omega)]
      rw [show (P * Q).natDegree - ((P * Q).natDegree - k) = k by omega]
      exact hk0
  have hP1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hR
  have hQ1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hP hq hp hRQ
  obtain ⟨hPr, hpr0, hdr, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
  obtain ⟨hQr, hqr0, hdqr, -⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
  have hpr : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hp _
  have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
  have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨ (P.reverse * Q.reverse).coeff n = 1 := by
    intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact hR _
  have hRrQ : ∀ n, (Q.reverse * P.reverse).coeff n = 0 ∨
      (Q.reverse * P.reverse).coeff n = 1 := by rw [mul_comm]; exact hRr
  have hPr1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQr hpr hqr hRr
  have hQr1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hPr hqr hpr hRrQ
  have hdr8 : P.reverse.natDegree = 8 := by rw [hdr, hd]
  have rc1 : P.reverse.coeff 1 = P.coeff 7 := by rw [hcr 1 (by omega), hd]
  have rc2 : P.reverse.coeff 2 = P.coeff 6 := by rw [hcr 2 (by omega), hd]
  have rc3 : P.reverse.coeff 3 = P.coeff 5 := by rw [hcr 3 (by omega), hd]
  have rc6 : P.reverse.coeff 6 = P.coeff 2 := by rw [hcr 6 (by omega), hd]
  have rc7 : P.reverse.coeff 7 = P.coeff 1 := by rw [hcr 7 (by omega), hd]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := eight_eqs hP hp0 hq0 hd hR
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := eight_eqs hPr hpr0 hqr0 hdr8 hRr
  have hz1 : P.coeff 1 = 0 ∨ P.coeff 1 = 1 :=
    eight_p1 (hp 1) (hP1 1) (hp 2) (hp 3) (hp 4) (hp 5) (hp 6) (hp 7)
      (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) (hq 8) (hq 9)
      (hP1 3) (hP1 4) (hP1 5) (hQ1 3) (hQ1 4) (hQ1 5)
      r1 r2 r3 r4 r5 r6 r7 r8 r9
  have hz7 : P.coeff 7 = 0 ∨ P.coeff 7 = 1 := by
    rw [← rc1]
    exact eight_p1 (hpr 1) (hPr1 1) (hpr 2) (hpr 3) (hpr 4) (hpr 5) (hpr 6) (hpr 7)
      (hqr 1) (hqr 2) (hqr 3) (hqr 4) (hqr 5) (hqr 6) (hqr 7) (hqr 8) (hqr 9)
      (hPr1 3) (hPr1 4) (hPr1 5) (hQr1 3) (hQr1 4) (hQr1 5)
      s1 s2 s3 s4 s5 s6 s7 s8 s9
  have hz2 : P.coeff 2 = 0 ∨ P.coeff 2 = 1 :=
    eight_p2 hz1 hz7 (hp 2) (hP1 2) (hp 3) (hp 4) (hp 5) (hp 6)
      (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) (hq 8) (hq 9)
      r1 r2 r3 r4 r5 r6 r7 r8 r9
  have hz6 : P.coeff 6 = 0 ∨ P.coeff 6 = 1 := by
    rw [← rc2]
    have hz1r : P.reverse.coeff 1 = 0 ∨ P.reverse.coeff 1 = 1 := by rw [rc1]; exact hz7
    have hz7r : P.reverse.coeff 7 = 0 ∨ P.reverse.coeff 7 = 1 := by rw [rc7]; exact hz1
    exact eight_p2 hz1r hz7r (hpr 2) (hPr1 2) (hpr 3) (hpr 4) (hpr 5) (hpr 6)
      (hqr 1) (hqr 2) (hqr 3) (hqr 4) (hqr 5) (hqr 6) (hqr 7) (hqr 8) (hqr 9)
      s1 s2 s3 s4 s5 s6 s7 s8 s9
  have hRzo := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff (P * Q)).mpr hR
  have hRrzo :=
    (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff (P.reverse * Q.reverse)).mpr hRr
  have eq_eight_1378 : ∀ {R : ℝ[X]}, R.Monic → R.natDegree = 8 → R.coeff 0 = 1 →
      R.coeff 1 = 0 → R.coeff 2 = 0 → R.coeff 4 = 0 → R.coeff 5 = 0 → R.coeff 6 = 0 →
      R.coeff 7 = 1 → R = 1 + C (R.coeff 3) * X ^ 3 + X ^ 7 + X ^ 8 := by
    intro R hRm hRd hr0 e1 e2 e4 e5 e6 e7
    have hr8 : R.coeff 8 = 1 := by rw [← hRd]; exact hRm.coeff_natDegree
    ext n
    rcases Nat.lt_or_ge 8 n with hn | hn
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      have a0 : n ≠ 0 := by omega
      have a3 : n ≠ 3 := by omega
      have a7 : n ≠ 7 := by omega
      have a8 : n ≠ 8 := by omega
      simp [coeff_one, coeff_X_pow, a0, a3, a7, a8]
    · interval_cases n <;> simp [coeff_one, coeff_X_pow, hr0, e1, e2, e4, e5, e6, e7, hr8]
  have eq_eight_11348 : ∀ {R : ℝ[X]}, R.Monic → R.natDegree = 8 → R.coeff 0 = 1 →
      R.coeff 1 = 1 → R.coeff 2 = 0 → R.coeff 4 = R.coeff 3 → R.coeff 5 = 0 → R.coeff 6 = 0 →
      R.coeff 7 = 0 → R = 1 + X + C (R.coeff 3) * X ^ 3 + C (R.coeff 3) * X ^ 4 + X ^ 8 := by
    intro R hRm hRd hr0 e1 e2 e4 e5 e6 e7
    have hr8 : R.coeff 8 = 1 := by rw [← hRd]; exact hRm.coeff_natDegree
    ext n
    rcases Nat.lt_or_ge 8 n with hn | hn
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      have a0 : n ≠ 0 := by omega
      have a1 : 1 ≠ n := by omega
      have a3 : n ≠ 3 := by omega
      have a4 : n ≠ 4 := by omega
      have a8 : n ≠ 8 := by omega
      simp [coeff_one, coeff_X, coeff_X_pow, a0, a1, a3, a4, a8]
    · interval_cases n <;> simp [coeff_one, coeff_X, coeff_X_pow, hr0, e1, e2, e4, e5, e6, e7, hr8]
  have hz3 : P.coeff 3 = 0 ∨ P.coeff 3 = 1 := by
    by_contra hne
    push Not at hne
    have hb : 0 < P.coeff 3 := lt_of_le_of_ne (hp 3) (Ne.symm hne.1)
    have hb1 : P.coeff 3 < 1 := lt_of_le_of_ne (hP1 3) hne.2
    rcases eight_p3 hz1 hz2 hz6 hz7 hb hb1 (hp 4) (hp 5)
      (hq 1) (hq 2) (hq 3) (hq 4) (hq 5) (hq 6) (hq 7) (hq 8) (hq 9)
      r1 r2 r3 r4 r5 r6 r7 r8 r9 with
      ⟨e1, e2, e4, e5, e6, e7⟩ | ⟨e1, e2, e4, e5, e6, e7⟩ |
      ⟨e1, e2, e4, e5, e6, e7⟩ | ⟨e1, e2, e4, e5, e6, e7⟩
    · have heq := eq_eight_trinom hP hd hp0 e1 e2 e4 e5 e6 e7
      exact h1 (P.coeff 3) hb hb1 Q hQ hq hq0 hdQ (by rw [← heq]; exact hRzo) (by rw [← heq]; exact hgap)
    · have heq := eq_eight_quad hP hd hp0 e1 e2 e4 e5 e6 e7
      exact h2 (P.coeff 3) hb hb1 Q hQ hq hq0 hdQ (by rw [← heq]; exact hRzo) (by rw [← heq]; exact hgap)
    · have heq := eq_eight_1378 hP hd hp0 e1 e2 e4 e5 e6 e7
      exact deg8_1378_false hb hb1 hq hq0 (by rw [← heq]; exact hR)
    · have heq := eq_eight_11348 hP hd hp0 e1 e2 e4 e5 e6 e7
      exact deg8_11348_false hb hb1 hq hq0 (by rw [← heq]; exact hR)
  have hz5 : P.coeff 5 = 0 ∨ P.coeff 5 = 1 := by
    by_contra hne
    push Not at hne
    have hb : 0 < P.reverse.coeff 3 := by rw [rc3]; exact lt_of_le_of_ne (hp 5) (Ne.symm hne.1)
    have hb1 : P.reverse.coeff 3 < 1 := by rw [rc3]; exact lt_of_le_of_ne (hP1 5) hne.2
    have hz1r : P.reverse.coeff 1 = 0 ∨ P.reverse.coeff 1 = 1 := by rw [rc1]; exact hz7
    have hz2r : P.reverse.coeff 2 = 0 ∨ P.reverse.coeff 2 = 1 := by rw [rc2]; exact hz6
    have hz6r : P.reverse.coeff 6 = 0 ∨ P.reverse.coeff 6 = 1 := by rw [rc6]; exact hz2
    have hz7r : P.reverse.coeff 7 = 0 ∨ P.reverse.coeff 7 = 1 := by rw [rc7]; exact hz1
    rcases eight_p3 hz1r hz2r hz6r hz7r hb hb1 (hpr 4) (hpr 5)
      (hqr 1) (hqr 2) (hqr 3) (hqr 4) (hqr 5) (hqr 6) (hqr 7) (hqr 8) (hqr 9)
      s1 s2 s3 s4 s5 s6 s7 s8 s9 with
      ⟨e1, e2, e4, e5, e6, e7⟩ | ⟨e1, e2, e4, e5, e6, e7⟩ |
      ⟨e1, e2, e4, e5, e6, e7⟩ | ⟨e1, e2, e4, e5, e6, e7⟩
    · have heq := eq_eight_trinom hPr hdr8 hpr0 e1 e2 e4 e5 e6 e7
      exact h1 (P.reverse.coeff 3) hb hb1 Q.reverse hQr hqr hqr0 (by rw [hdqr]; exact hdQ)
        (by rw [← heq]; exact hRrzo) (by rw [← heq]; exact hgapr)
    · have heq := eq_eight_quad hPr hdr8 hpr0 e1 e2 e4 e5 e6 e7
      exact h2 (P.reverse.coeff 3) hb hb1 Q.reverse hQr hqr hqr0 (by rw [hdqr]; exact hdQ)
        (by rw [← heq]; exact hRrzo) (by rw [← heq]; exact hgapr)
    · have heq := eq_eight_1378 hPr hdr8 hpr0 e1 e2 e4 e5 e6 e7
      exact deg8_1378_false hb hb1 hqr hqr0 (by rw [← heq]; exact hRr)
    · have heq := eq_eight_11348 hPr hdr8 hpr0 e1 e2 e4 e5 e6 e7
      exact deg8_11348_false hb hb1 hqr hqr0 (by rw [← heq]; exact hRr)
  have hz4 : P.coeff 4 = 0 ∨ P.coeff 4 = 1 := by
    apply OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.even_middle_zo (m := 4)
      (by omega) hP hp hq hp0 hq0 hR (by omega)
    intro i hi
    interval_cases i
    · exact Or.inr hp0
    · exact hz1
    · exact hz2
    · exact hz3
  intro n
  rcases Nat.lt_or_ge 8 n with hn | hn
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by omega))
  · have hp8 : P.coeff 8 = 1 := by rw [← hd]; exact hP.coeff_natDegree
    interval_cases n
    · exact Or.inr hp0
    · exact hz1
    · exact hz2
    · exact hz3
    · exact hz4
    · exact hz5
    · exact hz6
    · exact hz7
    · exact Or.inr hp8

theorem main : H1 → H2 → H3 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 P Q hP hQ hp hq hp0 hq0 h8 hlt hR hgap hPpal hQpal htrinom
  have hR' := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
  rcases Nat.lt_or_ge P.natDegree 9 with h9 | h9
  · rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff]
    exact deg_eight h1 h2 hP hQ hp hq hp0 hq0 hR' (by omega) (by omega) hgap
  · exact h3 P Q hP hQ hp hq hp0 hq0 h9 hlt hR hgap hPpal hQpal htrinom

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1
