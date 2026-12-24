import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1 of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Degree 10, fractional `P_1`: split by the support of the middle coefficients

Step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3 (degree 10, `0 < P_1 < 1`) is split into
4 parts by whether the coefficients `P_2`, `P_3` are zero or positive.
Each part is the step with these extra conditions; `main` covers all cases (each coefficient is `0` or positive,
since all coefficients are nonnegative).
-/

open Polynomial

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
open Polynomial Mathoverflow339137

/-- Step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3 with `P.coeff 2 = 0`, `P.coeff 3 = 0`. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) → 0 < P.coeff 1 → P.coeff 1 < 1 →
    P.coeff 2 = 0 → P.coeff 3 = 0 →
    (∃ i, 2 ≤ i ∧ i ≤ 9 ∧ P.coeff i ≠ 0) →
    False

/-- Step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3 with `P.coeff 2 = 0`, `0 < P.coeff 3`. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) → 0 < P.coeff 1 → P.coeff 1 < 1 →
    P.coeff 2 = 0 → 0 < P.coeff 3 →
    False

/-- Step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3 with `0 < P.coeff 2`, `P.coeff 3 = 0`. -/
def H3 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) → 0 < P.coeff 1 → P.coeff 1 < 1 →
    0 < P.coeff 2 → P.coeff 3 = 0 →
    False

/-- Step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3 with `0 < P.coeff 2`, `0 < P.coeff 3`. -/
def H4 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → P.natDegree = 10 →
    (∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) → 0 < P.coeff 1 → P.coeff 1 < 1 →
    0 < P.coeff 2 → 0 < P.coeff 3 →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 P Q hP hQ hp hq hp0 hq0 hd hR s1 t1 hex
  rcases (hp 2).eq_or_lt.imp Eq.symm id with a2 | a2
  · rcases (hp 3).eq_or_lt.imp Eq.symm id with a3 | a3
    · exact h1 P Q hP hQ hp hq hp0 hq0 hd hR s1 t1 a2 a3 hex
    · exact h2 P Q hP hQ hp hq hp0 hq0 hd hR s1 t1 a2 a3
  · rcases (hp 3).eq_or_lt.imp Eq.symm id with a3 | a3
    · exact h3 P Q hP hQ hp hq hp0 hq0 hd hR s1 t1 a2 a3
    · exact h4 P Q hP hQ hp hq hp0 hq0 hd hR s1 t1 a2 a3

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
