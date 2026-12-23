import OMAReductions.R_GoldbachConjecture_goldbach_R3
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

-- Reduction GoldbachConjecture.goldbach.R3.H1.R2 of step GoldbachConjecture.goldbach.R3.H1
-- Credit: @AB6162

/-!
# R3.H1 from the Hardy-Littlewood asymptotic, the singular series, and a finite check

The step R3.H1 is T(n) > 3n/10 for every even n > 50000, where
T(n) = sum_{x<n} Lambda(x) Lambda(n-x).

This reduction isolates three hypotheses:

* H1: the explicit Hardy-Littlewood asymptotic
  |T(n) - n * S(n)| <= n/100 for n > 10^8, where S(n) is the Goldbach
  singular series truncated at the constant 2 C_2.  A power-saving form
  of this asymptotic follows from GRH for Dirichlet L-functions together
  with the Ratios Conjecture RC_D (Gou-Wang-Xu, arXiv:2611.18825,
  Theorem 1.1); both the explicit threshold and the explicit constant
  1/100 are quantitative strengthenings of that theorem.
* H2: the elementary singular-series lower bound S(n) >= 1.32 for even n.
  It follows from S(n) >= 2 C_2 = 1.3203236...
* H3: the finite check T(n) > 3n/10 for 50000 < n <= 10^8.

Then T(n) >= 1.32 n - 0.01 n = 1.31 n > 0.3 n.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R3_H1_R2

open Finset ArithmeticFunction
open scoped BigOperators

private noncomputable def Lam (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

private noncomputable def T (n : ℕ) : ℝ :=
  ∑ x ∈ Finset.Icc 1 (n - 1), Lam x * Lam (n - x)

private noncomputable def S (n : ℕ) : ℝ :=
  (1.3203236316 : ℝ) *
    ∏ p ∈ (Finset.range (n + 1)).filter (fun p => Nat.Prime p ∧ 2 < p ∧ p ∣ n),
      ((p : ℝ) - 1) / ((p : ℝ) - 2)

def H1 : Prop :=
  ∀ n : ℕ, 100000000 < n → Even n →
    |T n - (n : ℝ) * S n| ≤ (n : ℝ) / 100

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → (1.32 : ℝ) ≤ S n

def H3 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 100000000 → Even n →
    (3 : ℝ) / 10 * (n : ℝ) < T n

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R3.H1 := by
  intro h1 h2 h3 n hn he
  by_cases hle : n ≤ 100000000
  · exact h3 n hn hle he
  · have hbig : 100000000 < n := by omega
    have a := h1 n hbig he
    have b := h2 n (by omega) he
    change (3 : ℝ) / 10 * (n : ℝ) < T n
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega)
    have hlow : (1.32 : ℝ) * (n : ℝ) - (n : ℝ) / 100 ≤ T n := by
      have habs := abs_le.mp a
      have hb : (1.32 : ℝ) * (n : ℝ) ≤ S n * (n : ℝ) :=
        mul_le_mul_of_nonneg_right b (le_of_lt hnpos)
      nlinarith [habs.1, hb]
    nlinarith [hlow, hnpos]

end OMA.R_GoldbachConjecture_goldbach_R3_H1_R2
