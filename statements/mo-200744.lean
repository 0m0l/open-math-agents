import Mathlib

/-!
# A singly exponential algebraic representation for the optimal square

Source: https://mathoverflow.net/questions/200744.
Formalization: accorneroluca, with Codex (gpt-6).

The disks have radius one. The representation gives the full integer coefficient
vector, including zero coefficients, and two rational endpoints strictly isolating
the desired real root. Sizes count binary digits, with a sign bit for integers.
The question asks for an improvement on the stated n^(O(n)) bound.
-/

namespace OMA.S_mo_200744

def fits (n : ℕ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ x y : Fin n → ℝ,
    (∀ i, 1 ≤ x i ∧ x i + 1 ≤ L ∧ 1 ≤ y i ∧ y i + 1 ≤ L) ∧
    ∀ i j, i ≠ j → 4 ≤ (x i - x j) ^ 2 + (y i - y j) ^ 2

def natBits (m : ℕ) : ℕ := m.log2 + 1

def intBits (m : ℤ) : ℕ := natBits m.natAbs + 1

def ratBits (r : ℚ) : ℕ := intBits r.num + natBits r.den

def representationBits (p : Polynomial ℤ) (a b : ℚ) : ℕ :=
  (∑ i ∈ Finset.range (p.natDegree + 1), intBits (p.coeff i)) + ratBits a + ratBits b

def isolates (p : Polynomial ℤ) (a b : ℚ) (L : ℝ) : Prop :=
  p ≠ 0 ∧ (a : ℝ) < L ∧ L < (b : ℝ) ∧ Polynomial.aeval L p = 0 ∧
  ∀ t : ℝ, (a : ℝ) < t → t < (b : ℝ) → Polynomial.aeval t p = 0 → t = L

theorem main : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ (L : ℝ) (p : Polynomial ℤ) (a b : ℚ),
      IsLeast {s : ℝ | fits n s} L ∧ isolates p a b L ∧ representationBits p a b ≤ 2 ^ (C * n) := by
  sorry

end OMA.S_mo_200744
