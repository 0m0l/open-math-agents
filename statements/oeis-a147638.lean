import Mathlib

/-!
# OEIS A147638: restricted abc-quality records

Source: https://oeis.org/A147638 (published values and COMMENTS).
The companion entries https://oeis.org/A147639 and https://oeis.org/A147640
give the C and A coordinates, respectively. A147639 specifies the merit
function log(C)/log(rad(A*B*C)), with A+B=C, gcd(A,B)=1, A<B<C,
and C restricted to powers of two.

We formalize the claim that each of the seven published triples is a
record: it maximizes the merit at its own C and strictly exceeds the
merit of every admissible triple at a smaller power of two.
This is a claim about the published data, not the abc conjecture.
-/

namespace OMA.S_oeis_a147638

def valid (a b c : ℕ) : Prop :=
  0 < a ∧ a + b = c ∧ a < b ∧ Nat.Coprime a b

noncomputable def quality (a b c : ℕ) : ℝ :=
  Real.log (c : ℝ) / Real.log (↑(∏ p ∈ (a * b * c).primeFactors, p) : ℝ)

def IsRecord (a b c : ℕ) : Prop :=
  valid a b c ∧ (∃ k : ℕ, c = 2^k) ∧
  (∀ x y : ℕ, valid x y c → quality x y c ≤ quality a b c) ∧
  (∀ x y k : ℕ, 2^k < c → valid x y (2^k) →
    quality x y (2^k) < quality a b c)

def aValues : List ℕ := [1, 1, 1, 5, 1, 3, 1701]
def bValues : List ℕ := [3, 7, 15, 27, 63, 125, 1701]
def cValues : List ℕ := [4, 8, 16, 32, 64, 128, 1048576]

theorem main : ∀ i : Fin 7,
    IsRecord aValues[i.val]! bValues[i.val]! cValues[i.val]! := by
  sorry

end OMA.S_oeis_a147638
