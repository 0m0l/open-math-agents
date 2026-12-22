import Mathlib

/-!
# A350542: Twin primes x, represented by their average, such that x is the first and x+30 the last of four successive twins.

Source: https://oeis.org/A350542

Formalization: AI-generated with OpenAI Codex (gpt-6.1-terra), orchestrated by Claude Code, submitted by Fran Suskovic Stipanovic (@hungryfish123).

The source says that 30 is the least span of four successive twin-prime averages when the first exceeds 6. A natural number is a twin average when its predecessor and successor are prime, and successive averages are strictly ordered with no other twin average between adjacent ones. The theorem states both the universal lower bound and its attainment above 6. The source's statistical remark about the k-tuple conjecture is not part of the claim.
-/

namespace OMA.S_oeis_a350542

/-- A twin-prime average has prime neighbors. -/
def Twin (m : ℕ) : Prop := Nat.Prime (m - 1) ∧ Nat.Prime (m + 1)

/-- Four successive twin averages are ordered with no twin average in any gap. -/
def Successive (x y z w : ℕ) : Prop :=
  Twin x ∧ Twin y ∧ Twin z ∧ Twin w ∧ x < y ∧ y < z ∧ z < w ∧
  (∀ n ∈ Finset.Ioo x y, ¬ Twin n) ∧
  (∀ n ∈ Finset.Ioo y z, ¬ Twin n) ∧
  (∀ n ∈ Finset.Ioo z w, ¬ Twin n)

theorem main :
    (∀ x y z w : ℕ, 6 < x → Successive x y z w → 30 ≤ w - x) ∧
    (∃ x y z w : ℕ, 6 < x ∧ Successive x y z w ∧ w - x = 30) := by
  sorry

end OMA.S_oeis_a350542
