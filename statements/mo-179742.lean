import Mathlib

/-!
# Asymptotic representations by triangular numbers

Source: https://mathoverflow.net/questions/179742
Credit: @jaredwilder

READING CHOICES:
- The source comment gives the exact transformation from k triangular numbers
  to k odd squares via 8n + k, removing the linear term in m(m+1)/2.
- Triangular numbers use m in the naturals, including zero.
- The odd square roots are positive odd naturals; choosing a canonical positive
  root avoids counting the same square under both signs.
- Ordered k-tuples are indexed by Fin k; zero summands are allowed.
- The result is a bijection of representation sets, hence equality of counts.
- No asymptotic formula is asserted: this exact equivalence is the source's
  stated reduction to the already-studied odd-square representation problem.
-/

namespace OMA.S_mo_179742

def tri (m : ℕ) : ℕ := m * (m + 1) / 2

def TriRep (n k : ℕ) : Type :=
  {f : Fin k → ℕ // (∑ i, tri (f i)) = n}

def OddRep (n k : ℕ) : Type :=
  {g : Fin k → ℕ // (∀ i, ∃ m : ℕ, g i = 2 * m + 1) ∧
    (∑ i, (g i)^2) = 8 * n + k}

theorem main : ∀ n k : ℕ,
    Nonempty (TriRep n k ≃ OddRep n k) ∧
      Nat.card (TriRep n k) = Nat.card (OddRep n k) := by
  sorry

end OMA.S_mo_179742
