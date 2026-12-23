import Mathlib

/-!
# Information-theoretic lower bound on unique binary chessboard labels

Source: https://mathoverflow.net/questions/161917
Credit: @jaredwilder

READING CHOICES:
- The chessboard dimensions n₁ and n₂ are positive natural numbers.
- A binary string of length L is a function Fin L → Bool.
- An assignment is unique exactly when it is an injective map from chessboard
  squares Fin n₁ × Fin n₂ to binary strings.
- Hamming distance counts differing bit positions; Manhattan distance sums
  the ordinary absolute differences between two coordinate indices.
- C is the integer cutoff in the source, and the local equality is imposed
  whenever Manhattan distance is at most C.
- The question explicitly notes the necessary lower bound
  L ≥ ln(n₁*n₂)/ln(2); this theorem proves exactly that necessary condition,
  without claiming it determines the optimal L.
-/

namespace OMA.S_mo_161917

def manhattan {n₁ n₂ : ℕ} (a b : Fin n₁ × Fin n₂) : ℕ :=
  Nat.dist a.1.val b.1.val + Nat.dist a.2.val b.2.val

def hamming {L : ℕ} (x y : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin L => x i ≠ y i).card

theorem main :
  ∀ (n₁ n₂ L : ℕ) (C : ℤ) (F : Fin n₁ × Fin n₂ → Fin L → Bool),
    0 < n₁ → 0 < n₂ →
    Function.Injective F →
    (∀ a b : Fin n₁ × Fin n₂,
      (manhattan a b : ℤ) ≤ C →
        hamming (F a) (F b) = manhattan a b) →
    Real.log ((n₁ * n₂ : ℕ) : ℝ) / Real.log (2 : ℝ) ≤ (L : ℝ) := by
  sorry

end OMA.S_mo_161917
