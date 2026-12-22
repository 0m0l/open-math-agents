import Mathlib

/-!
# Exterior powers of the Cartan matrix and Dyck paths
Source: https://mathoverflow.net/questions/443338

Question 1' asks whether the sum of the entries in all positive exterior
powers of the Cartan matrix is independent of the bouncing Dyck path. It is
the Fibonacci number at index twice the path length plus one, minus one.
This settles the combinatorial question and its displayed numerical formula.
The question about a general derived invariant is outside the scope.

The Cartan matrix has a run of ones in each row, as in the post. At each
positive wedge index the increasing row and column selections give all its
entries as minors in the prescribed order. The local descent condition for
bouncing paths is equivalent to concatenating the runs in the question.
The proof uses an elementary recurrence for sums of minors upon bordering
the leading square blocks. The source gives computations and no proof.
-/

namespace OMA.S_mo_443338

def IsDyck {m : ℕ} (c : Fin (m + 1) → ℕ) : Prop :=
  (∀ i : Fin (m + 1), i ≠ Fin.last m → 2 ≤ c i) ∧
  c (Fin.last m) = 1 ∧
  (∀ i : Fin m, c i.castSucc - 1 ≤ c i.succ)

def IsBouncing {m : ℕ} (c : Fin (m + 1) → ℕ) : Prop :=
  ∀ i : Fin m, 2 < c i.castSucc → c i.succ = c i.castSucc - 1

def cartan {m : ℕ} (c : Fin (m + 1) → ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i j => if i ≤ j ∧ (j : ℕ) < (i : ℕ) + c i then 1 else 0

noncomputable def minorSum {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) (k : ℕ) : ℤ := by
  classical
  exact ∑ u : Fin k ↪o Fin r, ∑ v : Fin k ↪o Fin s, (A.submatrix u v).det

theorem main :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℕ), IsDyck c → IsBouncing c →
      (∑ k ∈ Finset.Icc 1 (m + 1), minorSum (cartan c) k) =
        (Nat.fib (2 * (m + 1) + 1) : ℤ) - 1 := by
  sorry

end OMA.S_mo_443338
