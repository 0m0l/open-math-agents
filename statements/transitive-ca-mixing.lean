import Mathlib.Data.Nat.Notation

/-!
# Transitive cellular automata: are they always mixing?

Source: https://arxiv.org/abs/2605.22762
Problem: https://lefttosolve.com/cs/p/transitive-ca-mixing
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_transitive_ca_mixing

/-- one-dimensional cellular automaton, radius r, states 0..k-1 -/
structure CA where
  k : Nat
  r : Nat
  f : (Fin (2*r+1) → Fin k) → Fin k

def CA.step (A : CA) (x : Int → Fin A.k) : Int → Fin A.k := fun i => A.f fun j => x (i - A.r + j)

def CA.iter (A : CA) : Nat → (Int → Fin A.k) → (Int → Fin A.k)
  | 0, x => x
  | t+1, x => A.step (A.iter t x)

theorem main : ∀ A : CA, 0 < A.k →
    (∀ (m : Nat) (u v : Int → Fin A.k), ∃ x t, 1 ≤ t ∧ (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧ ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i) →
    ∀ (m : Nat) (u v : Int → Fin A.k), ∃ T, ∀ t, T ≤ t →
      ∃ x, (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧ ∀ i : Int, i.natAbs ≤ m → A.iter t x i = v i := by
  sorry

end OMA.S_transitive_ca_mixing
