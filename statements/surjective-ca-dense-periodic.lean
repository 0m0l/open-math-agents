import Mathlib.Logic.Function.Iterate

/-!
# Dense temporally periodic points of surjective 1D cellular automata

Source: https://math.umd.edu/~mboyle/papers/18nov2006.pdf
Problem: https://lefttosolve.com/cs/p/surjective-ca-dense-periodic
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_surjective_ca_dense_periodic

def IsCA {A : Type} (F : (Int → A) → (Int → A)) : Prop :=
  ∃ (r : ℕ) (f : (Fin (2*r+1) → A) → A), ∀ x i, F x i = f (fun j => x (i - r + j))

theorem main :
    ∀ (n : ℕ) (F : (Int → Fin n) → (Int → Fin n)), 0 < n → IsCA F → Function.Surjective F →
      ∀ (x : Int → Fin n) (m : ℕ), ∃ (y : Int → Fin n) (p : ℕ), 0 < p ∧ F^[p] y = y ∧
        ∀ i : Int, i.natAbs ≤ m → y i = x i := by
  sorry

end OMA.S_surjective_ca_dense_periodic
