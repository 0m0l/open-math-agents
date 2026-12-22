import Mathlib

/-!
# The two trace constructions for diagonal Weil sheaves (MO 199154)

Take the diagonal extension by zero of a constant equivariant sheaf V
with arbitrary invertible Weil operator W. This includes the example in
the question. Write X for the finite set of rational flags and g for its
permutation by the given rational group element.

By proper base change and Grothendieck's trace formula, pulling to the
graph of g and integrating gives a sum over rational flags. Only g-fixed
flags contribute and at each the stalk operator is W. In the opposite
construction the intersection with the Frobenius graph is the finite
reduced set X. Compactly supported cohomology is in degree zero with
one V per rational flag, and g permutes these copies with no Weil action.
We compare these operations for every diagonal coefficient space.

The one-dimensional sign example is already a counterexample with G=GL₁:
the flag variety is a point, both graph maps and the relevant projection
on that fiber are identities, but one trace sees -1 and the other sees 1.
So the assumptions in the question alone cannot imply equality.
-/

namespace OMA.S_mo_199154

open Matrix

variable {K X : Type} [Field K] [Fintype X] [DecidableEq X] {n : ℕ}

noncomputable def first (g : Equiv.Perm X) (W : Matrix (Fin n) (Fin n) K) : K :=
  ∑ x, if g x = x then W.trace else 0

noncomputable def second (g : Equiv.Perm X) (n : ℕ) (K : Type) [Field K] : K :=
  (Matrix.of fun (u v : X × Fin n) => if u = (g v.1,v.2) then (1 : K) else 0).trace

theorem main : (∀ (K X : Type) [Field K] [CharZero K] [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (n : ℕ) (W : (Matrix (Fin n) (Fin n) K)ˣ),
      (first g W.val = second g n K ↔ (∀ x, g x ≠ x) ∨ W.val.trace = (n : K)) ∧
      first g (1 : Matrix (Fin n) (Fin n) K) = second g n K) ∧
    (∀ (K : Type) [Field K] [CharZero K],
      ∃ W : (Matrix (Fin 1) (Fin 1) K)ˣ,
        first (Equiv.refl Unit) W.val = -1 ∧ second (Equiv.refl Unit) 1 K = 1 ∧
        first (Equiv.refl Unit) W.val ≠ second (Equiv.refl Unit) 1 K) := by
  sorry

end OMA.S_mo_199154
