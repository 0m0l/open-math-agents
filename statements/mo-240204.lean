import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Field.Basic

/-!
Source: https://mathoverflow.net/questions/240204
Credit: @Kay0k1

Scalar-weight sector of the level-zero Drinfeld current presentation,
with no degree operators. I indexes the affine nodes. X uses a Boolean
sign (true for positive), P and M are the two Cartan currents indexed
by all integers, extended by zero on the opposite open half-lines.
The node parameters q_i have square different from one. Assume each
zero Cartan mode acts by a scalar k_i and its inverse.

Only the same-node weight and mixed commutator relations are needed.
For any such current module, every root mode vanishes, all nonconstant
Cartan modes vanish and the remaining parameters are signs. Simplicity
for the current generators is equivalent to dimension one, expressed
by a single spanning vector. Conversely sign characters satisfy the
displayed relations. This characterizes a sector of simple modules, not
the general classification or representations with degree operators.
-/

namespace OMA.S_mo_240204

variable {I K V : Type} [Field K] [AddCommGroup V] [Module K V]

def Relations (q k : I → K) (X : Bool → I → ℤ → V → V)
    (P M : I → ℤ → V → V) : Prop :=
  (∀ i, k i ≠ 0) ∧
  (∀ i v, P i 0 v = k i • v ∧ M i 0 v = (k i)⁻¹ • v) ∧
  (∀ i n v, (n < 0 → P i n v = 0) ∧ (0 < n → M i n v = 0)) ∧
  (∀ i n v, k i • X true i n v = q i ^ 2 • (k i • X true i n v) ∧
    q i ^ 2 • (k i • X false i n v) = k i • X false i n v) ∧
  ∀ i r s v, (q i - (q i)⁻¹) •
    (X true i r (X false i s v) - X false i s (X true i r v)) =
      P i (r + s) v - M i (r + s) v

def Simple (X : Bool → I → ℤ → V → V) (P M : I → ℤ → V → V) (K : Type)
    [Field K] [Module K V] : Prop :=
  ∀ W : Submodule K V, (∀ v ∈ W, ∀ i n, P i n v ∈ W ∧ M i n v ∈ W ∧
    ∀ b, X b i n v ∈ W) → (∃ v ∈ W, v ≠ 0) → ∀ v, v ∈ W

theorem main :
    ∀ (I K V : Type) [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
      (q k : I → K) (X : Bool → I → ℤ → V → V) (P M : I → ℤ → V → V),
      (∀ i, q i ^ 2 ≠ 1) →
      (Relations q k X P M ↔
        (∀ i, k i = 1 ∨ k i = -1) ∧ (∀ b i n v, X b i n v = 0) ∧
        ∀ i n v, P i n v = (if n = 0 then k i • v else 0) ∧
          M i n v = (if n = 0 then k i • v else 0)) ∧
      (Relations q k X P M → (Simple X P M K ↔ ∃ v : V, ∀ w, ∃ a : K, a • v = w)) := by
  sorry

end OMA.S_mo_240204
