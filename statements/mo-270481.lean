import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Countable.Defs

/-!
Two obstructions to copying arguments on complex points in motivic
integration. Arcs of the affine line are written as sequences of
coefficients. The cylinders here depend only on the constant coefficient.

* Over any countable algebraically closed field the cylinders cutting
  out the individual residues form a countable cover with no finite
  subcover. The type avoiding all of them, finitely satisfiable but
  omitted over the given field, has an explicit realization over K(X)
  (and hence over its algebraic closure).
* In positive characteristic a bijective morphism of affine lines need
  not admit even a piecewise rational inverse. In particular replacing
  a constructible bijection by a piecewise isomorphism on the strength
  of point-level bijectivity alone is not justified. This issue occurs
  already at level zero of the jet spaces.

These are failures of two proof steps, not a claim that Frobenius is a
birational change of variables or that the birational formula is false.
-/
namespace OMA.S_mo_270481

open Polynomial

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p],
    (Function.Bijective (fun x : K => x ^ p) ∧
      (∀ A B : K[X], {x : K | B.eval (x^p) ≠ 0 ∧
        A.eval (x^p) = x * B.eval (x^p)}.Finite) ∧
      (∀ n : ℕ, ∀ A B : Fin n → K[X],
        ∃ x : K, ∀ i, (B i).eval (x^p) = 0 ∨
          (A i).eval (x^p) ≠ x * (B i).eval (x^p))) ∧
    (Countable K →
      ∃ c : ℕ → K, (∀ a : ℕ → K, ∃ i, a 0 = c i) ∧
        (∀ s : Finset ℕ, ∃ a : ℕ → K, ∀ i ∈ s, a 0 ≠ c i) ∧
        (∃ a : ℕ → RatFunc K, ∀ i, a 0 ≠ algebraMap K (RatFunc K) (c i))) := by
  sorry

end OMA.S_mo_270481
