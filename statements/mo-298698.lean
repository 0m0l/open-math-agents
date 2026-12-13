import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Basic

/-!
# Modular Root and Hensel Lifting Probabilistic Algorithms for Sparse Polynomial GCD
Source: https://mathoverflow.net/questions/298698/how-good-are-these-probabilistic-algorithms-for-the-np-hard-problem-gcd-of-spars
Formalization of the soundness, limitations, and deterministic special cases of the modular-root
and Hensel-lifting probabilistic algorithms for testing whether a family of sparse integer
polynomials `p_1, ..., p_k ∈ Z[x]` has a non-constant greatest common divisor (MO #298698):
1. Sparse representation and sparse derivative preservation: `toPoly (derivSparse s) = (toPoly s).derivative`.
2. Resultant/Bezout bound: if `p_1, ..., p_k` satisfy a resultant bound `R > 0`, any modulus `n`
   with a simultaneous root `a ∈ Z` satisfies `n ∣ R`; when `R = 1`, no `n > 1` has a common root.
3. Schur's infinitely-many-primes criterion: if `p_1, ..., p_k` share a non-constant common divisor
   `g ∈ Z[x]` (`deg g ≥ 1`), then there exist infinitely many primes `q` and `a ∈ Z` with `q ∣ p_i(a)`.
4. Hensel lifting dichotomy: under a resultant bound `R`, lifting modulo `p^e` terminates at
   `e ≤ R`; conversely, any simple root `a_0` of `g` mod `p` lifts to `p^e` for all `e ≥ 1`.
5. Explicit witnesses of limitations: `[X^2 + 1, (X^2 + 1) * (X + 2)]` has non-constant gcd
   but no root mod `3` or `4`; `[2X, 3X + 1]` is coprime with resultant bound `2`, has a common
   root mod `2`, and fails mod `4`.
-/

namespace OMA.S_mo_298698

open Polynomial

/-- A sparse integer polynomial represented as a list of `(coefficient, exponent)` pairs. -/
abbrev SparsePoly : Type := List (Int × Nat)

/-- Evaluate a sparse polynomial into `Z[x]`. -/
noncomputable def toPoly (s : SparsePoly) : Polynomial Int :=
  (s.map fun (c, d) => C c * X ^ d).sum

/-- Formal derivative computed directly on the sparse representation. -/
def derivSparse (s : SparsePoly) : SparsePoly :=
  s.map fun (c, d) => if d = 0 then (0, 0) else (c * (d : Int), d - 1)

/-- `ps` has a non-constant common divisor in `Z[x]`. -/
def HasNonConstCommonDivisor (ps : List (Polynomial Int)) : Prop :=
  ∃ g : Polynomial Int, 1 ≤ g.natDegree ∧ ∀ f ∈ ps, g ∣ f

/-- `ps` satisfies a positive integer resultant/Bezout bound `R > 0` in `Z[x]`. -/
def HasResultantBound (ps : List (Polynomial Int)) (R : Nat) : Prop :=
  0 < R ∧ ∃ us : List (Polynomial Int),
    us.length = ps.length ∧ (List.zipWith (· * ·) us ps).sum = C (R : Int)

/-- `a ∈ Z` is a simultaneous root of `ps` modulo `n`. -/
def IsSimultaneousRootMod (ps : List (Polynomial Int)) (n : Int) (a : Int) : Prop :=
  ∀ f ∈ ps, n ∣ f.eval a

/-- Explicit false-negative sparse example: `X^2 + 1` and `(X^2 + 1) * (X + 2)`. -/
noncomputable def falseNegPolys : List (Polynomial Int) :=
  [X ^ 2 + 1, (X ^ 2 + 1) * (X + 2)]

/-- Explicit false-positive sparse example: `2X` and `3X + 1`. -/
noncomputable def falsePosPolys : List (Polynomial Int) :=
  [2 * X, 3 * X + 1]

/-- Main theorem answering MathOverflow #298698. -/
theorem main :
    (∀ s : SparsePoly, toPoly (derivSparse s) = (toPoly s).derivative) ∧
    (∀ (ps : List (Polynomial Int)) (R : Nat), HasResultantBound ps R →
      (∀ (n a : Int), IsSimultaneousRootMod ps n a → n ∣ (R : Int)) ∧
      (R = 1 → ∀ (n : Nat), 1 < n → ∀ a : Int, ¬ IsSimultaneousRootMod ps (n : Int) a)) ∧
    (∀ (ps : List (Polynomial Int)), HasNonConstCommonDivisor ps →
      ∀ N : Nat, ∃ q : Nat, Nat.Prime q ∧ N < q ∧ ∃ a : Int, IsSimultaneousRootMod ps (q : Int) a) ∧
    (∀ (ps : List (Polynomial Int)) (R : Nat), HasResultantBound ps R →
      ∀ p : Nat, 1 < p → ∃ E : Nat, ∀ e : Nat, E ≤ e → ∀ a : Int, ¬ IsSimultaneousRootMod ps ((p : Int) ^ e) a) ∧
    (∀ (ps : List (Polynomial Int)) (g : Polynomial Int), (∀ f ∈ ps, g ∣ f) →
      ∀ (p : Nat), 0 < p → ∀ a₀ : Int, (p : Int) ∣ g.eval a₀ → IsCoprime (g.derivative.eval a₀) (p : Int) →
        ∀ e : Nat, 1 ≤ e → ∃ a : Int, IsSimultaneousRootMod ps ((p : Int) ^ e) a) ∧
    (HasNonConstCommonDivisor falseNegPolys ∧
      (∀ a : Int, ¬ IsSimultaneousRootMod falseNegPolys 3 a) ∧
      (∀ a : Int, ¬ IsSimultaneousRootMod falseNegPolys 4 a)) ∧
    (HasResultantBound falsePosPolys 2 ∧
      IsSimultaneousRootMod falsePosPolys 2 1 ∧
      ∀ a : Int, ¬ IsSimultaneousRootMod falsePosPolys 4 a) := by
  sorry

end OMA.S_mo_298698
