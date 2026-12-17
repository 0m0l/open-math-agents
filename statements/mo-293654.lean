import Mathlib

/-!
# Connes-Chern pairing, compatibility with periodicity operator in the odd case

Source: https://mathoverflow.net/questions/293654 (Adam Wegert, 23 February 2018)
Credit: @sobrien032

> How to prove that $\langle [\varphi],[u] \rangle=\langle S[\varphi],[u] \rangle$?

`main` states the equality of the two displayed pairings on the representatives
used in the question.

Conventions:
* We use the usual algebraic cyclic cochains of a unital associative complex algebra.
  A cochain of degree `d` is a multilinear functional on `d + 1` arguments.
  No normalization condition on cochains is imposed.
* Lists are used to evaluate functionals and to write the Hochschild formulas.
  Only lists of the prescribed length enter the cocycle conditions and the
  pairing. The value of the evaluation function at other lengths is set to zero.
* `bPrime` sums the successive adjacent products with signs starting at plus.
  `b` adds the signed last-first product placed at the front. Cyclicity is
  invariance under the signed right rotation, with sign `(-1)^d` in degree `d`.
  A cyclic cocycle also satisfies `b φ = 0`.
* The input degree is `2*n - 1` with `n ≥ 1`. The intermediate degree of
  `b' φ` is even, so the sign of its cyclic rotation is plus.
  `periodicity` implements the displayed `-b(1 + 2λ + ... + (2*n + 1)λ^(2*n))b'`.
* The pairings are evaluated on an arbitrary cocycle representative and on an
  arbitrary invertible representative `u : Aˣ`, as in the question. Since the
  claim concerns these evaluations, it is stated directly in terms of the
  representatives of the classes and requires no choice of quotient model.
  For matrix representatives the same equality applies in the matrix algebra
  to the cochain used for the matrix pairing.
* The left evaluation starts with `u⁻¹ - 1` and alternates with `u - 1`
  for `2*n` entries. The right evaluation has `2*(n+1)` entries.
  Each uses the coefficient given in the question for its own degree.
* The references to different proofs and the description using graded traces
  are background. The statement uses the explicit operator in the question.
-/

namespace OMA.S_mo_293654

open scoped BigOperators

/-- Evaluation of a cochain on a list of the specified length. -/
def eval {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ}
    (φ : MultilinearMap ℂ (fun _ : Fin k => A) ℂ) (l : List A) : ℂ :=
  if h : l.length = k then
    φ (fun i => l[i.val]'(by omega))
  else 0

/-- Rotate the arguments to the right by the specified number of positions. -/
def rotateRight {A : Type*} (l : List A) (i : ℕ) : List A :=
  (l.reverse.rotate i).reverse

/-- The adjacent-product sum with a fixed prefix of arguments. -/
def bPrimeAux {A : Type*} [Ring A] (f : List A → ℂ) (pre : List A) :
    List A → ℂ
  | a :: b :: tail =>
      f (pre ++ (a * b) :: tail) - bPrimeAux f (pre ++ [a]) (b :: tail)
  | _ => 0

/-- The Hochschild coboundary with its last summand removed. -/
def bPrime {A : Type*} [Ring A] (f : List A → ℂ) (l : List A) : ℂ :=
  bPrimeAux f [] l

/-- The Hochschild coboundary, including the cyclic last summand. -/
def b {A : Type*} [Ring A] (f : List A → ℂ) : List A → ℂ
  | a :: d :: tail =>
      bPrime f (a :: d :: tail) +
        (-1 : ℂ) ^ (d :: tail).length * f (((d :: tail).getLastD 0 * a) :: (d :: tail).dropLast)
  | _ => 0

/-- The two cyclic cocycle conditions in arity `k`. -/
def IsCyclicCocycle {A : Type*} [Ring A] (k : ℕ) (f : List A → ℂ) : Prop :=
  (∀ l, l.length = k → f (rotateRight l 1) = (-1 : ℂ) ^ (k - 1) * f l) ∧
  (∀ l, l.length = k + 1 → b f l = 0)

/-- The weighted sum of rotations in the intermediate, even degree. -/
def weighted {A : Type*} (g : List A → ℂ) (l : List A) : ℂ :=
  ∑ i ∈ Finset.range l.length, ((i : ℂ) + 1) * g (rotateRight l i)

/-- The question's periodicity operator on odd-degree cocycles. -/
def periodicity {A : Type*} [Ring A] (f : List A → ℂ) (l : List A) : ℂ :=
  -b (weighted (bPrime f)) l

/-- A list starting with `x` and alternating with `y`. -/
def alternating {A : Type*} (x y : A) : ℕ → List A
  | 0 => []
  | k + 1 => x :: alternating y x k

/-- The odd pairing coefficient in degree `2*n - 1`. -/
noncomputable def coefficient (n : ℕ) : ℂ :=
  (1 / (2 : ℂ) ^ (2*n + 1)) / ∏ i ∈ Finset.range n, ((i : ℂ) + 1/2)

/-- The stated odd Connes-Chern pairing on cocycle and unit representatives. -/
noncomputable def pairing {A : Type*} [Ring A] (n : ℕ)
    (f : List A → ℂ) (u : Aˣ) : ℂ :=
  coefficient n * f (alternating ((↑(u⁻¹) : A) - 1) ((↑u : A) - 1) (2*n))

theorem main :
    ∀ (A : Type*) [Ring A] [Algebra ℂ A] (n : ℕ), 1 ≤ n →
      ∀ (φ : MultilinearMap ℂ (fun _ : Fin (2*n) => A) ℂ),
        IsCyclicCocycle (2*n) (eval φ) →
        ∀ u : Aˣ, pairing n (eval φ) u = pairing (n + 1) (periodicity (eval φ)) u := by
  sorry

end OMA.S_mo_293654
