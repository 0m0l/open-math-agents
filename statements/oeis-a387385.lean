import Mathlib

/-!
# A387385: Least prime p such that p+x_1, ..., p+x_1+...+x_k are prime, where (x_1, ..., x_k) is the n-th composition corresponding to an admissible prime tuple pattern (see A387383); i.e., first column of A387384.

Source: https://oeis.org/A387385
Credit: @moopmopper

Comment in the entry: The first Hardy-Littlewood conjecture (or the k-tuple conjecture) implies
that such a prime exists for all n; otherwise a(n) = 0.

The existence claim is a consequence of the prime k-tuple conjecture and is open; we state the
unconditional claim made in the entry: such a prime exists for every n.

Conventions:
* A composition (x_1, ..., x_k) is a list of positive integers (k = 0 allowed). A387383 lists,
  in standard order (A066099), exactly those k whose composition has cumulative sums
  (0, x_1, ..., x_1 + ... + x_k) not covering all residue classes modulo any prime, i.e. forming
  an admissible prime tuple pattern; every composition occurs exactly once in standard order.
  So for all n is the same as: for every composition whose cumulative sums are admissible.
* `cumSums xs` is the list of cumulative sums (0, x_1, x_1 + x_2, ...); `Admissible S` says
  that for every prime q some residue class modulo q contains no element of S.
* Such a prime exists means: there is a prime p with p + s prime for every cumulative sum s
  (s = 0 included, which is p itself).
-/

namespace OMA.S_oeis_a387385

/-- The cumulative sums `(0, x₁, x₁ + x₂, …, x₁ + ⋯ + x_k)` of a list `(x₁, …, x_k)`. -/
def cumSums : List ℕ → List ℕ
  | [] => [0]
  | x :: xs => 0 :: (cumSums xs).map (· + x)

/-- `S` is an admissible prime tuple pattern: for every prime `q`, some residue class modulo `q`
contains no element of `S`. -/
def Admissible (S : List ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ r < q, ∀ s ∈ S, s % q ≠ r

theorem main :
    ∀ xs : List ℕ, (∀ x ∈ xs, 0 < x) → Admissible (cumSums xs) →
      ∃ p : ℕ, p.Prime ∧ ∀ s ∈ cumSums xs, (p + s).Prime := by
  sorry

end OMA.S_oeis_a387385
