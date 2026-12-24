import Mathlib

/-!
# The factorizable number of finite groups

Source: https://mathoverflow.net/questions/518284/the-factorizable-number-of-finite-groups-and-related-question (the question)

Let `G` be a finite group of order `n` and let `Ω(n)` denote the number of prime factors of `n`,
counted with multiplicity. For an ordered factorization `n = a_1 ⋯ a_k` into integers `a_i > 1`,
`G` has an `(a_1, …, a_k)`-factorization if there are subsets `A_1, …, A_k ⊆ G` with
`|A_i| = a_i` and `G = A_1 ⋯ A_k`. For `k ≥ 2`, `G` is `k`-factorizable if it has an
`(a_1, …, a_k)`-factorization for every such ordered factorization of `n` (by convention every
finite group is `1`-factorizable). A nontrivial group `G` is multifold-factorizable if either
`Ω(n) = 1` or it is `k`-factorizable for every `2 ≤ k ≤ Ω(n)`. The factorizable number of a
nontrivial finite group `G` is `k_0(G) = max {k ∈ {1, …, Ω(n)} : G is k-factorizable}`; by
monotonicity, `k_0(G) = Ω(n)` iff `G` is multifold-factorizable.

Question. Does there exist a finite group `G` with `2 < k_0(G) < Ω(|G|)`, i.e. `G` is
`k`-factorizable but not `(k+1)`-factorizable for some `3 ≤ k < Ω(|G|)`?

Conventions:
- Yes/no question, stated as the proposition it asks about: `main` asserts that such a group
  exists (a yes answer). The source conjectures neither answer; it only observes that in every
  example known to the asker `k_0(G)` is `Ω(n)` or `2` (or unknown), and that for groups of order
  at most 100 this dichotomy is complete.
- A finite group is `G : Type` with a `Group` instance and `Finite G`; `n = |G|` is `Nat.card G`;
  `Ω` is Mathlib's `ArithmeticFunction.cardFactors` (the length of `Nat.primeFactorsList`).
- An ordered factorization into `k` factors is `a : Fin k → ℕ` with every `a i > 1` and
  `∏ i, a i = Nat.card G`; the subsets `A_i` are `A i : Finset G` with `(A i).card = a i`. Indices
  run over `Fin k`, so index `i` is the source's `i + 1`.
- `G = A_1 ⋯ A_k` (the set of products `x_1 x_2 ⋯ x_k` with `x_i ∈ A_i`) is stated as: every
  `g : G` equals `(List.ofFn x).prod = x 0 * x 1 * ⋯ * x (k - 1)`, in this left-to-right order,
  for some `x : Fin k → G` with `x i ∈ A i`; the other inclusion always holds.
- `IsFactorizable G k` is `k = 1` (the convention) or `k ≥ 2` together with the condition above for
  every ordered factorization into `k` factors; the value at `k = 0` is never used.
- `factorizableNumber G` is the `sSup` (in `ℕ`) of `{k | 1 ≤ k ≤ Ω(|G|), G is k-factorizable}`. For
  a nontrivial finite `G` this set contains `1` and is bounded by `Ω(|G|)`, so the `sSup` is its
  maximum, which is the source's `k_0(G)`. The source defines `k_0` only for nontrivial groups; the
  trivial group has `Ω(1) = 0` (and an infinite group has `Nat.card G = 0`, `Ω(0) = 0`), so the set
  is then empty, the value is `0`, `k_0(G) < Ω(|G|)` fails and no extra hypothesis is needed.
- `main` takes the first form of the question, `2 < k_0(G) < Ω(|G|)`. The source's i.e. form is
  equivalent through the monotonicity it cites (for `1 ≤ j ≤ k ≤ Ω(n)`, `k`-factorizable implies
  `j`-factorizable).

Credit: @cenyejinxi
-/

namespace OMA.S_factorizable_number_of_finite_groups

/-- `G` has an `(a_1, …, a_k)`-factorization: there are subsets `A_1, …, A_k` of `G` with
`|A_i| = a_i` and `G = A_1 ⋯ A_k`, that is, every element of `G` is a product `x_1 x_2 ⋯ x_k`
(in this order) with `x_i ∈ A_i`. -/
def HasFactorization (G : Type*) [Group G] {k : ℕ} (a : Fin k → ℕ) : Prop :=
  ∃ A : Fin k → Finset G, (∀ i, (A i).card = a i) ∧
    ∀ g : G, ∃ x : Fin k → G, (∀ i, x i ∈ A i) ∧ (List.ofFn x).prod = g

/-- `G` is `k`-factorizable: `k = 1` (by convention every finite group is `1`-factorizable), or
`k ≥ 2` and `G` has an `(a_1, …, a_k)`-factorization for every ordered factorization
`|G| = a_1 ⋯ a_k` into integers `a_i > 1`. -/
def IsFactorizable (G : Type*) [Group G] (k : ℕ) : Prop :=
  k = 1 ∨ (2 ≤ k ∧ ∀ a : Fin k → ℕ, (∀ i, 1 < a i) → ∏ i, a i = Nat.card G →
    HasFactorization G a)

/-- The factorizable number `k_0(G) = max {k ∈ {1, …, Ω(|G|)} : G is k-factorizable}` of a
nontrivial finite group `G`; the value is `0` when the set is empty (trivial or infinite `G`). -/
noncomputable def factorizableNumber (G : Type*) [Group G] : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ k ≤ ArithmeticFunction.cardFactors (Nat.card G) ∧ IsFactorizable G k}

/-- There is a finite group `G` with `2 < k_0(G) < Ω(|G|)`. -/
theorem main :
    ∃ (G : Type) (group : Group G),
      letI := group
      Finite G ∧ 2 < factorizableNumber G ∧
        factorizableNumber G < ArithmeticFunction.cardFactors (Nat.card G) := by
  sorry

end OMA.S_factorizable_number_of_finite_groups
