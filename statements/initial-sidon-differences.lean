import Mathlib

/-!
# Is the initial run of Sidon differences bounded by O(n^(3/2))?

Source: https://lefttosolve.com/p/initial-sidon-differences (the community proposal, its
statement; proposed by alchemist2014, text CC BY-SA 4.0)

The proposal refines Problem 6.1(a) of A. Sárközy and V. T. Sós, On additive representation
functions, in The Mathematics of Paul Erdős I (1997), p. 144
(https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf#page=16), which asks what can be
said about the number and length of blocks of consecutive integers in the difference set D(A) of
a Sidon set A. The specific bound asked about below is the question of the proposal; it is not in
that paper.

A finite set A ⊆ ℤ is Sidon if for each integer t > 0 at most one ordered pair (a, b) ∈ A²
satisfies a - b = t. Define

  L(A) = max {ℓ ∈ ℤ≥0 : {1, …, ℓ} ⊆ A - A},

with the initial interval empty when ℓ = 0; here A - A = {a - b : a, b ∈ A}. Does there exist an
absolute constant C > 0 such that for every integer n ≥ 2 and every Sidon set A of n integers,
L(A) ≤ C n^(3/2)? There is no restriction on the diameter of A. Every positive difference must be
unique, including those larger than L(A). A negative answer requires sets for which
L(A) / |A|^(3/2) is unbounded.

Conventions:
- The yes/no question is stated as its positive proposition: `main` asserts that such a constant
  C exists. The source conjectures neither answer; a disproof of `main` shows that
  L(A) / |A|^(3/2) is unbounded over the Sidon sets A ⊆ ℤ with at least two elements.
- A finite set of integers is a `Finset ℤ` (its elements are distinct), and a Sidon set of n
  integers is one with `A.card = n`; n is a natural number with `2 ≤ n`, as in the source.
- `IsSidon A` is the definition of the source: for each integer `t > 0` the set of ordered pairs
  `(a, b)` with `a ∈ A`, `b ∈ A` and `a - b = t` is a `Set.Subsingleton` (it has at most one
  element). It quantifies over every `t > 0`, so differences larger than L(A) are unique too, and
  it puts no bound on the diameter of A. For sets of integers it is equivalent to the usual
  definition by distinct sums, which is not used here.
- `A - A` is the pointwise difference of finsets of Mathlib (`open scoped Pointwise`), whose
  elements are exactly the `a - b` with `a ∈ A` and `b ∈ A` (`Finset.mem_sub`); `{1, …, ℓ}` is
  `Finset.Icc (1 : ℤ) ℓ`, which is empty for `ℓ = 0`.
- `ℓ` ranges over `ℕ` (that is ℤ≥0). `L A` is the `sSup` of the set of those `ℓ` with
  `{1, …, ℓ} ⊆ A - A`. That set contains 0 and is bounded above (each of its elements ℓ ≥ 1 is
  itself an element of the finite set A - A), so its `sSup` is its maximum (`Nat.sSup_mem`), as
  in the source: the value 0 that `sSup` gives to unbounded subsets of `ℕ` never occurs.
- C is a real number with `0 < C`, `L A` is cast to `ℝ`, and n^(3/2) is the real power
  `(n : ℝ) ^ ((3 : ℝ) / 2)` (`Real.rpow`, at the positive base n ≥ 2).
- The O(n^(3/2)) of the title is this uniform bound: each element of {1, …, L(A)} is a difference
  a - b with a > b, so L(A) ≤ n(n - 1)/2 for each n, and a bound for large n gives one for all
  n ≥ 2 after enlarging C.

Not stated here: the bounds the page quotes as context (an upper bound of order n^(5/3), and Sidon
sets with L(A) ≥ (2/(3√3) - o(1)) n^(3/2)), and the wider Problem 6.1 of Sárközy and Sós (all
blocks of consecutive integers in D(A), the gaps of D(A)).

Credit: @cenyejinxi
-/

namespace OMA.S_initial_sidon_differences

open scoped Pointwise

/-- `A ⊆ ℤ` is a Sidon set (the definition of the source): for each integer `t > 0`, at most one
ordered pair `(a, b) ∈ A × A` satisfies `a - b = t`. -/
def IsSidon (A : Finset ℤ) : Prop :=
  ∀ t : ℤ, 0 < t → {p : ℤ × ℤ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 - p.2 = t}.Subsingleton

/-- `L A` is the largest `ℓ ≥ 0` with `{1, …, ℓ} ⊆ A - A`, the length of the initial run of
differences of `A` (the interval `Finset.Icc 1 ℓ` is empty for `ℓ = 0`). For a finite set `A`
this set of `ℓ` contains `0` and is bounded above, so its `sSup` is its maximum. -/
noncomputable def L (A : Finset ℤ) : ℕ :=
  sSup {ℓ : ℕ | Finset.Icc (1 : ℤ) ℓ ⊆ A - A}

/-- There is an absolute constant `C > 0` such that `L A ≤ C n^(3/2)` for every integer `n ≥ 2`
and every Sidon set `A` of `n` integers. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ A : Finset ℤ, A.card = n → IsSidon A →
        (L A : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  sorry

end OMA.S_initial_sidon_differences
