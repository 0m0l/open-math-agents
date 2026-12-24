import Mathlib

/-!
# Ouyang's one-sided restricted sumset conjecture, for every prime

Source: https://doi.org/10.1112/mtk.70045 (M. Ouyang, On restricted sumsets with bounded degree
relations, Mathematika 71 (2025): Conjecture 1.13; read in arXiv:2503.09121v3), in the nonempty-set
formulation of the community proposal
https://lefttosolve.com/p/ouyang-one-sided-restricted-sumsets-all-primes

Definition 1.1 of the source: for subsets `A, B` of `𝔽_p` and a relation `R ⊆ A × B` (the set of
forbidden pairs), the restricted sumset is `A +_R B = {a + b : a ∈ A, b ∈ B, (a, b) ∉ R}`.

Conjecture 1.13 of the source: suppose `p` is a prime number and `A, B ⊆ 𝔽_p` with `|B| ≤ |A|`.
Let `R : B → A` be an arbitrary function from `B` to `A`. If `|A| + 2|B| ≤ p`, then
`|A +_R B| ≥ |A| + |B| - 3`.

The proposal states it as: let `p` be prime and let `A, B` be nonempty subsets of `𝔽_p` with
`|B| ≤ |A|` and `|A| + 2|B| ≤ p`. For every function `f : B → A`, prove
`|{a + b : a ∈ A, b ∈ B, a ≠ f(b)}| ≥ |A| + |B| - 3`, or give a counterexample. The nonempty
condition makes explicit the usual sumset convention, since allowing `B = ∅` gives a degenerate
counterexample for `|A| ≥ 4` (the restricted sumset is then empty).

Conventions:
- `𝔽_p` is `ZMod p` with `p : ℕ` and the hypothesis `p.Prime`; only its addition is used.
- `A` and `B` are `Finset (ZMod p)` and `|A|`, `|B|` are `Finset.card`. Both are assumed nonempty,
  as in the proposal (`B.Nonempty` together with `|B| ≤ |A|` already gives `A.Nonempty`).
- A function `f : B → A` is a function `↥B → ↥A` between the subtypes of elements of `B` and of `A`.
  Viewed as the relation `R` of the source, its forbidden pairs are the `(f b, b)` for `b ∈ B`, so a
  pair `(a, b) ∈ A × B` is allowed exactly when `a ≠ f b`.
- `restrictedSumset A B f` is the finset of sums `a + b` (in `ZMod p`) over the allowed pairs, i.e.
  `{a + b : a ∈ A, b ∈ B, a ≠ f b}`; its `card` counts distinct sums.
- `|B| ≤ |A|` and `|A| + 2|B| ≤ p` are inequalities in `ℕ` (no subtraction). The bound
  `|A| + |B| - 3` is computed in `ℤ`, so there is no truncated subtraction.
- The source poses a conjecture (prove it or give a counterexample); `main` asserts the conjectured
  bound for every prime `p`, so a counterexample would be a disproof of `main`.

Credit: @cenyejinxi
-/

namespace OMA.S_ouyang_one_sided_restricted_sumsets_all_primes

/-- The restricted sumset `{a + b : a ∈ A, b ∈ B, a ≠ f b}` of `A` and `B` with respect to a
function `f : B → A`: the sums over the pairs `(a, b) ∈ A × B` other than the forbidden `(f b, b)`. -/
def restrictedSumset {p : ℕ} (A B : Finset (ZMod p)) (f : B → A) : Finset (ZMod p) :=
  ((A.attach ×ˢ B.attach).filter fun x => x.1 ≠ f x.2).image
    fun x => (x.1 : ZMod p) + (x.2 : ZMod p)

/-- Ouyang's Conjecture 1.13 (nonempty-set formulation), for every prime `p`: if `A, B ⊆ 𝔽_p` are
nonempty with `|B| ≤ |A|` and `|A| + 2|B| ≤ p`, then for every function `f : B → A`,
`|{a + b : a ∈ A, b ∈ B, a ≠ f b}| ≥ |A| + |B| - 3`. -/
theorem main :
    ∀ p : ℕ, p.Prime → ∀ A B : Finset (ZMod p), A.Nonempty → B.Nonempty →
      B.card ≤ A.card → A.card + 2 * B.card ≤ p →
      ∀ f : B → A, (A.card : ℤ) + B.card - 3 ≤ ((restrictedSumset A B f).card : ℤ) := by
  sorry

end OMA.S_ouyang_one_sided_restricted_sumsets_all_primes
