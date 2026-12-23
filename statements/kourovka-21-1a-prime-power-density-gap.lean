import Mathlib

/-!
# Kourovka 21.1(a): do prime-power density gaps imply a gap for the composite exponent?

Source: https://arxiv.org/html/1401.0300v51#p1227.1.1 (The Kourovka Notebook, Problem 21.1(a), by
A. Abdollahi and M. S. Malekan; the text is unchanged in v52). It is also Question 1.6 of
A. Abdollahi and M. Soleimani Malekan, Profinite groups with many elements of bounded order,
Adv. Group Theory Appl. 13 (2022), 71-81,
https://www.advgrouptheory.com/journal/Volumes/13/AbdollahiMalekan.pdf

Let `n` be a positive integer. For a finite group `K` and an automorphism `φ` of `K` of order
dividing `n`, let `X_{n,φ}(K) := {x ∈ K | x x^φ ⋯ x^{φ^{n-1}} = 1}`. Let `c_n` be the supremum of
the ratios `|X_{n,φ}(H)| / |H|` over all finite groups `H` and their automorphisms `φ ∈ Aut(H)`
such that `φ^n = id` and `X_{n,φ}(H) ≠ H`.

(a) Let `n > 1` be a positive integer such that `c_d < 1` for all prime power divisors `d` of `n`.
Is it true that `c_n < 1`?

Conventions:
- This is a yes/no question with no conjectured answer for (a); `main` states the proposition it
  asks about, the affirmative answer, for all `n > 1` at once. (The paper conjectures `c_n < 1` for
  every `n`, its Conjecture 1.2, which would give the affirmative answer.)
- `n` and `d` are natural numbers; `n > 1` is `1 < n`.
- A prime power divisor `d` of `n` is a `d` with `IsPrimePow d` (`d = p ^ k`, `p` prime, `k ≥ 1`)
  and `d ∣ n`: every prime power dividing `n`, as the source says, not only the largest power of
  each prime. Allowing also `d = 1` would change nothing: `X_{1,id}(H) = {1}`, so `c_1 = 1/2`.
- The source writes `x^φ` for the image `φ x`. The ordered product `x x^φ ⋯ x^{φ^{n-1}}` is
  `((List.range n).map fun i => (φ ^ i) x).prod`, that is `x * φ x * ⋯ * (φ ^ (n - 1)) x` with the
  factors in this order (`List.range n` lists `0, 1, …, n - 1`).
- `Aut(H)` is `MulAut H`, whose multiplication is composition, so `φ^n = id` is `φ ^ n = 1`
  (equivalently, the order of `φ` divides `n`).
- All finite groups: `H : Type` with `[Group H]` and `[Finite H]`. Every finite group is isomorphic
  to one in `Type` and the ratio is an isomorphism invariant, so the supremum is the same.
  `|·|` is `Nat.card` and the ratio is taken in `ℝ`.
- `X_{n,φ}(H) ≠ H` is `X n φ ≠ Set.univ`, i.e. the ratio is not `1` (the paper writes `c_n` as the
  supremum of the set of ratios with the value `1` removed).
- `c_n` is `sSup` of the set of these ratios in `ℝ`. For `n ≥ 1` this set is nonempty (a cyclic
  group of prime order `p` not dividing `n`, with `φ = id`, gives `1/p`) and bounded above by `1`,
  so `sSup` is the actual least upper bound, not a junk value.

Not stated here: part (b) of Problem 21.1 (the generalized Hughes-Thompson subgroup question).

Credit: @cenyejinxi
-/

namespace OMA.S_kourovka_21_1a_prime_power_density_gap

/-- `X n φ` is `X_{n,φ}(K)`: the elements `x` of `K` whose ordered product
`x * φ x * (φ ^ 2) x * ⋯ * (φ ^ (n - 1)) x` equals `1`. -/
def X (n : ℕ) {K : Type*} [Group K] (φ : MulAut K) : Set K :=
  {x | ((List.range n).map fun i => (φ ^ i) x).prod = 1}

/-- The ratios `|X_{n,φ}(H)| / |H|` over all finite groups `H` and automorphisms `φ` of `H` with
`φ ^ n = id` and `X_{n,φ}(H) ≠ H`. -/
def ratios (n : ℕ) : Set ℝ :=
  {r | ∃ (H : Type) (_ : Group H) (_ : Finite H) (φ : MulAut H),
    φ ^ n = 1 ∧ X n φ ≠ Set.univ ∧ r = (Nat.card (X n φ) : ℝ) / Nat.card H}

/-- `c n` is `c_n`, the supremum of `ratios n`. -/
noncomputable def c (n : ℕ) : ℝ :=
  sSup (ratios n)

theorem main :
    ∀ n : ℕ, 1 < n → (∀ d : ℕ, IsPrimePow d → d ∣ n → c d < 1) → c n < 1 := by
  sorry

end OMA.S_kourovka_21_1a_prime_power_density_gap
