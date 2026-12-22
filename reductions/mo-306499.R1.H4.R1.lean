import OMAReductions.R_mo_306499_R1

-- Reduction mo-306499.R1.H4.R1 of step mo-306499.R1.H4
-- Credit: @StefanSpengler

/-!
# The core of the exp-divisor game: three more closed regimes (growth needs abundant powers)

The step is the core left by `mo-306499.R1`: a map `f` obeying the one-step formula, and an orbit
whose power (the `g` in `a ^ g`, `a` not a perfect power) is not eventually constant and is at
least `18` infinitely often. This file removes three regimes from it.

* `H1` (periodic patterns): suppose the powers along the orbit are eventually given by a pattern
  `g` of period `r`. Over one period the exponent of every prime is sent through an affine map
  whose linear factor is `∏ s(g i) / ∏ g i`, with `s` the sum of the proper divisors. If this
  factor is not a whole number, the differences of the exponents over one period are divisible by
  arbitrarily high powers of a number `> 1`, so they vanish and the orbit repeats. For `r = 1`
  this is half of `mo-306499.R1.H2`.
* `H2` (descent): suppose that eventually, at every step, some prime `q` divides the power `g`
  but not the root `a`. Then the exponent of `q` in the next member is the exponent of `q` in
  `∏ d ∣ g, d`, which is positive and smaller than `g`, so the next power is smaller than `g`.
  Powers cannot decrease forever.
* `H3` (small powers, or powers that are deficient with a margin): suppose that eventually every
  power `g` is at most `17`, or is odd with `5 * s(g) ≤ 3 * g`, or is even with
  `10 * s(g) ≤ 9 * g`. For `g ≤ 17` the weights of `mo-306499.R1.H3` apply. For the other two
  classes `t (a ^ g) ≤ P(g) * a ^ s(g)` holds with or without overlaps, `P(g)` being the product
  of the divisors of `g`, and `log P(g) ≤ g / 50 + C`. With the same weights the weighted
  logarithmic size shrinks by one percent a step up to a constant, so it stays bounded and the
  orbit repeats. In short: an orbit can only run forever if its powers are, again and again,
  abundant or close to it.
* `H4` (what is left): the orbit is not eventually constant in power, infinitely often its power
  `g` is at least `18` and is odd with `3 * g < 5 * s(g)` or even with `9 * g < 10 * s(g)`,
  every periodic pattern it eventually follows has a whole-number factor, and infinitely often
  every prime of the power divides the root. Genuine cycles live here; unbounded growth is not
  excluded by anything known.

`main` is the case split.
-/

namespace OMA.R_mo_306499_R1_H4_R1

/-- Periodic patterns: if the powers along the orbit are eventually given by a pattern `g` of
period `r` and `∏ g i` does not divide `∏ s(g i)` over one period, the orbit is eventually
periodic. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∃ (K r : ℕ) (g : ℕ → ℕ), 0 < r ∧ (∀ k : ℕ, g (k + r) = g k) ∧
        (∀ k : ℕ, K ≤ k → ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g k) ∧
        ¬ (∏ i ∈ Finset.range r, g i) ∣ ∏ i ∈ Finset.range r, ∑ e ∈ (g i).properDivisors, e) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-- Descent: if eventually at every step some prime divides the power but not the root, the
orbit is eventually periodic. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ∃ a g q : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g ∧
          q.Prime ∧ q ∣ g ∧ ¬ q ∣ a) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-- Small powers or powers deficient with a margin: if eventually every power `g` is at most
`17`, or odd with `5 * s(g) ≤ 3 * g`, or even with `10 * s(g) ≤ 9 * g`, the orbit is eventually
periodic. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ∃ a g : ℕ, (g ≤ 17 ∨
            (g % 2 = 1 ∧ 5 * ∑ e ∈ g.properDivisors, e ≤ 3 * g) ∨
            (g % 2 = 0 ∧ 10 * ∑ e ∈ g.properDivisors, e ≤ 9 * g)) ∧
          (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-- What is left of the core. -/
def H4 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∀ K g : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n ≠ a ^ g) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          18 ≤ g ∧ (g % 2 = 1 ∧ 3 * g < 5 * ∑ e ∈ g.properDivisors, e ∨
            g % 2 = 0 ∧ 9 * g < 10 * ∑ e ∈ g.properDivisors, e)) →
      (∀ (K r : ℕ) (g : ℕ → ℕ), 0 < r → (∀ k : ℕ, g (k + r) = g k) →
        (∀ k : ℕ, K ≤ k → ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g k) →
        (∏ i ∈ Finset.range r, g i) ∣ ∏ i ∈ Finset.range r, ∑ e ∈ (g i).properDivisors, e) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          ∀ q : ℕ, q.Prime → q ∣ g → q ∣ a) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_306499_R1.H4 := by
  intro h1 h2 h3 h4 f hF n hn hns _
  by_cases hp : ∃ (K r : ℕ) (g : ℕ → ℕ), 0 < r ∧ (∀ k : ℕ, g (k + r) = g k) ∧
      (∀ k : ℕ, K ≤ k → ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g k) ∧
      ¬ (∏ i ∈ Finset.range r, g i) ∣ ∏ i ∈ Finset.range r, ∑ e ∈ (g i).properDivisors, e
  · exact h1 f hF n hn hp
  by_cases hd : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ a g q : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g ∧
        q.Prime ∧ q ∣ g ∧ ¬ q ∣ a
  · exact h2 f hF n hn hd
  by_cases hs : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ a g : ℕ, (g ≤ 17 ∨
          (g % 2 = 1 ∧ 5 * ∑ e ∈ g.properDivisors, e ≤ 3 * g) ∨
          (g % 2 = 0 ∧ 10 * ∑ e ∈ g.properDivisors, e ≤ 9 * g)) ∧
        (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g
  · exact h3 f hF n hn hs
  refine h4 f hF n hn hns ?_ ?_ ?_
  · intro K
    by_contra hK
    apply hs
    refine ⟨K, fun k hk => ?_⟩
    by_contra hk2
    apply hK
    refine ⟨k, hk, fun a g ha he => ?_⟩
    by_contra hg
    refine hk2 ⟨a, g, ?_, ha, he⟩
    by_contra hcl
    exact hg ⟨by omega, by omega⟩
  · intro K r g hr hper hfol
    by_contra hdv
    exact hp ⟨K, r, g, hr, hper, hfol, hdv⟩
  · intro K
    by_contra hK
    apply hd
    refine ⟨K, fun k hk => ?_⟩
    by_contra hk2
    apply hK
    refine ⟨k, hk, fun a g ha he q hq hqg => ?_⟩
    by_contra hqa
    exact hk2 ⟨a, g, q, ha, he, hq, hqg, hqa⟩

end OMA.R_mo_306499_R1_H4_R1
