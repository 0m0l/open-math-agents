import OMAReductions.R_mo_306499_R1_H4_R1

-- Reduction mo-306499.R1.H4.R1.H4.R1 of step mo-306499.R1.H4.R1.H4
-- Credit: @StefanSpengler

/-!
# The core of the exp-divisor game: runaway orbits need roots with unbounded exponents

The step is the core left by `mo-306499.R1.H4.R1`. Write each member of the orbit as `a ^ g`
with `a` not a perfect power (the root) and `g` the power. This file removes three more regimes.

* `H1` (bounded root exponents): suppose that eventually every root has all its prime exponents
  at most `B`. Let `x` be the exponent vector of the root and `c_q = τ(g) * v_q(g) / 2` the
  exponent of `q` in the product of the divisors of `g`. The next member is `P(g) * a ^ s'`, so
  the next power `g'` divides every exponent `c_q + s' * x_q` and hence every minor
  `x_r * c_q - x_q * c_r`. If `g` is not a power of `a` some minor is not zero, so
  `g' ≤ B * τ(g) * (v_q(g) + v_r(g)) / 2 ≤ g / 2 + C`. If `g` is a power of `a`, then
  `g' < τ(g) * g`, the next step is not of this kind (by the argument of `H2`), and the two
  steps together give `g'' ≤ g / 2 + C'`. The powers stay bounded, new primes can only come
  from the powers, so the roots stay bounded as well and the orbit repeats.
* `H2` (the power is a power of the root, twice in a row): if two consecutive members are
  `a ^ (a ^ h)` and `a' ^ (a' ^ h')`, then `a' = a` and `2 * a ^ h' = h * τ(a ^ h) + 2 * S`,
  `S` being the sum of the proper divisors of `a ^ h` above `h`. Since `σ(a ^ h) ≤ a * a ^ h`
  and `h * τ(a ^ h) < 2 * a ^ h` this gives `h' ≤ h`; and `S ≥ a ^ (h - 1)` gives `h' ≥ h`
  except when the second member is `a` itself. So the orbit sits at a fixed point or runs
  into `1`.
* `H3` (powers of two, mixed with powers that shrink): suppose that eventually every power is a
  power of two, or `12`, or odd with `5 * s(g) ≤ 3 * g`, or even with `10 * s(g) ≤ 9 * g`
  (`s` is the sum of the proper divisors). Powers of two are the powers for which the size
  argument of `mo-306499.R1.H4.R1.H3` gives nothing, since `s(g) / g` tends to `1`. Roots all
  equal to `2` would give a power of the root twice in a row, so from some point on the root
  has an odd prime `r`, and it keeps it. Weigh the logarithm of a member by `70` if its power is
  odd and by `100` if it is even. Every step shrinks this size by one percent up to a constant,
  except a power of two `2 ^ j` followed by an even power. At such a step the size grows by at
  most `100 * j ^ 2`, nothing overlaps, and the exponent of `r` is multiplied by the odd number
  `2 ^ j - 1` and divided by the even next power, so its `2`-adic valuation drops. That
  valuation is at most the logarithm of the size, so a potential (size plus a multiple of the
  valuation) stays bounded, and a bounded orbit repeats.
* `H4` (what is left): on top of the conditions of `mo-306499.R1.H4.R1.H4`, for every bound `B`
  infinitely many members have a root with a prime exponent above `B`, the power is never a
  power of the root twice in a row, and infinitely often the power is outside the set of `H3`.

`main` is the case split.
-/

namespace OMA.R_mo_306499_R1_H4_R1_H4_R1

/-- Bounded root exponents: if eventually every root has all prime exponents at most `B`, the
orbit is eventually periodic. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∃ K B : ℕ, ∀ k : ℕ, K ≤ k →
        ∃ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g ∧
          ∀ p : ℕ, a.factorization p ≤ B) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-- Twice in a row: if two consecutive members are `a ^ (a ^ h)` and `a' ^ (a' ^ h')` with `a`,
`a'` not perfect powers, the orbit is eventually periodic. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∃ k a h a' h' : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ (∀ b j : ℕ, b ^ j = a' → j = 1) ∧
        f^[k] n = a ^ (a ^ h) ∧ f^[k + 1] n = a' ^ (a' ^ h')) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-- Powers of two mixed with shrinking powers: if eventually every power is a power of two, or
`12`, or odd with `5 * s(g) ≤ 3 * g`, or even with `10 * s(g) ≤ 9 * g`, the orbit is eventually
periodic. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ∃ a g : ℕ, ((∃ j : ℕ, g = 2 ^ j) ∨ g = 12 ∨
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
      (∀ K B : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          ∃ p : ℕ, B < a.factorization p) →
      (∀ k a h a' h' : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → (∀ b j : ℕ, b ^ j = a' → j = 1) →
        f^[k] n = a ^ (a ^ h) → f^[k + 1] n ≠ a' ^ (a' ^ h')) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          (∀ j : ℕ, g ≠ 2 ^ j) ∧ g ≠ 12 ∧
            (g % 2 = 1 → 3 * g < 5 * ∑ e ∈ g.properDivisors, e) ∧
            (g % 2 = 0 → 9 * g < 10 * ∑ e ∈ g.properDivisors, e)) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_306499_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 f hF n hn c1 c2 c3 c4
  by_cases hb : ∃ K B : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g ∧
        ∀ p : ℕ, a.factorization p ≤ B
  · exact h1 f hF n hn hb
  by_cases ht : ∃ k a h a' h' : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧
      (∀ b j : ℕ, b ^ j = a' → j = 1) ∧
      f^[k] n = a ^ (a ^ h) ∧ f^[k + 1] n = a' ^ (a' ^ h')
  · exact h2 f hF n hn ht
  by_cases hp2 : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ a g : ℕ, ((∃ j : ℕ, g = 2 ^ j) ∨ g = 12 ∨
          (g % 2 = 1 ∧ 5 * ∑ e ∈ g.properDivisors, e ≤ 3 * g) ∨
          (g % 2 = 0 ∧ 10 * ∑ e ∈ g.properDivisors, e ≤ 9 * g)) ∧
        (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g
  · exact h3 f hF n hn hp2
  refine h4 f hF n hn c1 c2 c3 c4 ?_ ?_ ?_
  · intro K B
    by_contra hK
    apply hb
    refine ⟨K, B, fun k hk => ?_⟩
    by_contra hk2
    apply hK
    refine ⟨k, hk, fun a g ha he => ?_⟩
    by_contra hcl
    apply hk2
    refine ⟨a, g, ha, he, fun p => ?_⟩
    by_contra hp
    exact hcl ⟨p, by omega⟩
  · intro k a h a' h' ha ha' he he'
    exact ht ⟨k, a, h, a', h', ha, ha', he, he'⟩
  · intro K
    by_contra hK
    apply hp2
    refine ⟨K, fun k hk => ?_⟩
    by_contra hk2
    apply hK
    refine ⟨k, hk, fun a g ha he => ?_⟩
    refine ⟨fun j hj => hk2 ⟨a, g, Or.inl ⟨j, hj⟩, ha, he⟩,
      fun h12 => hk2 ⟨a, g, Or.inr (Or.inl h12), ha, he⟩, fun hodd => ?_, fun heven => ?_⟩
    · by_contra hlt
      exact hk2 ⟨a, g, Or.inr (Or.inr (Or.inl ⟨hodd, by omega⟩)), ha, he⟩
    · by_contra hlt
      exact hk2 ⟨a, g, Or.inr (Or.inr (Or.inr ⟨heven, by omega⟩)), ha, he⟩

end OMA.R_mo_306499_R1_H4_R1_H4_R1
