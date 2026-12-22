import Mathlib

/-!
# A possible generalization of the Borsuk–Ulam theorem via actions of symmetric groups

Source: https://mathoverflow.net/questions/184814
Credit: @TannerHurst

The question (MathOverflow 184814, asked in 2014) lets the symmetric group `S_m` act continuously
(but otherwise arbitrarily) on the sphere `S^n`, with `n ≥ m - 1`, takes a continuous map
`f : S^n → ℝ^n`, and asks whether there is always a point `x₀ ∈ S^n` with
`∫_{S_m} sgn(g) f(g · x₀) dμ = 0`, where `μ` is the counting Haar measure; in other words, the sum
of `f(g · x₀)` over the even permutations `g` equals the sum over the odd ones. The case `m = 2` is
the Borsuk–Ulam theorem for involutions, as the asker notes.

What is stated: the answer YES, for every `m ≥ 2` and every `n ≥ m - 1`. Reason (not part of the
formal statement): put `Φ(x) = ∑_g sgn(g) f(g · x)`, so that `Φ(h · x) = sgn(h) Φ(x)`. Take a
transposition `τ`. If `τ` fixes a point, `Φ` vanishes there. Otherwise `τ` acts as a fixed-point
free involution of `S^n`, and the Borsuk–Ulam theorem for arbitrary free involutions of spheres
(C.-T. Yang, 1954; D. G. Bourgin) gives a point with `Φ(x) = Φ(τ · x) = -Φ(x)`. This argument
does not use `n ≥ m - 1`, which is kept because the question assumes it.

Conventions:
* `S^n` is the unit sphere of `ℝ^{n+1} = EuclideanSpace ℝ (Fin (n + 1))`, and `ℝ^n` is
  `EuclideanSpace ℝ (Fin n)`.
* A continuous action of `S_m = Equiv.Perm (Fin m)` on `S^n` is a group homomorphism `ρ` into the
  group of homeomorphisms of `S^n`; `g · x` is `ρ g x`.
* The integral against the counting measure on the finite group `S_m` is the finite sum, and
  `sgn` is `Equiv.Perm.sign`, so the condition reads `∑ g, sgn(g) • f (ρ g x₀) = 0`. (The question
  writes `A_n` for the even permutations; it means `A_m`.)
* `m ≥ 2` is assumed: for `m = 1` the group is trivial, the sum is `f(x₀)`, and the claim fails
  for any `f` without zeros (the question's motivating case is `m = 2`).
-/

namespace OMA.S_mo_184814

/-- For every continuous action `ρ` of `S_m` (`m ≥ 2`) on `S^n` (`n ≥ m - 1`) and every
continuous `f : S^n → ℝ^n` there is `x₀` with `∑_{g ∈ S_m} sgn(g) f(g · x₀) = 0`. -/
theorem main : ∀ (m n : ℕ), 2 ≤ m → m - 1 ≤ n →
    ∀ (ρ : Equiv.Perm (Fin m) →* (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanSpace ℝ (Fin n)),
      Continuous f →
      ∃ x₀, ∑ g : Equiv.Perm (Fin m), (Equiv.Perm.sign g : ℤ) • f (ρ g x₀) = 0 := by
  sorry

end OMA.S_mo_184814
