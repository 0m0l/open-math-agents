import Mathlib

/-!
# Floating-body homothety conjecture for centrally symmetric convex bodies

Source: https://arxiv.org/abs/2612.31613 (Section 1: the homothety conjecture of Schütt and Werner,
for centrally symmetric bodies, as stated on https://lefttosolve.com/p/floating-body-homothety-conjecture)

Let `K ⊂ ℝⁿ` be a centrally symmetric convex body and let `|·|` denote `n`-dimensional Lebesgue
measure. For `0 < t < |K|/2` the convex floating body of `K` is
`K_t = ⋂ {H⁺ : H is a hyperplane and |K ∩ H⁻| ≤ t}`, where `H⁺` and `H⁻` are the two closed
half-spaces determined by `H`. Equivalently, `K_t` is the intersection of all closed half-spaces
whose complementary side cuts off from `K` volume at most `t`. (The paper writes this as
`K_t = ⋂_{u ∈ Sⁿ⁻¹} {x : x · u ≤ a(t, u)}`, where `a(t, u)` is the unique number with
`|K ∩ {x : x · u ≥ a(t, u)}| = t`; it is the same set.)

Conjecture: if there exist `t` with `0 < t < |K|/2`, a scalar `λ > 0` and a vector `x ∈ ℝⁿ` such
that `K_t = x + λK`, then `K` is an ellipsoid, that is, an affine image of the Euclidean unit ball.

Every ellipsoid is homothetic to each of its floating bodies in this range. The paper proves the
conjecture for centrally symmetric bodies of revolution in `ℝⁿ`, `n ≥ 3`, and for centrally
symmetric planar bodies with a reflection axis; it leaves the general centrally symmetric case open.

Conventions:
- `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`, with the dot product `inner ℝ`, and `|·|` is `volume`
  (Lebesgue measure). Every `n : ℕ` is allowed, as in the source; for `n ≤ 1` the conclusion holds
  trivially (a centrally symmetric convex body is then a point or a segment).
- A convex body is a compact convex set with nonempty interior: `Convex ℝ K`, `IsCompact K`,
  `(interior K).Nonempty`. Centrally symmetric means symmetric about some point `c`, not
  necessarily the origin: `2 • c - y ∈ K` for every `y ∈ K`.
- A closed half-space is `{y | inner ℝ y u ≤ a}` with `u ≠ 0` and `a : ℝ`; the complementary side is
  the closed half-space `{y | a ≤ inner ℝ y u}` with the same boundary hyperplane. All pairs
  `(u, a)` give every hyperplane `H` with both choices of `H⁺`. `floatingBody K t` is the
  intersection of the half-spaces whose complementary side meets `K` in volume at most `t`.
- `t` lives in `ENNReal`, the type of `volume`: `0 < t` and `t < volume K / 2`. As `K` is compact,
  `volume K` is finite, so `t` is a finite positive real number below `|K|/2`, as in the source.
- `x + λK` is the image of `K` under `y ↦ x + λ • y`, with `λ` written `lam` and `0 < lam`.
- An ellipsoid is `f '' Metric.closedBall 0 1` for an affine map `f` of `ℝⁿ` (the closed Euclidean
  unit ball). As `K` has nonempty interior, such an `f` is automatically invertible.
- The conjecture is stated in the affirmative, as the source conjectures it.

Not stated here: the homothety conjecture without central symmetry, for which the paper cites
planar counterexamples (its reference [1]), and the special cases the paper proves.

Credit: @cenyejinxi
-/

namespace OMA.S_floating_body_homothety_conjecture

open MeasureTheory

/-- The convex floating body `K_t` of `K ⊆ ℝⁿ`: the intersection of all closed half-spaces
`{y | inner ℝ y u ≤ a}` (`u ≠ 0`) whose complementary closed half-space `{y | a ≤ inner ℝ y u}`
cuts off from `K` a set of volume at most `t`. -/
def floatingBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (t : ENNReal) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → ∀ a : ℝ,
    volume (K ∩ {y | a ≤ inner ℝ y u}) ≤ t → inner ℝ x u ≤ a}

/-- A centrally symmetric convex body in `ℝⁿ` that is homothetic to one of its convex floating
bodies `K_t`, `0 < t < |K|/2`, is an ellipsoid. -/
theorem main : ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∃ c : EuclideanSpace ℝ (Fin n), ∀ y ∈ K, (2 : ℝ) • c - y ∈ K) →
    (∃ t : ENNReal, 0 < t ∧ t < volume K / 2 ∧
      ∃ lam : ℝ, 0 < lam ∧ ∃ x : EuclideanSpace ℝ (Fin n),
        floatingBody K t = (fun y => x + lam • y) '' K) →
    ∃ f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      K = f '' Metric.closedBall 0 1 := by
  sorry

end OMA.S_floating_body_homothety_conjecture
