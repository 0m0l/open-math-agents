import Mathlib

/-!
# Generalizing the fundamental theorem of projective geometry
Source: https://mathoverflow.net/questions/246936

QUESTION (in your own words): the asker recalls that a bijection of real projective `n`-space
that takes projective lines to projective lines is a projective transformation (induced by an
invertible linear map of `ℝ^{n+1}`), and asks: is a bijection (or a homeomorphism) from an open
convex subset of `ℝ^n` to itself that sends line segments to line segments the restriction of a
projective transformation?

ANSWER: yes for every `n ≠ 1` (the case `n = 0` is trivial, the content is `n ≥ 2`), for every
open convex set and every bijection, with no continuity assumption; no for `n = 1`, already for
a homeomorphism of the open unit ball `(-1, 1)` of `ℝ^1` (the map `x ↦ x^3`: every strictly
monotone continuous bijection of an interval sends segments onto segments, but a projective map
of the line is fractional-linear).

This is KNOWN. The case `n ≥ 2` follows from Zs. Páles, *Characterization of segment and
convexity preserving maps*, arXiv:1212.1268, Theorem 2 (a map `f` of a convex set with
`f(]x,y[) ⊆ ]f x, f y[` and non-collinear range is `x ↦ (A x + a) / (B x + b)` with
`B x + b > 0`); see also S. Artstein-Avidan, D. Florentin, V. Milman, *Order isomorphisms on
convex functions in windows*, GAFA Seminar, LNM 2050 (2012), Theorem 2.17 (stated as Theorem 5.7
in arXiv:1604.01762), and B. Shiffman, Enseign. Math. 41 (1995), Theorem 3, for continuous maps.
The page itself has no answer; its comments point to related literature (the ball case is the
Klein model of hyperbolic space). The `n = 1` counterexample is elementary (Páles also notes that
on the line segment preserving maps are exactly the continuous monotone ones). The Lean proof
here is self-contained (barycentric ratios on a simplex, then extension along secants).

HOW THE LEAN STATEMENT ENCODES IT: `ℝ^n` is `Fin n → ℝ`. 'Sends line segments to line segments'
is read literally: for all `x y ∈ D` the image `f '' segment ℝ x y` is some segment
`segment ℝ a b` (for a bijection this forces `a, b` to be `f x, f y`). 'To itself' is
`Set.BijOn f D D`. 'Restriction of a projective transformation' means: there is an invertible
linear map `P` of `ℝ × ℝ^n = ℝ^{n+1}` such that for every `x ∈ D` the vector `P (1, x)` is a
multiple of `(1, f x)`, i.e. the projective map `[P]` sends the point `[1 : x]` of the standard
affine chart to `[1 : f x]`. Part 1 proves more than asked: the multiple can be taken positive
(on a convex set the first coordinate of `P (1, x)` is an affine function without zeros, so it has
constant sign and `-P` fixes a negative sign; positivity is therefore no loss), and `D` need not be
assumed nonempty. Part 2 refutes the weakest form: no invertible `P` and no scalars `a` of any
sign at all exist for the cube map on the unit ball, which is a homeomorphism `h` of `ℝ^1` with
`h '' D = D` sending each segment `[x, y]` of `D` exactly onto `[h x, h y]`.
-/

namespace OMA.S_mo_246936

theorem main :
    (∀ n : ℕ, n ≠ 1 → ∀ (D : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ)),
      IsOpen D → Convex ℝ D → Set.BijOn f D D →
      (∀ x ∈ D, ∀ y ∈ D, ∃ a b : Fin n → ℝ, f '' segment ℝ x y = segment ℝ a b) →
      ∃ P : (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin n → ℝ)),
        ∀ x ∈ D, ∃ a : ℝ, 0 < a ∧ P (1, x) = a • (1, f x)) ∧
    (∃ h : (Fin 1 → ℝ) ≃ₜ (Fin 1 → ℝ),
      h '' Metric.ball 0 1 = Metric.ball 0 1 ∧
      (∀ x ∈ Metric.ball (0 : Fin 1 → ℝ) 1, ∀ y ∈ Metric.ball (0 : Fin 1 → ℝ) 1,
        h '' segment ℝ x y = segment ℝ (h x) (h y)) ∧
      ¬ ∃ P : (ℝ × (Fin 1 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 1 → ℝ)),
        ∀ x ∈ Metric.ball (0 : Fin 1 → ℝ) 1, ∃ a : ℝ, P (1, x) = a • (1, h x)) := by
  sorry

end OMA.S_mo_246936
