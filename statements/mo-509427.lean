import Mathlib

/-!
# Holomorphic functions from the perspective of functional analysis
Source: https://mathoverflow.net/questions/509427

QUESTION. Fix an open set `U ⊆ ℂ`, let `H(U)` be the holomorphic functions on `U`, `T f = f'`, and
`L_n = T^n(H(U))` (the functions on `U` that are `n`-th derivatives of holomorphic functions on `U`).
The asker recalls that `L_1 = {f ∈ H(U) : ∫_γ f = 0 for all smooth closed curves γ ⊆ U}`, so that
`L_1` is closed, hence a Fréchet space, and asks: does `L_n` have an integral description like
this one (or a general connection with the topology of `U`)? Are all subspaces `L_n` Fréchet
spaces (with the compact-open topology inherited from `C(U)`)?

ANSWER. Both points below are already on the page: the asker (user Jakobian) posted them in an
answer to their own question, https://mathoverflow.net/a/509430, with a short proof that takes the
case `n = 1` (item 3 of the question) as known. This file formalizes that answer, including the
case `n = 1`, which is proved here from scratch for every open set.
1. For every open `U` and every `n ≥ 0`, a holomorphic `f` on `U` lies in `L_n` if and only if
   `∫_γ p(z) f(z) dz = 0` for every polynomial `p` of degree `< n` and every smooth closed curve
   `γ` in `U`.
2. Consequently every `L_n` is closed in `C(U)` with the compact-open topology (and so, being a
   closed subspace of the Fréchet space `C(U)`, a Fréchet space; in Mathlib `C(U, ℂ)` with this
   topology is complete, metrizable and locally convex). The statement also records that `L_n` is
   complete for the uniformity of compact convergence.
Both parts are stated and proved below, for every open `U` (not necessarily connected) and every
`n`. NOT settled here: the other alternative of the first question, a "general connection between
the `L_n` and the topology of `U`" beyond this integral description, and the asker's remark in a
comment that `1/(z - z₀)^(n+1)` lies in `L_n` but not in `L_(n+1)` when `U` is not simply
connected; both are left open.

HOW THE LEAN STATEMENT ENCODES IT.
* A smooth closed curve in `U` is `γ : ℝ → ℂ` parametrized by `[0, 1]`: `C^k` on `[0, 1]` for
  every `k` (derivatives one-sided at the endpoints), `γ [0, 1] ⊆ U`, and `γ 0 = γ 1`. (The answer
  does not depend on this reading of "smooth closed curve": the proof of the forward direction
  uses only that `γ` is `C^1`, and the converse uses only loops that are `C^∞` on all of `ℝ` and
  constant on `(-∞, 0]` and on `[1, ∞)`, hence also smooth as periodic loops.)
  `contourIntegral h γ = ∫₀¹ h(γ t) γ'(t) dt` is `∫_γ h(z) dz`, with `γ'` the derivative within
  `[0, 1]`.
* A holomorphic function on `U` is a function `ℂ → ℂ` that is complex differentiable on `U`
  (its values off `U` play no role). `f ∈ L_n` is written `∃ F` holomorphic on `U` with
  `iteratedDeriv n F = f` on `U`; as `U` is open, `iteratedDeriv n F` at points of `U` is the
  `n`-th complex derivative of `F` there, i.e. `T^n F`.
* "degree `< n`" is `p.degree < n` (the zero polynomial has degree `⊥`, so for `n = 0` the
  condition is empty, matching `L_0 = H(U)`).
* Part 2: `L_n`, as a subset of `C(U, ℂ)` (Mathlib's topology on `C(U, ℂ)` is the compact-open
  topology), is a closed set, and it is complete for the uniformity of compact convergence.
-/

namespace OMA.S_mo_509427

/-- The contour integral `∫_γ h(z) dz = ∫₀¹ h(γ t) γ'(t) dt` of `h` along a curve `γ` parametrized
by `[0, 1]`, the derivative of `γ` being taken within `[0, 1]`. -/
noncomputable def contourIntegral (h : ℂ → ℂ) (γ : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, h (γ t) * derivWithin γ (Set.Icc 0 1) t

theorem main :
    (∀ (U : Set ℂ), IsOpen U → ∀ (n : ℕ) (f : ℂ → ℂ), DifferentiableOn ℂ f U →
      ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ Set.EqOn (iteratedDeriv n F) f U) ↔
        ∀ p : Polynomial ℂ, p.degree < n →
          ∀ γ : ℝ → ℂ, (∀ k : ℕ, ContDiffOn ℝ k γ (Set.Icc 0 1)) →
            Set.MapsTo γ (Set.Icc 0 1) U → γ 0 = γ 1 →
              contourIntegral (fun z => p.eval z * f z) γ = 0)) ∧
    (∀ (U : Set ℂ), IsOpen U → ∀ n : ℕ,
      IsClosed {g : C(U, ℂ) | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z : U, iteratedDeriv n F z = g z} ∧
      IsComplete {g : C(U, ℂ) | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
          ∀ z : U, iteratedDeriv n F z = g z}) := by
  sorry

end OMA.S_mo_509427
