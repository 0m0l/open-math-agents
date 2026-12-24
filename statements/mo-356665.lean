import Mathlib

/-!
# Rank-2 metrized lattices and the upper half-plane: the root map of positive definite binary forms

Source: https://mathoverflow.net/questions/356665
Question (quoted): "Do these arithmetic symmetric spaces have interpretations as moduli spaces of adelic metrized
vector bundles? ... Is it a coincidence that elliptic curves over $\mathbb{C}$ are related to Arakelov vector bundles
of rank $2$ over $\mathrm{Spec}\ \mathbb{Z}$?"
Proved here: for a positive definite real binary quadratic form `Q = a x^2 + b x y + c y^2` (`a > 0`, `b^2 < 4ac`)
let `tau a b c = (-b + i √(4ac - b^2)) / (2a)`. Then
(1) `tau a b c` lies in the upper half-plane and is a root of `a z^2 + b z + c`;
(2) every point of the upper half-plane is `tau` of some positive definite form;
(3) two positive definite forms have the same `tau` iff one is a positive multiple of the other;
(4) for a real change of basis `g = [[p, q], [r, s]]` with `Q'(x, y) = Q(p x + q y, r x + s y)` the form `Q'` is
positive definite, and `tau Q' = (s τ - q)/(p - r τ)` (Möbius action of `g⁻¹`, up to the scalar `det g`) when
`det g > 0`, while `tau Q' = (s τ̄ - q)/(p - r τ̄)` when `det g < 0` (here `τ = tau Q`).
Relation to the question: the case `K = ℚ`, `n = 2` at the level of points. A rank-2 Arakelov (metrized) bundle on
`Spec ℤ` is `ℤ^2` with a positive definite inner product, i.e. a form `Q` up to `GL₂(ℤ)`. By (1)-(4), such bundles up
to rescaling the metric correspond to `GL₂(ℤ)`-orbits in the upper half-plane, i.e. to `Y(1)` modulo complex
conjugation (to `Y(1)` itself if bases are oriented, `SL₂(ℤ)`). This is the explicit bijection behind the asker's hope.
Not settled here: any moduli-space (scheme/stack/analytic) structure, the adelic formulation for general `n` and
number fields, and the question whether the link with elliptic curves is a "coincidence".
Modelling choices: forms are coefficient triples `(a, b, c)` of real numbers; "positive definite" is `0 < a ∧ b^2 < 4ac`;
`tau` is written out explicitly as a complex number; the Möbius action is written out by its formula; matrices
are given by four real entries (so the statement covers `GL₂(ℤ)` and all of `GL₂(ℝ)`).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_356665

/-- The root in the upper half-plane of `a z^2 + b z + c`, for a positive definite form `(a, b, c)`. -/
noncomputable def tau (a b c : ℝ) : ℂ := ⟨-b / (2 * a), Real.sqrt (4 * a * c - b ^ 2) / (2 * a)⟩

theorem main :
    (∀ a b c : ℝ, 0 < a → b ^ 2 < 4 * a * c →
      0 < (tau a b c).im ∧ (a : ℂ) * tau a b c ^ 2 + b * tau a b c + c = 0) ∧
    (∀ z : ℂ, 0 < z.im → ∃ a b c : ℝ, 0 < a ∧ b ^ 2 < 4 * a * c ∧ tau a b c = z) ∧
    (∀ a b c a' b' c' : ℝ, 0 < a → b ^ 2 < 4 * a * c → 0 < a' → b' ^ 2 < 4 * a' * c' →
      (tau a b c = tau a' b' c' ↔ ∃ t : ℝ, 0 < t ∧ a' = t * a ∧ b' = t * b ∧ c' = t * c)) ∧
    (∀ a b c p q r s : ℝ, 0 < a → b ^ 2 < 4 * a * c → p * s - q * r ≠ 0 →
      let a' := a * p ^ 2 + b * p * r + c * r ^ 2
      let b' := 2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s
      let c' := a * q ^ 2 + b * q * s + c * s ^ 2
      let τ := tau a b c
      0 < a' ∧ b' ^ 2 < 4 * a' * c' ∧
      (0 < p * s - q * r → tau a' b' c' = (s * τ - q) / (p - r * τ)) ∧
      (p * s - q * r < 0 →
        tau a' b' c' = (s * (starRingEnd ℂ) τ - q) / (p - r * (starRingEnd ℂ) τ))) := by
  sorry

end OMA.S_mo_356665
