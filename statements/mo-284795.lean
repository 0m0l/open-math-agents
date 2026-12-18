import Mathlib

/-!
# A continuous function on a subvariety, holomorphic on the smooth part, need not be a local restriction
Source: https://mathoverflow.net/questions/284795
The asker asks whether a function `f : X → ℂ` on a subvariety `X ⊆ ℂⁿ`, continuous and holomorphic on
the smooth part of `X`, is locally the restriction of a holomorphic function on an open set of `ℂⁿ`;
and, if not, whether it is so when `X` is locally irreducible.
Claim: no, even for the (irreducible, locally irreducible) cusp `X = {y² = x³} ⊆ ℂ²`. There is
`f` continuous on `X`, locally the restriction of a holomorphic function near every point of `X`
other than the singular point `0` (which is the whole smooth part), but not near `0`
(`f(t², t³) = t`, while any holomorphic `F` has `(F ∘ (t², t³))'(0) = 0`).
Both questions are thus answered negatively (the true statement needs normality).
-/

namespace OMA.S_mo_284795

theorem main : ∃ f : ℂ × ℂ → ℂ,
    ContinuousOn f {p : ℂ × ℂ | p.2 ^ 2 = p.1 ^ 3} ∧
    (∀ p ∈ {p : ℂ × ℂ | p.2 ^ 2 = p.1 ^ 3}, p ≠ 0 →
      ∃ U : Set (ℂ × ℂ), IsOpen U ∧ p ∈ U ∧ ∃ G : ℂ × ℂ → ℂ, DifferentiableOn ℂ G U ∧
        ∀ q ∈ U ∩ {p : ℂ × ℂ | p.2 ^ 2 = p.1 ^ 3}, f q = G q) ∧
    ¬ ∃ U : Set (ℂ × ℂ), IsOpen U ∧ (0 : ℂ × ℂ) ∈ U ∧ ∃ F : ℂ × ℂ → ℂ, DifferentiableOn ℂ F U ∧
        ∀ q ∈ U ∩ {p : ℂ × ℂ | p.2 ^ 2 = p.1 ^ 3}, f q = F q := by
  sorry

end OMA.S_mo_284795
