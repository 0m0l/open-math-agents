import Mathlib

/-!
# MathOverflow 316562: Rough classification of segment metrics

Source: https://mathoverflow.net/questions/316562
Credit: @YevhenDiachenko0

`D(I)` is the set of metrics on `I = [0,1]` inducing the usual topology; a subset `M ⊆ D(I)` is
minorizing if for every `d' ∈ D(I)` there are `d ∈ M` and `C > 0` with `d ≤ C d'`. The focused
question of the post: is the set of metrics conjugate to the Euclidean metric by a homeomorphism,
i.e. `d(x, y) = |h x - h y|` for a self-homeomorphism `h` of `I`, minorizing?

Conventions: `I` is `unitInterval`; a metric is a function `d : I → I → ℝ` with
`d x y = 0 ↔ x = y`, symmetry and the triangle inequality; "induces the usual topology" is
stated pointwise by the two epsilon-delta conditions (the identity is continuous in both
directions between the Euclidean distance and `d`).
-/

namespace OMA.S_mo_316562

theorem main :
    ∀ d : unitInterval → unitInterval → ℝ,
      (∀ x y, d x y = 0 ↔ x = y) → (∀ x y, d x y = d y x) →
      (∀ x y z, d x z ≤ d x y + d y z) →
      (∀ x : unitInterval, ∀ ε > 0, ∃ δ > 0, ∀ y : unitInterval,
        |(x : ℝ) - y| < δ → d x y < ε) →
      (∀ x : unitInterval, ∀ ε > 0, ∃ δ > 0, ∀ y : unitInterval,
        d x y < δ → |(x : ℝ) - y| < ε) →
      ∃ h : unitInterval ≃ₜ unitInterval, ∃ C : ℝ, 0 < C ∧
        ∀ x y, |(h x : ℝ) - h y| ≤ C * d x y := by
  sorry

end OMA.S_mo_316562
