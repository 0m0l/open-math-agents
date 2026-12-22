import Mathlib

/-!
# Is the circle a topological fractal with two witnessing maps?

Source: https://mathoverflow.net/questions/488999
Credit: @petepp2

Let `𝕊` be the unit circle. Do there exist two continuous maps `f₁, f₂ : 𝕊 → 𝕊` such that
- `𝕊 = f₁(𝕊) ∪ f₂(𝕊)`, and
- for every `ε > 0` there is `n` such that every composition `f_{i₁} ∘ ⋯ ∘ f_{iₙ}` has image of
  diameter `< ε`?

Three maps are easily enough. An answer proposes two explicit maps backed only by computer
experiments, so the question is open as far as we know. We state the positive answer. The circle
carries the metric of `ℂ`.
-/

namespace OMA.S_mo_488999

/-- The composition `f (w 0) ∘ f (w 1) ∘ ⋯ ∘ f (w (n-1))`. -/
def comp {n : ℕ} (f : Fin 2 → Circle → Circle) (w : Fin n → Fin 2) : Circle → Circle :=
  (List.ofFn fun j => f (w j)).foldr (· ∘ ·) id

/-- MathOverflow 488999: two continuous self-maps of the circle witness that it is a topological
fractal. -/
theorem main : ∃ f : Fin 2 → Circle → Circle, (∀ i, Continuous (f i)) ∧
    Set.range (f 0) ∪ Set.range (f 1) = Set.univ ∧
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ w : Fin n → Fin 2, Metric.diam (Set.range (comp f w)) < ε := by
  sorry

end OMA.S_mo_488999
