import Mathlib

namespace OMA.S_mo_157016

/-- A realization of the grounded bars in the complex plane. Bars are listed
once, with an arbitrary ordering of their endpoints. -/
def Realizes {V : Type} (bar : V → V → ℝ → Prop) (pin : V → ℂ → Prop)
    (p : V → ℂ) : Prop :=
  (∀ v z, pin v z → p v = z) ∧
  (∀ u v r, bar u v r → Complex.normSq (p u - p v) = r ^ 2)

/-- A grounded planar bar linkage draws the full unit circle during one continuous
sweep. Every point of every bar remains outside the open disk during the sweep.
The bar and pin constraints force the tracer onto the circle in every realization.
A sweep need not return the entire mechanism to its starting configuration. -/
theorem main :
    ∃ (V : Type) (_ : Finite V) (bar : V → V → ℝ → Prop)
      (pin : V → ℂ → Prop) (pen : V) (p : ℝ → V → ℂ),
      (∀ u v r, bar u v r → 0 < r) ∧
      (∃ a z, pin a z ∧ Relation.ReflTransGen
        (fun u v => ∃ r, bar u v r ∨ bar v u r) a pen) ∧
      (∀ v, Continuous fun t => p t v) ∧
      (∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        Realizes bar pin (p t) ∧
        (∀ u v r, bar u v r → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          1 ≤ Complex.normSq ((↑(1 - s) : ℂ) * p t u + (↑s : ℂ) * p t v))) ∧
      (∀ q, Realizes bar pin q → Complex.normSq (q pen) = 1) ∧
      (∀ z : ℂ, Complex.normSq z = 1 →
        ∃ t ∈ Set.Icc (-Real.pi) Real.pi, p t pen = z) := by
  sorry

end OMA.S_mo_157016
