import Mathlib

open scoped Manifold ContDiff

namespace OMA.S_mo_210067

noncomputable section

universe u v

/-- The three arrows of the finite diagram are the identity and these translations
with parameters 1 and √2. -/
def translate (r : ℝ) (z : ℂ) : ℂ := z + (r : ℂ)

/-- A cocone is determined by its map out of the common codomain of the three arrows. -/
def Equalizes {Y : Type u} (f : ℂ → Y) : Prop :=
  ∀ z, f (translate 1 z) = f z ∧ f (translate (Real.sqrt 2) z) = f z

/-- The two complex lines with three parallel arrows have the real line as
their smooth colimit. No complex manifold structure on the colimit's underlying
real line makes the colimit map holomorphic. -/
theorem main :
    (∀ r : ℝ, ContMDiff (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) ω (translate r)) ∧
    ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ)) ∞ Complex.im ∧ Equalizes Complex.im ∧
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Y : Type v) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] (f : ℂ → Y),
      ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, E)) ∞ f → Equalizes f →
      ∃! g : ℝ → Y, ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ g ∧ f = g ∘ Complex.im) ∧
    (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold (𝓘(ℂ, E)) 1 Y]
      (e : ℝ ≃ₜ Y), ¬ ContMDiff (𝓘(ℂ, ℂ)) (𝓘(ℂ, E)) 1 (e ∘ Complex.im)) := by
  sorry

end

end OMA.S_mo_210067
