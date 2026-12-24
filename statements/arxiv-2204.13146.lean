import Mathlib

/-!
# The last differential of the two-variable monodromy complex

Sheldon Katz and Washington Taylor, *Dimensional Reduction of B-Fields in F-theory*,
Section 2.4, equation (11) and the surjectivity assertion following it.
https://arxiv.org/abs/2204.13146

For two commuting nilpotent logarithms of monodromy on a complex vector space,
the maps in the displayed sequence form a complex. Its final differential, from
the direct sum of the two images to the image of the product, is surjective.
-/

namespace OMA.S_arxiv_2204_13146

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def firstDifferential (N₁ N₂ : Module.End ℂ V) :
    V →ₗ[ℂ] (LinearMap.range N₁ × LinearMap.range N₂) :=
  N₁.rangeRestrict.prod N₂.rangeRestrict

def secondDifferential (N₁ N₂ : Module.End ℂ V) (h : Commute N₁ N₂) :
    (LinearMap.range N₁ × LinearMap.range N₂) →ₗ[ℂ] LinearMap.range (N₁ * N₂) :=
  (((N₂.comp (LinearMap.range N₁).subtype).comp (LinearMap.fst ℂ _ _)) -
    ((N₁.comp (LinearMap.range N₂).subtype).comp (LinearMap.snd ℂ _ _))).codRestrict _
    fun x => by
      obtain ⟨a, ha⟩ := x.1.property
      obtain ⟨b, hb⟩ := x.2.property
      refine ⟨a - b, ?_⟩
      change (N₁ * N₂) (a - b) = N₂ x.1 - N₁ x.2
      rw [map_sub, ← ha, ← hb]
      exact congrArg (fun v => v - N₁ (N₂ b)) (DFunLike.congr_fun h.eq a)

theorem main :
    ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (N₁ N₂ : Module.End ℂ V) (h : Commute N₁ N₂),
      IsNilpotent N₁ → IsNilpotent N₂ →
      (secondDifferential N₁ N₂ h).comp (firstDifferential N₁ N₂) = 0 ∧
        Function.Surjective (secondDifferential N₁ N₂ h) := by
  sorry

end OMA.S_arxiv_2204_13146
