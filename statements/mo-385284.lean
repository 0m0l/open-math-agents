import Mathlib

namespace OMA.S_mo_385284

open CategoryTheory

/-- A groupoid homomorphism from the pair groupoid on `I` to a groupoid `G`. -/
structure PairGroupoidHom (I : Type) (G : Type) [CategoryTheory.Groupoid G] where
  obj : I → G
  map : ∀ t₁ t₀ : I, obj t₀ ⟶ obj t₁
  map_id : ∀ t : I, map t t = 𝟙 (obj t)
  map_comp : ∀ t₂ t₁ t₀ : I, map t₁ t₀ ≫ map t₂ t₁ = map t₂ t₀

/-- A path in a single source fiber of `G` based at `t₀` whose value at `t₀` is the identity. -/
structure SourceFiberPath (I : Type) (t₀ : I) (G : Type) [CategoryTheory.Groupoid G] where
  target : I → G
  path : ∀ t : I, target t₀ ⟶ target t
  path_zero : path t₀ = 𝟙 (target t₀)

/-- Restrict a pair-groupoid homomorphism `Γ` to the source-fiber path `t ↦ Γ(t, t₀)`. -/
def toPath {I : Type} (t₀ : I) {G : Type} [CategoryTheory.Groupoid G]
    (Γ : PairGroupoidHom I G) : SourceFiberPath I t₀ G where
  target := Γ.obj
  path t := Γ.map t t₀
  path_zero := Γ.map_id t₀

theorem main :
    ∀ (I : Type) (t₀ : I) (G : Type) [CategoryTheory.Groupoid G],
      Function.Bijective (fun Γ : PairGroupoidHom I G => toPath t₀ Γ) := by
  sorry

end OMA.S_mo_385284
