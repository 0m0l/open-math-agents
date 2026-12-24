import Mathlib

/-!
# Pullback on the lisse-étale site under a smooth morphism

Source: https://mathoverflow.net/questions/464815

Let a smooth morphism f : 𝒳 → 𝒴 of Artin stacks and a coherent 𝒪_𝒴-module ℱ
be given. For a smooth chart v : V → 𝒳, the restriction of f*ℱ to the scheme V is
naturally isomorphic, as an 𝒪_V-module, to ℱ_(f ∘ v). The source prints 𝒳 as the
base of ℱ, but both f*ℱ and ℱ_(f ∘ v) require ℱ on 𝒴.

The formulation starts with the induced map on lisse-étale sites, whose existence
is a premise in the question. It uses the continuous and cocontinuous functor
from the source site to the target site (Stacks Project, Tag 0GR1). The map of
structure sheaves is invertible because a chart has the same underlying scheme
on both sites. A chart is used via its functor from the Zariski opens of its
scheme to the lisse-étale site, with the induced structure sheaf identification.
This gives restrictions as sheaves of modules on the actual scheme V.
The composite f ∘ v is a smooth chart, whether or not it is surjective.
-/

namespace OMA.S_mo_464815

open CategoryTheory AlgebraicGeometry Limits
open TopologicalSpace

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The restriction associated to a smooth scheme chart of a ringed lisse-étale site. -/
structure Chart (R : Sheaf J RingCat.{u}) (V : Scheme.{u}) where
  opens : V.Opens ⥤ C
  continuous : opens.IsContinuous (Opens.grothendieckTopology V) J
  rings : letI := continuous
    V.ringCatSheaf ≅
    (opens.sheafPushforwardContinuous RingCat (Opens.grothendieckTopology V) J).obj R

instance {R : Sheaf J RingCat.{u}} {V : Scheme.{u}} (v : Chart R V) :
    v.opens.IsContinuous (Opens.grothendieckTopology V) J := v.continuous

/-- Restrict a module sheaf to the scheme of the chart. -/
noncomputable def restrict {R : Sheaf J RingCat.{u}} {V : Scheme.{u}} (v : Chart R V) :
    SheafOfModules.{u} R ⥤ SheafOfModules.{u} V.ringCatSheaf :=
  SheafOfModules.pushforward v.rings.hom

variable {R : Sheaf J RingCat.{u}} {S : Sheaf K RingCat.{u}}
  (f : C ⥤ D) [f.IsContinuous J K]

/-- The chart obtained by postcomposing with the smooth morphism. -/
noncomputable def compositeChart {V : Scheme.{u}} (v : Chart R V)
    (φ : R ≅ (f.sheafPushforwardContinuous RingCat J K).obj S) :
    Chart S V where
  opens := v.opens ⋙ f
  continuous := Functor.isContinuous_comp _ _ _ J _
  rings := v.rings ≪≫
    (v.opens.sheafPushforwardContinuous RingCat _ J).mapIso φ

/-- Inverse image of a module sheaf for a cocontinuous site functor with invertible
structure ring map. Inverse image is sheafification of presheaf restriction.
Transport of scalars along the ring isomorphism gives the module structure. -/
noncomputable def pullback
    (φ : R ≅ (f.sheafPushforwardContinuous RingCat J K).obj S) :
    SheafOfModules.{u} S ⥤ SheafOfModules.{u} R :=
  SheafOfModules.forget S ⋙ PresheafOfModules.pushforward φ.hom.hom ⋙
    PresheafOfModules.sheafification (𝟙 R.obj)

/-- Coherence on a scheme, using finite type and finite type of kernels of
maps from finite free sheaves on open subsets. -/
def CoherentOnScheme {V : Scheme.{u}} (M : SheafOfModules.{u} V.ringCatSheaf) : Prop :=
  M.IsFiniteType ∧
    ∀ (U : V.Opens) (n : ℕ)
      (g : SheafOfModules.free (R := V.ringCatSheaf.over U) (ULift.{u} (Fin n)) ⟶ M.over U),
      (kernel g).IsFiniteType

theorem main : ∀ [f.IsCocontinuous J K]
    (φ : R ≅ (f.sheafPushforwardContinuous RingCat J K).obj S)
    {V : Scheme.{u}} (v : Chart R V) (F : SheafOfModules.{u} S)
    (_ : CoherentOnScheme ((restrict (compositeChart f v φ)).obj F)),
    Nonempty ((restrict v).obj ((pullback f φ).obj F) ≅
      (restrict (compositeChart f v φ)).obj F) ∧
    CoherentOnScheme ((restrict v).obj ((pullback f φ).obj F)) := by
  sorry

end OMA.S_mo_464815
