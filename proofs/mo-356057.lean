import OMAStatements.S_mo_356057
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_356057.main := by
  refine ⟨fun C _ => ⟨(skeletonEquivalence C).symm⟩, ?_⟩
  intro C _ D _ hC hD F
  have h : ∀ d : D, F.functor.obj (F.inverse.obj d) = d := fun d => hD ⟨F.counitIso.app d⟩
  have h' : ∀ c : C, F.inverse.obj (F.functor.obj c) = c :=
    fun c => hC ⟨(F.unitIso.app c).symm⟩
  let hF := F.fullyFaithfulFunctor
  let G : D ⥤ C :=
    { obj := fun d => F.inverse.obj d
      map := fun {d d'} g => hF.preimage (eqToHom (h d) ≫ g ≫ eqToHom (h d').symm)
      map_id := fun d => hF.map_injective (by simp)
      map_comp := fun f g => hF.map_injective (by simp) }
  refine ⟨G, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun c => h' c) (fun c c' f => ?_)
    apply hF.map_injective
    simp [G, hF, eqToHom_map]
  · refine CategoryTheory.Functor.ext (fun d => h d) (fun d d' g => ?_)
    simp [G, hF]
