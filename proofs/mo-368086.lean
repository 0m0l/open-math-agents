import OMAStatements.S_mo_368086
import Mathlib

open OMA.S_mo_368086

theorem OMA.solution : type_of% @OMA.S_mo_368086.main := by
  intro X H _ R ρ
  have hOA : ∀ a : MulAut H, outerAction H (QuotientGroup.mk a) = abelianized H a := fun a => rfl
  constructor
  · rintro ⟨φ, hφ⟩
    choose s hs using fun x : X => QuotientGroup.mk_surjective (φ (PresentedGroup.of x))
    refine ⟨s, ?_, ?_⟩
    · intro x
      rw [← hOA, hs x, ← MonoidHom.comp_apply, hφ]
    · intro r hr
      have heq : (QuotientGroup.mk' (Inner H)).comp (FreeGroup.lift s) =
          φ.comp (PresentedGroup.mk R) := by
        apply FreeGroup.ext_hom
        intro x
        simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, QuotientGroup.mk'_apply]
        exact hs x
      have h1 := congrArg (fun f => f r) heq
      simp only [MonoidHom.comp_apply] at h1
      rw [PresentedGroup.one_of_mem hr, map_one, QuotientGroup.mk'_apply] at h1
      exact (QuotientGroup.eq_one_iff _).mp h1
  · rintro ⟨s, hs1, hs2⟩
    have hrel : ∀ r ∈ R, FreeGroup.lift (fun x => (QuotientGroup.mk (s x) : Outer H)) r = 1 := by
      intro r hr
      have heq : FreeGroup.lift (fun x => (QuotientGroup.mk (s x) : Outer H)) =
          (QuotientGroup.mk' (Inner H)).comp (FreeGroup.lift s) := by
        apply FreeGroup.ext_hom
        intro x
        simp
      rw [heq, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      exact (QuotientGroup.eq_one_iff _).mpr (hs2 r hr)
    refine ⟨PresentedGroup.toGroup hrel, ?_⟩
    apply PresentedGroup.ext
    intro x
    rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, hOA, hs1]
