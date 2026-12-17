import OMAStatements.S_mo_368086
import Mathlib

/-!
The quotient map to outer automorphisms commutes with lifting from the free group. A lift
through the outer action is determined by images of generators; choosing preimages of
these gives the automorphisms s, and conversely s induces the lift since relators map
to inner automorphisms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368086.main := by
  intro X H _ R ρ
  let π : MulAut H →* OMA.S_mo_368086.Outer H := QuotientGroup.mk' (OMA.S_mo_368086.Inner H)
  have hK : ∀ (s : X → MulAut H) (w : FreeGroup X),
      π (FreeGroup.lift s w) = FreeGroup.lift (fun x => π (s x)) w := by
    intro s w
    exact DFunLike.congr_fun (FreeGroup.ext_hom (π.comp (FreeGroup.lift s))
      (FreeGroup.lift fun x => π (s x)) (fun x => by simp)) w
  have hM : ∀ a : MulAut H, a ∈ OMA.S_mo_368086.Inner H ↔ π a = 1 := fun a =>
    (QuotientGroup.eq_one_iff a).symm
  have hO : ∀ a : MulAut H, OMA.S_mo_368086.outerAction H (π a) =
      OMA.S_mo_368086.abelianized H a := fun _ => rfl
  constructor
  · rintro ⟨φ, hφ⟩
    choose s hs using fun x =>
      QuotientGroup.mk'_surjective (OMA.S_mo_368086.Inner H) (φ (PresentedGroup.of x))
    have hs' : (fun x => π (s x)) = fun x => φ (PresentedGroup.of x) := funext hs
    refine ⟨s, fun x => ?_, fun r hr => ?_⟩
    · rw [← hO, hs x, ← hφ, MonoidHom.comp_apply]
    · rw [hM, hK, hs']
      have hL : ∀ w : FreeGroup X, FreeGroup.lift (fun x => φ (PresentedGroup.of x)) w =
          φ (PresentedGroup.mk R w) := fun w =>
        DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun x => φ (PresentedGroup.of x))
          (φ.comp (PresentedGroup.mk R)) (fun x => by simp [PresentedGroup.of])) w
      rw [hL, PresentedGroup.one_of_mem hr, map_one]
  · rintro ⟨s, hs1, hs2⟩
    have h : ∀ r ∈ R, FreeGroup.lift (fun x => π (s x)) r = 1 := fun r hr => by
      rw [← hK, ← hM]
      exact hs2 r hr
    refine ⟨PresentedGroup.toGroup h, ?_⟩
    apply PresentedGroup.ext
    intro x
    rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of, hO, hs1]
