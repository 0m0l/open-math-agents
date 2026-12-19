import OMAStatements.S_mo_135135
import Mathlib

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_135135.main := by
  intro A
  rw [Functor.lanAdjunction_unit]
  let L := OMA.S_mo_135135.inclusion.op
  let F : SimplexCategoryᵒᵖ ⥤ Type := (Functor.const _).obj A
  change IsIso (L.leftKanExtensionUnit F)
  suffices hX : ∀ X, IsIso ((L.leftKanExtensionUnit F).app X) by
    exact NatIso.isIso_of_isIso_app _
  intro X
  have h := Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit L F (L.obj X)
  let c := (Functor.LeftExtension.mk _ (L.leftKanExtensionUnit F)).coconeAt (L.obj X)
  let j0 : CostructuredArrow L (L.obj X) := CostructuredArrow.mk (𝟙 (L.obj X))
  have hj0 : c.ι.app j0 = (L.leftKanExtensionUnit F).app X := by
    simp [c, j0, Functor.LeftExtension.coconeAt]
  let f0 : L.obj (Opposite.op (SimplexCategory.mk 0)) ⟶ L.obj X :=
    Quiver.Hom.op (fun _ => ⟨0, Nat.succ_pos 0⟩)
  let t : CostructuredArrow L (L.obj X) := CostructuredArrow.mk f0
  have hmor : ∀ j : CostructuredArrow L (L.obj X), Nonempty (t ⟶ j) := by
    intro j
    refine ⟨CostructuredArrow.homMk
      (Quiver.Hom.op (SimplexCategory.const j.left.unop (SimplexCategory.mk 0) 0)) ?_⟩
    apply Quiver.Hom.unop_inj
    funext x
    exact Subsingleton.elim (α := Fin 1) _ _
  have hconst : ∀ j, c.ι.app j = c.ι.app t := by
    intro j
    obtain ⟨g⟩ := hmor j
    have := c.w g
    exact this
  have hb : Function.Bijective (c.ι.app j0) := by
    constructor
    · let s : Cocone (CostructuredArrow.proj L (L.obj X) ⋙ F) :=
        { pt := A, ι := { app := fun _ => 𝟙 A, naturality := fun _ _ _ => rfl } }
      have hf := h.fac s j0
      exact Function.LeftInverse.injective (g := h.desc s) (fun a => ConcreteCategory.congr_hom hf a)
    · intro x
      obtain ⟨j, y, rfl⟩ := Types.jointly_surjective _ h x
      refine ⟨y, ?_⟩
      rw [hconst j0, hconst j]
  have key : ∀ a, (L.leftKanExtensionUnit F).app X a = c.ι.app j0 a :=
    fun a => (ConcreteCategory.congr_hom hj0 a).symm
  rw [isIso_iff_bijective]
  constructor
  · intro a b hab
    rw [key, key] at hab
    exact hb.1 hab
  · intro x
    obtain ⟨y, hy⟩ := hb.2 x
    exact ⟨y, (key y).trans hy⟩
