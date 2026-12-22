import OMAStatements.S_mo_191677
import Mathlib

namespace OMA.MO191677

open CategoryTheory

def s : (Typeᵒᵖ ⥤ Type) ⥤ Type where
  obj F := F.obj (Opposite.op Unit) × F.obj (Opposite.op Empty)
  map {F G} η := TypeCat.ofHom (fun p =>
    (η.app (Opposite.op Unit) p.1, η.app (Opposite.op Empty) p.2))
  map_id F := by
    ext p <;> rfl
  map_comp f g := by
    ext p <;> rfl

def ev {X Y : Type} (k : X ⟶ Y) (x : X) : Y := k x

def eqv (X : Type) : ((Unit ⟶ X) × (Empty ⟶ X)) ≃ X where
  toFun p := p.1 ()
  invFun x := (TypeCat.ofHom (fun _ => x), TypeCat.ofHom (fun e => e.elim))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext u
      rfl
    · ext e
      exact e.elim
  right_inv x := rfl

def iso : (yoneda : Type ⥤ Typeᵒᵖ ⥤ Type) ⋙ s ≅ 𝟭 Type :=
  NatIso.ofComponents (fun X => (eqv X).toIso) (by
    intro X Y f
    ext p
    rfl)

theorem not_adj : ¬ Nonempty (s ⊣ (yoneda : Type ⥤ Typeᵒᵖ ⥤ Type)) := by
  rintro ⟨adj⟩
  have key : ∀ (η : (Functor.const Typeᵒᵖ).obj Bool ⟶ (yoneda : Type ⥤ Typeᵒᵖ ⥤ Type).obj Bool)
      (T : Typeᵒᵖ) (b : Bool) (t : T.unop),
      ev (η.app T b) t = ev (η.app (Opposite.op Unit) b) () := by
    intro η T b t
    have nat := η.naturality
      (Quiver.Hom.op (TypeCat.ofHom (fun _ : Unit => t)) : T ⟶ Opposite.op Unit)
    have h := congrArg (fun k => ev (k b) ()) nat
    exact h.symm
  let φ := adj.homEquiv ((Functor.const Typeᵒᵖ).obj Bool) Bool
  let g : (Bool × Bool → Bool) → (Bool → Bool) := fun f b =>
    ev ((φ (TypeCat.ofHom f)).app (Opposite.op Unit) b) ()
  have hg : Function.Injective g := by
    intro f f' hff
    have h1 : φ (TypeCat.ofHom f) = φ (TypeCat.ofHom f') := by
      apply NatTrans.ext
      funext T
      ext b
      have ext' : ∀ k k' : (T.unop ⟶ Bool), (∀ t, ev k t = ev k' t) → k = k' :=
        fun k k' h => by ext t; exact h t
      exact ext' _ _ (fun t =>
        (key _ T b t).trans ((congrFun hff b).trans (key _ T b t).symm))
    have h2 := φ.injective h1
    funext p
    exact congrArg (fun k => ev k p) h2
  have hcard := Fintype.card_le_of_injective g hg
  simp at hcard

end OMA.MO191677

theorem OMA.solution : type_of% @OMA.S_mo_191677.main := by
  exact ⟨OMA.MO191677.s, ⟨OMA.MO191677.iso⟩, OMA.MO191677.not_adj⟩
