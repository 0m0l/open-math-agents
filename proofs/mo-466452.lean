import OMAStatements.S_mo_466452
import Mathlib
open CategoryTheory CategoryTheory.Limits
theorem OMA.solution : type_of% @OMA.S_mo_466452.main := by
  let P : Cat.{0, 0} := Cat.of (Discrete PUnit.{1})
  constructor
  · refine ⟨P, P, Cat.of WalkingIso.{0}, Cat.Hom.ofFunctor ((Functor.const _).obj .zero), Cat.Hom.ofFunctor ((Functor.const _).obj .one), P, 𝟙 P, 𝟙 P, NatIso.ofComponents fun _ => { hom := (), inv := () }, fun c _ ⟨l, _⟩ => ?_⟩
    have := congrArg (fun k : c.pt ⟶ Cat.of WalkingIso.{0} => (k.toFunctor.obj (l.toFunctor.obj ⟨()⟩)).as.down) c.condition
    exact Bool.noConfusion this
  let W : Cat.{0, 0} := Cat.of (SingleObj (Multiplicative ℤ))
  refine ⟨P, P, 𝟙 P, 𝟙 P, W, Cat.Hom.ofFunctor ((Functor.const _).obj (SingleObj.star _)), NatIso.ofComponents (fun _ => (Groupoid.isoEquivHom (SingleObj.star _) (SingleObj.star _)).symm (Multiplicative.ofAdd (1 : ℤ))) (by rintro ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟨⟩⟩⟩; rfl), fun c _ ⟨d, i, h⟩ => ?_⟩
  have := h ⟨()⟩
  simp at this
  exact absurd (show (1 : Multiplicative ℤ) = .ofAdd 1 from this) (by decide)
