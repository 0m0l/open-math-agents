import Mathlib

/-!
# Is totality a (large) cocompleteness condition?

Source: https://mathoverflow.net/questions/444795
Credit: @myonlinecode1988

The post (varkor, 2023) recalls that a locally small category `A` is *total* if its Yoneda
embedding `A → [A^op, Set]` has a left adjoint, recalls Kelly's characterisation of totality by
weighted colimits `φ * d` (which depends on weights AND diagrams), and then asks:

  Is there a class `Φ` of weights such that the locally small `Φ`-cocomplete categories are
  precisely the total categories?

THIS IS AN OPEN YES/NO QUESTION, NOT A CLAIM OF THE SOURCE. The asker writes that he suspects the
answer is trivial but cannot see whether it is trivially true or trivially false; the thread has
no answer, and in the comments Simon Henry expects the answer to be no, without a proof. `main`
is the question in its affirmative polarity, as it is asked: a proof of `main` and a disproof of
`main` both settle the question.

Conventions (all standard, following Kelly's enriched setting with `V = Set`):
* small sets are the types of `Type`; a locally small category is `A : Type 1` with
  `Category.{0} A` (a class of objects, hom-sets small). `Type 1` rather than an independent
  universe so that `Set = Type` itself and all genuinely large categories are in range.
* a weight is a presheaf `φ : K^op → Set` on a locally small category `K` (a `Set`-category in
  Kelly's sense, possibly large, as in the presheaves `φ : A^op → Set` of Kelly's theorem quoted
  in the post). A small `K` is covered up to equivalence of categories by `ULift K`.
* the weighted colimit `φ * d` of `d : K → A` is an object `c` with a weighted cocone
  `φ ⟶ A(d -, c)` inducing bijections `A(c, a) ≅ [K^op, Set](φ, A(d -, a))` for all `a`.
* `A` is `Φ`-cocomplete if it admits `φ * d` for every weight `φ` in `Φ` and EVERY diagram `d`
  of the matching shape (the class depends on the weights only, which is the point of the post).
-/

open CategoryTheory

namespace OMA.S_mo_444795

universe v

/-- A locally small category `A` is total if its Yoneda embedding `A ⥤ [Aᵒᵖ, Set]` has a left
adjoint. -/
def IsTotal (A : Type (v + 1)) [Category.{v} A] : Prop :=
  (yoneda : A ⥤ Aᵒᵖ ⥤ Type v).IsRightAdjoint

/-- `A` admits the weighted colimit `φ * d` of the diagram `d : K ⥤ A` weighted by the presheaf
`φ : Kᵒᵖ ⥤ Set`: there are an object `c` and a weighted cocone `unit : φ ⟶ A(d -, c)` such that
for every `a` the map `A(c, a) → [Kᵒᵖ, Set](φ, A(d -, a))`, `g ↦ unit ≫ A(d -, g)`, is a
bijection. -/
def HasWeightedColimit {K : Type (v + 1)} [Category.{v} K] {A : Type (v + 1)} [Category.{v} A]
    (φ : Kᵒᵖ ⥤ Type v) (d : K ⥤ A) : Prop :=
  ∃ (c : A) (unit : φ ⟶ d.op ⋙ yoneda.obj c),
    ∀ a : A, Function.Bijective
      (fun g : c ⟶ a => unit ≫ Functor.whiskerLeft d.op (yoneda.map g))

/-- A class of weights: a property of presheaves `φ : Kᵒᵖ ⥤ Set`, where `K` ranges over all
locally small categories. -/
abbrev WeightClass : Type (v + 2) :=
  ∀ (K : Type (v + 1)) [Category.{v} K], (Kᵒᵖ ⥤ Type v) → Prop

/-- `A` is `Φ`-cocomplete: it admits the weighted colimit `φ * d` for every weight `φ` in the
class `Φ` and every diagram `d : K ⥤ A` on the domain of `φ`. -/
def IsCocompleteFor (Φ : WeightClass.{v}) (A : Type (v + 1)) [Category.{v} A] : Prop :=
  ∀ (K : Type (v + 1)) [Category.{v} K] (φ : Kᵒᵖ ⥤ Type v), Φ K φ →
    ∀ d : K ⥤ A, HasWeightedColimit φ d

/-- Open question of the post, affirmative polarity: there is a class `Φ` of weights such that
the locally small `Φ`-cocomplete categories are precisely the total categories. -/
theorem main :
    ∃ Φ : WeightClass.{0}, ∀ (A : Type 1) [Category.{0} A],
      IsCocompleteFor Φ A ↔ IsTotal A := by
  sorry

end OMA.S_mo_444795
