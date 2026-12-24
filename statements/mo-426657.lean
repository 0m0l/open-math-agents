import Mathlib

/-!
# A Grothendieck opfibration with initial and terminal objects in fibers has both adjoints

Source: https://mathoverflow.net/questions/426657 (comment on the question, score 2).

Formalizes the concrete categorical remark in the comment:
> "Under the condition you have it is both left and right adjoint: taking each object to the
> initial or terminal object of the fibers gives both adjoint."

Specifically, for any category `C` and any pseudofunctor/functor `F : C ⥤ Cat` whose fibers
`F.obj c` each possess an initial object and a terminal object, and whose transition functors
`(F.map f).toFunctor` preserve initial objects:
- the projection `p := CategoryTheory.Grothendieck.forget F : CategoryTheory.Grothendieck F ⥤ C`
  is **both** a right adjoint (`L ⊣ p`, with `L c = ⟨c, ⊥_{F c}⟩`) **and** a left adjoint
  (`p ⊣ R`, with `R c = ⟨c, ⊤_{F c}⟩`).
- Explicitly, we exhibit `L, R : C ⥤ CategoryTheory.Grothendieck F` with `L ⋙ p = 𝟭 C` (resp.
  `R ⋙ p = 𝟭 C` on objects: `(L.obj c).base = c` and `(R.obj c).base = c`) together with
  adjunctions `L ⊣ p` and `p ⊣ R` where `(L.obj c).fiber` is initial in `F.obj c` and
  `(R.obj c).fiber` is terminal in `F.obj c`.

(Notice that `p ⊣ R` does not even require transition functors to preserve terminal objects,
while `L ⊣ p` uses preservation of initial objects, which holds automatically for colimit-
preserving functors in `Pr^L`.)

Notes on conventions:
- Modeled with Mathlib's `CategoryTheory.Grothendieck`, `CategoryTheory.Limits.HasInitial`,
  `CategoryTheory.Limits.HasTerminal`, `CategoryTheory.Limits.PreservesColimitsOfShape`, and
  `CategoryTheory.Adjunction` (in `Type 0` / `Category.{0, 0}` for clean universe instantiation).
- This formalizes the 1-categorical Grothendieck-opfibration core of the comment on `mo-426657`;
  it does not formalize presentable `∞`-categories `Pr^L_κ` or descent conditions.

Credit: @yhay81
-/

namespace OMA.S_mo_426657

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (C : Type) [SmallCategory C] (F : C ⥤ Cat.{0, 0}),
      (∀ c : C, HasInitial (F.obj c)) →
      (∀ c : C, HasTerminal (F.obj c)) →
      (∀ {c d : C} (f : c ⟶ d),
        PreservesColimitsOfShape (Discrete PEmpty.{1}) (F.map f).toFunctor) →
      (∃ L : C ⥤ Grothendieck F,
        (∀ c : C, (L.obj c).base = c ∧ Nonempty (IsInitial (L.obj c).fiber)) ∧
        Nonempty (L ⊣ Grothendieck.forget F)) ∧
      (∃ R : C ⥤ Grothendieck F,
        (∀ c : C, (R.obj c).base = c ∧ Nonempty (IsTerminal (R.obj c).fiber)) ∧
        Nonempty (Grothendieck.forget F ⊣ R)) := by
  sorry

end OMA.S_mo_426657
