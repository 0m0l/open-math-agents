import Mathlib

/-!
# Slice Restriction Preserves Limits and Colimits and Is Jointly Conservative (MO 492836)

Source: https://mathoverflow.net/q/492836
Claim location: Comment [1] (for a big site such as the smooth-étale site, the restriction
functor from sheaves on the big site to sheaves on the small/slice site over each object `X`
commutes with small limits and colimits, and the family of all such restrictions is jointly
conservative).

For any small site `(C, J)` (`C : Type u`, `[Category.{v} C]`) and every object `X : C`, let
`r_X := J.overPullback (Type max u v) X : Sheaf J (Type max u v) ⥤ Sheaf (J.over X) (Type max u v)`
be the canonical restriction functor along `Over.forget X : Over X ⥤ C`. This formalizes:
1. **Right adjoint `R_X` (product over morphisms to `X`):** There exists a functor
   `R_X : Sheaf (J.over X) (Type max u v) ⥤ Sheaf J (Type max u v)` with `r_X ⊣ R_X`
   (explicitly `(R_X.obj H).obj (op Y) = ((s : Y ⟶ X) → H.obj (op (Over.mk s)))`).
2. **Preservation of all small limits and colimits:** For every `X : C`, `r_X` preserves both
   all limits of shape `K` (`PreservesLimitsOfSize.{w₁, w₂} r_X`) and all colimits of shape `K`
   (`PreservesColimitsOfSize.{w₁, w₂} r_X`), for `w₁, w₂` bounded by `max u v` (in particular
   all `Small` limits and colimits when `v ≤ u`).
3. **Joint conservativity:** For any morphism `f : F ⟶ G` in `Sheaf J (Type max u v)`,
   `IsIso f ↔ ∀ X : C, IsIso (r_X.map f)`.
4. **Sheaves of abelian groups:** The exact same right adjoint and limit preservation hold for
   `r_X^{Ab} := J.overPullback AddCommGrpCat.{max u v} X`, together with joint conservativity
   `IsIso f ↔ ∀ X : C, IsIso (r_X^{Ab}.map f)`.

Note: This formalizes the 1-categorical site-theoretic statement in comment [1] (limit/colimit
preservation and joint conservativity of slice restrictions). It does not formalize
Postnikov/hypercompleteness of spectral Deligne–Mumford stacks or finite valuative dimension.

Credit: @yhay81
-/

universe v u

namespace OMA.S_mo_492836

open CategoryTheory CategoryTheory.Limits

theorem main : ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C), (∀ X : C, ∃ R : Sheaf (J.over X) (Type max u v) ⥤ Sheaf J (Type max u v), Nonempty (J.overPullback (Type max u v) X ⊣ R) ∧ PreservesLimitsOfSize.{v, max u v} (J.overPullback (Type max u v) X) ∧ PreservesColimitsOfSize.{v, max u v} (J.overPullback (Type max u v) X)) ∧ (∀ {F G : Sheaf J (Type max u v)} (f : F ⟶ G), IsIso f ↔ ∀ X : C, IsIso ((J.overPullback (Type max u v) X).map f)) ∧ (∀ X : C, ∃ R : Sheaf (J.over X) AddCommGrpCat.{max u v} ⥤ Sheaf J AddCommGrpCat.{max u v}, Nonempty (J.overPullback AddCommGrpCat.{max u v} X ⊣ R) ∧ PreservesLimitsOfSize.{v, max u v} (J.overPullback AddCommGrpCat.{max u v} X) ∧ PreservesColimitsOfSize.{v, max u v} (J.overPullback AddCommGrpCat.{max u v} X)) ∧ (∀ {F G : Sheaf J AddCommGrpCat.{max u v}} (f : F ⟶ G), IsIso f ↔ ∀ X : C, IsIso ((J.overPullback AddCommGrpCat.{max u v} X).map f)) := by sorry

end OMA.S_mo_492836
