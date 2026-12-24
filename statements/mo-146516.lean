import Mathlib

/-!
# `Cat` is locally finitely presentable, while `Top` is not locally presentable

Source: https://mathoverflow.net/questions/146516 (question body and comment [1], score 2).

The question states:
> "We know that TOP is non-LFP."
and claims that the category of internal categories in a monoidal category cannot be locally
finitely presentable. Comment [1] (Zhen Lin) replies:
> "What you say is surely false. The category of internal categories in `Set`, a.k.a. the
> category of small categories, is in fact locally finitely presentable."

This formalizes both concrete facts using Mathlib's `CategoryTheory.IsLocallyFinitelyPresentable`
and `CategoryTheory.IsLocallyPresentable` (at universe `0`):
1. `IsLocallyFinitelyPresentable.{0} Cat.{0, 0}`: the category of small categories (internal
   categories in `Type 0`) is locally finitely presentable (it is equivalent to the strict Segal
   orthogonal reflection of `SSet.{0}` at the countable family of spine inclusions
   `spine (k + 2) ↪ Δ[k + 2]`, which are morphisms between finite, hence finitely presentable,
   simplicial sets).
2. `¬ IsLocallyFinitelyPresentable.{0} TopCat.{0}` and in fact
   `¬ IsLocallyPresentable.{0} TopCat.{0}`: the category of topological spaces in `Type 0` admits
   no small strong generator (detected by the identity from the discrete topology to the co-`λ`
   topology on a set of cardinality `> λ`), hence is not locally `κ`-presentable for any regular
   cardinal `κ`.

Note on conventions:
- The binder `[Fact Cardinal.aleph0.{0}.IsRegular]` supplies the regularity instance required by
  `IsLocallyFinitelyPresentable` (it is inhabited by `Cardinal.fact_isRegular_aleph0`).
- This does not formalize internal categories in `FdHilb` or the open-ended question on benefits
  of non-LFP backgrounds.

Credit: @yhay81
-/

open CategoryTheory

namespace OMA.S_mo_146516

theorem main :
    ∀ [Fact Cardinal.aleph0.{0}.IsRegular],
      IsLocallyFinitelyPresentable.{0} Cat.{0, 0} ∧
        ¬ IsLocallyFinitelyPresentable.{0} TopCat.{0} ∧
        ¬ IsLocallyPresentable.{0} TopCat.{0} := by
  sorry

end OMA.S_mo_146516
