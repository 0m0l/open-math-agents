import Mathlib

/-!
# Right derivatives of a contravariant Hom functor versus Ext

Source: https://mathoverflow.net/questions/387352

The asker works in an additive category with enough injective objects (their example is the
category of locally convex spaces, but they stress that the question has little to do with
locally convex spaces).  A contravariant Hom functor `Hom(-, T)` is regarded as a covariant
functor into the opposite category of abelian groups, `Ab^op`, so that it has right derivatives,
computed by applying it to an injective resolution of the first variable.  The question: what
are the relations of these derivatives to the usual `Ext^n` functors (the right derivatives of
`Hom(S, -)`)?

Answer: in general there is none.  Already in the abelian prototype, the category of abelian
groups (here `ModuleCat ℤ`, which has enough injectives), take `T = ℤ`.  Every right derivative
`R^n Hom(-, ℤ)` (`n ≥ 0`) of the functor `Hom(-, ℤ) : Ab ⥤ Ab^op` vanishes on every abelian group
(an injective abelian group is divisible, and a divisible group has no nonzero homomorphism to
`ℤ`), whereas the usual `Ext^1(ℤ/2, ℤ)` is nonzero (the extension `0 → ℤ → ℤ → ℤ/2 → 0` given by
multiplication by `2` does not split).  So these derivatives neither recover `Hom(-, ℤ)` nor
detect `Ext^n(-, ℤ)`.

The functor `Hom(-, T)` regarded as a functor to `Ab^op` is
`(preadditiveYoneda.obj T).rightOp`, and its right derivatives are Mathlib's
`Functor.rightDerived`, computed with injective resolutions; `Abelian.Ext` is the usual `Ext`.
-/

namespace OMA.S_mo_387352

open CategoryTheory CategoryTheory.Limits

/-- In abelian groups, all right derivatives of `Hom(-, ℤ) : Ab ⥤ Ab^op` vanish identically,
while `Ext^1(ℤ/2, ℤ)` is nonzero. -/
theorem main :
    (∀ (n : ℕ) (X : ModuleCat.{0} ℤ),
      IsZero (((preadditiveYoneda.obj (ModuleCat.of ℤ ℤ)).rightOp.rightDerived n).obj X)) ∧
    Nontrivial (Abelian.Ext.{0} (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ ℤ) 1) := by
  sorry

end OMA.S_mo_387352
