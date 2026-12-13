import Mathlib

/-!
# MathOverflow 495702: module categories versus categories of finitely generated modules

Source: https://mathoverflow.net/questions/495702
Credit: @mjkang-estrella

The asker quotes an exercise of Anderson and Fuller (Exercise 22.4): for two rings `R` and `S`, the
categories of all left modules are equivalent if and only if the categories of finitely generated
left modules are equivalent; and asks whether this is true. The question also asks whether it holds
at least for perfect rings (a special case of the general claim), and an edit adds a loosely posed
question about determining a module category by even smaller subcategories, which is not a precise
claim and is not formalized here.

Encoding.
* Rings are arbitrary (not necessarily commutative) rings `R S : Type`; left modules over `R` are
  Mathlib's `ModuleCat R` (Mathlib modules are left modules). Taking the rings in `Type` and the
  modules in `ModuleCat.{0}` is the usual small setting and loses nothing for the question.
* The category of finitely generated left `R`-modules is the full subcategory `FGMod R` of
  `ModuleCat.{0} R` on the modules `M` with `Module.Finite R M`, with all `R`-linear maps between
  them as morphisms.
* Equivalence of categories is Mathlib's `≌` (no additivity or linearity is required of the
  equivalences, as in the exercise).

Status: the claim is true and is a textbook exercise (Anderson and Fuller, Exercise 22.4), whose
hint the asker quotes. MathOverflow has no posted answer, but the comments resolve the asker's only
sticking point: Benjamin Steinberg noted that a finitely generated module is projective in the
category of finitely generated modules iff it is a projective module, both meaning a direct summand
of a finitely generated free module; Qiaochu Yuan answered the edit by Morita theory. So the
question was already essentially settled at the source; this pair checks the claim in Lean.
-/

namespace OMA.S_mo_495702

open CategoryTheory

/-- The category of finitely generated left `R`-modules, as a full subcategory of `ModuleCat R`. -/
abbrev FGMod (R : Type) [Ring R] : Type 1 :=
  ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R => Module.Finite R M)

theorem main : ∀ (R S : Type) [Ring R] [Ring S],
    Nonempty (ModuleCat.{0} R ≌ ModuleCat.{0} S) ↔ Nonempty (FGMod R ≌ FGMod S) := by
  sorry

end OMA.S_mo_495702
