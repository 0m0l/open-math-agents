import Mathlib

/-!
# The club filter under Luzin's hypothesis

Source: https://mathoverflow.net/questions/510194
Proof reference: https://mathoverflow.net/a/510945

Martin and Solovay state that Luzin's hypothesis II implies that `ω₁` is
0-1-measurable. Hypothesis II says that every union of constituents of a
coanalytic set is coanalytic. For the coanalytic set of well-order codes on the natural numbers, the
constituents are the individual order types. We allow repeated names for an
element. The strict comparison on the names then induces a well-order on
the quotient by equality of the named elements. Its rank is its order type.

We formalize the stronger conclusion in the MathOverflow answer, using just
this instance of II. If for every subset `A` of `ω₁` the set of codes for
well-orders of type in `A` is coanalytic, the club filter on `ω₁` is a proper,
nonprincipal, countably complete ultrafilter. In particular, every `A` or its
complement contains a club. Codes with domain `ℕ` represent every nonzero countable order type.
-/

namespace OMA.S_mo_510194

open Ordinal Set Filter

abbrev OmegaOne := (ω₁ : Ordinal.{0}).ToType

abbrev Code := ℕ × ℕ → Bool

/-- The union of the well-order constituents indexed by `A`. -/
def codeSet (A : Set OmegaOne) : Set Code :=
  {x | ∃ a ∈ A, ∃ e : ℕ → Iio a, Function.Surjective e ∧ ∀ i j, x (i, j) = true ↔ e i < e j}

/-- The family of subsets that contain a closed unbounded set. -/
def clubLarge (A : Set OmegaOne) : Prop :=
  ∃ C ⊆ A, IsClub C

theorem main :
    (∀ A : Set OmegaOne, MeasureTheory.AnalyticSet (codeSet A)ᶜ) →
    ∃ F : Filter OmegaOne, (∀ A, A ∈ F ↔ clubLarge A) ∧ F.NeBot ∧
      CountableInterFilter F ∧ (∀ a, ({a} : Set OmegaOne) ∉ F) ∧
      ∀ A : Set OmegaOne, A ∈ F ∨ Aᶜ ∈ F := by
  sorry

end OMA.S_mo_510194
