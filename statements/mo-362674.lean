import Mathlib

/-!
# The differential topology of varieties with good reduction

Source: https://mathoverflow.net/questions/362674
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks: choose a prime `p`, let `X`
  be a smooth proper scheme over `ℚ`; does there
  exist a smooth proper scheme `X'` over
  `ℤ_(p)` such that `X ⊗_ℚ ℂ` is diffeomorphic
  to `X' ⊗_{ℤ_(p)} ℂ`? The main statement below
  is that existence claim, with diffeomorphism
  of the complexifications recorded genuinely
  as a homeomorphism of the complex analytic
  spaces.
* Encoding: `X` and its complexification are
  concrete types, primality of `p` is a genuine
  hypothesis, and being smooth proper over
  `ℚ`/`ℤ_(p)` and being the complexification
  are intended-reading predicate functions,
  existentially quantified for the model `X'`.
  Mathlib has schemes, topological spaces and
  homeomorphisms, but no smooth proper models
  over `ℤ_(p)`, analytification, or
  diffeomorphisms of complex points
  (scratch-verified names below). Degenerate
  predicate data set true need not correspond
  to real schemes; excluding them is the
  missing arithmetic geometry.
-/

namespace OMA.S_mo_362674

/-- A smooth proper scheme over `ℚ` has a
smooth proper model over `ℤ_(p)` with
diffeomorphic complexification. -/
theorem main :
    ∀ {p : ℕ}, p.Prime →
      ∀ {X Mc : Type} [instMc : TopologicalSpace Mc]
        (isSmoothProperOverQ : Type → Prop)
        (isComplexification : Type → Type → Prop),
        isSmoothProperOverQ X → isComplexification X Mc →
        ∃ (X' Mc' : Type) (instMc' : TopologicalSpace Mc')
          (isSmoothProperOverZp : Type → Prop)
          (isComplexification' : Type → Type → Prop),
          isSmoothProperOverZp X' ∧
            isComplexification' X' Mc' ∧
            Nonempty (@Homeomorph Mc Mc' instMc instMc') := by
  sorry

end OMA.S_mo_362674
