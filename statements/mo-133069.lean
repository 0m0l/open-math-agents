import Mathlib

/-!
# Nisnevich covers of algebraic spaces

Source: https://mathoverflow.net/questions/133069
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks: does every algebraic space
  have a Nisnevich cover by a scheme, assuming
  it quasi-separated, quasi-compact, and over a
  scheme `S`, where a Nisnevich cover is a
  surjective étale morphism `f : U → X` such
  that every point `x ∈ X` lifts to `u ∈ U`
  with `k(x) → k(u)` an isomorphism? The main
  statement below is that existence claim.
* Encoding: algebraic space, base scheme,
  covering scheme, and the property of the
  morphism are concrete types/functions with
  intended-reading predicate functions,
  existentially quantified for the cover;
  the morphism itself is a genuine function.
  Mathlib has schemes and étale morphisms in
  limited form, but no algebraic spaces,
  Nisnevich topology, or residue-field
  criteria in this form (scratch-verified
  names below). Degenerate predicate data
  set true need not correspond to real
  algebraic spaces; excluding them is the
  missing theory.
-/

namespace OMA.S_mo_133069

/-- Every quasi-separated quasi-compact
algebraic space over a scheme has a Nisnevich
cover by a scheme. -/
theorem main :
    ∀ {X S : Type}
      (isAlgSpaceQSQCOver : Type → Type → Prop),
      isAlgSpaceQSQCOver X S →
      ∃ (U : Type) (f : U → X)
        (isSchemeOverS : Type → Prop)
        (isNisnevichCover : (U → X) → Prop),
        isSchemeOverS U ∧ isNisnevichCover f := by
  sorry

end OMA.S_mo_133069
