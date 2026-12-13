import Mathlib.RingTheory.PicardGroup

/-!
# Embeddability order on Picard groups

Source: https://mathoverflow.net/questions/507128
Credit: @cadenlu

The question fixes a commutative ring `R` that is its own total ring of fractions (in the words of the
question: every element of `R` is either a unit or a zero divisor) and asks, as its main question,
whether `Pic(R)` can contain a class of infinite order comparable to `[R]`; the question itself restates
this as: could there be an invertible, proper ideal of `R`?  We state that restated form as an existential.
`r` is a zero divisor: `∃ s, s ≠ 0 ∧ r * s = 0`.  `I` is proper: `I ≠ ⊤`.  `I` is invertible: the `R`-module
`I` is an invertible module in the sense of Mathlib (`Module.Invertible R I`, the notion behind `CommRing.Pic`).
The remaining remarks of the post (Noetherian case, localizations, surjective variant) are asides.
-/

namespace OMA.S_mo_507128

theorem main : ∃ (R : Type) (_ : CommRing R),
    (∀ r : R, IsUnit r ∨ ∃ s : R, s ≠ 0 ∧ r * s = 0) ∧
    ∃ I : Ideal R, I ≠ ⊤ ∧ Module.Invertible R I := by
  sorry

end OMA.S_mo_507128
