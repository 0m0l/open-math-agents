import Mathlib

/-!
# When adic completion preserves projectives?

Source: https://mathoverflow.net/questions/375627
Credit: @marcusbuffett

The ring of sequences of rational numbers is a non-Artinian L-ring in
the sense of the question. For every finitely generated ideal, adic
completion of a projective module is again projective.
-/

namespace OMA.S_mo_375627

abbrev SequenceRing := ℕ → ℚ

theorem main :
  (¬ IsArtinianRing SequenceRing) ∧
    ∀ (I : Ideal SequenceRing), I.FG →
      ∀ (M : Type) [AddCommGroup M] [Module SequenceRing M]
        [Module.Projective SequenceRing M],
        Module.Projective SequenceRing (AdicCompletion I M) := by
  sorry

end OMA.S_mo_375627
