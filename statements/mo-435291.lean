import Mathlib

/-!
Source: https://mathoverflow.net/questions/435291
Credit: @Kay0k1

Finite reciprocity quotient model: killing the uniformizer and reducing units modulo a descending filtration recovers nested kernels and identifies each quotient with the unit quotient. No local existence theorem or field identification.
-/

namespace OMA.S_mo_435291

theorem main :
  ∀ (U : Type) [CommGroup U] (V : ℕ → Subgroup U), Antitone V →
    ∃ F : ∀ n, (Multiplicative ℤ × U) →* U ⧸ V n,
      (∀ n, Function.Surjective (F n)) ∧ Antitone (fun n => (F n).ker) ∧
      ∀ n x, x ∈ (F n).ker ↔ x.2 ∈ V n := by
  sorry

end OMA.S_mo_435291
