import Mathlib

/-!
Source: https://mathoverflow.net/questions/248982
Credit: @Kay0k1

Two strata, given the Borel-Moore localization exact sequence. Identifies the two surviving columns as the image filtration and its quotient (kernel and cokernel of the connecting maps). Does not construct localization or a longer spectral sequence.
-/

namespace OMA.S_mo_248982

theorem main :
  ∀ (A B C D E : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] (δ : A →+ B) (i : B →+ C) (j : C →+ D) (ε : D →+ E),
    δ.range = i.ker → i.range = j.ker → j.range = ε.ker →
    Nonempty ((B ⧸ δ.range) ≃+ i.range) ∧ Nonempty ((C ⧸ i.range) ≃+ ε.ker) := by
  sorry

end OMA.S_mo_248982
