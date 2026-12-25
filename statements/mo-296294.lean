import Mathlib

/-!
Source: https://mathoverflow.net/questions/296294
Credit: @Kay0k1

Degree zero cellular coefficient calculation for a reflected interval with two fixed endpoints and one free edge. With rank preserving complexification the differential is the difference of ranks; its kernel is diagonal and cokernel vanishes. No construction of a KR spectral sequence.
-/

namespace OMA.S_mo_296294

theorem main :
  ∀ (A : Type) [AddCommGroup A],
    let d : A × A →+ A := (AddMonoidHom.fst A A) - (AddMonoidHom.snd A A)
    Function.Surjective d ∧ ∀ p : A × A, p ∈ d.ker ↔ ∃ a : A, p = (a,a) := by
  sorry

end OMA.S_mo_296294
