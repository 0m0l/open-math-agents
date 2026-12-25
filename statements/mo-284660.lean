import Mathlib

/-!
Source: https://mathoverflow.net/questions/284660
Credit: @Kay0k1

Cusp orbit computation for the weight-k Eisenstein kernel: a width-w translation permutes the bilateral sum over a parabolic orbit, for arbitrary positive integral width including noncongruence cusp widths. No subgroup-specific Fourier expansion or historical survey.
-/

namespace OMA.S_mo_284660

theorem main :
  ∀ (w k : ℕ) (c d z : ℂ), 0 < w →
    let E := fun u : ℂ => ∑' n : ℤ, (c * (u + n * (w : ℂ)) + d)⁻¹ ^ k
    ∀ m : ℤ, E (z + m * (w : ℂ)) = E z := by
  sorry

end OMA.S_mo_284660
