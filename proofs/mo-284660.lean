import OMAStatements.S_mo_284660

/-!
Source: https://mathoverflow.net/questions/284660
Credit: @Kay0k1

Cusp orbit computation for the weight-k Eisenstein kernel: a width-w translation permutes the bilateral sum over a parabolic orbit, for arbitrary positive integral width including noncongruence cusp widths. No subgroup-specific Fourier expansion or historical survey.
-/

open OMA.S_mo_284660

theorem OMA.solution : type_of% @OMA.S_mo_284660.main := by
  intro w k c d z _ E m
  let f := fun n : ℤ => (c * (z + n * (w : ℂ)) + d)⁻¹ ^ k
  change _ = ∑' n : ℤ, f n
  rw [← (Equiv.addLeft m).tsum_eq f]
  unfold E
  apply tsum_congr
  intro n
  simp only [f, Equiv.coe_addLeft, Int.cast_add]
  ring_nf
