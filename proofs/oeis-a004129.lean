import OMAStatements.S_oeis_a004129
import Mathlib
-- Credit: earlier Lean disproof by @Volkopat (#24935).

open Finset OMA.S_oeis_a004129 PowerSeries Pointwise in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a004129.main) := by
  intro h
  generalize g : mk (fun _ => _) = F at h
  have e n := congrArg (coeff n) (show F = (X ^ 2 + X ^ 3 - X ^ 6) * F + (X ^ 4 + X ^ 3 + C 2 * X ^ 2 + 1) * (X ^ 2 + X + 1) + C 2 * (X ^ 3 + X ^ 2 + X) by linear_combination h)
  have k : coeff 37 F = A004129 39 := g ▸ coeff_mk _ _
  simp [e, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul', coeff_X, coeff_one, coeff_X_pow, two_mul] at k
  have : A004129 39 ≤ 1521 := csSup_le' fun m ⟨S, s, c⟩ => by
    simpa [s] using (card_le_card (show Icc 1 m ⊆ S + S by grind [mem_add])).trans card_add_le
  omega
