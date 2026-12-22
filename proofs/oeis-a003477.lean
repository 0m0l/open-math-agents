import OMAStatements.S_oeis_a003477
import Mathlib

open PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003477.main) := fun h => by
  have h4 := h 4 le_rfl
  let s (f : ℤ⟦X⟧) := invOfUnit ((1 - C 2 * X) * (1 + X ^ 2) * f) 1
  change coeff 4 (s (1 - X - C 2 * X ^ 3)) = coeff 4 (s (1 - X)) + 2 * ∑ j ∈ Finset.range (4 - 3), coeff (j + 1) (s (1 - X - C 2 * X ^ 3)) at h4
  have h1 : s (1 - X - C 2 * X ^ 3) * _ = 1 := invOfUnit_mul _ _ (by simp)
  have h2 : s (1 - X) * _ = 1 := invOfUnit_mul _ _ (by simp)
  simp only [map_ofNat] at h1 h2 h4
  ring_nf at h1 h2
  have E : ∀ n ∈ Finset.range 5, _ := fun n _ => And.intro (congrArg (coeff n) h1) (congrArg (coeff n) h2)
  simp [← map_ofNat C, coeff_mul_C, coeff_X_pow_mul', coeff_mul_X_pow', -eq_intCast, coeff_one, Finset.range_add_one] at E h4
  linarith
