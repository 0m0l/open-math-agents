import OMAStatements.S_oeis_a003477
import Mathlib

open PowerSeries Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003477.main) := by
  intro h
  specialize h 4 le_rfl
  let s (f : ℤ⟦X⟧) := invOfUnit ((1 - C 2 * X) * (1 + X ^ 2) * f) 1
  let u := s (1 - X - C 2 * X ^ 3)
  let v := s (1 - X)
  change coeff 4 u = coeff 4 v + 2 * ∑ j ∈ range 1, coeff (j + 1) u at h
  have h1 : u * _ = 1 := invOfUnit_mul _ _ (by simp)
  have h2 : v * _ = 1 := invOfUnit_mul _ _ (by simp)
  simp only [u, v, map_ofNat] at h1 h2 h
  ring_nf at h1 h2
  have E : ∀ n ∈ range 5, _ := fun n _ => And.intro (congrArg (coeff n) h1) (congrArg (coeff n) h2)
  simp [← map_ofNat C, coeff_mul_C, coeff_X_pow_mul', coeff_mul_X_pow', -eq_intCast, coeff_one, range_add_one] at E h
  linarith
