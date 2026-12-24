import OMAStatements.S_oeis_a131758
import Mathlib

/-!
# A131758: the row content conjecture fails at n = 8

Row 8 has a(8,0) = 6209, which is odd, so the gcd of the row cannot be A038548(8) = 2.
Shortened from the earlier proof adapted from the-omega-institute/trureturing
(D5/S0/Certificates/CopelandA131758PolynomialContentRefutation.lean, Apache License 2.0).
-/

open OMA.S_oeis_a131758

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131758.main) := by
  rintro ⟨h, h2⟩
  obtain ⟨r, hr⟩ := h 8
  have e := hr 0
  norm_num [a, Finset.sum_range_succ, Nat.choose, Nat.factorial] at e
  have d : rowContent r ∣ (r 0).natAbs := Finset.gcd_dvd (Finset.mem_univ _)
  rw [h2 8 (by omega) r hr, show D 8 = 2 by decide, show r 0 = 6209 by exact_mod_cast e] at d
  omega
