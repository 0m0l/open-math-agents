import OMAStatements.S_oeis_a002376
import Mathlib

open OMA.S_oeis_a002376 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002376.main) := fun h => by
  have hc := congrArg (coeff 26) (show (1 - X ^ 32 : ℤ⟦X⟧) ^ 2 * mk _ = ((1+X)*(1+X^2)*(1+X^4)*(1+X^8)^2*(1+X^16)^2 * (1+X+X^2+X^3+X^4+X^5+X^6-6*X^7) : ℤ⟦X⟧) by
    simp only [map_ofNat] at h; linear_combination (1+X)*(1+X^2)*(1+X^4)*(1+X^8)^2*(1+X^16)^2 * h)
  ring_nf at hc
  simp [← map_ofNat (C : ℤ →+* _), -eq_intCast, coeff_C_mul, coeff_X_pow, coeff_mul_X_pow', coeff_X_pow_mul', coeff_X, mul_comm _ (C _)] at hc
  have : A002376 27 ≤ 1 := Nat.sInf_le ⟨fun _ => 3, fun _ => by norm_num, by norm_num⟩
  omega
