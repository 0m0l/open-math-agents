import OMAStatements.S_mse_2360165
import Mathlib.FieldTheory.Finite.Basic

open Filter

-- Adapt the Euler argument in the original proof. The upper twin
-- itself suffices, since its totient is n.
theorem OMA.solution : type_of% @OMA.S_mse_2360165.main := by
  intro n _ hp
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop ((n+1)^n+2)] with k hk
  suffices n ≤ (n+k+1).totient by exact_mod_cast (Nat.totient_le n).trans this
  by_contra! h
  have t := Nat.totient_pos.mpr (show 0 < n+k+1 by omega)
  have c := hp.coprime_iff_not_dvd.mpr (fun d : n+1 ∣ n+k+1 => by
    have := Nat.le_of_dvd t (Nat.totient_dvd_of_dvd d)
    rw [Nat.totient_prime hp] at this
    omega)
  have := Nat.pow_le_pow_right hp.pos h.le
  exact (Nat.one_lt_pow t.ne' hp.one_lt).ne'
    ((Nat.ModEq.pow_totient c).eq_of_lt_of_lt (by omega) (by omega))
