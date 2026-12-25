import OMAReductions.R_oeis_a249061_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Bound the search for the least survivor using a full period.
-- Continues the finite sieve observation by @hafidh561 in #162112.

theorem OMA.solution : OMA.R_oeis_a249061_R2_H2_R1.H3 := by
  intro n k M hk hM
  let t := (k-1) % (2*M) + 1
  have hl := Nat.mod_lt (k-1) (show 0 < 2*M by omega)
  have hu := Nat.mod_le (k-1) (2*M)
  refine ⟨t, Finset.mem_Icc.mpr (by unfold t; omega), by unfold t; omega, ?_⟩
  have h : t ≡ k [MOD 2*M] := by
    simpa only [Nat.sub_add_cancel hk] using (Nat.mod_modEq (k-1) (2*M)).add_right 1
  -- Reducing the numerator modulo 2M before division works even for even M.
  have hh : t*(t+1)/2 ≡ k*(k+1)/2 [MOD M] := by
    rw [Nat.ModEq, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
    exact congrArg (fun z : ℕ => z / 2) (h.mul (h.add_right 1))
  exact fun _ hp => (hh.add_left n).dvd_iff hp
