import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R5
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R5.H1
-- Credit: @faddat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R5.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R5.H1
  intro n k p hp hkn hkp hdvd
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hdvd
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine ⟨i, hik, hpi, fun r => ?_⟩
  have hip : i < p := by omega
  have hin : i ≤ n := by omega
  -- i is the residue of n mod p
  have hmod : n % p = i := by
    obtain ⟨q, hq⟩ := hpi
    have hn : n = p * q + i := by omega
    rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hip]
  have hdiv : (n - i) / p = n / p := by
    have := Nat.div_add_mod n p
    rw [hmod] at this
    rw [show n - i = p * (n / p) by omega, Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv, Nat.div_div_eq_div_mul, ← pow_succ']
