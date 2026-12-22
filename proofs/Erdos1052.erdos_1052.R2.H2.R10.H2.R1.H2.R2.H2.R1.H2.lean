import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R1
import Mathlib

namespace Mod7ChainAux

theorem X : ∀ x : ℕ → ℕ, (∀ i < 7, (x i).Prime ∧ x i % 15 = 13) → ∃ i < 6, (1+x i)%7 ≠ x (i+1)%7 := by
  intro x hx
  by_contra hcon
  push Not at hcon
  have key : ∀ i < 7, x i % 7 ≠ 0 := by
    intro i hi h0
    have hd : 7 ∣ x i := Nat.dvd_of_mod_eq_zero h0
    have h7 : 7 = x i := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hx i hi).1).mp hd
    have := (hx i hi).2
    omega
  have h0 := hcon 0 (by norm_num)
  have h1 := hcon 1 (by norm_num)
  have h2 := hcon 2 (by norm_num)
  have h3 := hcon 3 (by norm_num)
  have h4 := hcon 4 (by norm_num)
  have h5 := hcon 5 (by norm_num)
  have k0 := key 0 (by norm_num)
  have k1 := key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  have k3 := key 3 (by norm_num)
  have k4 := key 4 (by norm_num)
  have k5 := key 5 (by norm_num)
  have k6 := key 6 (by norm_num)
  norm_num at h0 h1 h2 h3 h4 h5
  omega

end Mod7ChainAux

open Mod7ChainAux in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2_H2_R1.H2 := by
  exact X
