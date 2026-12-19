import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H2: q^a_q divides the balance product with its own factor removed (shorter proof).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1.H2 := by
  intro n _ S R _ hb q hq
  obtain ⟨hm, -, h1⟩ := Finset.mem_filter.1 hq
  have h := ((Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq).mul_left
    (2 ^ (n.factorization 2 + 1))).mul_right (∏ p ∈ S, p)
  rw [← hb, ← R.mul_prod_erase _ hq] at h
  refine ⟨by have := Finsupp.mem_support_iff.1 (n.support_factorization ▸ hm); omega,
    (Nat.coprime_add_self_right.2 (Nat.coprime_one_right _)).dvd_of_dvd_mul_left ?_⟩
  convert h using 1 <;> first | rfl | ring
