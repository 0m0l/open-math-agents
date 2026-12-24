import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

/-!
The 83 case of the canonical `odd_sieve_extra` in the sibling reduction
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R3`
supplies the arithmetic certificate below (Git blob 62df27658fd5c07e046fa9f7d20d6fa6e48c7708).
The binary component forces 997 into the prime support. Its unitary component
then forces 499, which violates the registered restriction modulo five.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (fac_one mem_pf odd_dvd seed_dvd single_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1 (two_pow_add_one_dvd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hS _ _ _ h4 _ _ hres
  intros
  have hd : 83 ∣ padicValNat 2 n := by assumption
  exfalso
  have binary : 1 + 2 ^ padicValNat 2 n ∣ n := by
    rw [Nat.add_comm 1]
    exact two_pow_add_one_dvd h (by omega)
  have hq : 997 ∣ n :=
    (by decide +kernel : 997 ∣ 2 ^ (2 * 83) + 1).trans ((seed_dvd h4 (by decide) hd).trans binary)
  have hqmem := mem_pf h.2.ne' (by norm_num : Nat.Prime 997) hq
  have component := single_dvd h hqmem
  rw [fac_one h.2.ne' hS hqmem (by decide) (by decide), pow_one] at component
  have hr : 499 ∣ n := odd_dvd (by decide) ((by decide : 499 ∣ 1 + 997).trans component)
  exact (hres 499 (mem_pf h.2.ne' (by norm_num) hr) (by decide) (by decide)
    (by decide) (by decide)).2 (by decide)
