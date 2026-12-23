import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H3.R1
-- Credit: @shtorin
-- Uses the merged balance equation prod_eq_two_mul of reduction Erdos1052.erdos_1052.R1 (credit: adammcarter)
-- and seed_dvd_two_mul of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1.H2 := by
  intro n hn S _ _ _ ha _ _ hs _ _ _ _
  refine ⟨((Nat.coprime_two_right.2 (Nat.even_pow.2 ⟨even_two, by omega⟩).one_add).pow_right
    (padicValNat 2 n + 1)).dvd_of_dvd_mul_left ?_, hs, fun q hq r hr hr2 hd => ?_⟩
  · rw [pow_succ', mul_assoc, Nat.mul_div_cancel' pow_padicValNat_dvd, add_comm]
    exact R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.seed_dvd_two_mul hn ha
  have hrn := ((Nat.coprime_primes hr Nat.prime_two).2 hr2).dvd_of_dvd_mul_left
    (hd.trans ((Finset.dvd_prod_of_mem _ (Finset.mem_of_mem_erase hq)).trans
      (R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn).dvd))
  exact ⟨by simp [*, hn.2.ne'], fun h => hr.not_dvd_one
    ((Nat.dvd_add_left (Nat.dvd_ordProj_of_dvd hn.2.ne' hr hrn)).1 (h ▸ hd))⟩
