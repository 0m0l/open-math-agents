import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Deldor14
/-! The displayed divisor of 11^512 + 1 was located with FactorDB.
   As in #299976, only its residues are needed. Here the valuation congruence is given modulo 4. The parent lemmas are due to @rudyschnare-tech. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1 (ud_pow_add_one_dvd ledger3_kill)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ ha _ _ _ _ _ he _ _ _ _ _ _ _ _ _ _ _
  exfalso
  obtain ⟨hp, _, hd⟩ := (hs 11).mpr rfl
  have hm : 11 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 11 (by decide : (2 : ℕ) ≠ 0)).trans hd, hn.2.ne'⟩
  have hdiv : 1578535964835518545627495431146947018052208210150401 ∣ 11 ^ 512 + 1 :=
    Nat.dvd_of_mod_eq_zero (by decide +kernel)
  have hc := hdiv.trans (ud_pow_add_one_dvd hn hm (K := 512) he)
  exact ledger3_kill hn hs (by decide) (by decide) ha hc
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
