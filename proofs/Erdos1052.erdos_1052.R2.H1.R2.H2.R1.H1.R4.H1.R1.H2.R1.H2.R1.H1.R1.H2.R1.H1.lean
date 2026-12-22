import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1,
-- solved in proofs/Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.lean (LTS 22403eb). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/22403ebade1bcf69904271a5bd763e8b77b8d924/proofs/Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1.lean (via LTS Wiki)

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1
-- Credit: @Miaozhh233
-- The unitary divisor identities used below are provided by the ancestor R2
-- (credit there to @ubuwaits and @adammcarter).

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn q _ hq
  have prod : (∏ r ∈ n.primeFactors, (r ^ n.factorization r + 1)) = 2 * n := by
    simp_rw [add_comm (_ ^ _) 1]
    exact (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have eq := congrArg (fun k : ℕ => k.factorization q) prod
  rw [Nat.factorization_prod_apply (S := n.primeFactors) (g := fun r => r ^ n.factorization r + 1)
      (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg hq.symm, zero_add] at eq
  exact eq.symm
