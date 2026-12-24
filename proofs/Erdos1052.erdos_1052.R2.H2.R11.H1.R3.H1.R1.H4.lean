import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1

-- Credit: @JinhyeokYun
-- Apply the capacity lemma in the upstream R2.H2.R11 reduction.
-- The external factor is 3^9. No member of P divides that factor,
-- so each member can occur in the odd part of just one successor.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R3_H1_R1.H4 := by
  intro a P primes balance q hq p hp r hr _ _ dp dr
  have away (v : ℕ) (hv : v ∈ P) : v.Prime ∧ v ≠ 2 ∧ ¬v ∣ 19683 := by
    obtain ⟨pr,odd,no⟩ := primes v hv
    refine ⟨pr,odd,?_⟩
    intro dv
    rw [show (19683 : ℕ) = 3^9 by decide] at dv
    have eq := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp
      (pr.dvd_of_dvd_pow dv)
    apply no
    rw [eq]
    simp
  have cap : (∏ v ∈ P, ordCompl[2] (v+1)) ∣ 19683 * ∏ v ∈ P, v :=
    balance ▸ dvd_mul_left _ _
  exact Core1594323Support.Sparse139.unique_consumers away cap q hq p hp r hr dp dr

