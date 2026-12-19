import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3_H2_R1

-- Credit: @longvvy

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3_H2_R1.H1 := by
  intro n hn q hq hq3
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
    rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne']
    exact hsum
  have hq3_prod : q ^ 3 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hbal]
    exact dvd_mul_of_dvd_right hq3 2
  have hq_prod : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    dvd_trans (dvd_pow_self q (by decide : 3 ≠ 0)) hq3_prod
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hq_prod
  by_cases hother : ∃ r ∈ n.primeFactors.erase p, q ∣ 1 + r ^ n.factorization r
  · obtain ⟨r, hr_erase, hqr⟩ := hother
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr_erase
    exact Or.inr ⟨p, hp, r, hr, hne.symm, Nat.dvd_gcd hqp hqr⟩
  · rw [← Finset.mul_prod_erase n.primeFactors (fun t => 1 + t ^ n.factorization t) hp] at hq3_prod
    have hcop : Nat.Coprime (q ^ 3)
        (∏ r ∈ n.primeFactors.erase p, (1 + r ^ n.factorization r)) := by
      refine Nat.Coprime.pow_left 3 ?_
      refine Nat.Coprime.prod_right fun r hr => ?_
      exact hq.coprime_iff_not_dvd.mpr fun hd => hother ⟨r, hr, hd⟩
    exact Or.inl ⟨p, hp, hcop.dvd_of_dvd_mul_right hq3_prod⟩
