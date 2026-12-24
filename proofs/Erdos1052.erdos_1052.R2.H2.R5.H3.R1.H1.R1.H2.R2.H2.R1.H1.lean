import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R5.H3.R1.H1.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R5.H3.R1.H1.R1.H2.R2.H2.R1
-- Credit: @NathanNT
-- H1 := ∀ n : ℕ, 0 < n → ∀ P : Finset ℕ, P ⊆ n.primeFactors →     ∃ d : ℕ, d ∣ n ∧ d * d ≤ n ∧ P.card ≤ 2 * (P ∩ d.primeFactors).card + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro n hn P hP
  obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq (Nat.div_le_self P.card 2)
  have hall : (∏ p ∈ P, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hP).trans (Nat.prod_primeFactors_dvd n)
  have hmul : (∏ p ∈ P \ A, p) * (∏ p ∈ A, p) ≤ n := by
    rw [Finset.prod_sdiff hA]
    exact Nat.le_of_dvd hn hall
  -- The smaller product is below the square root, and either part is large enough.
  have usePart (S : Finset ℕ) (hS : S ⊆ P) (hs : P.card / 2 ≤ S.card)
      (hsq : (∏ p ∈ S, p) * (∏ p ∈ S, p) ≤ n) :
      ∃ d : ℕ, d ∣ n ∧ d * d ≤ n ∧ P.card ≤ 2 * (P ∩ d.primeFactors).card + 1 := by
    let d := ∏ p ∈ S, p
    have hd : d ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hS).trans hall
    refine ⟨d, hd, hsq, ?_⟩
    have hsub : S ⊆ P ∩ d.primeFactors := by
      intro p hp
      exact Finset.mem_inter.mpr ⟨hS hp, Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp (hP (hS hp))).1,
          Finset.dvd_prod_of_mem (fun x : ℕ => x) hp, ne_zero_of_dvd_ne_zero hn.ne' hd⟩⟩
    have := Finset.card_le_card hsub
    omega
  rcases le_total (∏ p ∈ P \ A, p) (∏ p ∈ A, p) with h | h
  · refine usePart (P \ A) Finset.sdiff_subset ?_ ((Nat.mul_le_mul_left _ h).trans hmul)
    rw [Finset.card_sdiff_of_subset hA, hc]
    omega
  · exact usePart A hA hc.ge ((Nat.mul_le_mul_right _ h).trans hmul)
