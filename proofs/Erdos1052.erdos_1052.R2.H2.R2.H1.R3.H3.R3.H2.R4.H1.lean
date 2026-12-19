import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4

theorem OMA.aux_fprod {α : Type*} (S : Finset α) (g : α → ℕ) (h : ∀ x ∈ S, g x ≠ 0) :
    (∏ x ∈ S, g x).factorization 2 = ∑ x ∈ S, (g x).factorization 2 := by
  rw [Nat.factorization_prod h, Finsupp.finsetSum_apply]

theorem OMA.aux_core (c a : ℕ) (S : Finset ℕ) (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q)) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ∧
    (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ q ∈ S, (1 + q).factorization 2) = a + 1 ∧
    S.card + (S.filter (fun q => q % 4 = 3)).card ≤ ∑ q ∈ S, (1 + q).factorization 2 ∧
    c.primeFactors.card ≤ ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 := by
  have hc2 : ¬ 2 ∣ c := hc.not_two_dvd_nat
  have hc0 : c ≠ 0 := fun h => hc2 (h ▸ dvd_zero 2)
  have hp0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have h2b : 2 ∣ 2 ^ a * c := Dvd.dvd.mul_right h2a c
  have h2nc : 2 ∉ c.primeFactors := fun h => hc2 (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hp0 hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    rfl
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hp0 hc0, Nat.factorization_pow, Nat.prime_two.factorization]
    simp [Nat.factorization_eq_zero_of_not_dvd hc2]
  have hfq : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2nc (h ▸ hq)
    rw [Nat.factorization_mul hp0 hc0, Nat.factorization_pow, Nat.prime_two.factorization]
    simp [Finsupp.single_apply, hq2.symm]
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
    rw [hpf, Finset.prod_insert h2nc, hf2]
    congr 1
    exact Finset.prod_congr rfl (fun q hq => by rw [hfq q hq])
  have hSodd : ∀ q ∈ S, q % 2 = 1 := by
    intro q hq
    obtain ⟨hqp, hqb⟩ := hS q hq
    rcases hqp.eq_two_or_odd with e | e
    · exact absurd (e ▸ h2b) hqb
    · exact e
  have hcodd : ∀ q ∈ c.primeFactors, (q ^ c.factorization q) % 2 = 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have : q % 2 = 1 := by
      rcases hqp.eq_two_or_odd with e | e
      · exact absurd (e ▸ hq) h2nc
      · exact e
    rw [Nat.pow_mod, this]; simp
  have hS1 : ∀ q ∈ S, 1 ≤ (1 + q).factorization 2 := by
    intro q hq
    have := hSodd q hq
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (by omega)
  have hS2 : ∀ q ∈ S, q % 4 = 3 → 2 ≤ (1 + q).factorization 2 := by
    intro q hq h4
    have h : 2 ^ 2 ∣ 1 + q := by norm_num; omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h
  have hC1 : ∀ q ∈ c.primeFactors, 1 ≤ (1 + q ^ c.factorization q).factorization 2 := by
    intro q hq
    have := hcodd q hq
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (by omega)
  have hPS : ¬ 2 ∣ ∏ q ∈ S, q := by
    intro h
    obtain ⟨q, hq, h2⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp Nat.prime_two) _).mp h
    have := hSodd q hq
    omega
  have hPS0 : (∏ q ∈ S, q) ≠ 0 := fun h => hPS (h ▸ dvd_zero 2)
  have hodd1 : ¬ 2 ∣ 1 + 2 ^ a := by omega
  have hL : ((∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q))).factorization 2 =
      (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ q ∈ S, (1 + q).factorization 2) := by
    have n1 : (1 + 2 ^ a) ≠ 0 := by omega
    have n2 : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
    have n3 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
    rw [hu, Nat.factorization_mul (mul_ne_zero n1 n2) n3, Nat.factorization_mul n1 n2]
    simp only [Finsupp.add_apply]
    rw [OMA.aux_fprod _ _ (fun q _ => by omega), OMA.aux_fprod _ _ (fun q _ => by omega),
      Nat.factorization_eq_zero_of_not_dvd hodd1, zero_add]
  have hR : ((2 * (2 ^ a * c)) * (∏ q ∈ S, q)).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (by positivity) hPS0,
      Nat.factorization_mul (by norm_num) (mul_ne_zero hp0 hc0)]
    simp only [Finsupp.add_apply]
    rw [hf2, Nat.prime_two.factorization, Nat.factorization_eq_zero_of_not_dvd hPS]
    simp
    omega
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [← hL, heq, hR]
  · rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    have h1 := hS1 q hq
    split_ifs with h
    · have := hS2 q hq h; omega
    · omega
  · rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hC1

theorem OMA.aux_main : ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
    u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
    u = (1 + 2 ^ a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) ∧
    (∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2) +
      (∑ q ∈ S, (1 + q).factorization 2) = a + 1 ∧
    S.card + (S.filter (fun q => q % 4 = 3)).card ≤ a + 1 := by
  intro c a S hc ha b u hS heq
  obtain ⟨h1, h2, h3, h4⟩ := OMA.aux_core c a S hc (by omega) hS heq
  exact ⟨h1, h2, by omega⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4.H1 := OMA.aux_main
