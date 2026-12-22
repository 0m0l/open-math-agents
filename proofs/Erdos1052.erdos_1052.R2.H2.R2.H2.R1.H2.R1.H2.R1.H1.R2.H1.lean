import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R2

/-! Proof of Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R2.H1: unitary perfect reconstruction from a squarefree completion. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro c a S hc ha hS hbal
  set b := 2 ^ a * c
  set P := ∏ p ∈ S, p
  have hcpos : 0 < c := by obtain ⟨k, rfl⟩ := hc; omega
  have hbpos : 0 < b := Nat.mul_pos (pow_pos (by norm_num) a) hcpos
  have hPpos : 0 < P := Finset.prod_pos fun p hp => (hS p hp).1.pos
  have hnpos : 0 < b * P := Nat.mul_pos hbpos hPpos
  have hP_pf : P.primeFactors = S := by
    ext q
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hqd, _⟩
      obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff (fun x => x)).mp hqd
      have heq := ((hS p hp).1.dvd_iff_eq hq.ne_one).mp hqp
      exact heq ▸ hp
    · intro hq
      exact ⟨(hS q hq).1, Finset.dvd_prod_of_mem (fun x => x) hq, hPpos.ne'⟩
  have hP_fac : ∀ q, P.factorization q = if q ∈ S then 1 else 0 := by
    intro q
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl fun p hp => by
      rw [(hS p hp).1.factorization, Finsupp.single_apply]]
    exact Finset.sum_ite_eq' S q (fun _ => 1)
  have hdisj : Disjoint b.primeFactors S := by
    rw [Finset.disjoint_left]
    intro q hqb hqS
    exact (hS q hqS).2 (Nat.dvd_of_mem_primeFactors hqb)
  have hnpf : (b * P).primeFactors = b.primeFactors ∪ S := by
    rw [Nat.primeFactors_mul hbpos.ne' hPpos.ne', hP_pf]
  have h2notS : 2 ∉ S := fun h2 =>
    (hS 2 h2).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have h2notc : ¬ 2 ∣ c := by
    obtain ⟨k, rfl⟩ := hc
    omega
  have hnfac2 : (b * P).factorization 2 = a := by
    rw [Nat.factorization_mul hbpos.ne' hPpos.ne', Finsupp.add_apply, hP_fac 2, if_neg h2notS, add_zero]
    rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) hcpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2notc, add_zero]
  have hnfacS : ∀ p ∈ S, (b * P).factorization p = 1 := by
    intro p hp
    rw [Nat.factorization_mul hbpos.ne' hPpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hS p hp).2, hP_fac p, if_pos hp, zero_add]
  have hnfacb : ∀ p ∈ b.primeFactors, (b * P).factorization p = b.factorization p := by
    intro p hp
    have hpnotS : p ∉ S := Finset.disjoint_left.mp hdisj hp
    rw [Nat.factorization_mul hbpos.ne' hPpos.ne', Finsupp.add_apply, hP_fac p, if_neg hpnotS, add_zero]
  have hprod : ∏ p ∈ (b * P).primeFactors, (1 + p ^ (b * P).factorization p) = 2 * (b * P) := by
    rw [hnpf, Finset.prod_union hdisj]
    have hL : (∏ p ∈ b.primeFactors, (1 + p ^ (b * P).factorization p)) =
        ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) :=
      Finset.prod_congr rfl fun p hp => by rw [hnfacb p hp]
    have hR : (∏ p ∈ S, (1 + p ^ (b * P).factorization p)) = ∏ p ∈ S, (1 + p) :=
      Finset.prod_congr rfl fun p hp => by rw [hnfacS p hp, pow_one]
    rw [hL, hR, hbal, mul_assoc]
  have hup : Erdos1052.IsUnitaryPerfect (b * P) := by
    refine ⟨?_, hnpos⟩
    have hsum := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add hnpos.ne'
    rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne', hprod] at hsum
    omega
  exact ⟨hup, hnfac2, hnfacS⟩
