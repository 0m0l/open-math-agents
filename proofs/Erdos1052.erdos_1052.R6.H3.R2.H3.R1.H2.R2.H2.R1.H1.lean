-- Credit: @longvvy
import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1
import Mathlib.Tactic

/-!
For a unitary perfect number `n`, the unitary divisor sum satisfies
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
Taking the `q`-adic valuation at an odd prime `q` yields the desired budget inequality.
-/

namespace Erdos1052ValBudget

private def unitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}

private lemma sum_unitaryDivisors_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ d ∈ unitaryDivisors n, d = 2 * n := by
  have hpos : 0 < n := hn.2
  have hn_notin : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hunion : unitaryDivisors n = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [unitaryDivisors, Erdos1052.properUnitaryDivisors, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, hle⟩, hdvd, hcop⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · exact Or.inr ⟨⟨h1, lt_of_le_of_ne hle hdn⟩, hdvd, hcop⟩
    · rintro (hdn | ⟨⟨h1, hlt⟩, hdvd, hcop⟩)
      · rw [hdn]
        exact ⟨⟨hpos, le_rfl⟩, dvd_refl n, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right n⟩
      · exact ⟨⟨h1, le_of_lt hlt⟩, hdvd, hcop⟩
  rw [hunion, Finset.sum_insert hn_notin, hn.1, two_mul]

private lemma prod_one_add_primeFactors_eq_sum_unitary {n : ℕ} (hn_pos : 0 < n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = ∑ d ∈ unitaryDivisors n, d := by
  have hn_ne : n ≠ 0 := hn_pos.ne'
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro T hT
    have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    let d := ∏ p ∈ T, p ^ n.factorization p
    let d' := ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p
    have hmul : d * d' = n := by
      dsimp only [d, d']
      rw [mul_comm, Finset.prod_sdiff hTsub]
      exact Nat.prod_factorization_pow_eq_self hn_ne
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hTsub hp)).pos _
    have hd_dvd : d ∣ n := ⟨d', hmul.symm⟩
    have hdiv : n / d = d' := by
      rw [← hmul, Nat.mul_div_cancel_left d' hd_pos]
    have hcop : d.Coprime d' := by
      dsimp only [d, d']
      refine Nat.coprime_prod_left_iff.mpr fun p hp =>
        Nat.coprime_prod_right_iff.mpr fun r hr => ?_
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors (hTsub hp)
      have hr' : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1
      have hne : p ≠ r := fun h => (Finset.mem_sdiff.mp hr).2 (h ▸ hp)
      exact ((Nat.coprime_primes hp' hr').mpr hne).pow _ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_of_dvd hn_pos hd_dvd⟩, hd_dvd, ?_⟩
    rwa [hdiv]
  · intro T₁ hT₁ T₂ hT₂ heq
    have hsub : ∀ {A B : Finset ℕ}, A ⊆ n.primeFactors → B ⊆ n.primeFactors →
        (∏ p ∈ A, p ^ n.factorization p) = (∏ p ∈ B, p ^ n.factorization p) → A ⊆ B := by
      intro A B hA hB hAB p hpA
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hA hpA)
      have hfp_pos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hA hpA))
      have hp_dvd_A : p ∣ ∏ r ∈ A, r ^ n.factorization r :=
        dvd_trans (dvd_pow_self p hfp_pos.ne') (Finset.dvd_prod_of_mem _ hpA)
      rw [hAB] at hp_dvd_A
      obtain ⟨r, hrB, hpr⟩ := hp_prime.prime.dvd_finsetProd_iff _ |>.mp hp_dvd_A
      have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (hB hrB)
      have hpr' : p ∣ r := hp_prime.dvd_of_dvd_pow hpr
      have heq_pr : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp hpr'
      exact heq_pr ▸ hrB
    exact Finset.Subset.antisymm
      (hsub (Finset.mem_powerset.mp hT₁) (Finset.mem_powerset.mp hT₂) heq)
      (hsub (Finset.mem_powerset.mp hT₂) (Finset.mem_powerset.mp hT₁) heq.symm)
  · intro d hd
    simp only [unitaryDivisors, Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, _⟩, hd_dvd, hd_cop⟩ := hd
    have hd_ne : d ≠ 0 := by omega
    have hq_ne : n / d ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hd_dvd
      rw [h0, mul_zero] at this
      exact hn_ne this.symm
    have hTsub : d.primeFactors ⊆ n.primeFactors :=
      Nat.primeFactors_mono hd_dvd hn_ne
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr hTsub, ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_ndvd_q : ¬ p ∣ (n / d) := by
        intro hpq
        have hpg : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_dvd_d hpq
        rw [hd_cop] at hpg
        exact hp_prime.not_dvd_one hpg
      have hq_fac : (n / d).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_q
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
      rw [hmul, Nat.factorization_mul hd_ne hq_ne, Finsupp.add_apply, hq_fac, add_zero]
    rw [Finset.prod_congr rfl (fun p hp => by rw [hfac_eq p hp])]
    exact Nat.prod_factorization_pow_eq_self hd_ne
  · intro _ _; rfl

private theorem solve_H1 :
    OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1.H1 := by
  intro n hn q hq hq2 S hS
  have hn_ne : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [prod_one_add_primeFactors_eq_sum_unitary hn.2, sum_unitaryDivisors_eq_two_mul hn]
  have hfac_prod : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q =
      n.factorization q := by
    have hnz : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by positivity
    have h1 := congrArg (fun m => m.factorization q) hprod
    rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn_ne, Finsupp.add_apply] at h1
    have h2q : (2 : ℕ).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    rwa [h2q, zero_add] at h1
  rw [← hfac_prod, ← Finset.sum_sdiff hS]
  apply Nat.add_le_add_right
  calc ((n.primeFactors \ S).filter (fun p => q ∣ 1 + p ^ n.factorization p)).card
      = ∑ _p ∈ (n.primeFactors \ S).filter (fun p => q ∣ 1 + p ^ n.factorization p), 1 := by
        simp
    _ ≤ ∑ p ∈ (n.primeFactors \ S).filter (fun p => q ∣ 1 + p ^ n.factorization p),
          (1 + p ^ n.factorization p).factorization q := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hdvd : q ∣ 1 + p ^ n.factorization p := (Finset.mem_filter.mp hp).2
        exact (hq.dvd_iff_one_le_factorization (by positivity)).mp hdvd
    _ ≤ ∑ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p).factorization q :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Erdos1052ValBudget

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2_H2_R1.H1 :=
  Erdos1052ValBudget.solve_H1
