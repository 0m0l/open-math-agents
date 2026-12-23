import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R1

private lemma unitary_prod_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  rcases hn with ⟨hsum, hpos⟩
  have hn0 : n ≠ 0 := hpos.ne'
  let U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hU_eq : U = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [U, Erdos1052.properUnitaryDivisors, Finset.mem_filter, Nat.mem_divisors,
      Finset.mem_insert, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdn, _⟩, hcop⟩
      by_cases hdn_eq : d = n
      · exact Or.inl hdn_eq
      · refine Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hdn hpos,
          lt_of_le_of_ne (Nat.le_of_dvd hpos hdn) hdn_eq⟩, hdn, hcop⟩
    · rintro (rfl | ⟨⟨_, _⟩, hdn, hcop⟩)
      · exact ⟨⟨dvd_refl d, hn0⟩, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right d⟩
      · exact ⟨⟨hdn, hn0⟩, hcop⟩
  have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hU_sum : ∑ d ∈ U, d = 2 * n := by
    rw [hU_eq, Finset.sum_insert hn_not, hsum]
    omega
  let f : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p ^ n.factorization p
  have hf_prod : ∀ s ⊆ n.primeFactors, f s * f (n.primeFactors \ s) = n := by
    intro s hs
    dsimp [f]
    rw [mul_comm, Finset.prod_sdiff hs]
    exact Nat.factorization_prod_pow_eq_self hn0
  have hf_cop : ∀ s ⊆ n.primeFactors, (f s).Coprime (f (n.primeFactors \ s)) := by
    intro s hs
    refine Nat.coprime_prod_left_iff.mpr (fun p hp => ?_)
    refine Nat.coprime_prod_right_iff.mpr (fun q hq => ?_)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hs hp)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq)
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _
  have hf_mem : ∀ s ∈ n.primeFactors.powerset, f s ∈ U := by
    intro s hs
    have hsub : s ⊆ n.primeFactors := Finset.mem_powerset.mp hs
    have hmul := hf_prod s hsub
    have hpos_fs : 0 < f s := by
      dsimp [f]
      exact Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hsub hp)).pos _)
    have hdiv : n / f s = f (n.primeFactors \ s) := by
      conv_lhs => rw [← hmul]
      exact Nat.mul_div_cancel_left _ hpos_fs
    simp only [U, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨f (n.primeFactors \ s), hmul.symm⟩, hn0⟩, hdiv ▸ hf_cop s hsub⟩
  have hf_inj : ∀ s₁ ∈ n.primeFactors.powerset, ∀ s₂ ∈ n.primeFactors.powerset,
      f s₁ = f s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hsub₁ : s₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hs₁
    have hsub₂ : s₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hs₂
    have hdvd_iff : ∀ s ⊆ n.primeFactors, ∀ p ∈ n.primeFactors, p ∣ f s ↔ p ∈ s := by
      intro s hs p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · intro hdvd
        obtain ⟨q, hqs, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd hdvd
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs hqs)
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
        exact hpeq ▸ hqs
      · intro hps
        have he_pos : 0 < n.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
        exact dvd_trans (dvd_pow_self p he_pos.ne') (Finset.dvd_prod_of_mem _ hps)
    ext p
    constructor
    · intro hp₁
      exact (hdvd_iff s₂ hsub₂ p (hsub₁ hp₁)).mp (heq ▸ (hdvd_iff s₁ hsub₁ p (hsub₁ hp₁)).mpr hp₁)
    · intro hp₂
      exact (hdvd_iff s₁ hsub₁ p (hsub₂ hp₂)).mp (heq.symm ▸ (hdvd_iff s₂ hsub₂ p (hsub₂ hp₂)).mpr hp₂)
  have hf_surj : ∀ d ∈ U, ∃ s ∈ n.primeFactors.powerset, f s = d := by
    intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdn, _⟩, hcop⟩
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdn hpos)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn0), ?_⟩
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hpos hdn) (Nat.pos_of_ne_zero hd0)
      rw [← hmul, Nat.factorization_mul hd0 hnd_pos.ne', Finsupp.add_apply]
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h =>
        hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      rw [Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
    dsimp [f]
    rw [Finset.prod_congr rfl (fun p hp => by rw [hfac p hp])]
    exact Nat.factorization_prod_pow_eq_self hd0
  rw [← hU_sum]
  have h1 : ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) =
      ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, p ^ n.factorization p := by
    simpa [add_comm] using (Finset.prod_one_add (s := n.primeFactors) (f := fun p => p ^ n.factorization p))
  rw [h1]
  exact Finset.sum_bij (fun s _ => f s) hf_mem hf_inj
    (fun d hd => let ⟨s, hs, h⟩ := hf_surj d hd; ⟨s, hs, h⟩) (fun _ _ => rfl)

private lemma unitary_two_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hprod_eq := unitary_prod_eq hn
  have hn0 : n ≠ 0 := hn.2.ne'
  by_contra h2not
  have hodd : ∀ p ∈ n.primeFactors, 2 ∣ p ^ n.factorization p + 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h => h2not (h ▸ hp)
    obtain ⟨k, hk⟩ := (hp_prime.odd_of_ne_two hp_ne2).pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  by_cases hcard0 : n.primeFactors.card = 0
  · rw [Finset.card_eq_zero.mp hcard0, Finset.prod_empty] at hprod_eq
    omega
  · by_cases hcard1 : n.primeFactors.card = 1
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
      have hnp : n = p ^ n.factorization p := by
        have := Nat.factorization_prod_pow_eq_self hn0
        rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at this
        exact this.symm
      rw [hp_eq, Finset.prod_singleton] at hprod_eq
      have hp2 : 2 ≤ n := by
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; exact Finset.mem_singleton_self p)
        have he_pos : 1 ≤ n.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization, hp_eq]; exact Finset.mem_singleton_self p))
        calc
          2 ≤ p := hp_prime.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_prime.pos he_pos
          _ = n := hnp.symm
      omega
    · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
      have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hdvd_pair : (p ^ n.factorization p + 1) * (q ^ n.factorization q + 1) ∣
          ∏ r ∈ n.primeFactors, (r ^ n.factorization r + 1) := by
        rw [← Finset.prod_pair (f := fun r => r ^ n.factorization r + 1) hpq]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
      have h4 : 4 ∣ 2 * n := by
        rw [← hprod_eq]
        exact dvd_trans (mul_dvd_mul (hodd p hp) (hodd q hq)) hdvd_pair
      have h2n : 2 ∣ n := by
        obtain ⟨k, hk⟩ := h4
        exact ⟨k, by omega⟩
      exact h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro n hn
  have h2mem := unitary_two_mem hn
  have hprod := unitary_prod_eq hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hv2 : 1 ≤ n.factorization 2 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ h2mem))
  have hsplit : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    have h1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
      simpa [add_comm] using hprod
    rw [← h1]
    exact Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  have hprod_ne0 : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    (Finset.prod_pos (fun p _ => by positivity)).ne'
  have hodd1 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have h2 : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ := h2
    omega
  have hsum_eq : (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 := by
    have hfac := congrArg (fun x => x.factorization 2) hsplit
    rw [Nat.factorization_mul (by positivity) hprod_ne0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd1, zero_add,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finset_sum_apply,
      Nat.factorization_mul (by omega) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two, add_comm] at hfac
    exact hfac
  have hcard_le : (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
    rw [← hsum_eq]
    have h1le : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
      obtain ⟨k, hk⟩ := (hp_prime.odd_of_ne_two hp_ne2).pow (n := n.factorization p)
      have h2dvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
      have hpos : 0 < (1 + p ^ n.factorization p).factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) h2dvd
      omega
    calc
      (n.primeFactors.erase 2).card = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum h1le
  exact ⟨hv2, hsum_eq, hcard_le⟩
