import OMAReductions.R_Erdos1052_erdos_1052_R48_H2_R1

/-!
Proof of `Erdos1052.erdos_1052.R48.H2.R1.H1`:
Exact 2-adic valuation balance and prime-factor count bound for unitary perfect numbers.
-/

open Finset

private theorem prod_one_add_pow_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h1 : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
    have hset : n.divisors.filter (fun d => Nat.Coprime d (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
        Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hdn, _⟩, hcop⟩
        by_cases hdn_eq : d = n
        · left; exact hdn_eq
        · right
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn.2
          have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn.2 hdn) hdn_eq
          exact ⟨⟨hd_pos, hd_lt⟩, hdn, hcop⟩
      · rintro (h | ⟨⟨_, _⟩, hdn, hcop⟩)
        · rw [h]
          exact ⟨⟨dvd_refl n, hn0⟩, by rw [Nat.div_self hn.2]; exact Nat.coprime_one_right n⟩
        · exact ⟨⟨hdn, hn0⟩, hcop⟩
    have hn_not : n ∉ Erdos1052.properUnitaryDivisors n := by
      simp [Erdos1052.properUnitaryDivisors]
    rw [hset, Finset.sum_insert hn_not, hn.1, two_mul]
  have hmul :
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) =
        ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d := by
    have hgen : ∀ k : ℕ, k ≠ 0 →
        (∏ p ∈ k.primeFactors, (1 + p ^ k.factorization p)) =
          ∑ d ∈ k.divisors.filter (fun d => Nat.Coprime d (k / d)), d := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk0
        by_cases hk1 : k = 1
        · subst hk1
          simp
          decide
        · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
          set e := k.factorization p
          set m := k / p ^ e
          have he_pos : 0 < e := hp.factorization_pos_of_dvd hk0 hpk
          have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
          have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
          have hkm : k = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
          have hm0 : m ≠ 0 := by
            intro hm0
            rw [hm0, mul_zero] at hkm
            exact hk0 hkm
          have hcop : Nat.Coprime (p ^ e) m := by
            have hndvd : ¬ p ∣ m := by
              intro hpm
              have hpe1 : p ^ (e + 1) ∣ k := by
                rw [hkm, pow_succ]
                exact mul_dvd_mul_left (p ^ e) hpm
              have := (hp.pow_dvd_iff_le_factorization hk0).mp hpe1
              omega
            exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
          have hm_lt : m < k := by
            have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
            have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            calc m = 1 * m := (one_mul m).symm
              _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm_pos
              _ = k := hkm.symm
          have hih := ih m hm_lt hm0
          have hpf_eq : k.primeFactors = insert p m.primeFactors := by
            rw [hkm, Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hm0,
              Nat.primeFactors_pow p he_pos.ne', hp.primeFactors]
            ext q
            simp
          have hp_not_m : p ∉ m.primeFactors := by
            intro hmem
            have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hmem
            have : p ∣ Nat.gcd (p ^ e) m := Nat.dvd_gcd (dvd_pow_self p he_pos.ne') hpm
            rw [hcop.gcd_eq_one] at this
            exact hp.not_dvd_one this
          have hfac_m : ∀ q ∈ m.primeFactors, k.factorization q = m.factorization q := by
            intro q hq
            have hqp : q ≠ p := fun h => hp_not_m (h ▸ hq)
            rw [hkm, Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hm0, Finsupp.add_apply,
              hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
          have hlhs :
              (∏ q ∈ k.primeFactors, (1 + q ^ k.factorization q)) =
                (1 + p ^ e) * (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) := by
            rw [hpf_eq, Finset.prod_insert hp_not_m]
            congr 1
            exact Finset.prod_congr rfl (fun q hq => by rw [hfac_m q hq])
          rw [hlhs, hih]
          set U : ℕ → Finset ℕ := fun x => x.divisors.filter (fun d => Nat.Coprime d (x / d))
          have hdisj : Disjoint (U m) (Finset.image (fun d => p ^ e * d) (U m)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
            have hxm : p ^ e * d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx1).1
            have hpm : p ∣ m := (dvd_pow_self p he_pos.ne').trans (dvd_trans (dvd_mul_right _ _) hxm)
            exact hp_not_m (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩)
          have hU_eq : U k = U m ∪ Finset.image (fun d => p ^ e * d) (U m) := by
            ext d
            simp only [U, Finset.mem_filter, Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨⟨hdk, _⟩, hdcop⟩
              by_cases hp_d : p ∣ d
              · right
                have hpe_d : p ^ e ∣ d := by
                  have hndvd_q : ¬ p ∣ k / d := by
                    intro hq
                    have := Nat.dvd_gcd hp_d hq
                    rw [hdcop.gcd_eq_one] at this
                    exact hp.not_dvd_one this
                  have hkm' : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
                  have hcop_q : Nat.Coprime (p ^ e) (k / d) :=
                    (hp.coprime_iff_not_dvd.mpr hndvd_q).pow_left e
                  exact hcop_q.dvd_of_dvd_mul_right (hkm' ▸ hpe_dvd)
                obtain ⟨d', rfl⟩ := hpe_d
                refine ⟨d', ⟨⟨?_, hm0⟩, ?_⟩, rfl⟩
                · rw [hkm] at hdk
                  exact Nat.dvd_of_mul_dvd_mul_left hpe_pos hdk
                · have hdiv_eq : k / (p ^ e * d') = m / d' := by
                    rw [hkm, Nat.mul_div_mul_left _ _ hpe_pos]
                  rw [hdiv_eq] at hdcop
                  exact (Nat.coprime_mul_iff_left.mp hdcop).2
              · left
                have hcop_d : Nat.Coprime (p ^ e) d := (hp.coprime_iff_not_dvd.mpr hp_d).pow_left e
                have hdm : d ∣ m := hcop_d.symm.dvd_of_dvd_mul_left (hkm ▸ hdk)
                have hdiv_eq : k / d = p ^ e * (m / d) := by
                  rw [hkm, Nat.mul_div_assoc _ hdm]
                rw [hdiv_eq] at hdcop
                exact ⟨⟨hdm, hm0⟩, (Nat.coprime_mul_iff_right.mp hdcop).2⟩
            · rintro (⟨⟨hdm, _⟩, hdcop⟩ | ⟨d', ⟨⟨hdm, _⟩, hdcop⟩, rfl⟩)
              · have hdk : d ∣ k := hkm ▸ dvd_mul_of_dvd_right hdm (p ^ e)
                have hdiv_eq : k / d = p ^ e * (m / d) := by
                  rw [hkm, Nat.mul_div_assoc _ hdm]
                have hcop_d : Nat.Coprime d (p ^ e) := (hcop.coprime_dvd_right hdm).symm
                exact ⟨⟨hdk, hk0⟩, by rw [hdiv_eq]; exact hcop_d.mul_right hdcop⟩
              · have hdk : p ^ e * d' ∣ k := hkm ▸ mul_dvd_mul_left (p ^ e) hdm
                have hdiv_eq : k / (p ^ e * d') = m / d' := by
                  rw [hkm, Nat.mul_div_mul_left _ _ hpe_pos]
                have hcop_q : Nat.Coprime (p ^ e) (m / d') :=
                  hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hdm)
                exact ⟨⟨hdk, hk0⟩, by rw [hdiv_eq]; exact hcop_q.mul_left hdcop⟩
          change (1 + p ^ e) * ∑ d ∈ U m, d = ∑ d ∈ U k, d
          rw [hU_eq, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpe_pos h),
            ← Finset.mul_sum]
          ring
    exact hgen n hn0
  rw [hmul, h1]

private theorem two_dvd_of_unitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  by_contra h2
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod_one_add_pow_eq_two_mul hn
  have hv2 : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 = 1 := by
    rw [hprod, Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd h2, add_zero]
  rw [Nat.factorization_prod (g := fun p => 1 + p ^ n.factorization p) (fun p _ => by positivity),
    Finsupp.finsetSum_apply] at hv2
  have hcard_le : n.primeFactors.card ≤ 1 := by
    have h1 : ∀ p ∈ n.primeFactors, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun h => h2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have hodd : Odd p := hpp.odd_of_ne_two hp2
      have heven : 2 ∣ 1 + p ^ n.factorization p := by
        obtain ⟨k, hk⟩ := hodd.pow (n := n.factorization p)
        exact ⟨k + 1, by omega⟩
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
    have hsum : n.primeFactors.card ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
      simpa using Finset.card_nsmul_le_sum n.primeFactors _ 1 h1
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
  · have hpf : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
    rw [hpf, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ n.primeFactors := by rw [hpf]; simp
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    have hpe : n = p ^ n.factorization p := by
      have hrec := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at hrec
      exact hrec.symm
    rw [hpf, Finset.prod_singleton] at hprod
    have hpe_ge2 : 2 ≤ p ^ n.factorization p := by
      have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
      calc 2 ≤ p := hpp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos hpos
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R48_H2_R1.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2dvd : 2 ∣ n := two_dvd_of_unitaryPerfect hn
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have ha_pos : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd hn0 h2dvd
  have hprod := prod_one_add_pow_eq_two_mul hn
  have hv2_eq :
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 = n.factorization 2 + 1 := by
    rw [hprod, Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  rw [Nat.factorization_prod (g := fun p => 1 + p ^ n.factorization p) (fun p _ => by positivity),
    Finsupp.finsetSum_apply] at hv2_eq
  rw [← Finset.sum_erase_add _ _ h2mem] at hv2_eq
  have h2odd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ha_pos.ne'
    intro hd
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_left h2pow).mp hd)
  rw [Nat.factorization_eq_zero_of_not_dvd h2odd, add_zero] at hv2_eq
  refine ⟨hv2_eq, ?_⟩
  have h1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hodd : Odd p := hpp.odd_of_ne_two hp2
    have heven : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := hodd.pow (n := n.factorization p)
      exact ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  have hcard_erase :
      (n.primeFactors.erase 2).card ≤
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    simpa using Finset.card_nsmul_le_sum (n.primeFactors.erase 2) _ 1 h1
  have hcard : n.primeFactors.card = (n.primeFactors.erase 2).card + 1 :=
    (Finset.card_erase_add_one h2mem).symm
  omega
