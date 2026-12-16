import OMAReductions.R_arxiv_2207_02509_R1

-- Credit: @longvvy

namespace OMA.R_arxiv_2207_02509_R1_H2

open OMA.S_arxiv_2207_02509 OMA.R_arxiv_2207_02509_R1

private lemma isSquare_of_even_fac {a : ℕ} (ha : a ≠ 0)
    (hfac : ∀ q : ℕ, Even (a.factorization q)) : IsSquare a := by
  refine ⟨∏ q ∈ a.primeFactors, q ^ (a.factorization q / 2), ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self ha
  conv_lhs => rw [← hprod]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← pow_add]
  obtain ⟨m, hm⟩ := hfac q
  congr 1
  omega

private lemma isSquare_left_of_coprime_mul {a b : ℕ} (hcop : a.Coprime b)
    (hsq : IsSquare (a * b)) : IsSquare a := by
  rcases hsq with ⟨k, hk⟩
  have hsq' : a * b = k ^ 2 := by simpa [sq] using hk
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by simp⟩
  by_cases hb : b = 0
  · subst hb; simp at hcop; subst hcop; exact ⟨1, by simp⟩
  apply isSquare_of_even_fac ha
  intro q
  by_cases hq : q ∈ a.primeFactors
  · have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
    have hqa : q ∣ a := (Nat.mem_primeFactors.mp hq).2.1
    have hqb : ¬ q ∣ b := fun h => hqp.not_dvd_one (hcop ▸ Nat.dvd_gcd hqa h)
    have hbz : b.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqb
    have hev : Even ((a * b).factorization q) := by
      rw [hsq', Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact even_two_mul _
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hbz, add_zero] at hev
    exact hev
  · rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hq)]
    exact ⟨0, rfl⟩

private lemma isSquare_of_coprime_mul {a b : ℕ} (hcop : a.Coprime b)
    (hsq : IsSquare (a * b)) : IsSquare a ∧ IsSquare b :=
  ⟨isSquare_left_of_coprime_mul hcop hsq,
   isSquare_left_of_coprime_mul hcop.symm (mul_comm a b ▸ hsq)⟩

private lemma coprime_mul_eq_p_mul_sq {p a b : ℕ} (hp : p.Prime) (hcop : a.Coprime b)
    {k : ℕ} (heq : a * b = p * k ^ 2) :
    (∃ u v : ℕ, a = p * u ^ 2 ∧ b = v ^ 2) ∨ (∃ u v : ℕ, a = u ^ 2 ∧ b = p * v ^ 2) := by
  have hpdvd : p ∣ a * b := ⟨k ^ 2, heq⟩
  rcases hp.dvd_mul.mp hpdvd with hpa | hpb
  · left
    obtain ⟨a', rfl⟩ := hpa
    have hcop' : a'.Coprime b := hcop.coprime_mul_left
    have heq' : a' * b = k ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith only [heq])
    have ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := isSquare_of_coprime_mul hcop' ⟨k, by simpa [sq] using heq'⟩
    exact ⟨u, v, by rw [hu, sq], by rw [hv, sq]⟩
  · right
    obtain ⟨b', rfl⟩ := hpb
    have hcop' : a.Coprime b' := hcop.symm.coprime_mul_left.symm
    have heq' : a * b' = k ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith only [heq])
    have ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := isSquare_of_coprime_mul hcop' ⟨k, by simpa [sq] using heq'⟩
    exact ⟨u, v, by rw [hu, sq], by rw [hv, sq]⟩

private lemma sq_mod_four (n : ℕ) : n ^ 2 % 4 = if n % 2 = 0 then 0 else 1 := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rw [sq, Nat.mul_mod]
  rcases h with h | h | h | h <;> simp [h] <;> omega

private lemma sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rw [sq, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma descent_cover {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 1) :
    ∀ V : ℕ, ∀ U W d : ℕ, 0 < U → 0 < V → 0 < W → 0 < d →
      V.Coprime d → V ^ 2 + p * d ^ 2 = U ^ 2 → V ^ 2 = W ^ 2 + p * d ^ 2 →
      (∃ x u v w : ℚ, (p : ℚ) < x ∧ x + p = p * u ^ 2 ∧ x = 1 * v ^ 2 ∧ x - p = p * w ^ 2) ∨
      (∃ x u v w : ℚ, (p : ℚ) < x ∧ x + p = p * u ^ 2 ∧ x = p * v ^ 2 ∧ x - p = 1 * w ^ 2) ∨
      (∃ x u v w : ℚ, (p : ℚ) < x ∧ x + p = 1 * u ^ 2 ∧ x = p * v ^ 2 ∧ x - p = p * w ^ 2) := by
  intro V
  induction V using Nat.strong_induction_on with
  | h V ih =>
    intro U W d hU hV hW hd hcop hplus hminus
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
    have hp4 : p % 4 = 1 := by omega
    have hVodd : V % 2 = 1 := by
      by_contra hVe
      have hV2 : V % 2 = 0 := by omega
      have hdo : d % 2 = 1 := by
        by_contra hde
        have h2V : 2 ∣ V := Nat.dvd_of_mod_eq_zero hV2
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
        exact Nat.prime_two.not_dvd_one (hcop ▸ Nat.dvd_gcd h2V h2d)
      have hmod4 := congrArg (· % 4) hminus
      rw [Nat.add_mod, Nat.mul_mod, hp4, sq_mod_four V, sq_mod_four W, sq_mod_four d,
        if_pos hV2, if_neg (by omega : d % 2 ≠ 0)] at hmod4
      split_ifs at hmod4 <;> omega
    have hdeven : d % 2 = 0 := by
      by_contra hdo
      have hmod4 := congrArg (· % 4) hplus
      rw [Nat.add_mod, Nat.mul_mod, hp4, sq_mod_four V, sq_mod_four U, sq_mod_four d,
        if_neg (by omega : V % 2 ≠ 0), if_neg hdo] at hmod4
      split_ifs at hmod4 <;> omega
    have hUodd : U % 2 = 1 := by
      have h := congrArg (· % 2) hplus
      rw [Nat.add_mod, Nat.mul_mod, sq_mod_two V, sq_mod_two d, sq_mod_two U, hVodd, hdeven] at h
      omega
    have hWodd : W % 2 = 1 := by
      have h := congrArg (· % 2) hminus
      rw [Nat.add_mod, Nat.mul_mod, sq_mod_two V, sq_mod_two d, sq_mod_two W, hVodd, hdeven] at h
      omega
    have hWU : W < U := by nlinarith only [hplus, hminus, hp.pos, hd, hU, hW]
    let d2 := d / 2
    have hd2_eq : 2 * d2 = d := by omega
    have hd2_pos : 0 < d2 := by omega
    let r := (U + W) / 2
    let s := (U - W) / 2
    have hrs_add : r + s = U := by omega
    have hrs_sub : r - s = W := by omega
    have hr_pos : 0 < r := by omega
    have hs_pos : 0 < s := by omega
    have hsr : s < r := by omega
    have hpyth : r ^ 2 + s ^ 2 = V ^ 2 := by
      have hsum : U ^ 2 + W ^ 2 = 2 * V ^ 2 := by linarith only [hplus, hminus]
      have h1 : (r + s) ^ 2 + (r - s) ^ 2 = 2 * (r ^ 2 + s ^ 2) := by
        zify [hsr.le]; ring
      rw [hrs_add, hrs_sub, hsum] at h1
      omega
    have hprod_rs : r * s = 2 * p * d2 ^ 2 := by
      have hdiff : U ^ 2 = W ^ 2 + 2 * p * d ^ 2 := by linarith only [hplus, hminus]
      have hsqdiff : (r + s) ^ 2 = (r - s) ^ 2 + 4 * (r * s) := by
        zify [hsr.le]; ring
      rw [hrs_add, hrs_sub, hdiff, ← hd2_eq] at hsqdiff
      nlinarith only [hsqdiff]
    have hcop_rs : r.Coprime s := by
      refine Nat.coprime_of_dvd fun q hq hqr hqs => ?_
      have hqV : q ∣ V := by
        have hqV2 : q ∣ V ^ 2 := by
          rw [← hpyth]
          exact dvd_add (dvd_pow hqr (by decide)) (dvd_pow hqs (by decide))
        exact hq.dvd_of_dvd_pow hqV2
      have hq2 : q ≠ 2 := by
        rintro rfl
        have := Nat.dvd_iff_mod_eq_zero.mp hqV
        omega
      have hqd : q ∣ d := by
        have hq2rs : q * q ∣ 2 * p * d2 ^ 2 := by
          rw [← hprod_rs]
          exact mul_dvd_mul hqr hqs
        by_cases hqp : q = p
        · subst hqp
          have hqpd2 : q ∣ 2 * d2 ^ 2 := by
            obtain ⟨t, ht⟩ := hq2rs
            exact ⟨t, by nlinarith only [ht, hq.pos]⟩
          rcases hq.dvd_mul.mp hqpd2 with hq2' | hqd2
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2') hq2
          · exact (hq.dvd_of_dvd_pow hqd2).trans ⟨2, by linarith only [hd2_eq]⟩
        · have hqp_ndvd : ¬ q ∣ 2 * p := by
            intro h
            rcases hq.dvd_mul.mp h with h2 | hp'
            · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
            · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hp')
          have hqrs : q ∣ 2 * p * d2 ^ 2 := (dvd_mul_right q q).trans hq2rs
          rcases hq.dvd_mul.mp hqrs with hbad | hqd2
          · exact absurd hbad hqp_ndvd
          · exact (hq.dvd_of_dvd_pow hqd2).trans ⟨2, by linarith only [hd2_eq]⟩
      exact hq.not_dvd_one (hcop ▸ Nat.dvd_gcd hqV hqd)
    have hpar_rs : (r % 2 = 0 ∧ s % 2 = 1) ∨ (r % 2 = 1 ∧ s % 2 = 0) := by
      by_cases hr2 : r % 2 = 0
      · left
        refine ⟨hr2, ?_⟩
        by_contra hs2
        exact Nat.prime_two.not_dvd_one
          (hcop_rs ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hr2) (Nat.dvd_of_mod_eq_zero (by omega)))
      · right
        refine ⟨by omega, ?_⟩
        by_contra hs2
        have hmod4 := congrArg (· % 4) hpyth
        rw [Nat.add_mod, sq_mod_four r, sq_mod_four s, sq_mod_four V,
          if_neg hr2, if_neg hs2, if_neg (by omega : V % 2 ≠ 0)] at hmod4
        omega
    have hkm : ∃ m k : ℕ, 0 < m ∧ 0 < k ∧ m % 2 = 1 ∧ m < V ∧
        m ^ 2 + (2 * k) ^ 2 = V ^ 2 ∧ k * m = p * d2 ^ 2 ∧ (2 * k).Coprime m := by
      rcases hpar_rs with ⟨hr2, hs2⟩ | ⟨hr2, hs2⟩
      · refine ⟨s, r / 2, hs_pos, by omega, hs2, by nlinarith only [hpyth, hr_pos, hs_pos, hV], ?_, ?_, ?_⟩
        · have h2r : 2 * (r / 2) = r := by omega
          rw [h2r]; linarith only [hpyth]
        · have h2r : 2 * (r / 2) = r := by omega
          nlinarith only [h2r, hprod_rs]
        · have h2r : 2 * (r / 2) = r := by omega
          rw [h2r]; exact hcop_rs
      · refine ⟨r, s / 2, hr_pos, by omega, hr2, by nlinarith only [hpyth, hr_pos, hs_pos, hV], ?_, ?_, ?_⟩
        · have h2s : 2 * (s / 2) = s := by omega
          rw [h2s]; linarith only [hpyth]
        · have h2s : 2 * (s / 2) = s := by omega
          nlinarith only [h2s, hprod_rs]
        · have h2s : 2 * (s / 2) = s := by omega
          rw [h2s]; exact hcop_rs.symm
    obtain ⟨m, k, hm_pos, hk_pos, hmodd, hmV, hpyth2, hkm_eq, hcop_2km⟩ := hkm
    let a := (V + m) / 2
    let b := (V - m) / 2
    have hab_add : a + b = V := by omega
    have hab_sub : a - b = m := by omega
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have hba : b < a := by omega
    have hab_mul : a * b = k ^ 2 := by
      have h1 : (a + b) ^ 2 = (a - b) ^ 2 + 4 * (a * b) := by zify [hba.le]; ring
      rw [hab_add, hab_sub] at h1
      nlinarith only [h1, hpyth2]
    have hcop_ab : a.Coprime b := by
      refine Nat.coprime_of_dvd fun q hq hqa hqb => ?_
      have hqm : q ∣ m := by rw [← hab_sub]; exact Nat.dvd_sub hqa hqb
      have hqk : q ∣ k := hq.dvd_of_dvd_pow (hab_mul ▸ dvd_mul_of_dvd_left hqa b)
      exact hq.not_dvd_one (hcop_2km ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right hqk 2) hqm)
    obtain ⟨⟨c, hc⟩, ⟨e, he⟩⟩ := isSquare_of_coprime_mul hcop_ab ⟨k, by simpa [sq] using hab_mul⟩
    have hc_eq : a = c ^ 2 := by simpa [sq] using hc
    have he_eq : b = e ^ 2 := by simpa [sq] using he
    have hc_pos : 0 < c := by
      by_contra h0; have : c = 0 := by omega
      rw [this] at hc_eq; omega
    have he_pos : 0 < e := by
      by_contra h0; have : e = 0 := by omega
      rw [this] at he_eq; omega
    have hec : e < c := by nlinarith only [hba, hc_eq, he_eq, hc_pos, he_pos]
    have hce_k : c * e = k := by
      have hsq : (c * e) ^ 2 = k ^ 2 := by
        calc (c * e) ^ 2 = c ^ 2 * e ^ 2 := by ring
          _ = a * b := by rw [← hc_eq, ← he_eq]
          _ = k ^ 2 := hab_mul
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
    have hcop_ce : c.Coprime e := by
      refine Nat.coprime_of_dvd fun q hq hqc hqe => ?_
      exact hq.not_dvd_one (hcop_ab ▸ Nat.dvd_gcd
        (hc_eq ▸ dvd_pow hqc (by decide)) (he_eq ▸ dvd_pow hqe (by decide)))
    have hm_ce : m = (c + e) * (c - e) := by
      rw [← hab_sub, hc_eq, he_eq, Nat.sq_sub_sq]
    have hce_par : (c + e) % 2 = 1 := by
      have hm2 : ((c + e) % 2) * ((c - e) % 2) % 2 = 1 := by
        rw [← Nat.mul_mod, ← hm_ce]; exact hmodd
      rcases Nat.mod_two_eq_zero_or_one (c + e) with h | h
      · simp [h] at hm2
      · exact h
    have hfour : (c * e) * ((c + e) * (c - e)) = p * d2 ^ 2 := by
      rw [hce_k, ← hm_ce, hkm_eq]
    have hcop_c_add : c.Coprime (c + e) := by simpa [Nat.coprime_self_add_right] using hcop_ce
    have hcop_c_sub : c.Coprime (c - e) := by
      refine Nat.coprime_of_dvd fun q hq hqc hqs => ?_
      have hqe : q ∣ e := by
        have hce' : c = (c - e) + e := by omega
        exact (Nat.dvd_add_right hqs).mp (hce' ▸ hqc)
      exact hq.not_dvd_one (hcop_ce ▸ Nat.dvd_gcd hqc hqe)
    have hcop_e_add : e.Coprime (c + e) := by
      rw [add_comm]; simpa [Nat.coprime_self_add_right] using hcop_ce.symm
    have hcop_e_sub : e.Coprime (c - e) := by
      refine Nat.coprime_of_dvd fun q hq hqe hqs => ?_
      have hqc : q ∣ c := by
        have hce' : c = (c - e) + e := by omega
        exact hce' ▸ dvd_add hqs hqe
      exact hq.not_dvd_one (hcop_ce ▸ Nat.dvd_gcd hqc hqe)
    have hcop_add_sub : (c + e).Coprime (c - e) := by
      refine Nat.coprime_of_dvd fun q hq hqa hqs => ?_
      have hq2 : q ≠ 2 := by
        rintro rfl
        have := Nat.dvd_iff_mod_eq_zero.mp hqa
        omega
      have hq2c : q ∣ 2 * c := by
        have h2c' : 2 * c = (c + e) + (c - e) := by omega
        exact h2c' ▸ dvd_add hqa hqs
      have hqc : q ∣ c := (hq.dvd_mul.mp hq2c).resolve_left fun h2 =>
        hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
      have hqe : q ∣ e := (Nat.dvd_add_right hqc).mp hqa
      exact hq.not_dvd_one (hcop_ce ▸ Nat.dvd_gcd hqc hqe)
    have hcop_ce_m : (c * e).Coprime ((c + e) * (c - e)) :=
      (hcop_c_add.mul_right hcop_c_sub).mul_left (hcop_e_add.mul_right hcop_e_sub)
    rcases coprime_mul_eq_p_mul_sq hp hcop_ce_m hfour with
      ⟨u, v, hce_p, hm_sq⟩ | ⟨u, v, hce_sq, hm_p⟩
    · obtain ⟨⟨γ, hγ⟩, ⟨δ, hδ⟩⟩ :=
        isSquare_of_coprime_mul hcop_add_sub ⟨v, by simpa [sq] using hm_sq⟩
      have hγ_eq : c + e = γ ^ 2 := by simpa [sq] using hγ
      have hδ_eq : c - e = δ ^ 2 := by simpa [sq] using hδ
      rcases coprime_mul_eq_p_mul_sq hp hcop_ce hce_p with
        ⟨α, β, hc_p, he_sq⟩ | ⟨α, β, hc_sq, he_p⟩
      · left
        have hβ_pos : 0 < β := by
          by_contra h0; have : β = 0 := by omega
          rw [this] at he_sq; omega
        have hβ_ne : (β : ℚ) ≠ 0 := by exact_mod_cast hβ_pos.ne'
        have he_ne : (e : ℚ) ≠ 0 := by exact_mod_cast he_pos.ne'
        have hc_q : (c : ℚ) = (p : ℚ) * (α : ℚ) ^ 2 := by exact_mod_cast hc_p
        have he_q : (e : ℚ) = (β : ℚ) ^ 2 := by exact_mod_cast he_sq
        have hγ_q : (c : ℚ) + (e : ℚ) = (γ : ℚ) ^ 2 := by exact_mod_cast hγ_eq
        have hδ_q : (c : ℚ) - (e : ℚ) = (δ : ℚ) ^ 2 := by
          have h : (c : ℚ) = (δ : ℚ) ^ 2 + (e : ℚ) := by
            exact_mod_cast (show c = δ ^ 2 + e by omega)
          linarith only [h]
        refine ⟨(p : ℚ) * ((c : ℚ) / (e : ℚ)), (γ : ℚ) / (β : ℚ),
          (p : ℚ) * (α : ℚ) / (β : ℚ), (δ : ℚ) / (β : ℚ), ?_, ?_, ?_, ?_⟩
        · have he_qpos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast he_pos
          have hec_q : (e : ℚ) < (c : ℚ) := by exact_mod_cast hec
          have h1 : (1 : ℚ) < (c : ℚ) / (e : ℚ) := (one_lt_div he_qpos).mpr hec_q
          nlinarith only [hp_pos, h1]
        · calc (p : ℚ) * ((c : ℚ) / (e : ℚ)) + (p : ℚ)
              = (p : ℚ) * ((c : ℚ) + (e : ℚ)) / (e : ℚ) := by field_simp [he_ne]
            _ = (p : ℚ) * ((γ : ℚ) / (β : ℚ)) ^ 2 := by rw [hγ_q, he_q]; field_simp [hβ_ne]
        · rw [hc_q, he_q]; field_simp [hβ_ne]
        · calc (p : ℚ) * ((c : ℚ) / (e : ℚ)) - (p : ℚ)
              = (p : ℚ) * ((c : ℚ) - (e : ℚ)) / (e : ℚ) := by field_simp [he_ne]
            _ = (p : ℚ) * ((δ : ℚ) / (β : ℚ)) ^ 2 := by rw [hδ_q, he_q]; field_simp [hβ_ne]
      · have hα_pos : 0 < α := by
          by_contra h0; have : α = 0 := by omega
          rw [this] at hc_sq; omega
        have hβ_pos : 0 < β := by
          by_contra h0; have : β = 0 := by omega
          rw [this] at he_p; omega
        have hγ_pos : 0 < γ := by
          by_contra h0; have : γ = 0 := by omega
          rw [this] at hγ_eq; omega
        have hδ_pos : 0 < δ := by
          by_contra h0; have : δ = 0 := by omega
          rw [this] at hδ_eq; omega
        have hα_lt : α < V := by
          have h1 : α ≤ α ^ 2 := Nat.le_self_pow (by decide) α
          have h2 : α ^ 2 < c ^ 2 + e ^ 2 := by
            rw [← hc_sq]
            have hcle : c ≤ c ^ 2 := Nat.le_self_pow (by decide) c
            nlinarith only [hcle, he_pos]
          have h3 : c ^ 2 + e ^ 2 = V := by rw [← hc_eq, ← he_eq, hab_add]
          omega
        have hcop_αβ : α.Coprime β := by
          refine Nat.coprime_of_dvd fun q hq hqα hqβ => ?_
          exact hq.not_dvd_one (hcop_ce ▸ Nat.dvd_gcd
            (hc_sq ▸ dvd_pow hqα (by decide))
            (he_p ▸ dvd_mul_of_dvd_right (dvd_pow hqβ (by decide)) p))
        exact ih α hα_lt γ δ β hγ_pos hα_pos hδ_pos hβ_pos hcop_αβ
          (by rw [← hc_sq, ← he_p, hγ_eq])
          (by rw [← hc_sq, ← he_p, ← hδ_eq]; omega)
    · obtain ⟨⟨α, hα⟩, ⟨β, hβ⟩⟩ :=
        isSquare_of_coprime_mul hcop_ce ⟨u, by simpa [sq] using hce_sq⟩
      have hc_sq : c = α ^ 2 := by simpa [sq] using hα
      have he_sq : e = β ^ 2 := by simpa [sq] using hβ
      have hβ_pos : 0 < β := by
        by_contra h0; have : β = 0 := by omega
        rw [this] at he_sq; omega
      have hβ_ne : (β : ℚ) ≠ 0 := by exact_mod_cast hβ_pos.ne'
      have he_ne : (e : ℚ) ≠ 0 := by exact_mod_cast he_pos.ne'
      have hc_q : (c : ℚ) = (α : ℚ) ^ 2 := by exact_mod_cast hc_sq
      have he_q : (e : ℚ) = (β : ℚ) ^ 2 := by exact_mod_cast he_sq
      have hx_gt : (p : ℚ) < (p : ℚ) * ((c : ℚ) / (e : ℚ)) := by
        have he_qpos : (0 : ℚ) < (e : ℚ) := by exact_mod_cast he_pos
        have hec_q : (e : ℚ) < (c : ℚ) := by exact_mod_cast hec
        have h1 : (1 : ℚ) < (c : ℚ) / (e : ℚ) := (one_lt_div he_qpos).mpr hec_q
        nlinarith only [hp_pos, h1]
      rcases coprime_mul_eq_p_mul_sq hp hcop_add_sub hm_p with
        ⟨γ, δ, hadd_p, hsub_sq⟩ | ⟨γ, δ, hadd_sq, hsub_p⟩
      · right; right
        have hγ_q : (c : ℚ) + (e : ℚ) = (p : ℚ) * (γ : ℚ) ^ 2 := by exact_mod_cast hadd_p
        have hδ_q : (c : ℚ) - (e : ℚ) = (δ : ℚ) ^ 2 := by
          have h : (c : ℚ) = (δ : ℚ) ^ 2 + (e : ℚ) := by
            exact_mod_cast (show c = δ ^ 2 + e by omega)
          linarith only [h]
        refine ⟨(p : ℚ) * ((c : ℚ) / (e : ℚ)), (p : ℚ) * (γ : ℚ) / (β : ℚ),
          (α : ℚ) / (β : ℚ), (δ : ℚ) / (β : ℚ), hx_gt, ?_, ?_, ?_⟩
        · calc (p : ℚ) * ((c : ℚ) / (e : ℚ)) + (p : ℚ)
              = (p : ℚ) * ((c : ℚ) + (e : ℚ)) / (e : ℚ) := by field_simp [he_ne]
            _ = 1 * ((p : ℚ) * (γ : ℚ) / (β : ℚ)) ^ 2 := by rw [hγ_q, he_q]; field_simp [hβ_ne]
        · rw [hc_q, he_q]; field_simp [hβ_ne]
        · calc (p : ℚ) * ((c : ℚ) / (e : ℚ)) - (p : ℚ)
              = (p : ℚ) * ((c : ℚ) - (e : ℚ)) / (e : ℚ) := by field_simp [he_ne]
            _ = (p : ℚ) * ((δ : ℚ) / (β : ℚ)) ^ 2 := by rw [hδ_q, he_q]; field_simp [hβ_ne]
      · right; left
        have hγ_q : (c : ℚ) + (e : ℚ) = (γ : ℚ) ^ 2 := by exact_mod_cast hadd_sq
        have hδ_q : (c : ℚ) - (e : ℚ) = (p : ℚ) * (δ : ℚ) ^ 2 := by
          have h : (c : ℚ) = (p : ℚ) * (δ : ℚ) ^ 2 + (e : ℚ) := by
            exact_mod_cast (show c = p * δ ^ 2 + e by omega)
          linarith only [h]
        refine ⟨(p : ℚ) * ((c : ℚ) / (e : ℚ)), (γ : ℚ) / (β : ℚ),
          (α : ℚ) / (β : ℚ), (p : ℚ) * (δ : ℚ) / (β : ℚ), hx_gt, ?_, ?_, ?_⟩
        · calc (p : ℚ) * ((c : ℚ) / (e : ℚ)) + (p : ℚ)
              = (p : ℚ) * ((c : ℚ) + (e : ℚ)) / (e : ℚ) := by field_simp [he_ne]
            _ = (p : ℚ) * ((γ : ℚ) / (β : ℚ)) ^ 2 := by rw [hγ_q, he_q]; field_simp [hβ_ne]
        · rw [hc_q, he_q]; field_simp [hβ_ne]
        · calc (p : ℚ) * ((c : ℚ) / (e : ℚ)) - (p : ℚ)
              = (p : ℚ) * ((c : ℚ) - (e : ℚ)) / (e : ℚ) := by field_simp [he_ne]
            _ = 1 * ((p : ℚ) * (δ : ℚ) / (β : ℚ)) ^ 2 := by rw [hδ_q, he_q]; field_simp [hβ_ne]

private lemma rat_mul_den_toNat {q : ℚ} (hq : 0 < q) :
    (q.num.toNat : ℚ) = q * (q.den : ℚ) := by
  have hpos : 0 < q.num := Rat.num_pos.mpr hq
  have htoNat : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hpos.le
  have hcast : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast htoNat
  rw [hcast, Rat.mul_den_eq_num]

end OMA.R_arxiv_2207_02509_R1_H2

theorem OMA.solution : OMA.R_arxiv_2207_02509_R1.H2 := by
  open OMA.R_arxiv_2207_02509_R1_H2 in
  intro p hp hmod ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
  let D : ℕ := a.den * b.den * c.den
  let A : ℕ := a.num.toNat * b.den * c.den
  let B : ℕ := b.num.toNat * a.den * c.den
  let C : ℕ := c.num.toNat * a.den * b.den
  have hD_pos : 0 < D := mul_pos (mul_pos a.den_pos b.den_pos) c.den_pos
  have hD_q : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
  have hA_eq : (A : ℚ) = a * (D : ℚ) := by
    dsimp [A, D]; push_cast
    rw [rat_mul_den_toNat ha]; ring
  have hB_eq : (B : ℚ) = b * (D : ℚ) := by
    dsimp [B, D]; push_cast
    rw [rat_mul_den_toNat hb]; ring
  have hC_eq : (C : ℚ) = c * (D : ℚ) := by
    dsimp [C, D]; push_cast
    rw [rat_mul_den_toNat hc]; ring
  have hA_pos : 0 < A := by
    have : (0 : ℚ) < (A : ℚ) := hA_eq ▸ mul_pos ha hD_q
    exact_mod_cast this
  have hB_pos : 0 < B := by
    have : (0 : ℚ) < (B : ℚ) := hB_eq ▸ mul_pos hb hD_q
    exact_mod_cast this
  have hC_pos : 0 < C := by
    have : (0 : ℚ) < (C : ℚ) := hC_eq ▸ mul_pos hc hD_q
    exact_mod_cast this
  have hpythN : A ^ 2 + B ^ 2 = C ^ 2 := by
    have hq : ((A ^ 2 + B ^ 2 : ℕ) : ℚ) = ((C ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [hA_eq, hB_eq, hC_eq]; linear_combination (D : ℚ) ^ 2 * hpyth
    exact_mod_cast hq
  have hareaN : A * B = 2 * p * D ^ 2 := by
    have hq : ((A * B : ℕ) : ℚ) = ((2 * p * D ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [hA_eq, hB_eq]; linear_combination 2 * (D : ℚ) ^ 2 * harea
    exact_mod_cast hq
  have hAB_ne : A ≠ B := by
    intro hAB
    have h2 : 2 * A ^ 2 = C ^ 2 := by rw [← hAB] at hpythN; linarith only [hpythN]
    have hval := congrArg (fun n => n.factorization 2) h2
    have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA_pos.ne'
    rw [Nat.factorization_mul (by decide) hA2, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hval
    omega
  let U0 : ℕ := A + B
  let W0 : ℕ := if A < B then B - A else A - B
  let d0 : ℕ := 2 * D
  have hU0_pos : 0 < U0 := by omega
  have hW0_pos : 0 < W0 := by dsimp [W0]; split_ifs <;> omega
  have hd0_pos : 0 < d0 := by omega
  have hplus0 : C ^ 2 + p * d0 ^ 2 = U0 ^ 2 := by
    dsimp [U0, d0]; nlinarith only [hpythN, hareaN]
  have hminus0 : C ^ 2 = W0 ^ 2 + p * d0 ^ 2 := by
    dsimp [W0, d0]
    split_ifs with hlt
    · have hsq : (B - A) ^ 2 + 4 * (A * B) = (A + B) ^ 2 := by zify [hlt.le]; ring
      nlinarith only [hsq, hpythN, hareaN]
    · have hle : B ≤ A := by omega
      have hsq : (A - B) ^ 2 + 4 * (A * B) = (A + B) ^ 2 := by zify [hle]; ring
      nlinarith only [hsq, hpythN, hareaN]
  let g := C.gcd d0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d0 hC_pos
  have hgC : g ∣ C := Nat.gcd_dvd_left C d0
  have hgd : g ∣ d0 := Nat.gcd_dvd_right C d0
  have hgU : g ∣ U0 := by
    have : g ^ 2 ∣ U0 ^ 2 := by
      rw [← hplus0]
      exact dvd_add (pow_dvd_pow_of_dvd hgC 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgd 2) p)
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp this
  have hgW : g ∣ W0 := by
    have : g ^ 2 ∣ W0 ^ 2 := by
      have : W0 ^ 2 = C ^ 2 - p * d0 ^ 2 := by omega
      rw [this]
      exact Nat.dvd_sub (pow_dvd_pow_of_dvd hgC 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hgd 2) p)
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp this
  obtain ⟨V, hVeq⟩ := hgC
  obtain ⟨d, hdeq⟩ := hgd
  obtain ⟨U, hUeq⟩ := hgU
  obtain ⟨W, hWeq⟩ := hgW
  have hV_pos : 0 < V := by nlinarith only [hVeq, hC_pos, hg_pos]
  have hd_pos : 0 < d := by nlinarith only [hdeq, hd0_pos, hg_pos]
  have hU_pos : 0 < U := by nlinarith only [hUeq, hU0_pos, hg_pos]
  have hW_pos : 0 < W := by nlinarith only [hWeq, hW0_pos, hg_pos]
  have hcop : V.Coprime d := by
    have h1 : V = C / g := by rw [hVeq, Nat.mul_div_cancel_left V hg_pos]
    have h2 : d = d0 / g := by rw [hdeq, Nat.mul_div_cancel_left d hg_pos]
    rw [h1, h2]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hg2_pos : 0 < g ^ 2 := pow_pos hg_pos 2
  have hplus1 : V ^ 2 + p * d ^ 2 = U ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hg2_pos
    calc g ^ 2 * (V ^ 2 + p * d ^ 2) = (g * V) ^ 2 + p * (g * d) ^ 2 := by ring
      _ = C ^ 2 + p * d0 ^ 2 := by rw [← hVeq, ← hdeq]
      _ = U0 ^ 2 := hplus0
      _ = (g * U) ^ 2 := by rw [hUeq]
      _ = g ^ 2 * U ^ 2 := by ring
  have hminus1 : V ^ 2 = W ^ 2 + p * d ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hg2_pos
    calc g ^ 2 * V ^ 2 = (g * V) ^ 2 := by ring
      _ = C ^ 2 := by rw [← hVeq]
      _ = W0 ^ 2 + p * d0 ^ 2 := hminus0
      _ = (g * W) ^ 2 + p * (g * d) ^ 2 := by rw [hWeq, hdeq]
      _ = g ^ 2 * (W ^ 2 + p * d ^ 2) := by ring
  exact descent_cover hp hmod V U W d hU_pos hV_pos hW_pos hd_pos hcop hplus1 hminus1
