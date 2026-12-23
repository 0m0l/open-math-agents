import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41

theorem L1 : ∀ (n p : ℕ), 0 < n → p.Prime → p ∣ n → n.factorization p = 1 → ∃ m : ℕ, 0 < m ∧ n = p * m ∧ p.Coprime m := by
  intro n p hn hp hd hfac
  obtain ⟨m, hnm⟩ := hd
  refine ⟨m, ?_, hnm, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hm
    apply (Nat.ne_of_gt hn)
    simpa [hm] using hnm
  · rw [hp.coprime_iff_not_dvd]
    rintro ⟨k, hk⟩
    have hpow : p ^ 2 ∣ n := by
      refine ⟨k, ?_⟩
      rw [hnm, hk, pow_two, Nat.mul_assoc]
    rw [hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn), hfac] at hpow
    omega

theorem L2 : ∀ (p m d : ℕ), p.Prime → 0 < m → ¬ p ∣ d → (d ∈ (p * m).divisors.filter (fun x : ℕ => x.Coprime (p * m / x)) ↔ d ∈ m.divisors.filter (fun x : ℕ => x.Coprime (m / x))) := by
  intro p m d hp hm hnd
  have hpd : p.Coprime d := (hp.coprime_iff_not_dvd).2 hnd
  have hd : 0 < d := Nat.pos_of_ne_zero (by
    intro h
    subst d
    exact hnd (dvd_zero p))
  have hcancel (a : ℕ) : d * a / d = a := by
    first
    | exact Nat.mul_div_cancel_left a hd
    | exact Nat.mul_div_cancel a hd
    | exact?
  have hcop (hdm : d ∣ m) : d.Coprime (p * m / d) ↔ d.Coprime (m / d) := by
    obtain ⟨k, hk⟩ := hdm
    rw [hk, show p * (d * k) = d * (p * k) by ac_rfl]
    simp [hcancel, Nat.coprime_mul_iff_right, hpd.symm]
    exact fun _ => hpd.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdiv, _⟩, hc⟩
    have hdm : d ∣ m := by
      first
      | exact hpd.symm.dvd_of_dvd_mul_left hdiv
      | exact hpd.symm.dvd_of_dvd_mul_right hdiv
      | exact?
    exact ⟨⟨hdm, ne_of_gt hm⟩, (hcop hdm).1 hc⟩
  · rintro ⟨⟨hdm, _⟩, hc⟩
    have hdiv : d ∣ p * m := by
      obtain ⟨k, hk⟩ := hdm
      refine ⟨p * k, ?_⟩
      rw [hk]
      ac_rfl
    exact ⟨⟨hdiv, ne_of_gt (Nat.mul_pos hp.pos hm)⟩, (hcop hdm).2 hc⟩

theorem L3 : ∀ (p m d : ℕ), p.Prime → 0 < m → p.Coprime m →
    (p * d ∈ (p * m).divisors.filter (fun x : ℕ => x.Coprime (p * m / x)) ↔
      d ∈ m.divisors.filter (fun x : ℕ => x.Coprime (m / x))) := by
  intro p m d hp hm hpm
  have hdiv : p * d ∣ p * m ↔ d ∣ m := by
    constructor
    · rintro ⟨k, hk⟩
      have he : p * m = p * (d * k) := by
        simpa only [Nat.mul_assoc] using hk
      exact ⟨k, mul_left_cancel₀ hp.ne_zero he⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [Nat.mul_assoc, ← hk]⟩
  have hcancel (a k : ℕ) (ha : 0 < a) : a * k / a = k := by
    first
    | exact Nat.mul_div_cancel_left k ha
    | exact?
  have hm₀ : m ≠ 0 := Nat.ne_of_gt hm
  have hcop (hdm : d ∣ m) :
      (p * d).Coprime (p * m / (p * d)) ↔ d.Coprime (m / d) := by
    obtain ⟨k, hk⟩ := hdm
    have hd : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hz
      exact hm₀ (by simpa [hz] using hk)
    have hq₁ : p * m / (p * d) = k := by
      rw [hk, ← Nat.mul_assoc]
      exact hcancel (p * d) k (Nat.mul_pos hp.pos hd)
    have hq₂ : m / d = k := by
      rw [hk]
      exact hcancel d k hd
    have hkm : k ∣ m := ⟨d, hk.trans (Nat.mul_comm d k)⟩
    have hpk : p.Coprime k := by
      first
      | exact hpm.coprime_dvd_right hkm
      | exact Nat.Coprime.coprime_dvd_right hkm hpm
      | exact?
    rw [hq₁, hq₂, Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.2, fun h => ⟨hpk, h⟩⟩
  have hpm₀ : p * m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp.pos hm)
  simp only [Finset.mem_filter, Nat.mem_divisors, hdiv]
  constructor
  · rintro ⟨⟨hdm, _⟩, hc⟩
    exact ⟨⟨hdm, hm₀⟩, (hcop hdm).mp hc⟩
  · rintro ⟨⟨hdm, _⟩, hc⟩
    exact ⟨⟨hdm, hpm₀⟩, (hcop hdm).mpr hc⟩

theorem L4 : ∀ (p m : ℕ), p.Prime → 0 < m → p.Coprime m → (∑ d ∈ (p * m).divisors.filter (fun x : ℕ => x.Coprime (p * m / x)), d) = (p + 1) * (∑ d ∈ m.divisors.filter (fun x : ℕ => x.Coprime (m / x)), d) := by
  intro p m hp hm hcop
  let U := m.divisors.filter (fun x : ℕ => x.Coprime (m / x))
  let f : ℕ ↪ ℕ :=
    ⟨fun d => p * d, by
      intro a b hab
      change p * a = p * b at hab
      exact mul_left_cancel₀ hp.ne_zero hab⟩
  have hnot (d : ℕ) (hd : d ∈ U) : ¬ p ∣ d := by
    intro hpd
    change d ∈ m.divisors.filter (fun x : ℕ => x.Coprime (m / x)) at hd
    have hdm : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have hg : p ∣ Nat.gcd p m := Nat.dvd_gcd (dvd_refl p) (dvd_trans hpd hdm)
    change Nat.gcd p m = 1 at hcop
    rw [hcop] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have hdisj : Disjoint U (U.map f) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hmap
    obtain ⟨e, _, he⟩ := Finset.mem_map.mp hmap
    change p * e = d at he
    exact hnot d hd ⟨e, he.symm⟩
  have hsplit :
      (p * m).divisors.filter (fun x : ℕ => x.Coprime (p * m / x)) =
        U ∪ U.map f := by
    ext d
    rw [Finset.mem_union]
    constructor
    · intro hd
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        exact Or.inr (Finset.mem_map.mpr ⟨e, (L3 p m e hp hm hcop).mp hd, rfl⟩)
      · exact Or.inl ((L2 p m d hp hm hpd).mp hd)
    · rintro (hd | hd)
      · exact (L2 p m d hp hm (hnot d hd)).mpr hd
      · obtain ⟨e, he, hed⟩ := Finset.mem_map.mp hd
        change p * e = d at hed
        rw [← hed]
        exact (L3 p m e hp hm hcop).mpr he
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_map]
  change (∑ d ∈ U, d) + (∑ d ∈ U, p * d) = (p + 1) * (∑ d ∈ U, d)
  rw [← Finset.mul_sum, add_mul, one_mul]
  exact Nat.add_comm _ _

theorem L5 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → (∑ d ∈ n.divisors.filter (fun x : ℕ => x.Coprime (n / x)), d) = 2 * n := by
  intro n hn
  unfold Erdos1052.IsUnitaryPerfect at hn
  obtain ⟨hsum, hnpos⟩ := hn
  have hnzero : n ≠ 0 := Nat.ne_of_gt hnpos
  have hfin :
      n.divisors.filter (fun x : ℕ => x.Coprime (n / x)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_Ico, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      by_cases he : d = n
      · exact Or.inl he
      · have hdpos := Nat.pos_of_dvd_of_pos hd hnpos
        have hdle := Nat.le_of_dvd hnpos hd
        exact Or.inr ⟨⟨by omega, by omega⟩, hd, hc⟩
    · rintro (he | ⟨_, hd, hc⟩)
      · subst d
        exact ⟨⟨dvd_rfl, hnzero⟩, by simp [Nat.div_self hnpos]⟩
      · exact ⟨⟨hd, hnzero⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    intro h
    unfold Erdos1052.properUnitaryDivisors at h
    exact (lt_irrefl n) (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
  rw [hfin, Finset.sum_insert hnot, hsum, two_mul]

theorem L6 : ∀ (n p : ℕ), Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → n.factorization p = 1 → p + 1 ∣ 2 * n := by
  intro n p hn hp hfac
  have hprime : p.Prime := by
    first
    | exact Nat.prime_of_mem_primeFactors hp
    | exact (Nat.mem_primeFactors.mp hp).1
  have hdvd : p ∣ n := by
    first
    | exact Nat.dvd_of_mem_primeFactors hp
    | exact (Nat.mem_primeFactors.mp hp).2.1
  have hpos : 0 < n := hn.2
  obtain ⟨m, hm, heq, hcop⟩ := L1 n p hpos hprime hdvd hfac
  subst n
  have hsum := (L5 (p * m) hn).symm.trans (L4 p m hprime hm hcop)
  exact ⟨_, hsum⟩

theorem L7 : ∀ (p q : ℕ), p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → q ∣ p + 1 → q < p := by
  intro p q hp hp2 hq hq2 hd
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have he : p + 1 = 2 * (k + 1) := by omega
  rw [he] at hd
  rcases (hq.dvd_mul).mp hd with h | h
  · have hle : q ≤ 2 := Nat.le_of_dvd (by decide) h
    have hge : 2 ≤ q := hq.two_le
    exact (hq2 (by omega)).elim
  · have hle : q ≤ k + 1 := Nat.le_of_dvd (by omega) h
    have hpge : 2 ≤ p := hp.two_le
    omega

theorem L8 : ∀ (a : ℕ), 0 < a → (∀ (q : ℕ), q.Prime → q ∣ a → q = 2) → ∃ c : ℕ, a = 2 ^ c := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha hprime
    by_cases h1 : a = 1
    · exact ⟨0, by simpa only [pow_zero] using h1⟩
    · obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd h1
      have htwo : 2 ∣ a := by
        simpa only [hprime p hp hpa] using hpa
      obtain ⟨b, hb⟩ := htwo
      have hbpos : 0 < b := by omega
      have hblt : b < a := by omega
      have hba : b ∣ a := ⟨2, hb.trans (Nat.mul_comm 2 b)⟩
      obtain ⟨c, hc⟩ :=
        ih b hblt hbpos (fun q hq hqb => hprime q hq (dvd_trans hqb hba))
      refine ⟨c + 1, ?_⟩
      rw [hb, hc, pow_succ, Nat.mul_comm 2 (2 ^ c)]

theorem L9 : ∀ (n p : ℕ), Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c := by
  intro n p hn hp hp2 hmin hfac
  refine L8 (p + 1) (Nat.succ_pos p) ?_
  intro q hq hqd
  have hqprod : q ∣ 2 * n := dvd_trans hqd (L6 n p hn hp hfac)
  rcases hq.dvd_mul.mp hqprod with hqtwo | hqn
  · exact le_antisymm (Nat.le_of_dvd (by decide) hqtwo) hq.two_le
  · by_contra hq2
    have hnpos : 0 < n := hn.2
    have hqmem : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqn, Nat.ne_of_gt hnpos⟩
    have hpprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    exact (Nat.not_lt_of_ge (hmin q hqmem hq2)) (L7 p q hpprime hp2 hq hq2 hqd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  exact L9 n p hn hp hp2 hmin hfac
