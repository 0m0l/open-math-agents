import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3_H3_R41

theorem L1 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → (∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d) = 2 * n := by
  intro n hn
  unfold Erdos1052.IsUnitaryPerfect at hn
  obtain ⟨hsum, hpos⟩ := hn
  have hn0 : n ≠ 0 := Nat.ne_of_gt hpos
  have hsplit :
      n.divisors.filter (fun d => d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
    apply Finset.ext
    intro d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_insert,
      Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hc⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hpos hdvd) hdn
        have hdpos : 1 ≤ d := by
          by_contra h
          have hd0 : d = 0 := by omega
          obtain ⟨k, hk⟩ := hdvd
          exact hn0 (by simpa [hd0] using hk)
        exact Or.inr ⟨⟨hdpos, hlt⟩, hdvd, hc⟩
    · rintro (hdn | ⟨_, hdvd, hc⟩)
      · subst d
        exact ⟨⟨dvd_refl n, hn0⟩, by simp [Nat.div_self hpos]⟩
      · exact ⟨⟨hdvd, hn0⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [hsplit, Finset.sum_insert hnot, hsum, two_mul]

theorem L2 : ∀ n p : ℕ, 0 < n → p ∈ n.primeFactors → n.factorization p = 1 → ∃ m : ℕ, 0 < m ∧ n = p * m ∧ ¬ p ∣ m := by
  intro n p hn hpn hfac
  have hp : p.Prime := (Nat.mem_primeFactors.mp hpn).1
  have hd : p ∣ n := (Nat.mem_primeFactors.mp hpn).2.1
  obtain ⟨m, hnm⟩ := hd
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm0
    rw [hm0, mul_zero] at hnm
    omega
  refine ⟨m, hm, hnm, ?_⟩
  intro hd'
  obtain ⟨k, hmk⟩ := hd'
  have hk : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hmk
    omega
  have hself : p.factorization p = 1 := by
    first
    | exact hp.factorization_self
    | simp [hp.factorization]
  rw [hnm, hmk, Nat.factorization_mul hp.ne_zero (mul_ne_zero hp.ne_zero hk),
    Nat.factorization_mul hp.ne_zero hk] at hfac
  simp only [Finsupp.add_apply, hself] at hfac
  omega

theorem L3 : ∀ n d : ℕ, 0 < n → (d ∈ n.divisors.filter (fun a => a.Coprime (n / a)) ↔ ∃ e : ℕ, n = d * e ∧ d.Coprime e) := by
  intro n d hn
  rw [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hc⟩
    refine ⟨n / d, ?_, hc⟩
    rw [Nat.mul_comm d (n / d), Nat.div_mul_cancel hd]
  · rintro ⟨e, he, hc⟩
    refine ⟨⟨⟨e, he⟩, ne_of_gt hn⟩, ?_⟩
    have hd : 0 < d := by
      apply Nat.pos_of_ne_zero
      intro hd
      exact (ne_of_gt hn) (by simpa [hd] using he)
    have hdiv : d * e / d = e := by
      first
      | exact Nat.mul_div_cancel_left e hd
      | exact Nat.mul_div_cancel e hd
      | exact?
    rw [he, hdiv]
    exact hc

theorem L4 : ∀ p m d : ℕ, Nat.Prime p → ¬ p ∣ m → ((∃ e : ℕ, p * m = d * e ∧ d.Coprime e) ↔ (∃ e : ℕ, m = d * e ∧ d.Coprime e) ∨ (∃ a e : ℕ, d = p * a ∧ m = a * e ∧ a.Coprime e)) := by
  intro p m d hp hpm
  have hcop (x y z : ℕ) : (x * y).Coprime z ↔ x.Coprime z ∧ y.Coprime z := by
    first
    | rw [Nat.coprime_mul_iff_left]
    | rw [Nat.coprime_mul_iff_right]
  have hcancel {x y : ℕ} (h : p * x = p * y) : x = y := by
    have hp0 : 0 < p := hp.pos
    first
    | exact Nat.eq_of_mul_eq_mul_left hp0 h
    | exact (Nat.mul_left_cancel_iff_of_pos hp0).mp h
    | exact?
  constructor
  · rintro ⟨e, h, hc⟩
    have hv : p ∣ d * e := ⟨m, h.symm⟩
    rw [hp.dvd_mul] at hv
    rcases hv with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have hm : m = a * e := hcancel (h.trans (Nat.mul_assoc p a e))
      exact Or.inr ⟨a, e, rfl, hm, ((hcop p a e).mp hc).2⟩
    · have hm : m = d * b := hcancel (calc
        p * m = d * (p * b) := h
        _ = p * (d * b) := by ac_rfl)
      have hb : b.Coprime d := ((hcop p b d).mp hc.symm).2
      exact Or.inl ⟨b, hm, hb.symm⟩
  · rintro (⟨e, hm, hc⟩ | ⟨a, e, rfl, hm, hc⟩)
    · have hpd : p.Coprime d := by
        rw [hp.coprime_iff_not_dvd]
        intro hd
        exact hpm (dvd_trans hd (show d ∣ m from ⟨e, hm⟩))
      refine ⟨p * e, ?_, ((hcop p e d).mpr ⟨hpd, hc.symm⟩).symm⟩
      calc
        p * m = p * (d * e) := congrArg (fun x => p * x) hm
        _ = d * (p * e) := by ac_rfl
    · have hpe : p.Coprime e := by
        rw [hp.coprime_iff_not_dvd]
        intro he
        exact hpm (dvd_trans he (show e ∣ m from ⟨a, hm.trans (Nat.mul_comm a e)⟩))
      refine ⟨e, ?_, (hcop p a e).mpr ⟨hpe, hc⟩⟩
      rw [hm, Nat.mul_assoc]

theorem L5 : ∀ p m : ℕ, Nat.Prime p → 0 < m → ¬ p ∣ m → (p * m).divisors.filter (fun d => d.Coprime ((p * m) / d)) = (m.divisors.filter (fun d => d.Coprime (m / d))) ∪ (m.divisors.filter (fun d => d.Coprime (m / d))).image (fun d => p * d) := by
  intro p m hp hm hnd
  apply Finset.ext
  intro d
  rw [L3 (p * m) d (Nat.mul_pos hp.pos hm), L4 p m d hp hnd,
    Finset.mem_union, Finset.mem_image, L3 m d hm]
  constructor
  · rintro (h | ⟨a, e, hda, hme, hae⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, (L3 m a hm).2 ⟨e, hme, hae⟩, hda.symm⟩
  · rintro (h | ⟨a, ha, had⟩)
    · exact Or.inl h
    · obtain ⟨e, hme, hae⟩ := (L3 m a hm).1 ha
      exact Or.inr ⟨a, e, had.symm, hme, hae⟩

theorem L6 : ∀ p m : ℕ, Nat.Prime p → 0 < m → ¬ p ∣ m → (∑ d ∈ (p * m).divisors.filter (fun d => d.Coprime ((p * m) / d)), d) = (p + 1) * (∑ d ∈ m.divisors.filter (fun d => d.Coprime (m / d)), d) := by
  intro p m hp hm hnd
  rw [L5 p m hp hm hnd]
  let s := m.divisors.filter (fun d => d.Coprime (m / d))
  change (∑ d ∈ s ∪ s.image (fun d => p * d), d) = (p + 1) * (∑ d ∈ s, d)
  have hdisj : Disjoint s (s.image (fun d => p * d)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hdi
    have hdm : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hdi
    have hpd : p ∣ d := ⟨a, ha.symm⟩
    exact hnd (dvd_trans hpd hdm)
  have himage : (∑ d ∈ s.image (fun d => p * d), d) = ∑ d ∈ s, p * d := by
    apply Finset.sum_image
    intro a ha b hb hab
    exact mul_left_cancel₀ hp.ne_zero hab
  rw [Finset.sum_union hdisj, himage, ← Finset.mul_sum]
  ring

theorem L7 : ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → n.factorization p = 1 → p + 1 ∣ 2 * n := by
  intro n p hn hp hfac
  have hnpos : 0 < n := hn.2
  have hprime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨m, hm, hnm, hnot⟩ := L2 n p hnpos hp hfac
  have hsum := L1 n hn
  rw [hnm, L6 p m hprime hm hnot] at hsum
  refine ⟨(∑ d ∈ m.divisors.filter (fun d => d.Coprime (m / d)), d), ?_⟩
  rw [hnm]
  exact hsum.symm

theorem L8 : ∀ n p : ℕ, n ≠ 0 → Nat.Prime p → p ≠ 2 → (∀ q : ℕ, q ∈ n.primeFactors → q ≠ 2 → p ≤ q) → p + 1 ∣ 2 * n → ∀ r : ℕ, Nat.Prime r → r ∣ p + 1 → r = 2 := by
  intro n p hn hp hp2 hmin hdiv r hr hrd
  by_contra hr2
  have hprod : r ∣ 2 * n := dvd_trans hrd hdiv
  have hrn : r ∣ n := by
    rcases (Nat.Prime.dvd_mul hr).mp hprod with h | h
    · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
      · exact (hr.ne_one h1).elim
      · exact (hr2 h2).elim
    · exact h
  have hmem : r ∈ n.primeFactors := by
    simp [Nat.mem_primeFactors, hr, hrn, hn]
  have hlo : p ≤ r := hmin r hmem hr2
  have hhi : r ≤ p + 1 := Nat.le_of_dvd (by omega) hrd
  rcases (show r = p ∨ r = p + 1 by omega) with heq | heq
  · subst r
    have hsub := Nat.dvd_sub hrd (dvd_refl p)
    have hval : p + 1 - p = 1 := by omega
    rw [hval] at hsub
    exact hp.ne_one (Nat.dvd_one.mp hsub)
  · have hpodd : ¬ 2 ∣ p := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · omega
      · exact hp2 h.symm
    have h2r : 2 ∣ r := by
      rw [Nat.dvd_iff_mod_eq_zero] at hpodd ⊢
      omega
    rcases (Nat.dvd_prime hr).mp h2r with h | h
    · omega
    · exact hr2 h.symm

theorem L9 : ∀ m : ℕ, 0 < m → (∀ r : ℕ, Nat.Prime r → r ∣ m → r = 2) → ∃ c : ℕ, m = 2 ^ c := by
  intro m
  induction m using Nat.strongRecOn
  rename_i m ih
  intro hm h
  by_cases h1 : m = 1
  · exact ⟨0, by simp [h1]⟩
  · obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd h1
    have h2 : 2 ∣ m := h r hr hrd ▸ hrd
    obtain ⟨k, hmk⟩ := h2
    have hk : 0 < k := by omega
    have hlt : k < m := by omega
    have hkm : k ∣ m := ⟨2, by simpa [Nat.mul_comm] using hmk⟩
    obtain ⟨c, hc⟩ := ih k hlt hk (fun q hq hqd => h q hq (dvd_trans hqd hkm))
    refine ⟨c + 1, ?_⟩
    rw [hmk, hc, pow_succ, Nat.mul_comm 2 (2 ^ c)]

theorem L10 : ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 → (∀ q : ℕ, q ∈ n.primeFactors → q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c := by
  intro n p hn hp hp2 hmin hfac
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn.2
  have hpPrime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
  have hdiv : p + 1 ∣ 2 * n := L7 n p hn hp hfac
  exact L9 (p + 1) (Nat.succ_pos p) (L8 n p hn0 hpPrime hp2 hmin hdiv)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3_H3_R41.H2 := by
  exact L10
