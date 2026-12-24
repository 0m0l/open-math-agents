import OMAStatements.S_oeis_a342067

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private def tau (m : ℕ) : ℕ := m.divisors.card

private def phi11 (p : ℕ) : ℕ :=
  1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10

private lemma tau_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tau (p ^ k) = k + 1 := by
  unfold tau
  rw [Nat.divisors_prime_pow hp k, Finset.card_map, Finset.card_range]

private lemma tau_prime {p : ℕ} (hp : p.Prime) :
    tau p = 2 := by
  simpa using tau_prime_pow hp 1

private lemma tau_mul_coprime {a b : ℕ} (hab : a.Coprime b) :
    tau (a * b) = tau a * tau b := by
  unfold tau
  rw [hab.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

private lemma prime_iff_tau_eq_two {m : ℕ} (hm2 : 2 ≤ m) :
    m.Prime ↔ tau m = 2 := by
  constructor
  · exact tau_prime
  · intro htau
    by_contra hnp
    set d := m.minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ m := Nat.minFac_dvd m
    have hd_le : d ≤ m := Nat.minFac_le (by omega)
    have hd_lt : d < m := by
      rcases eq_or_lt_of_le hd_le with heq | hlt
      · exact False.elim (hnp (heq ▸ hd_prime))
      · exact hlt
    have hd_gt1 : 1 < d := hd_prime.one_lt
    unfold tau at htau
    let s : Finset ℕ := {1, d, m}
    have hsub : s ⊆ m.divisors := by
      intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd m, by omega⟩
      · exact ⟨hd_dvd, by omega⟩
      · exact ⟨dvd_refl x, by omega⟩
    have hle := Finset.card_le_card hsub
    have hcard_s : s.card = 3 := by
      simp only [s]
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_singleton]
    omega

private lemma mul_phi11 {p : ℕ} (hp : 1 ≤ p) :
    (p - 1) * phi11 p = p ^ 11 - 1 := by
  have hp11 : 1 ≤ p ^ 11 := Nat.one_le_pow 11 p (by omega)
  unfold phi11
  zify [hp, hp11]
  ring

private lemma phi11_eq_div {p : ℕ} (hp : 2 ≤ p) :
    (p ^ 11 - 1) / (p - 1) = phi11 p := by
  rw [← mul_phi11 (by omega), Nat.mul_div_right _ (by omega)]

private lemma phi11_mod_sub_one {p : ℕ} (hp : 1 ≤ p) :
    ∃ q : ℕ, phi11 p = (p - 1) * q + 11 := by
  refine ⟨p ^ 9 + 2 * p ^ 8 + 3 * p ^ 7 + 4 * p ^ 6 + 5 * p ^ 5 +
    6 * p ^ 4 + 7 * p ^ 3 + 8 * p ^ 2 + 9 * p + 10, ?_⟩
  unfold phi11
  zify [hp]
  ring

private lemma gcd_sub_one_phi11_dvd_11 {p : ℕ} (hp : 1 ≤ p) :
    (p - 1).gcd (phi11 p) ∣ 11 := by
  obtain ⟨q, hq⟩ := phi11_mod_sub_one hp
  set g := (p - 1).gcd (phi11 p)
  obtain ⟨a, ha⟩ : g ∣ p - 1 := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ phi11 p := Nat.gcd_dvd_right _ _
  have hb_ge : a * q ≤ b := by
    by_contra hlt
    have h1 : b + 1 ≤ a * q := by omega
    have hg_pos : 1 ≤ g := by
      rcases eq_or_lt_of_le (Nat.zero_le g) with hg0 | hpos
      · rw [← hg0] at hb
        unfold phi11 at hb
        omega
      · omega
    nlinarith
  refine ⟨b - a * q, ?_⟩
  zify [hb_ge]
  have hq_z : (phi11 p : ℤ) = ((p - 1 : ℕ) : ℤ) * (q : ℤ) + 11 := by exact_mod_cast hq
  have ha_z : ((p - 1 : ℕ) : ℤ) = (g : ℤ) * (a : ℤ) := by exact_mod_cast ha
  have hb_z : (phi11 p : ℤ) = (g : ℤ) * (b : ℤ) := by exact_mod_cast hb
  linear_combination hb_z - hq_z - (q : ℤ) * ha_z

private lemma not_mem_of_eleven_dvd_sub_one {p : ℕ} (hp : p.Prime) (h11 : 11 ∣ p - 1) :
    p ∉ OMA.S_oeis_a342067.a342067Set := by
  rintro ⟨_, hcard⟩
  have hp_odd : p % 2 = 1 := by
    by_contra hev
    have hd2 : 2 ∣ p := ⟨p / 2, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | hself <;> omega
  have hp_ge23 : 23 ≤ p := by
    obtain ⟨u, hu⟩ := h11
    have hu_ne0 : u ≠ 0 := by
      rintro rfl
      have hp1 : p = 1 := by
        have := hp.two_le
        omega
      exact hp.ne_one hp1
    have hu_ne1 : u ≠ 1 := by
      rintro rfl
      omega
    omega
  obtain ⟨u, hu⟩ := h11
  have hu_even : 2 ∣ u := ⟨u / 2, by omega⟩
  obtain ⟨v, rfl⟩ := hu_even
  obtain ⟨q, hq⟩ := phi11_mod_sub_one (le_of_lt hp.one_lt)
  have hphi_11 : 11 ∣ phi11 p := ⟨2 * v * q + 1, by rw [hq, hu]; ring⟩
  obtain ⟨w, hw⟩ := hphi_11
  have hN_eq : p ^ 11 - 1 = 242 * (v * w) := by
    rw [← mul_phi11 (le_of_lt hp.one_lt), hu, hw]
    ring
  have hN_big : 242 * 11 < p ^ 11 - 1 := by
    have h23 : 23 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp_ge23 11
    norm_num at h23 ⊢
    omega
  set vw := v * w
  have hvw_gt11 : 11 < vw := by
    have : 242 * 11 < 242 * vw := by dsimp [vw]; omega
    omega
  let s : Finset ℕ := {1, 2, 11, 22, 121, 242, 22 * vw, 121 * vw, 242 * vw}
  have hsub : s ⊆ (p ^ 11 - 1).divisors := by
    rw [hN_eq]
    intro x hx
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    have hN_ne0 : 242 * (v * w) ≠ 0 := by dsimp [vw] at hvw_gt11; omega
    have hvw_def : vw = v * w := rfl
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨one_dvd _, hN_ne0⟩
    · exact ⟨⟨121 * (v * w), by ring⟩, hN_ne0⟩
    · exact ⟨⟨22 * (v * w), by ring⟩, hN_ne0⟩
    · exact ⟨⟨11 * (v * w), by ring⟩, hN_ne0⟩
    · exact ⟨⟨2 * (v * w), by ring⟩, hN_ne0⟩
    · exact ⟨⟨v * w, rfl⟩, hN_ne0⟩
    · exact ⟨⟨11, by rw [hvw_def]; ring⟩, hN_ne0⟩
    · exact ⟨⟨2, by rw [hvw_def]; ring⟩, hN_ne0⟩
    · exact ⟨⟨1, by rw [hvw_def]; ring⟩, hN_ne0⟩
  have hle := Finset.card_le_card hsub
  have hcard_s : s.card = 9 := by
    simp only [s]
    repeat rw [Finset.card_insert_of_notMem (by simp; omega)]
    simp
  omega

private lemma mem_three : (3 : ℕ) ∈ OMA.S_oeis_a342067.a342067Set := by
  refine ⟨by norm_num, ?_⟩
  change tau (3 ^ 11 - 1) = 8
  have heq : 3 ^ 11 - 1 = (2 * 23) * 3851 := by norm_num
  rw [heq, tau_mul_coprime (by decide), tau_mul_coprime (by decide),
    tau_prime (by norm_num), tau_prime (by norm_num), tau_prime (by norm_num)]

private lemma a342067_iff (p : ℕ) :
    p ∈ OMA.S_oeis_a342067.a342067Set ↔
      p = 3 ∨ (∃ r : ℕ, 3 ≤ r ∧ r.Prime ∧ p = 2 * r + 1 ∧ p.Prime ∧
        ((p ^ 11 - 1) / (p - 1)).Prime) := by
  constructor
  · intro hmem
    have hp : p.Prime := hmem.1
    have htau8 : tau (p ^ 11 - 1) = 8 := hmem.2
    have hn11 : ¬ 11 ∣ p - 1 := fun h11 => not_mem_of_eleven_dvd_sub_one hp h11 hmem
    have hcop11 : (p - 1).Coprime (phi11 p) := by
      set g := (p - 1).gcd (phi11 p)
      have hg_dvd11 : g ∣ 11 := gcd_sub_one_phi11_dvd_11 (le_of_lt hp.one_lt)
      rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd g hg_dvd11 with hg1 | hg11
      · exact hg1
      · exfalso
        apply hn11
        rw [← hg11]
        exact Nat.gcd_dvd_left _ _
    rw [← mul_phi11 (le_of_lt hp.one_lt), tau_mul_coprime hcop11] at htau8
    by_cases hp7 : p < 7
    · have hp_small : p = 2 ∨ p = 3 ∨ p = 5 := by
        have := hp.two_le
        rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 by omega) with
            rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact False.elim ((by norm_num : ¬ Nat.Prime 4) hp)
        · exact Or.inr (Or.inr rfl)
        · exact False.elim ((by norm_num : ¬ Nat.Prime 6) hp)
      rcases hp_small with rfl | rfl | rfl
      · exfalso
        have hphi2 : phi11 2 = 23 * 89 := by decide
        have htau1 : tau (2 - 1) = 1 := by decide
        rw [htau1, hphi2, tau_mul_coprime (by decide),
          tau_prime (by norm_num), tau_prime (by norm_num)] at htau8
        omega
      · exact Or.inl rfl
      · exfalso
        have htau4 : tau (5 - 1) = 3 := by decide
        rw [htau4] at htau8
        omega
    · right
      have hp_ge7 : 7 ≤ p := by omega
      have hp_odd : p % 2 = 1 := by
        by_contra hev
        rcases hp.eq_one_or_self_of_dvd 2 ⟨p / 2, by omega⟩ with h1 | hself <;> omega
      set r := (p - 1) / 2
      have hp_eq : p = 2 * r + 1 := by omega
      have hr_ge3 : 3 ≤ r := by omega
      have htau_sub_ge3 : 3 ≤ tau (p - 1) := by
        unfold tau
        let s : Finset ℕ := {1, 2, p - 1}
        have hsub : s ⊆ (p - 1).divisors := by
          intro x hx
          simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Nat.mem_divisors]
          rcases hx with rfl | rfl | rfl
          · exact ⟨one_dvd _, by omega⟩
          · exact ⟨⟨r, by omega⟩, by omega⟩
          · exact ⟨dvd_refl _, by omega⟩
        have hle := Finset.card_le_card hsub
        have hcs : s.card = 3 := by
          simp only [s]
          rw [Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_insert_of_notMem (by simp; omega),
            Finset.card_singleton]
        omega
      have hphi_ge2 : 2 ≤ phi11 p := by
        unfold phi11
        omega
      have htau_phi_ge2 : 2 ≤ tau (phi11 p) := by
        unfold tau
        let s : Finset ℕ := {1, phi11 p}
        have hsub : s ⊆ (phi11 p).divisors := by
          intro x hx
          simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Nat.mem_divisors]
          rcases hx with rfl | rfl
          · exact ⟨one_dvd _, by omega⟩
          · exact ⟨dvd_refl _, by omega⟩
        have hle := Finset.card_le_card hsub
        have hcs : s.card = 2 := Finset.card_pair (by omega)
        omega
      have htau_split : tau (p - 1) = 4 ∧ tau (phi11 p) = 2 := by
        rcases (show tau (p - 1) = 3 ∨ tau (p - 1) = 4 ∨ 5 ≤ tau (p - 1) by omega) with
            h3 | h4 | h5
        · rw [h3] at htau8; omega
        · rw [h4] at htau8; exact ⟨h4, by omega⟩
        · nlinarith
      have hr_odd : r % 2 = 1 := by
        by_contra hrev
        obtain ⟨t, hrt⟩ : ∃ t, r = 2 * t := ⟨r / 2, by omega⟩
        rcases (show t = 2 ∨ 3 ≤ t by omega) with rfl | ht3
        · have hp9 : p = 9 := by omega
          exact (by norm_num : ¬ Nat.Prime 9) (hp9 ▸ hp)
        · have htau5 : 5 ≤ tau (p - 1) := by
            unfold tau
            let s : Finset ℕ := {1, 2, 4, 2 * t, 4 * t}
            have hp1_eq : p - 1 = 4 * t := by omega
            rw [hp1_eq]
            have hsub : s ⊆ (4 * t).divisors := by
              intro x hx
              simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Nat.mem_divisors]
              rcases hx with rfl | rfl | rfl | rfl | rfl
              · exact ⟨one_dvd _, by omega⟩
              · exact ⟨⟨2 * t, by ring⟩, by omega⟩
              · exact ⟨⟨t, rfl⟩, by omega⟩
              · exact ⟨⟨2, by ring⟩, by omega⟩
              · exact ⟨dvd_refl _, by omega⟩
            have hle := Finset.card_le_card hsub
            have hcs : s.card = 5 := by
              simp only [s]
              repeat rw [Finset.card_insert_of_notMem (by simp; omega)]
              simp
            omega
          omega
      have hcop2r : Nat.Coprime 2 r :=
        (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr (fun ⟨t, ht⟩ => by omega)
      have htau_2r : tau (p - 1) = 2 * tau r := by
        rw [show p - 1 = 2 * r by omega, tau_mul_coprime hcop2r, tau_prime (by norm_num)]
      have htau_r : tau r = 2 := by linarith [htau_split.1]
      have hr_prime : r.Prime := (prime_iff_tau_eq_two (by omega)).mpr htau_r
      have hphi_prime : (phi11 p).Prime :=
        (prime_iff_tau_eq_two hphi_ge2).mpr htau_split.2
      rw [phi11_eq_div (by omega)]
      exact ⟨r, hr_ge3, hr_prime, hp_eq, hp, hphi_prime⟩
  · rintro (rfl | ⟨r, hr3, hr_prime, rfl, hp_prime, hphi_prime⟩)
    · exact mem_three
    · refine ⟨hp_prime, ?_⟩
      change tau ((2 * r + 1) ^ 11 - 1) = 8
      rw [phi11_eq_div (by omega)] at hphi_prime
      have hphi_gt11 : 11 < phi11 (2 * r + 1) := by
        unfold phi11
        have hsq : 49 ≤ (2 * r + 1) ^ 2 := by nlinarith
        omega
      have hn11_phi : ¬ 11 ∣ phi11 (2 * r + 1) := by
        intro hd11
        rcases hphi_prime.eq_one_or_self_of_dvd 11 hd11 with h1 | hself <;> omega
      have hcop11 : ((2 * r + 1) - 1).Coprime (phi11 (2 * r + 1)) := by
        set g := ((2 * r + 1) - 1).gcd (phi11 (2 * r + 1))
        have hg_dvd11 := gcd_sub_one_phi11_dvd_11 (p := 2 * r + 1) (by omega)
        rcases (by norm_num : Nat.Prime 11).eq_one_or_self_of_dvd g hg_dvd11 with hg1 | hg11
        · exact hg1
        · exfalso
          apply hn11_phi
          rw [← hg11]
          exact Nat.gcd_dvd_right _ _
      have hr_odd : ¬ 2 ∣ r := by
        intro hd2
        rcases hr_prime.eq_one_or_self_of_dvd 2 hd2 with h1 | hself <;> omega
      have hcop2r : Nat.Coprime 2 r :=
        (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr hr_odd
      rw [← mul_phi11 (by omega), tau_mul_coprime hcop11,
        show (2 * r + 1) - 1 = 2 * r by omega, tau_mul_coprime hcop2r,
        tau_prime (by norm_num), tau_prime hr_prime, tau_prime hphi_prime]

private def SafeCycloIdx : Set ℕ :=
  {r : ℕ | 3 ≤ r ∧ r.Prime ∧ (2 * r + 1).Prime ∧
    (((2 * r + 1) ^ 11 - 1) / (2 * r)).Prime}

private lemma main_from_hyps
    (h1 : {r : ℕ | r.Prime ∧ (2 * r + 1).Prime}.Infinite)
    (h2 : {r : ℕ | r.Prime ∧ (2 * r + 1).Prime}.Infinite → SafeCycloIdx.Infinite) :
    type_of% @OMA.S_oeis_a342067.main := by
  have hinf := h2 h1
  have himg_inf : ((fun r => 2 * r + 1) '' SafeCycloIdx).Infinite :=
    hinf.image (fun i _ j _ hij => by omega)
  refine himg_inf.mono ?_
  rintro p ⟨r, ⟨hr3, hrp, hpp, hphip⟩, rfl⟩
  rw [a342067_iff]
  right
  refine ⟨r, hr3, hrp, rfl, hpp, ?_⟩
  simpa [show (2 * r + 1) - 1 = 2 * r by omega] using hphip

namespace OMA.R_oeis_a342067_R1

/-- Infinitude of Sophie Germain primes r (primes r with 2r + 1 prime). -/
def H1 : Prop :=
  {r : ℕ | r.Prime ∧ (2 * r + 1).Prime}.Infinite

/-- Conditional infinitude of odd Sophie Germain primes r ≥ 3 for which the 11th cyclotomic
value ((2r + 1)^11 - 1) / (2r) is also prime, assuming infinitely many Sophie Germain primes. -/
def H2 : Prop :=
  {r : ℕ | r.Prime ∧ (2 * r + 1).Prime}.Infinite →
    {r : ℕ | 3 ≤ r ∧ r.Prime ∧ (2 * r + 1).Prime ∧
      (((2 * r + 1) ^ 11 - 1) / (2 * r)).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342067.main :=
  main_from_hyps

private lemma necessity_of_hyps
    (hmain : type_of% @OMA.S_oeis_a342067.main) :
    H1 ∧ H2 := by
  have hsub : OMA.S_oeis_a342067.a342067Set ⊆
      ({3} : Set ℕ) ∪ ((fun r => 2 * r + 1) '' SafeCycloIdx) := by
    intro p hp
    rw [a342067_iff] at hp
    rcases hp with rfl | ⟨r, hr3, hrp, rfl, hpp, hphip⟩
    · exact Or.inl rfl
    · right
      refine ⟨r, ⟨hr3, hrp, hpp, ?_⟩, rfl⟩
      simpa [show (2 * r + 1) - 1 = 2 * r by omega] using hphip
  have hunion_inf : (({3} : Set ℕ) ∪ ((fun r => 2 * r + 1) '' SafeCycloIdx)).Infinite :=
    hmain.mono hsub
  have himg_inf : ((fun r => 2 * r + 1) '' SafeCycloIdx).Infinite := by
    intro himg_fin
    exact hunion_inf ((Set.finite_singleton 3).union himg_fin)
  have hsafe_cyclo_inf : SafeCycloIdx.Infinite :=
    himg_inf.of_image _
  have hsg_inf : {r : ℕ | r.Prime ∧ (2 * r + 1).Prime}.Infinite :=
    hsafe_cyclo_inf.mono (fun r hr => ⟨hr.2.1, hr.2.2.1⟩)
  exact ⟨hsg_inf, fun _ => hsafe_cyclo_inf⟩

end OMA.R_oeis_a342067_R1
