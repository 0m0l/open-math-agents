import OMAReductions.R_oeis_a250070_R1_H1_R1

open OMA.S_oeis_a250070

private lemma rowLen_iff (k j : ℕ) : j ≤ rowLen k ↔ j * (j + 1) ≤ 2 * k := by
  have hpos : 1 ≤ (8 * k + 1).sqrt := Nat.le_sqrt.mpr (by omega)
  unfold rowLen
  have h1 : j ≤ ((8 * k + 1).sqrt - 1) / 2 ↔ 2 * j + 1 ≤ (8 * k + 1).sqrt := by omega
  rw [h1, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

private lemma odd_dvd_two_pow_mul {a u d : ℕ} (hd : Odd d) :
    d ∣ 2 ^ a * u ↔ d ∣ u := by
  have hcop : Nat.Coprime d (2 ^ a) :=
    Nat.Coprime.pow_right a (Nat.coprime_two_right.mpr hd)
  exact hcop.dvd_mul_left

private lemma even_t_iff {a u l : ℕ} (hu : Odd u) (hl : 0 < l) :
    ((2 * l : ℕ) : ℤ) ∣ ((2 ^ a * u : ℕ) : ℤ) - (l : ℤ) ↔
    ∃ d : ℕ, d ∣ u ∧ l = 2 ^ a * d := by
  constructor
  · rintro ⟨z, hz⟩
    have hmul : ((2 ^ a * u : ℕ) : ℤ) = (l : ℤ) * (2 * z + 1) := by
      push_cast at hz ⊢; linarith
    have hu_pos : 0 < u := by obtain ⟨r, rfl⟩ := hu; omega
    have hpos : (0 : ℤ) < (2 ^ a * u : ℕ) := by positivity
    have hlz : (0 : ℤ) < l := by exact_mod_cast hl
    have hz_nonneg : 0 ≤ z := by
      by_contra hlt
      have : 2 * z + 1 ≤ -1 := by omega
      nlinarith
    lift z to ℕ using hz_nonneg
    have hnat : 2 ^ a * u = l * (2 * z + 1) := by exact_mod_cast hmul
    have hodd_w : Odd (2 * z + 1) := ⟨z, by ring⟩
    have h2a_dvd_l : 2 ^ a ∣ l := by
      have hcop : Nat.Coprime (2 ^ a) (2 * z + 1) :=
        Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hodd_w)
      exact hcop.dvd_of_dvd_mul_right ⟨u, hnat.symm⟩
    obtain ⟨d, rfl⟩ := h2a_dvd_l
    have h2pos : 0 < 2 ^ a := pow_pos (by decide) a
    have hu_eq : u = d * (2 * z + 1) := by
      have : 2 ^ a * u = 2 ^ a * (d * (2 * z + 1)) := by linarith
      exact Nat.eq_of_mul_eq_mul_left h2pos this
    exact ⟨d, ⟨2 * z + 1, hu_eq⟩, rfl⟩
  · rintro ⟨d, ⟨w, hw⟩, rfl⟩
    have hw_odd : Odd w := by
      rcases Nat.even_or_odd w with ⟨r, hr⟩ | hodd
      · exfalso
        have hev : Even u := ⟨d * r, by rw [hw, hr]; ring⟩
        exact (Nat.not_even_iff_odd.mpr hu) hev
      · exact hodd
    obtain ⟨z, rfl⟩ := hw_odd
    refine ⟨(z : ℤ), ?_⟩
    push_cast [hw]
    ring

private lemma width_eq_card_window {a u x : ℕ} (hu : Odd u) :
    width (2 ^ a * u) x =
      (((u.divisors).filter (fun d => d ≤ x ∧ x < 2 ^ (a + 1) * d)).card : ℤ) := by
  have hu_pos : 0 < u := by obtain ⟨r, rfl⟩ := hu; omega
  have hodd_div : ∀ d ∈ u.divisors, Odd d := by
    intro d hd
    have hdvd : d ∣ u := Nat.dvd_of_mem_divisors hd
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | hodd
    · exfalso
      obtain ⟨w, hw⟩ := hdvd
      exact (Nat.not_even_iff_odd.mpr hu) ⟨r * w, by rw [hw, hr]; ring⟩
    · exact hodd
  -- Prove by induction on x
  induction x with
  | zero =>
    unfold width
    simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
    symm
    norm_cast
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hu_pos
    omega
  | succ x ih =>
    have hstep : width (2 ^ a * u) (x + 1) =
        width (2 ^ a * u) x + (-1 : ℤ) ^ (x + 2) * t (2 ^ a * u) (x + 1) := by
      unfold width
      have hins : insert (x + 1) (Finset.Icc 1 x) = Finset.Icc 1 (x + 1) :=
        Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := x) (Nat.succ_pos x)
      rw [← hins, Finset.sum_insert (by simp)]
      ring
    rw [hstep, ih]
    set S := u.divisors.filter (fun d => d ≤ x ∧ x < 2 ^ (a + 1) * d)
    set S' := u.divisors.filter (fun d => d ≤ x + 1 ∧ x + 1 < 2 ^ (a + 1) * d)
    by_cases hpar : (x + 1) % 2 = 1
    · -- x + 1 is odd: no divisor can leave (since 2^(a+1)*d is even), x+1 enters iff x+1 ∣ u
      have hsign : (-1 : ℤ) ^ (x + 2) = 1 := by
        obtain ⟨r, hr⟩ : ∃ r, x + 2 = 2 * r := ⟨(x + 2) / 2, by omega⟩
        rw [hr, pow_mul]; norm_num
      rw [hsign, one_mul]
      unfold t
      rw [if_pos hpar]
      have hdvd_iff : ((x + 1 : ℕ) : ℤ) ∣ ((2 ^ a * u : ℕ) : ℤ) ↔ (x + 1) ∣ u := by
        rw [Int.natCast_dvd_natCast]
        exact odd_dvd_two_pow_mul (Nat.odd_iff.mpr hpar)
      by_cases hdu : (x + 1) ∣ u
      · rw [if_pos (hdvd_iff.mpr hdu)]
        have hS' : S' = insert (x + 1) S := by
          ext d
          simp only [S', S, Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, hle, hgt⟩
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hd, hu_pos.ne'⟩, by omega, by omega⟩
          · rintro (rfl | ⟨⟨hd, _⟩, hle, hgt⟩)
            · refine ⟨⟨hdu, hu_pos.ne'⟩, le_refl _, ?_⟩
              have h2 : 2 ≤ 2 ^ (a + 1) := by
                have := Nat.one_le_pow a 2 (by decide)
                rw [pow_succ]; omega
              nlinarith
            · refine ⟨⟨hd, hu_pos.ne'⟩, by omega, ?_⟩
              have hev : 2 ∣ 2 ^ (a + 1) * d := by
                rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left 2 _) d
              omega
        have hnotmem : x + 1 ∉ S := by
          simp only [S, Finset.mem_filter]; omega
        rw [hS', Finset.card_insert_of_notMem hnotmem]
        push_cast; ring
      · rw [if_neg (fun h => hdu (hdvd_iff.mp h)), add_zero]
        have hS' : S' = S := by
          ext d
          simp only [S', S, Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, hle, hgt⟩
            have hne : d ≠ x + 1 := fun h => hdu (h ▸ hd)
            exact ⟨⟨hd, hu_pos.ne'⟩, by omega, by omega⟩
          · rintro ⟨⟨hd, _⟩, hle, hgt⟩
            have hev : 2 ∣ 2 ^ (a + 1) * d := by
              rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left 2 _) d
            exact ⟨⟨hd, hu_pos.ne'⟩, by omega, by omega⟩
        rw [hS']
    · -- x + 1 is even: no odd divisor enters; d leaves iff 2^(a+1)*d = x + 1
      have hev_x1 : (x + 1) % 2 = 0 := by omega
      have hsign : (-1 : ℤ) ^ (x + 2) = -1 := by
        obtain ⟨r, hr⟩ : ∃ r, x + 2 = 2 * r + 1 := ⟨(x + 1) / 2, by omega⟩
        rw [hr, pow_succ, pow_mul]; norm_num
      rw [hsign]
      unfold t
      rw [if_neg hpar]
      set l := (x + 1) / 2
      have h2l : 2 * l = x + 1 := by omega
      have hl_pos : 0 < l := by omega
      have hiff : ((x + 1 : ℕ) : ℤ) ∣ ((2 ^ a * u : ℕ) : ℤ) - (l : ℤ) ↔
          ∃ d : ℕ, d ∣ u ∧ 2 ^ (a + 1) * d = x + 1 := by
        rw [← h2l, even_t_iff hu hl_pos]
        constructor
        · rintro ⟨d, hd, hl_eq⟩
          exact ⟨d, hd, by rw [pow_succ, hl_eq]; ring⟩
        · rintro ⟨d, hd, hmul⟩
          refine ⟨d, hd, ?_⟩
          have h1 : 2 * l = 2 * (2 ^ a * d) := by
            rw [← hmul, pow_succ]; ring
          omega
      by_cases hex : ∃ d : ℕ, d ∣ u ∧ 2 ^ (a + 1) * d = x + 1
      · rw [if_pos (hiff.mpr hex)]
        obtain ⟨d0, hd0, hmul0⟩ := hex
        have hd0_mem : d0 ∈ S := by
          simp only [S, Finset.mem_filter, Nat.mem_divisors]
          have h2 : 2 ≤ 2 ^ (a + 1) := by
            have := Nat.one_le_pow a 2 (by decide); rw [pow_succ]; omega
          have hd0_pos : 0 < d0 := Nat.pos_of_dvd_of_pos hd0 hu_pos
          exact ⟨⟨hd0, hu_pos.ne'⟩, by nlinarith, by omega⟩
        have hS' : S' = S.erase d0 := by
          ext d
          simp only [S', S, Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, hle, hgt⟩
            have hne_x1 : d ≠ x + 1 := by
              intro h; have hodd := hodd_div d (Nat.mem_divisors.mpr ⟨hd, hu_pos.ne'⟩)
              rw [h] at hodd; obtain ⟨r, hr⟩ := hodd; omega
            have hne_d0 : d ≠ d0 := fun h => by rw [h, hmul0] at hgt; omega
            exact ⟨hne_d0, ⟨hd, hu_pos.ne'⟩, by omega, by omega⟩
          · rintro ⟨hne_d0, ⟨hd, _⟩, hle, hgt⟩
            have hne_mul : 2 ^ (a + 1) * d ≠ x + 1 := by
              intro h; apply hne_d0
              have : 2 ^ (a + 1) * d = 2 ^ (a + 1) * d0 := h.trans hmul0.symm
              exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) this
            exact ⟨⟨hd, hu_pos.ne'⟩, by omega, by omega⟩
        rw [hS', Finset.card_erase_of_mem hd0_mem]
        have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨d0, hd0_mem⟩
        omega
      · rw [if_neg (fun h => hex (hiff.mp h))]
        have hS' : S' = S := by
          ext d
          simp only [S', S, Finset.mem_filter, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, _⟩, hle, hgt⟩
            have hne_x1 : d ≠ x + 1 := by
              intro h; have hodd := hodd_div d (Nat.mem_divisors.mpr ⟨hd, hu_pos.ne'⟩)
              rw [h] at hodd; obtain ⟨r, hr⟩ := hodd; omega
            exact ⟨⟨hd, hu_pos.ne'⟩, by omega, by omega⟩
          · rintro ⟨⟨hd, _⟩, hle, hgt⟩
            have hne_mul : 2 ^ (a + 1) * d ≠ x + 1 := fun h => hex ⟨d, hd, h⟩
            exact ⟨⟨hd, hu_pos.ne'⟩, by omega, by omega⟩
        rw [hS']
        ring

private lemma hasMaxWidth_1 : HasMaxWidth 1 1 := by
  have hr : rowLen 1 = 1 := by
    have h1 : 1 ≤ rowLen 1 := (rowLen_iff 1 1).mpr (by decide)
    have h2 : ¬ 2 ≤ rowLen 1 := fun h => by have := (rowLen_iff 1 2).mp h; omega
    omega
  rw [HasMaxWidth, hr]
  refine ⟨⟨1, by decide, by decide⟩, ?_⟩
  intro k hk
  rw [Finset.mem_Icc] at hk
  have : k = 1 := by omega
  subst this; decide

private lemma hasMaxWidth_6 : HasMaxWidth 6 2 := by
  have hr : rowLen 6 = 3 := by
    have h1 : 3 ≤ rowLen 6 := (rowLen_iff 6 3).mpr (by decide)
    have h2 : ¬ 4 ≤ rowLen 6 := fun h => by have := (rowLen_iff 6 4).mp h; omega
    omega
  rw [HasMaxWidth, hr]
  refine ⟨⟨3, by decide, by decide⟩, ?_⟩
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  interval_cases k <;> decide

private lemma dvd_prime_pow_mul_prime {p q m d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hd : d ∣ p ^ m * q) :
    (∃ j ≤ m, d = p ^ j) ∨ (∃ j ≤ m, d = p ^ j * q) := by
  have hcop : Nat.Coprime (p ^ m) q :=
    Nat.Coprime.pow_left m ((Nat.coprime_primes hp hq).mpr hne)
  obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd1
  rcases hq.eq_one_or_self_of_dvd d2 hd2 with rfl | rfl
  · left; exact ⟨j, hj, by ring⟩
  · right; exact ⟨j, hj, rfl⟩

private lemma card_pows_in_window {p m B x : ℕ} (hp : 1 < p) (hB : B < p) :
    ((Finset.range (m + 1)).filter (fun j => p ^ j ≤ x ∧ x < B * p ^ j)).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro j1 hj1 j2 hj2
  simp only [Finset.mem_filter] at hj1 hj2
  by_contra hne
  wlog hlt : j1 < j2 generalizing j1 j2
  · exact this j2 j1 hj2 hj1 (Ne.symm hne) (by omega)
  have h1 : p ^ (j1 + 1) ≤ p ^ j2 := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : p ^ (j1 + 1) = p * p ^ j1 := by rw [pow_succ, mul_comm]
  have h3 : B * p ^ j1 < p * p ^ j1 := Nat.mul_lt_mul_of_pos_right hB (pow_pos (by omega) j1)
  omega

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a250070_R1_H1_R1.H1 := by
  intro n a m p q hn1 hm1 hp hq hpq hodd h2a hterm
  set u := p ^ m * q
  set k := 2 ^ a * u
  have hp3 : 3 ≤ p := by
    have h2 : p ≠ 2 := by
      intro h2; subst h2
      have hev : Even u := by
        refine ⟨2 ^ (m - 1) * q, ?_⟩
        have : 2 ^ m = 2 * 2 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
        dsimp [u]; rw [this]; ring
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    have := hp.two_le; omega
  have hq5 : 5 ≤ q := by
    have h4 : q ≠ 4 := fun h => by subst h; norm_num at hq
    omega
  have hu_pos : 0 < u := mul_pos (pow_pos hp.pos m) hq.pos
  have hk_pos : 0 < k := mul_pos (pow_pos (by decide) a) hu_pos
  have hr_pos : 1 ≤ rowLen k := (rowLen_iff k 1).mpr (by omega)
  -- Reduce SinglePart k to showing width k x ≠ 0 for all 1 ≤ x ≤ rowLen k
  intro i hi
  simp only [Finset.mem_Icc] at hi
  unfold fullWidth
  set x := min i (2 * rowLen k - i)
  have hx1 : 1 ≤ x := by omega
  have hxr : x ≤ rowLen k := by omega
  intro hwx0
  rw [width_eq_card_window hodd] at hwx0
  have hcard0 : (u.divisors.filter (fun d => d ≤ x ∧ x < 2 ^ (a + 1) * d)).card = 0 := by
    exact_mod_cast hwx0
  have hempty : ∀ d, d ∣ u → d ≤ x → 2 ^ (a + 1) * d ≤ x := by
    intro d hd hdx
    by_contra hgt
    have hmem : d ∈ u.divisors.filter (fun d => d ≤ x ∧ x < 2 ^ (a + 1) * d) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hu_pos.ne'⟩, hdx, by omega⟩
    have := Finset.card_pos.mpr ⟨d, hmem⟩
    omega
  -- Split into Case 1: 2^(a+1) < p, and Case 2: p ≤ 2^(a+1)
  by_cases hcase : 2 ^ (a + 1) < p
  · -- Case 1: Every width k y ≤ 2, so n ≤ 2, contradicting minimality of k >= 15
    have hn_le2 : n ≤ 2 := by
      obtain ⟨⟨y, hy, hwy⟩, _⟩ := hterm.1.2
      rw [width_eq_card_window hodd] at hwy
      have hcard_eq : (u.divisors.filter (fun d => d ≤ y ∧ y < 2 ^ (a + 1) * d)).card = n := by
        exact_mod_cast hwy
      set S := u.divisors.filter (fun d => d ≤ y ∧ y < 2 ^ (a + 1) * d)
      set A1 := (Finset.range (m + 1)).filter (fun j => p ^ j ≤ y ∧ y < 2 ^ (a + 1) * p ^ j)
      set A2 := (Finset.range (m + 1)).filter (fun j => p ^ j * q ≤ y ∧ y < 2 ^ (a + 1) * (p ^ j * q))
      have hsub : S ⊆ A1.image (fun j => p ^ j) ∪ A2.image (fun j => p ^ j * q) := by
        intro d hd
        simp only [S, Finset.mem_filter, Nat.mem_divisors] at hd
        rcases dvd_prime_pow_mul_prime hp hq (by omega) hd.1.1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd.2⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd.2⟩, rfl⟩)
      have hA1 : A1.card ≤ 1 := card_pows_in_window hp.one_lt hcase
      have hA2 : A2.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro j1 hj1 j2 hj2
        simp only [A2, Finset.mem_filter] at hj1 hj2
        by_contra hne
        wlog hlt : j1 < j2 generalizing j1 j2
        · exact this j2 j1 hj2 hj1 (Ne.symm hne) (by omega)
        have h1 : p ^ (j1 + 1) ≤ p ^ j2 := Nat.pow_le_pow_right hp.pos (by omega)
        have h2 : p ^ (j1 + 1) = p * p ^ j1 := by rw [pow_succ, mul_comm]
        have h3 : 2 ^ (a + 1) * (p ^ j1 * q) < p * (p ^ j1 * q) :=
          Nat.mul_lt_mul_of_pos_right hcase (mul_pos (pow_pos hp.pos j1) hq.pos)
        have h4 : p * (p ^ j1 * q) ≤ p ^ j2 * q := by
          calc p * (p ^ j1 * q) = (p * p ^ j1) * q := by ring
            _ = p ^ (j1 + 1) * q := by rw [h2]
            _ ≤ p ^ j2 * q := Nat.mul_le_mul_right q h1
        omega
      have hle : S.card ≤ 2 := by
        calc S.card ≤ (A1.image (fun j => p ^ j) ∪ A2.image (fun j => p ^ j * q)).card :=
              Finset.card_le_card hsub
          _ ≤ (A1.image (fun j => p ^ j)).card + (A2.image (fun j => p ^ j * q)).card :=
              Finset.card_union_le _ _
          _ ≤ A1.card + A2.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ 1 + 1 := Nat.add_le_add hA1 hA2
      omega
    have hk_ge15 : 15 ≤ k := by
      have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      have h2 : 3 ≤ p ^ m := by
        calc 3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm1
      have h3 : 15 ≤ u := by dsimp [u]; nlinarith
      dsimp [k]; nlinarith
    have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · have hle := hterm.2 ⟨by decide, hasMaxWidth_1⟩
      omega
    · have hle := hterm.2 ⟨by decide, hasMaxWidth_6⟩
      omega
  · -- Case 2: p ≤ 2^(a+1)
    have hp_le : p ≤ 2 ^ (a + 1) := by omega
    -- Take the largest divisor d0 of u with d0 ≤ x
    set Dle := u.divisors.filter (fun d => d ≤ x)
    have hDle_ne : Dle.Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hu_pos.ne', hx1⟩⟩
    set d0 := Dle.max' hDle_ne
    have hd0_mem : d0 ∈ Dle := Finset.max'_mem Dle hDle_ne
    have hd0_dvd : d0 ∣ u := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd0_mem).1
    have hd0_le : d0 ≤ x := (Finset.mem_filter.mp hd0_mem).2
    have hgap : ∀ d, d ∣ u → d0 < d → 2 ^ (a + 1) * d0 < d := by
      intro d hd hgt
      have hdx : x < d := by
        by_contra hle
        have hmem : d ∈ Dle := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hu_pos.ne'⟩, by omega⟩
        have := Finset.le_max' Dle d hmem
        omega
      have h2d0 : 2 ^ (a + 1) * d0 ≤ x := hempty d0 hd0_dvd hd0_le
      omega
    -- Show d0 = p^m
    have hd0_eq : d0 = p ^ m := by
      rcases dvd_prime_pow_mul_prime hp hq (by omega) hd0_dvd with ⟨j, hj, hdj⟩ | ⟨j, hj, hdj⟩
      · by_cases hjm : j = m
        · rw [hdj, hjm]
        · exfalso
          have hj1 : j + 1 ≤ m := by omega
          have hd_next : p ^ (j + 1) ∣ u := dvd_trans (pow_dvd_pow p hj1) (dvd_mul_right _ q)
          have hgt : d0 < p ^ (j + 1) := by
            rw [hdj, pow_succ]
            have : 0 < p ^ j := pow_pos hp.pos j
            nlinarith
          have hbig := hgap (p ^ (j + 1)) hd_next hgt
          rw [hdj] at hbig
          rw [pow_succ p j, mul_comm (p ^ j) p] at hbig
          have : p * p ^ j ≤ 2 ^ (a + 1) * p ^ j := Nat.mul_le_mul_right _ hp_le
          omega
      · by_cases hjm : j = m
        · exfalso
          have hdu : d0 = u := by rw [hdj, hjm]
          have h2u : 2 ^ (a + 1) * u ≤ x := hdu ▸ hempty d0 hd0_dvd hd0_le
          have hx2 : x * (x + 1) ≤ 2 * k := (rowLen_iff k x).mp hxr
          have h2k : 2 * k = 2 ^ (a + 1) * u := by dsimp [k]; rw [pow_succ]; ring
          rw [h2k] at hx2
          nlinarith
        · exfalso
          have hj1 : j + 1 ≤ m := by omega
          have hd_next : p ^ (j + 1) * q ∣ u := Nat.mul_dvd_mul_right (pow_dvd_pow p hj1) q
          have hgt : d0 < p ^ (j + 1) * q := by
            rw [hdj, pow_succ]
            have : 0 < p ^ j * q := mul_pos (pow_pos hp.pos j) hq.pos
            nlinarith
          have hbig := hgap (p ^ (j + 1) * q) hd_next hgt
          rw [hdj] at hbig
          have : p ^ (j + 1) * q = p * (p ^ j * q) := by rw [pow_succ]; ring
          rw [this] at hbig
          have : p * (p ^ j * q) ≤ 2 ^ (a + 1) * (p ^ j * q) := Nat.mul_le_mul_right _ hp_le
          omega
    -- Deduce q > 2^(a+1) * p^m
    have hq_big : 2 ^ (a + 1) * p ^ m < q := by
      by_cases hqp : p ^ m < q
      · exact hd0_eq ▸ hgap q (dvd_mul_left q (p ^ m)) (hd0_eq.symm ▸ hqp)
      · exfalso
        -- Find minimal j <= m with p^m < p^j * q
        have hex : ∃ j, p ^ m < p ^ j * q := ⟨m, by have := pow_pos hp.pos m; nlinarith⟩
        set j := Nat.find hex
        have hj_spec : p ^ m < p ^ j * q := Nat.find_spec hex
        have hj_le : j ≤ m := Nat.find_le (by have := pow_pos hp.pos m; nlinarith)
        have hj_pos : 1 ≤ j := by
          by_contra h0
          have : j = 0 := by omega
          rw [this, pow_zero, one_mul] at hj_spec
          omega
        have hj_prev : p ^ (j - 1) * q ≤ p ^ m := by
          by_contra hgt
          have := Nat.find_min hex (show j - 1 < j by omega)
          exact this (by omega)
        have hd_next : p ^ j * q ∣ u := Nat.mul_dvd_mul_right (pow_dvd_pow p hj_le) q
        have hbig := hgap (p ^ j * q) hd_next (hd0_eq.symm ▸ hj_spec)
        rw [hd0_eq] at hbig
        have hmul_j : p ^ j * q = p * (p ^ (j - 1) * q) := by
          have : p ^ j = p * p ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
          rw [this, mul_assoc]
        have hle_next : p ^ j * q ≤ 2 ^ (a + 1) * p ^ m := by
          rw [hmul_j]
          exact Nat.mul_le_mul hp_le hj_prev
        omega
    -- Therefore rowLen k < q
    have hr_lt_q : rowLen k < q := by
      by_contra hge
      have hq_le_r : q ≤ rowLen k := by omega
      have hq2 : q * (q + 1) ≤ 2 * k := (rowLen_iff k q).mp hq_le_r
      have h2k : 2 * k = (2 ^ (a + 1) * p ^ m) * q := by dsimp [k, u]; rw [pow_succ]; ring
      rw [h2k] at hq2
      have hlt : (2 ^ (a + 1) * p ^ m) * q < q * (q + 1) := by
        calc (2 ^ (a + 1) * p ^ m) * q < q * q := Nat.mul_lt_mul_of_pos_right hq_big hq.pos
          _ ≤ q * (q + 1) := Nat.mul_le_mul_left q (Nat.le_succ q)
      omega
    -- Take x0 in [1, rowLen k] achieving width k x0 = n
    clear Dle hDle_ne d0 hd0_mem hd0_dvd hd0_le hgap hd0_eq
    obtain ⟨⟨x0, hx0_mem, hwx0⟩, _⟩ := hterm.1.2
    rw [Finset.mem_Icc] at hx0_mem
    have hx0_lt_q : x0 < q := lt_of_le_of_lt hx0_mem.2 hr_lt_q
    rw [width_eq_card_window hodd] at hwx0
    set S0 := u.divisors.filter (fun d => d ≤ x0 ∧ x0 < 2 ^ (a + 1) * d)
    have hS0_card : S0.card = n := by exact_mod_cast hwx0
    -- Every element of S0 is of the form p^j for j <= m
    set J0 := (Finset.range (m + 1)).filter (fun j => p ^ j ≤ x0 ∧ x0 < 2 ^ (a + 1) * p ^ j)
    have hS0_eq : S0 = J0.image (fun j => p ^ j) := by
      ext d
      simp only [S0, J0, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, _⟩, hle, hgt⟩
        rcases dvd_prime_pow_mul_prime hp hq (by omega) hd with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact ⟨j, ⟨by omega, hle, hgt⟩, rfl⟩
        · exfalso
          have : q ≤ p ^ j * q := Nat.le_mul_of_pos_left q (pow_pos hp.pos j)
          omega
      · rintro ⟨j, ⟨hj, hle, hgt⟩, rfl⟩
        exact ⟨⟨dvd_trans (pow_dvd_pow p (by omega)) (dvd_mul_right _ q), hu_pos.ne'⟩, hle, hgt⟩
    have hJ0_card : J0.card = n := by
      rw [← hS0_card, hS0_eq, Finset.card_image_of_injective]
      intro j1 j2 heq
      exact Nat.pow_right_injective hp.two_le heq
    have hJ0_ne : J0.Nonempty := Finset.card_pos.mp (by omega)
    set jmin := J0.min' hJ0_ne
    set jmax := J0.max' hJ0_ne
    have hjmin_mem : jmin ∈ J0 := Finset.min'_mem J0 hJ0_ne
    have hjmax_mem : jmax ∈ J0 := Finset.max'_mem J0 hJ0_ne
    have hJ0_sub : J0 ⊆ Finset.Icc jmin jmax := fun j hj =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le J0 j hj, Finset.le_max' J0 j hj⟩
    have hdiff_ge : n - 1 ≤ jmax - jmin := by
      have hle := Finset.card_le_card hJ0_sub
      rw [hJ0_card, Nat.card_Icc] at hle
      omega
    have hn_le_m1 : n ≤ m + 1 := by
      have hle := Finset.card_le_card (Finset.filter_subset (fun j => p ^ j ≤ x0 ∧ x0 < 2 ^ (a + 1) * p ^ j) (Finset.range (m + 1)))
      rw [hJ0_card, Finset.card_range] at hle
      exact hle
    have hp_n1_lt : p ^ (n - 1) < 2 ^ (a + 1) := by
      have h1 : p ^ jmax ≤ x0 := (Finset.mem_filter.mp hjmax_mem).2.1
      have h2 : x0 < 2 ^ (a + 1) * p ^ jmin := (Finset.mem_filter.mp hjmin_mem).2.2
      have h3 : p ^ (jmax - jmin) * p ^ jmin = p ^ jmax := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.min'_le J0 jmax hjmax_mem)]
      have h4 : p ^ (jmax - jmin) < 2 ^ (a + 1) := by
        have hlt : p ^ (jmax - jmin) * p ^ jmin < 2 ^ (a + 1) * p ^ jmin := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos hdiff_ge) h4
    -- Now k' = 2^a * p^(n-1) satisfies 1 <= k' < k and HasMaxWidth k' n!
    set u' := p ^ (n - 1)
    set k' := 2 ^ a * u'
    have hu'_odd : Odd u' := by
      have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      exact hp_odd.pow
    have hk'_pos : 1 ≤ k' := mul_pos (pow_pos (by decide) a) (pow_pos hp.pos _)
    have hk'_lt : k' < k := by
      have h1 : u' ≤ p ^ m := Nat.pow_le_pow_right hp.pos (by omega)
      have h2 : p ^ m < u := by
        dsimp [u]; have := pow_pos hp.pos m; nlinarith
      exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 h2) (pow_pos (by decide) a)
    have hu'_le_r' : u' ≤ rowLen k' := by
      rw [rowLen_iff]
      have h2k' : 2 * k' = 2 ^ (a + 1) * u' := by dsimp [k']; rw [pow_succ]; ring
      rw [h2k']
      have hu'_le : u' + 1 ≤ 2 ^ (a + 1) := by omega
      calc u' * (u' + 1) ≤ u' * 2 ^ (a + 1) := Nat.mul_le_mul_left u' hu'_le
        _ = 2 ^ (a + 1) * u' := mul_comm _ _
    have hmax' : HasMaxWidth k' n := by
      constructor
      · refine ⟨u', Finset.mem_Icc.mpr ⟨pow_pos hp.pos _, hu'_le_r'⟩, ?_⟩
        rw [width_eq_card_window hu'_odd]
        have hfilt : u'.divisors.filter (fun d => d ≤ u' ∧ u' < 2 ^ (a + 1) * d) = u'.divisors := by
          ext d
          simp only [Finset.mem_filter, and_iff_left_iff_imp, Nat.mem_divisors]
          rintro ⟨hd, _⟩
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (pow_pos hp.pos _)
          have hd_le : d ≤ u' := Nat.le_of_dvd (pow_pos hp.pos _) hd
          have hgt : u' < 2 ^ (a + 1) * d := by
            calc u' < 2 ^ (a + 1) := hp_n1_lt
              _ = 2 ^ (a + 1) * 1 := (mul_one _).symm
              _ ≤ 2 ^ (a + 1) * d := Nat.mul_le_mul_left _ hd_pos
          exact ⟨hd_le, hgt⟩
        rw [hfilt, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        omega
      · intro y _
        rw [width_eq_card_window hu'_odd]
        have hle : (u'.divisors.filter (fun d => d ≤ y ∧ y < 2 ^ (a + 1) * d)).card ≤ u'.divisors.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have hcard_u' : u'.divisors.card = n := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]; omega
        omega
    have hle_k := hterm.2 ⟨hk'_pos, hmax'⟩
    omega
