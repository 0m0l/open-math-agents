import OMAStatements.S_oeis_a192718

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma div_div_eq_of_dvd {n d : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    n / (n / d) = d := by
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  set q := n / d
  have hq : 0 < q := by nlinarith
  calc n / q = (d * q) / q := by rw [hmul]
    _ = d := Nat.mul_div_cancel d hq

private lemma odd_sigma_odd_iff_isSquare {u : ℕ} (hu : Odd u) :
    Odd (ArithmeticFunction.sigma 1 u) ↔ IsSquare u := by
  have hu_pos : 0 < u := Odd.pos hu
  rw [ArithmeticFunction.sigma_one_apply]
  by_cases hsq : IsSquare u
  · obtain ⟨r, rfl⟩ := hsq
    have hr_odd : Odd r := hu.of_dvd_nat ⟨r, rfl⟩
    have hr_div : r ∈ (r * r).divisors := Nat.mem_divisors.mpr ⟨⟨r, rfl⟩, by positivity⟩
    have hsplit := (Finset.add_sum_erase (r * r).divisors id hr_div).symm
    dsimp only [id] at hsplit
    simp only [show IsSquare (r * r) from ⟨r, rfl⟩, iff_true]
    rw [hsplit]
    have heven_rest : 2 ∣ ∑ d ∈ (r * r).divisors.erase r, d := by
      have hinv : ∀ d ∈ (r * r).divisors.erase r,
          (r * r / d) ∈ (r * r).divisors.erase r ∧ r * r / (r * r / d) = d ∧ r * r / d ≠ d := by
        intro d hd
        have hd_mem := Finset.mem_of_mem_erase hd
        have hd_ne : d ≠ r := Finset.ne_of_mem_erase hd
        obtain ⟨hddvd, hne0⟩ := Nat.mem_divisors.mp hd_mem
        have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' hddvd
        have hq_mem : r * r / d ∈ (r * r).divisors :=
          Nat.mem_divisors.mpr ⟨⟨d, by linarith⟩, hne0⟩
        have hq_ne_r : r * r / d ≠ r := by
          intro hqr
          rw [hqr] at hmul
          have hr0 : 0 < r := Odd.pos hr_odd
          exact hd_ne (Nat.eq_of_mul_eq_mul_right hr0 hmul)
        have hq_ne_d : r * r / d ≠ d := by
          intro hqd
          rw [hqd] at hmul
          exact hd_ne (by nlinarith)
        exact ⟨Finset.mem_erase.mpr ⟨hq_ne_r, hq_mem⟩,
          div_div_eq_of_dvd hddvd hu_pos, hq_ne_d⟩
      have hpart : (r * r).divisors.erase r =
          ((r * r).divisors.filter (· < r)) ∪ ((r * r).divisors.filter (r < ·)) := by
        ext d
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hd⟩
          rcases lt_or_gt_of_ne hne with h1 | h2
          · exact Or.inl ⟨hd, h1⟩
          · exact Or.inr ⟨hd, h2⟩
        · rintro (⟨hd, h1⟩ | ⟨hd, h2⟩) <;> exact ⟨by omega, hd⟩
      have hdisj : Disjoint ((r * r).divisors.filter (· < r)) ((r * r).divisors.filter (r < ·)) := by
        rw [Finset.disjoint_filter]
        intro d _ h1 h2; omega
      rw [hpart, Finset.sum_union hdisj]
      have hbij : ∑ d ∈ (r * r).divisors.filter (r < ·), d =
          ∑ d ∈ (r * r).divisors.filter (· < r), (r * r / d) := by
        symm
        refine Finset.sum_bij (fun d _ => r * r / d) ?_ ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter] at hd ⊢
          have hmem := (hinv d (Finset.mem_erase.mpr ⟨by omega, hd.1⟩)).1
          have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd.1)
          exact ⟨Finset.mem_of_mem_erase hmem, by nlinarith⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          simp only [Finset.mem_filter] at hd₁ hd₂
          have h1 := (hinv d₁ (Finset.mem_erase.mpr ⟨by omega, hd₁.1⟩)).2.1
          have h2 := (hinv d₂ (Finset.mem_erase.mpr ⟨by omega, hd₂.1⟩)).2.1
          rw [← h1, ← h2, heq]
        · intro b hb
          simp only [Finset.mem_filter] at hb
          have hb_er : b ∈ (r * r).divisors.erase r := Finset.mem_erase.mpr ⟨by omega, hb.1⟩
          have hmul : b * (r * r / b) = r * r := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb.1)
          have hq_lt : r * r / b < r := by
            by_contra hge
            have hle : (r + 1) * r ≤ b * (r * r / b) := Nat.mul_le_mul hb.2 (by omega)
            nlinarith
          refine ⟨r * r / b, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hinv b hb_er).1, hq_lt⟩,
            (hinv b hb_er).2.1⟩
        · intro _ _; rfl
      rw [hbij, ← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun d hd => ?_
      simp only [Finset.mem_filter] at hd
      have hd_odd : Odd d := hu.of_dvd_nat (Nat.dvd_of_mem_divisors hd.1)
      have hq_odd : Odd (r * r / d) :=
        hu.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1))
      exact (hd_odd.add_odd hq_odd).two_dvd
    obtain ⟨m, hm⟩ := heven_rest
    obtain ⟨k, hk⟩ := hr_odd
    exact ⟨k + m, by omega⟩
  · simp only [hsq, iff_false, Nat.not_odd_iff_even, even_iff_two_dvd]
    have hpart : u.divisors =
        (u.divisors.filter (fun d => d * d < u)) ∪ (u.divisors.filter (fun d => u < d * d)) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        have hne : d * d ≠ u := fun heq => hsq ⟨d, heq.symm⟩
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Or.inl ⟨hd, h1⟩
        · exact Or.inr ⟨hd, h2⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint (u.divisors.filter (fun d => d * d < u))
        (u.divisors.filter (fun d => u < d * d)) := by
      rw [Finset.disjoint_filter]
      intro d _ h1 h2; omega
    conv_rhs => rw [hpart]
    rw [Finset.sum_union hdisj]
    have hbij : ∑ d ∈ u.divisors.filter (fun d => u < d * d), d =
        ∑ d ∈ u.divisors.filter (fun d => d * d < u), (u / d) := by
      symm
      refine Finset.sum_bij (fun d _ => u / d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        have hddvd := Nat.dvd_of_mem_divisors hd.1
        have hmul : d * (u / d) = u := Nat.mul_div_cancel' hddvd
        exact ⟨Nat.mem_divisors.mpr ⟨⟨d, by linarith⟩, by omega⟩, by nlinarith⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter] at hd₁ hd₂
        have hm1 : d₁ * (u / d₁) = u := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁.1)
        have hm2 : d₂ * (u / d₂) = u := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂.1)
        rw [heq] at hm1
        have hpos : 0 < u / d₂ := by nlinarith
        exact Nat.eq_of_mul_eq_mul_right hpos (hm1.trans hm2.symm)
      · intro b hb
        simp only [Finset.mem_filter] at hb
        have hbdvd := Nat.dvd_of_mem_divisors hb.1
        have hmul : b * (u / b) = u := Nat.mul_div_cancel' hbdvd
        have hinv_b : u / (u / b) = b := div_div_eq_of_dvd hbdvd hu_pos
        exact ⟨u / b, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b, by linarith⟩, by omega⟩,
          by
            by_contra hge
            have hle : b * b ≤ b * (u / b) := by nlinarith
            omega⟩, hinv_b⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_add_distrib]
    refine Finset.dvd_sum fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    have hd_odd : Odd d := hu.of_dvd_nat (Nat.dvd_of_mem_divisors hd.1)
    have hq_odd : Odd (u / d) :=
      hu.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1))
    exact (hd_odd.add_odd hq_odd).two_dvd

private lemma coeff_sigma_odd_not_sq {k : ℕ} (hk_odd : k % 2 = 1) (hnsq : ¬ IsSquare k) :
    PowerSeries.coeff k OMA.S_oeis_a192718.Sigma = 0 := by
  rw [OMA.S_oeis_a192718.Sigma, PowerSeries.coeff_mk, if_neg (by omega)]
  have hu : Odd k := Nat.odd_iff.mpr hk_odd
  have hev : Even (ArithmeticFunction.sigma 1 k) := by
    rw [← Nat.not_odd_iff_even]
    exact mt (odd_sigma_odd_iff_isSquare hu).mp hnsq
  obtain ⟨m, hm⟩ := hev
  rw [hm]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination m * h2

private lemma coeff_sigma_mod8_seven {k : ℕ} (hk : k % 8 = 7) :
    PowerSeries.coeff k OMA.S_oeis_a192718.Sigma = 0 := by
  apply coeff_sigma_odd_not_sq (by omega)
  rintro ⟨r, rfl⟩
  have hrmod : r % 8 < 8 := Nat.mod_lt r (by omega)
  have hsq : (r * r) % 8 = ((r % 8) * (r % 8)) % 8 := Nat.mul_mod r r 8
  interval_cases (r % 8) <;> omega

private lemma sigma_coeff_small :
    PowerSeries.coeff 0 OMA.S_oeis_a192718.Sigma = 1 ∧
    PowerSeries.coeff 1 OMA.S_oeis_a192718.Sigma = 1 ∧
    PowerSeries.coeff 2 OMA.S_oeis_a192718.Sigma = 1 ∧
    PowerSeries.coeff 3 OMA.S_oeis_a192718.Sigma = 0 ∧
    PowerSeries.coeff 4 OMA.S_oeis_a192718.Sigma = 1 ∧
    PowerSeries.coeff 5 OMA.S_oeis_a192718.Sigma = 0 ∧
    PowerSeries.coeff 6 OMA.S_oeis_a192718.Sigma = 0 ∧
    PowerSeries.coeff 7 OMA.S_oeis_a192718.Sigma = 0 ∧
    PowerSeries.coeff 8 OMA.S_oeis_a192718.Sigma = 1 ∧
    PowerSeries.coeff 9 OMA.S_oeis_a192718.Sigma = 1 ∧
    PowerSeries.coeff 10 OMA.S_oeis_a192718.Sigma = 0 ∧
    PowerSeries.coeff 11 OMA.S_oeis_a192718.Sigma = 0 ∧
    PowerSeries.coeff 12 OMA.S_oeis_a192718.Sigma = 0 ∧
    PowerSeries.coeff 13 OMA.S_oeis_a192718.Sigma = 0 ∧
    PowerSeries.coeff 14 OMA.S_oeis_a192718.Sigma = 0 ∧
    PowerSeries.coeff 15 OMA.S_oeis_a192718.Sigma = 0 := by
  simp only [OMA.S_oeis_a192718.Sigma, PowerSeries.coeff_mk]
  decide

private lemma coeff_g_seven_and_fifteen (g : PowerSeries (ZMod 2))
    (hg : OMA.S_oeis_a192718.Sigma * g = 1) :
    PowerSeries.coeff 7 g = 1 ∧ PowerSeries.coeff 15 g = 0 := by
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
    hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15⟩ := sigma_coeff_small
  have hmul : ∀ n : ℕ,
      (∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i OMA.S_oeis_a192718.Sigma * PowerSeries.coeff (n - i) g) =
      if n = 0 then 1 else 0 := by
    intro n
    have h := congr_arg (PowerSeries.coeff n) hg
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i OMA.S_oeis_a192718.Sigma * PowerSeries.coeff j g)] at h
    exact h
  have hc0 : PowerSeries.coeff 0 g = 1 := by
    have h := hmul 0
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ↓reduceIte, hs0] at h
    revert h; generalize PowerSeries.coeff 0 g = x; revert x; decide
  have hc1 : PowerSeries.coeff 1 g = 1 := by
    have h := hmul 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, one_ne_zero, ↓reduceIte,
      Nat.reduceSub, hs0, hs1, hc0] at h
    revert h; generalize PowerSeries.coeff 1 g = x; revert x; decide
  have hc2 : PowerSeries.coeff 2 g = 0 := by
    have h := hmul 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hc0, hc1] at h
    revert h; generalize PowerSeries.coeff 2 g = x; revert x; decide
  have hc3 : PowerSeries.coeff 3 g = 1 := by
    have h := hmul 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hc0, hc1, hc2] at h
    revert h; generalize PowerSeries.coeff 3 g = x; revert x; decide
  have hc4 : PowerSeries.coeff 4 g = 0 := by
    have h := hmul 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hc0, hc1, hc2, hc3] at h
    revert h; generalize PowerSeries.coeff 4 g = x; revert x; decide
  have hc5 : PowerSeries.coeff 5 g = 0 := by
    have h := hmul 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hc0, hc1, hc2, hc3, hc4] at h
    revert h; generalize PowerSeries.coeff 5 g = x; revert x; decide
  have hc6 : PowerSeries.coeff 6 g = 0 := by
    have h := hmul 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6,
      hc0, hc1, hc2, hc3, hc4, hc5] at h
    revert h; generalize PowerSeries.coeff 6 g = x; revert x; decide
  have hc7 : PowerSeries.coeff 7 g = 1 := by
    have h := hmul 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6] at h
    revert h; generalize PowerSeries.coeff 7 g = x; revert x; decide
  have hc8 : PowerSeries.coeff 8 g = 0 := by
    have h := hmul 8
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7] at h
    revert h; generalize PowerSeries.coeff 8 g = x; revert x; decide
  have hc9 : PowerSeries.coeff 9 g = 1 := by
    have h := hmul 9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8] at h
    revert h; generalize PowerSeries.coeff 9 g = x; revert x; decide
  have hc10 : PowerSeries.coeff 10 g = 0 := by
    have h := hmul 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9] at h
    revert h; generalize PowerSeries.coeff 10 g = x; revert x; decide
  have hc11 : PowerSeries.coeff 11 g = 1 := by
    have h := hmul 11
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10] at h
    revert h; generalize PowerSeries.coeff 11 g = x; revert x; decide
  have hc12 : PowerSeries.coeff 12 g = 0 := by
    have h := hmul 12
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11] at h
    revert h; generalize PowerSeries.coeff 12 g = x; revert x; decide
  have hc13 : PowerSeries.coeff 13 g = 0 := by
    have h := hmul 13
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12] at h
    revert h; generalize PowerSeries.coeff 13 g = x; revert x; decide
  have hc14 : PowerSeries.coeff 14 g = 0 := by
    have h := hmul 14
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13] at h
    revert h; generalize PowerSeries.coeff 14 g = x; revert x; decide
  have hc15 : PowerSeries.coeff 15 g = 0 := by
    have h := hmul 15
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, OfNat.ofNat_ne_zero,
      ↓reduceIte, Nat.reduceSub, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14] at h
    revert h; generalize PowerSeries.coeff 15 g = x; revert x; decide
  exact ⟨hc7, hc15⟩

private lemma sigma_inv_unique (g : PowerSeries (ZMod 2))
    (hg : OMA.S_oeis_a192718.Sigma * g = 1) :
    g = OMA.S_oeis_a192718.Sigma⁻¹ := by
  have hc0 : PowerSeries.constantCoeff OMA.S_oeis_a192718.Sigma ≠ 0 := by
    rw [OMA.S_oeis_a192718.Sigma, PowerSeries.constantCoeff_mk, if_pos rfl]
    exact one_ne_zero
  calc g = 1 * g := (one_mul g).symm
    _ = (OMA.S_oeis_a192718.Sigma⁻¹ * OMA.S_oeis_a192718.Sigma) * g := by
        rw [PowerSeries.inv_mul_cancel _ hc0]
    _ = OMA.S_oeis_a192718.Sigma⁻¹ * (OMA.S_oeis_a192718.Sigma * g) := mul_assoc _ _ _
    _ = OMA.S_oeis_a192718.Sigma⁻¹ := by rw [hg, mul_one]

private lemma ncard_mod8_eq_prog16 (g : PowerSeries (ZMod 2))
    (hg : OMA.S_oeis_a192718.Sigma * g = 1)
    (h15 : ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff (16 * m + 15) g = 0) (x : ℕ) :
    Set.ncard {k : ℕ | k ≤ x ∧ PowerSeries.coeff k g ≠ 0 ∧ k % 8 = 7} =
      Set.ncard {m : ℕ | m < (x + 9) / 16 ∧ PowerSeries.coeff (16 * m + 7) g ≠ 0} := by
  have hc15_0 := (coeff_g_seven_and_fifteen g hg).2
  have hinj : Function.Injective (fun m : ℕ => 16 * m + 7) := by
    intro a b hab
    dsimp only at hab
    omega
  have himg : {k : ℕ | k ≤ x ∧ PowerSeries.coeff k g ≠ 0 ∧ k % 8 = 7} =
      (fun m : ℕ => 16 * m + 7) ''
        {m : ℕ | m < (x + 9) / 16 ∧ PowerSeries.coeff (16 * m + 7) g ≠ 0} := by
    ext k
    simp only [Set.mem_image]
    change (k ≤ x ∧ PowerSeries.coeff k g ≠ 0 ∧ k % 8 = 7) ↔
      ∃ m, (m < (x + 9) / 16 ∧ PowerSeries.coeff (16 * m + 7) g ≠ 0) ∧ 16 * m + 7 = k
    constructor
    · rintro ⟨hkx, hnz, hmod8⟩
      have hmod16 : k % 16 = 7 ∨ k % 16 = 15 := by omega
      rcases hmod16 with hm7 | hm15
      · refine ⟨k / 16, ⟨by omega, ?_⟩, by omega⟩
        rwa [show 16 * (k / 16) + 7 = k by omega]
      · exfalso
        apply hnz
        by_cases hq0 : k / 16 = 0
        · rw [show k = 15 by omega]
          exact hc15_0
        · rw [show k = 16 * (k / 16) + 15 by omega]
          exact h15 (k / 16) (by omega)
    · rintro ⟨m, ⟨hm_lt, hnz⟩, rfl⟩
      exact ⟨by omega, hnz, by omega⟩
  rw [himg, Set.ncard_image_of_injective _ hinj]

private lemma tendsto_prog_len_atTop :
    Filter.Tendsto (fun x : ℕ => (x + 9) / 16) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨16 * b, fun x hx => by omega⟩

private lemma tendsto_prog_ratio :
    Filter.Tendsto (fun x : ℕ => (((x + 9) / 16 : ℕ) : ℝ) / x)
      Filter.atTop (nhds (1 / 16)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε + 1)
  refine ⟨K + 1, fun x hx => ?_⟩
  rw [Real.dist_eq]
  have hx_pos_nat : 0 < x := by omega
  have hx_gt : 1 / ε + 1 < (x : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast (show K ≤ x by omega))
  have hx_pos : (0 : ℝ) < x := by positivity
  have h16x_pos : (0 : ℝ) < 16 * (x : ℝ) := by linarith
  set q : ℕ := (x + 9) / 16
  have hdiv_nat : 16 * q + (x + 9) % 16 = x + 9 := Nat.div_add_mod (x + 9) 16
  have hrem_nat : (x + 9) % 16 < 16 := Nat.mod_lt _ (by omega)
  have hlo : (x : ℝ) - 6 ≤ 16 * (q : ℝ) := by
    have : x ≤ 16 * q + 6 := by omega
    have hcast : (x : ℝ) ≤ (16 * q + 6 : ℕ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hhi : 16 * (q : ℝ) ≤ (x : ℝ) + 9 := by
    have : 16 * q ≤ x + 9 := by omega
    have hcast : (16 * q : ℕ) ≤ ((x + 9 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hdiff_eq : (q : ℝ) / x - 1 / 16 = (16 * (q : ℝ) - x) / (16 * x) := by
    field_simp
  rw [hdiff_eq, abs_div, abs_of_pos h16x_pos]
  have habs_le : |16 * (q : ℝ) - x| ≤ 9 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h9_lt : (9 : ℝ) < ε * (16 * (x : ℝ)) := by
    have h1 : 1 / ε < (x : ℝ) := by linarith
    have h2 : 1 < (x : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  rw [div_lt_iff₀ h16x_pos]
  linarith

private lemma main_from_hyps
    (h₁ : ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma * g = 1 →
      ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff (16 * m + 15) g = 0)
    (h₂ : ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma * g = 1 →
      Filter.Tendsto
        (fun M : ℕ => (Set.ncard {m : ℕ | m < M ∧ PowerSeries.coeff (16 * m + 7) g ≠ 0} : ℝ) / M)
        Filter.atTop (nhds (1 / 2))) :
    type_of% @OMA.S_oeis_a192718.main := by
  intro g hg
  have _huniq := sigma_inv_unique g hg
  have _hs7 := @coeff_sigma_mod8_seven
  have _hc7 := (coeff_g_seven_and_fifteen g hg).1
  have h15 := h₁ g hg
  have hf := (h₂ g hg).comp tendsto_prog_len_atTop
  have hprod := hf.mul tendsto_prog_ratio
  have hlim : (1 / 2 : ℝ) * (1 / 16) = 1 / 32 := by norm_num
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 7] with x hx7
  dsimp only [Function.comp_apply]
  rw [ncard_mod8_eq_prog16 g hg h15 x]
  set M : ℕ := (x + 9) / 16
  have hM_pos : (0 : ℝ) < M := by
    have : 0 < M := by omega
    positivity
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  set C : ℝ := (Set.ncard {m : ℕ | m < M ∧ PowerSeries.coeff (16 * m + 7) g ≠ 0} : ℝ)
  field_simp

namespace OMA.R_oeis_a192718_R1

/-- Cooper–Riasanovsky 15-mod-16 vanishing for m ≥ 1 (the base case k = 15 is proved unconditionally above). -/
def H1 : Prop :=
  ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma * g = 1 →
    ∀ m : ℕ, 1 ≤ m → PowerSeries.coeff (16 * m + 15) g = 0

/-- Mod-2 equidistribution of nonvanishing coefficients on the surviving arithmetic progression 16m + 7. -/
def H2 : Prop :=
  ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma * g = 1 →
    Filter.Tendsto
      (fun M : ℕ => (Set.ncard {m : ℕ | m < M ∧ PowerSeries.coeff (16 * m + 7) g ≠ 0} : ℝ) / M)
      Filter.atTop (nhds (1 / 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192718.main :=
  main_from_hyps

private lemma converse_H2_from_H1_and_main
    (h₁ : H1)
    (hmain : ∀ g : PowerSeries (ZMod 2), OMA.S_oeis_a192718.Sigma * g = 1 →
      Filter.Tendsto
        (fun x : ℕ => (Set.ncard {k : ℕ | k ≤ x ∧ PowerSeries.coeff k g ≠ 0 ∧ k % 8 = 7} : ℝ) / x)
        Filter.atTop (nhds (1 / 32))) : H2 := by
  intro g hg
  have hsub : Filter.Tendsto (fun M : ℕ => 16 * M) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b => ⟨b, fun M hM => by omega⟩
  have hcomp := ((hmain g hg).comp hsub).mul_const (16 : ℝ)
  have hlim : (1 / 32 : ℝ) * 16 = 1 / 2 := by norm_num
  rw [hlim] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM1
  dsimp only [Function.comp_apply]
  rw [ncard_mod8_eq_prog16 g hg (h₁ g hg) (16 * M),
      show (16 * M + 9) / 16 = M by omega]
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end OMA.R_oeis_a192718_R1
