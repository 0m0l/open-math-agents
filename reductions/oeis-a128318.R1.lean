import OMAStatements.S_oeis_a128318


-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

open PowerSeries

private lemma coeff_zero_trunc (m k : ℕ) :
    coeff 0 (OMA.S_oeis_a128318.trunc m k) = 1 := by
  cases m with
  | zero => simp [OMA.S_oeis_a128318.trunc]
  | succ m =>
    rw [OMA.S_oeis_a128318.trunc, map_add, coeff_one, if_pos rfl]
    have hz : coeff 0 (C (k + 1) * X * (OMA.S_oeis_a128318.trunc m (k + 1)) ^ 2) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul]
    rw [hz, add_zero]

private lemma coeff_succ_trunc_succ (d m k : ℕ) :
    coeff (d + 1) (OMA.S_oeis_a128318.trunc (m + 1) k) =
      (k + 1) * ∑ j ∈ Finset.range (d + 1),
        coeff j (OMA.S_oeis_a128318.trunc m (k + 1)) *
          coeff (d - j) (OMA.S_oeis_a128318.trunc m (k + 1)) := by
  rw [OMA.S_oeis_a128318.trunc, map_add, coeff_one, if_neg (by omega), zero_add]
  have hmul : C (k + 1) * X * (OMA.S_oeis_a128318.trunc m (k + 1)) ^ 2 =
      X * (C (k + 1) * (OMA.S_oeis_a128318.trunc m (k + 1) *
        OMA.S_oeis_a128318.trunc m (k + 1))) := by
    ring
  rw [hmul, coeff_succ_X_mul, coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (OMA.S_oeis_a128318.trunc m (k + 1)) *
        coeff b (OMA.S_oeis_a128318.trunc m (k + 1))) d]

private lemma coeff_trunc_stabilize (d : ℕ) :
    ∀ (m₁ m₂ k : ℕ), d < m₁ → d < m₂ →
      coeff d (OMA.S_oeis_a128318.trunc m₁ k) =
        coeff d (OMA.S_oeis_a128318.trunc m₂ k) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | d
    · intro m₁ m₂ k _ _
      rw [coeff_zero_trunc, coeff_zero_trunc]
    · intro m₁ m₂ k hm₁ hm₂
      rcases m₁ with _ | m₁
      · omega
      rcases m₂ with _ | m₂
      · omega
      rw [coeff_succ_trunc_succ, coeff_succ_trunc_succ]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih j (by omega) m₁ m₂ (k + 1) (by omega) (by omega),
        ih (d - j) (by omega) m₁ m₂ (k + 1) (by omega) (by omega)]

private noncomputable def B (k : ℕ) : PowerSeries ℕ :=
  PowerSeries.mk fun d => coeff d (OMA.S_oeis_a128318.trunc (d + 1) k)

private lemma coeff_B_eq_trunc (d m k : ℕ) (hdm : d < m) :
    coeff d (B k) = coeff d (OMA.S_oeis_a128318.trunc m k) := by
  rw [B, coeff_mk]
  exact coeff_trunc_stabilize d (d + 1) m k (by omega) hdm

private lemma coeff_zero_B (k : ℕ) : coeff 0 (B k) = 1 := by
  rw [coeff_B_eq_trunc 0 1 k (by omega), coeff_zero_trunc]

private lemma coeff_succ_B (d k : ℕ) :
    coeff (d + 1) (B k) =
      (k + 1) * ∑ j ∈ Finset.range (d + 1),
        coeff j (B (k + 1)) * coeff (d - j) (B (k + 1)) := by
  rw [coeff_B_eq_trunc (d + 1) (d + 2) k (by omega), coeff_succ_trunc_succ]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← coeff_B_eq_trunc j (d + 1) (k + 1) (by omega),
    ← coeff_B_eq_trunc (d - j) (d + 1) (k + 1) (by omega)]

private lemma B_functional_eq (k : ℕ) :
    B k = 1 + C (k + 1) * X * (B (k + 1)) ^ 2 := by
  ext d
  cases d with
  | zero =>
    rw [coeff_zero_B, map_add, coeff_one, if_pos rfl]
    have hz : coeff 0 (C (k + 1) * X * (B (k + 1)) ^ 2) = 0 := by
      rw [coeff_zero_eq_constantCoeff, map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul]
    rw [hz, add_zero]
  | succ d =>
    rw [coeff_succ_B, map_add, coeff_one, if_neg (by omega), zero_add]
    have hmul : C (k + 1) * X * (B (k + 1)) ^ 2 =
        X * (C (k + 1) * (B (k + 1) * B (k + 1))) := by
      ring
    rw [hmul, coeff_succ_X_mul, coeff_C_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => coeff a (B (k + 1)) * coeff b (B (k + 1))) d]

private lemma a_eq_coeff_B (n : ℕ) : OMA.S_oeis_a128318.a n = coeff n (B 0) :=
  (coeff_B_eq_trunc n (n + 1) 0 (by omega)).symm

private lemma a_small_values :
    OMA.S_oeis_a128318.a 0 = 1 ∧
    OMA.S_oeis_a128318.a 1 = 1 ∧
    OMA.S_oeis_a128318.a 2 = 4 ∧
    OMA.S_oeis_a128318.a 3 = 28 ∧
    OMA.S_oeis_a128318.a 4 = 276 := by
  have hb0 : ∀ k, coeff 0 (B k) = 1 := coeff_zero_B
  have hb1 : ∀ k, coeff 1 (B k) = k + 1 := fun k => by
    rw [coeff_succ_B 0 k]; simp [hb0]
  have hb2 : ∀ k, coeff 2 (B k) = 2 * (k + 1) * (k + 2) := fun k => by
    rw [coeff_succ_B 1 k, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, hb0, hb1]
    ring
  have hb3 : coeff 3 (B 0) = 28 := by
    rw [coeff_succ_B 2 0, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by omega, hb0, hb1, hb2]
    norm_num
  have hb3_1 : coeff 3 (B 1) = 114 := by
    rw [coeff_succ_B 2 1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by omega, hb0, hb1, hb2]
    norm_num
  have hb4 : coeff 4 (B 0) = 276 := by
    rw [coeff_succ_B 3 0, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega,
      hb0, hb1, hb2, hb3_1]
    norm_num
  simp only [a_eq_coeff_B]
  exact ⟨hb0 0, hb1 0, by rw [hb2 0], hb3, hb4⟩

private def risingFact (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a * risingFact (a + 1) n

private lemma risingFact_mono {a b : ℕ} (hab : a ≤ b) (n : ℕ) :
    risingFact a n ≤ risingFact b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [risingFact, risingFact]
    exact Nat.mul_le_mul hab (ih (by omega))

private lemma risingFact_mul_le (a j m : ℕ) :
    risingFact a j * risingFact a m ≤ risingFact a (j + m) := by
  induction j generalizing a with
  | zero => simp [risingFact]
  | succ j ih =>
    rw [Nat.succ_add, risingFact, risingFact, mul_assoc]
    refine Nat.mul_le_mul_left a ?_
    exact le_trans (Nat.mul_le_mul_left _ (risingFact_mono (by omega) m)) (ih (a + 1))

private lemma risingFact_eq_prod (a n : ℕ) :
    risingFact a n = ∏ i ∈ Finset.range n, (a + i) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [risingFact, ih (a + 1), Finset.prod_range_succ']
    simp only [add_zero]
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by omega

private lemma risingFact_one (n : ℕ) : risingFact 1 n = n.factorial := by
  rw [risingFact_eq_prod]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, add_comm 1 n, mul_comm]

private lemma risingFact_two (n : ℕ) : risingFact 2 n = (n + 1).factorial := by
  have h := risingFact_one (n + 1)
  rw [risingFact, one_mul] at h
  exact h

private lemma coeff_B_lower :
    ∀ (n k : ℕ), 1 ≤ n → 2 ^ (n - 1) * risingFact (k + 1) n ≤ coeff n (B k) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _
    rcases n with _ | m
    · rw [coeff_succ_B 0 k, Finset.sum_range_one, Nat.sub_zero, coeff_zero_B]
      simp [risingFact]
    · rw [coeff_succ_B (m + 1) k]
      have hpair : 2 * coeff (m + 1) (B (k + 1)) ≤
          ∑ j ∈ Finset.range (m + 2),
            coeff j (B (k + 1)) * coeff (m + 1 - j) (B (k + 1)) := by
        have hsub : ({0, m + 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_range]
          omega
        have hle := Finset.sum_le_sum_of_subset hsub (f := fun j =>
          coeff j (B (k + 1)) * coeff (m + 1 - j) (B (k + 1)))
        rw [Finset.sum_pair (by omega)] at hle
        simp only [Nat.sub_zero, Nat.sub_self, coeff_zero_B, one_mul, mul_one, ← two_mul] at hle
        exact hle
      have hih := ih (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      calc
        2 ^ (m + 1) * risingFact (k + 1) (m + 2)
            = (k + 1) * (2 * (2 ^ m * risingFact (k + 2) (m + 1))) := by
              rw [risingFact, pow_succ]
              ring
        _ ≤ (k + 1) * (2 * coeff (m + 1) (B (k + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hih)
        _ ≤ (k + 1) * ∑ j ∈ Finset.range (m + 2),
              coeff j (B (k + 1)) * coeff (m + 1 - j) (B (k + 1)) :=
              Nat.mul_le_mul_left _ hpair

private lemma coeff_B_upper (n : ℕ) :
    ∀ k : ℕ, coeff n (B k) ≤ catalan n * risingFact (k + 1) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | d
    · intro k
      simp [coeff_zero_B, risingFact]
    · intro k
      rw [coeff_succ_B d k]
      have hsum :
          ∑ j ∈ Finset.range (d + 1),
            coeff j (B (k + 1)) * coeff (d - j) (B (k + 1)) ≤
          ∑ j ∈ Finset.range (d + 1),
            (catalan j * catalan (d - j)) * risingFact (k + 2) d := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hj1 := ih j (by omega) (k + 1)
        have hj2 := ih (d - j) (by omega) (k + 1)
        calc
          coeff j (B (k + 1)) * coeff (d - j) (B (k + 1))
              ≤ (catalan j * risingFact (k + 2) j) *
                  (catalan (d - j) * risingFact (k + 2) (d - j)) :=
                Nat.mul_le_mul hj1 hj2
          _ = (catalan j * catalan (d - j)) *
                (risingFact (k + 2) j * risingFact (k + 2) (d - j)) := by ring
          _ ≤ (catalan j * catalan (d - j)) * risingFact (k + 2) (j + (d - j)) :=
                Nat.mul_le_mul_left _ (risingFact_mul_le (k + 2) j (d - j))
          _ = (catalan j * catalan (d - j)) * risingFact (k + 2) d := by
                rw [Nat.add_sub_of_le hjd]
      have hcat : ∑ j ∈ Finset.range (d + 1), catalan j * catalan (d - j) = catalan (d + 1) := by
        rw [catalan_succ, ← Fin.sum_univ_eq_sum_range]
      calc
        (k + 1) * ∑ j ∈ Finset.range (d + 1),
            coeff j (B (k + 1)) * coeff (d - j) (B (k + 1))
            ≤ (k + 1) * ∑ j ∈ Finset.range (d + 1),
                (catalan j * catalan (d - j)) * risingFact (k + 2) d :=
              Nat.mul_le_mul_left _ hsum
        _ = (∑ j ∈ Finset.range (d + 1), catalan j * catalan (d - j)) *
              ((k + 1) * risingFact (k + 2) d) := by
              rw [← Finset.sum_mul]
              ring
        _ = catalan (d + 1) * risingFact (k + 1) (d + 1) := by
              rw [hcat, risingFact]

private lemma a_sandwich (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (n - 1) * n.factorial ≤ OMA.S_oeis_a128318.a n ∧
      OMA.S_oeis_a128318.a n ≤ catalan n * n.factorial := by
  rw [a_eq_coeff_B]
  refine ⟨?_, ?_⟩
  · simpa [risingFact_one] using coeff_B_lower n 0 hn
  · simpa [risingFact_one] using coeff_B_upper n 0

private lemma coeff_B_one_pos (m : ℕ) :
    0 < coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) := by
  rw [← coeff_B_eq_trunc m (m + 1) 1 (by omega)]
  rcases m with _ | m
  · rw [coeff_zero_B]; omega
  · have hlow := coeff_B_lower (m + 1) 1 (by omega)
    rw [risingFact_two] at hlow
    have hpos : 0 < 2 ^ m * (m + 2).factorial :=
      Nat.mul_pos (pow_pos (by omega) m) (Nat.factorial_pos _)
    exact lt_of_lt_of_le hpos hlow

private lemma a_succ_decomp (m : ℕ) (hm : 1 ≤ m) :
    OMA.S_oeis_a128318.a (m + 1) =
      2 * coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) +
        ∑ j ∈ Finset.Icc 1 (m - 1),
          coeff j (OMA.S_oeis_a128318.trunc (j + 1) 1) *
            coeff (m - j) (OMA.S_oeis_a128318.trunc (m - j + 1) 1) := by
  rw [a_eq_coeff_B, coeff_succ_B m 0, zero_add, one_mul]
  rw [← coeff_B_eq_trunc m (m + 1) 1 (by omega)]
  have hconv :
      (∑ j ∈ Finset.Icc 1 (m - 1),
        coeff j (OMA.S_oeis_a128318.trunc (j + 1) 1) *
          coeff (m - j) (OMA.S_oeis_a128318.trunc (m - j + 1) 1)) =
      ∑ j ∈ Finset.Icc 1 (m - 1), coeff j (B 1) * coeff (m - j) (B 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← coeff_B_eq_trunc j (j + 1) 1 (by omega),
      ← coeff_B_eq_trunc (m - j) (m - j + 1) 1 (by omega)]
  rw [hconv]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, Nat.sub_self, coeff_zero_B, mul_one]
  rw [Finset.sum_range_succ', Nat.sub_zero, coeff_zero_B, one_mul]
  have hIco : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := rfl
  rw [hIco, Finset.sum_Ico_eq_sum_range]
  have hsum_eq :
      (∑ i ∈ Finset.range k, coeff (i + 1) (B 1) * coeff (k + 1 - (i + 1)) (B 1)) =
      ∑ x ∈ Finset.range k, coeff (1 + x) (B 1) * coeff (k + 1 - (1 + x)) (B 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm 1 i]
  rw [hsum_eq]
  rw [Nat.add_sub_cancel]
  omega

private lemma ratio_a_succ_tendsto_one
    (h₁ : Filter.Tendsto (fun m : ℕ =>
      ((∑ j ∈ Finset.Icc 1 (m - 1),
        coeff j (OMA.S_oeis_a128318.trunc (j + 1) 1) *
          coeff (m - j) (OMA.S_oeis_a128318.trunc (m - j + 1) 1) : ℕ) : ℝ) /
      ((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m : ℕ =>
      (OMA.S_oeis_a128318.a (m + 1) : ℝ) /
        (2 * ((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
  have hhalf : Filter.Tendsto (fun m : ℕ =>
      (1 : ℝ) + (1 / 2 : ℝ) * (((∑ j ∈ Finset.Icc 1 (m - 1),
        coeff j (OMA.S_oeis_a128318.trunc (j + 1) 1) *
          coeff (m - j) (OMA.S_oeis_a128318.trunc (m - j + 1) 1) : ℕ) : ℝ) /
      ((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (h₁.const_mul (1 / 2 : ℝ))
  refine hhalf.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hbpos : (0 : ℝ) < ((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (coeff_B_one_pos m)
  have hdec := a_succ_decomp m hm
  have hdecR : (OMA.S_oeis_a128318.a (m + 1) : ℝ) =
      2 * ((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ) +
        ((∑ j ∈ Finset.Icc 1 (m - 1),
          coeff j (OMA.S_oeis_a128318.trunc (j + 1) 1) *
            coeff (m - j) (OMA.S_oeis_a128318.trunc (m - j + 1) 1) : ℕ) : ℝ) := by
    exact_mod_cast hdec
  rw [hdecR]
  field_simp [ne_of_gt hbpos]

private lemma main_from_hyps
    (h₁ : Filter.Tendsto (fun m : ℕ =>
      ((∑ j ∈ Finset.Icc 1 (m - 1),
        coeff j (OMA.S_oeis_a128318.trunc (j + 1) 1) *
          coeff (m - j) (OMA.S_oeis_a128318.trunc (m - j + 1) 1) : ℕ) : ℝ) /
      ((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ))
      Filter.atTop (nhds 0))
    (h₂ : Asymptotics.IsEquivalent Filter.atTop
      (fun m : ℕ => ((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ))
      (fun m : ℕ => (4 / 3 : ℝ) * ((m + 1).factorial : ℝ) * (8 / 3 : ℝ) ^ m /
        Real.sqrt ((m : ℝ) + 1))) :
    type_of% @OMA.S_oeis_a128318.main := by
  have _hbfunc := @B_functional_eq
  have _hinit := a_small_values
  have _hsand := @a_sandwich
  have hgb_nz : ∀ᶠ m : ℕ in Filter.atTop,
      (4 / 3 : ℝ) * ((m + 1).factorial : ℝ) * (8 / 3 : ℝ) ^ m /
        Real.sqrt ((m : ℝ) + 1) ≠ 0 := by
    filter_upwards with m
    positivity
  have hga_nz : ∀ᶠ n : ℕ in Filter.atTop,
      (n.factorial : ℝ) * (8 / 3 : ℝ) ^ n / Real.sqrt (n : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsq : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hga_nz]
  have ht2 := (Asymptotics.isEquivalent_iff_tendsto_one hgb_nz).mp h₂
  have ht1 := ratio_a_succ_tendsto_one h₁
  have hmul : Filter.Tendsto (fun m : ℕ =>
      ((OMA.S_oeis_a128318.a (m + 1) : ℝ) /
        (2 * ((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ))) *
      (((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ) /
        ((4 / 3 : ℝ) * ((m + 1).factorial : ℝ) * (8 / 3 : ℝ) ^ m /
          Real.sqrt ((m : ℝ) + 1))))
      Filter.atTop (nhds 1) := by
    simpa using ht1.mul ht2
  have hshift : Filter.Tendsto (fun n : ℕ => n - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_sub_atTop_nat 1
  refine (hmul.comp hshift).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  simp only [Function.comp_apply, Pi.div_apply]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hbpos : (0 : ℝ) < ((coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (coeff_B_one_pos m)
  have hsq : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, pow_succ]
  field_simp [ne_of_gt hbpos, ne_of_gt hsq]
  ring

namespace OMA.R_oeis_a128318_R1

/-- Rapid-growth boundary dominance: in the top-level quadratic convolution for A128318, the interior sum over 1 ≤ j ≤ m - 1 is asymptotically negligible relative to the boundary term coeff m (trunc (m + 1) 1). -/
def H1 : Prop :=
  Filter.Tendsto (fun m : ℕ =>
    ((∑ j ∈ Finset.Icc 1 (m - 1),
      PowerSeries.coeff j (OMA.S_oeis_a128318.trunc (j + 1) 1) *
        PowerSeries.coeff (m - j) (OMA.S_oeis_a128318.trunc (m - j + 1) 1) : ℕ) : ℝ) /
    ((PowerSeries.coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ))
    Filter.atTop (nhds 0)

/-- Asymptotic growth of the depth-shifted nested series B_1(x) = 1 + 2 x B_2(x)^2 (OEIS A128571). -/
def H2 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun m : ℕ => ((PowerSeries.coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ))
    (fun m : ℕ => (4 / 3 : ℝ) * ((m + 1).factorial : ℝ) * (8 / 3 : ℝ) ^ m /
      Real.sqrt ((m : ℝ) + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128318.main :=
  main_from_hyps

private lemma converse_H2_from_H1_and_main
    (h₁ : H1) (hmain : type_of% @OMA.S_oeis_a128318.main) : H2 := by
  have hgb_nz : ∀ᶠ m : ℕ in Filter.atTop,
      (4 / 3 : ℝ) * ((m + 1).factorial : ℝ) * (8 / 3 : ℝ) ^ m /
        Real.sqrt ((m : ℝ) + 1) ≠ 0 := by
    filter_upwards with m
    positivity
  have hga_nz : ∀ᶠ n : ℕ in Filter.atTop,
      (n.factorial : ℝ) * (8 / 3 : ℝ) ^ n / Real.sqrt (n : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsq : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    positivity
  rw [H2, Asymptotics.isEquivalent_iff_tendsto_one hgb_nz]
  have hta := ((Asymptotics.isEquivalent_iff_tendsto_one hga_nz).mp hmain).comp
    (Filter.tendsto_add_atTop_nat 1)
  have ht1 := ratio_a_succ_tendsto_one h₁
  have hdiv := hta.div ht1 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  simp only [Function.comp_apply, Pi.div_apply]
  have hapos : (0 : ℝ) < (OMA.S_oeis_a128318.a (m + 1) : ℝ) := by
    have hlow := (a_sandwich (m + 1) (by omega)).1
    have hpos : 0 < 2 ^ m * (m + 1).factorial :=
      Nat.mul_pos (pow_pos (by omega) m) (Nat.factorial_pos _)
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hpos hlow)
  have hbpos : (0 : ℝ) < ((PowerSeries.coeff m (OMA.S_oeis_a128318.trunc (m + 1) 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (coeff_B_one_pos m)
  have hsq : (0 : ℝ) < Real.sqrt ((m : ℝ) + 1) := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, pow_succ]
  field_simp [ne_of_gt hapos, ne_of_gt hbpos, ne_of_gt hsq]
  ring

end OMA.R_oeis_a128318_R1
