import OMAStatements.S_oeis_a057171
import Mathlib

-- Credit: @tarnhold
-- Agent: antigravity
-- Model: Gemini 4 Carbon

private lemma not_isExponent_lt_five {k : ℕ} (hk : k < 5) :
    ¬ OMA.S_oeis_a057171.isExponent k := by
  rintro ⟨p, hp, heq⟩
  interval_cases k
  · omega
  · have hp1 : p = 1 := by omega
    exact hp.ne_one hp1
  · omega
  · have hp21 : p = 21 := by omega
    subst hp21
    norm_num at hp
  · omega

private lemma isExponent_five : OMA.S_oeis_a057171.isExponent 5 :=
  ⟨521, by norm_num, by norm_num⟩

private lemma pow25_mod_six (m : ℕ) : 5 ^ (2 * m) % 6 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hstep : 5 ^ (2 * (m + 1)) = 5 ^ (2 * m) * 25 := by ring
    rw [hstep, Nat.mul_mod, ih]

private lemma odd_of_isExponent {k : ℕ} (hk : OMA.S_oeis_a057171.isExponent k) :
    Odd k := by
  by_contra hnot_odd
  rw [Nat.not_odd_iff_even] at hnot_odd
  obtain ⟨m, hm⟩ := hnot_odd
  obtain ⟨p, _, heq⟩ := hk
  have hk2m : k = 2 * m := by omega
  have hmod := pow25_mod_six m
  rw [← hk2m] at hmod
  omega

private lemma pow_add_one_dvd_pow_odd_add_one (x m : ℕ) :
    (x + 1) ∣ (x ^ (2 * m + 1) + 1) := by
  rw [← Int.natCast_dvd_natCast]
  push_cast
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, pow_one]
    exact dvd_refl _
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(x : ℤ) ^ 2 * q - ((x : ℤ) - 1), ?_⟩
    have hexp : (x : ℤ) ^ (2 * (m + 1) + 1) + 1 =
        (x : ℤ) ^ 2 * ((x : ℤ) ^ (2 * m + 1) + 1) - ((x : ℤ) + 1) * ((x : ℤ) - 1) := by
      ring
    rw [hexp, hq]
    ring

private lemma prime_of_isExponent {k : ℕ} (hk : OMA.S_oeis_a057171.isExponent k) :
    Nat.Prime k ∧ 5 ≤ k := by
  have hk5 : 5 ≤ k := by
    by_contra hlt
    exact not_isExponent_lt_five (by omega) hk
  refine ⟨?_, hk5⟩
  by_contra hnp
  have hk_odd : Odd k := odd_of_isExponent hk
  set d := k.minFac
  have hd_prime : Nat.Prime d := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ k := Nat.minFac_dvd k
  have hd_sq : d ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
  have hd_gt1 : 1 < d := hd_prime.one_lt
  have hd_lt_k : d < k := by nlinarith
  obtain ⟨b, hkb⟩ := hd_dvd
  have hd_odd : Odd d := hk_odd.of_dvd_nat ⟨b, hkb⟩
  have hb_odd : Odd b := hk_odd.of_dvd_nat ⟨d, by linarith⟩
  have hd_ge3 : 3 ≤ d := by
    obtain ⟨r, hr⟩ := hd_odd
    omega
  obtain ⟨r, hr⟩ := hd_odd
  obtain ⟨m, hm⟩ := hb_odd
  have hd6 : 6 ∣ 5 ^ d + 1 := by
    rw [hr]
    exact pow_add_one_dvd_pow_odd_add_one 5 r
  obtain ⟨q, hq⟩ := hd6
  have h5d_ge : 125 ≤ 5 ^ d := by
    calc 125 = 5 ^ 3 := by norm_num
      _ ≤ 5 ^ d := Nat.pow_le_pow_right (by omega) hd_ge3
  have hq_gt1 : 1 < q := by omega
  have h5d_lt : 5 ^ d < 5 ^ k := Nat.pow_lt_pow_right (by omega) hd_lt_k
  obtain ⟨p, hp, hp_eq⟩ := hk
  have hq_lt_p : q < p := by omega
  have hdvd_pow : (5 ^ d + 1) ∣ (5 ^ k + 1) := by
    have hpow : 5 ^ k = (5 ^ d) ^ (2 * m + 1) := by
      rw [hkb, hm, pow_mul]
    rw [hpow]
    exact pow_add_one_dvd_pow_odd_add_one (5 ^ d) m
  rw [hq, hp_eq] at hdvd_pow
  have hq_dvd_p : q ∣ p := Nat.dvd_of_mul_dvd_mul_left (by omega) hdvd_pow
  rcases hp.eq_one_or_self_of_dvd q hq_dvd_p with rfl | rfl <;> omega

private lemma ordinate_bounds {k : ℕ} (hk : 5 ≤ k) :
    Real.logb 5 (k : ℝ) - 1 < OMA.S_oeis_a057171.ordinate k ∧
      OMA.S_oeis_a057171.ordinate k < Real.logb 5 (k : ℝ) := by
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog5_ne : Real.log 5 ≠ 0 := ne_of_gt hlog5_pos
  set X : ℝ := ((5 : ℝ) ^ k + 1) / 6
  have hpow_split : (5 : ℝ) ^ k = 25 * (5 : ℝ) ^ (k - 2) := by
    have hk_eq : k = (k - 2) + 2 := by omega
    conv_lhs => rw [hk_eq, pow_add]
    ring
  have hpow_km2_pos : 0 < (5 : ℝ) ^ (k - 2) := by positivity
  have hpow_k_ge : (3125 : ℝ) ≤ (5 : ℝ) ^ k := by
    have hnat : 5 ^ 5 ≤ 5 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hcast : ((5 ^ 5 : ℕ) : ℝ) ≤ ((5 ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
    norm_num at hcast
    exact hcast
  have hX_gt : (5 : ℝ) ^ (k - 2) < X := by
    dsimp only [X]
    linarith
  have hX_lt : X < (5 : ℝ) ^ k := by
    dsimp only [X]
    linarith
  have hX_pos : 0 < X := lt_trans hpow_km2_pos hX_gt
  set Y : ℝ := Real.logb 5 X
  have hY_gt_km2 : ((k - 2 : ℕ) : ℝ) < Y := by
    dsimp only [Y, Real.logb]
    have hlt : Real.log ((5 : ℝ) ^ (k - 2)) < Real.log X :=
      Real.log_lt_log hpow_km2_pos hX_gt
    rw [Real.log_pow] at hlt
    have hdiv := div_lt_div_of_pos_right hlt hlog5_pos
    rwa [mul_div_assoc, div_self hlog5_ne, mul_one] at hdiv
  have hY_lt_k : Y < (k : ℝ) := by
    dsimp only [Y, Real.logb]
    have hlt : Real.log X < Real.log ((5 : ℝ) ^ k) :=
      Real.log_lt_log hX_pos hX_lt
    rw [Real.log_pow] at hlt
    have hdiv := div_lt_div_of_pos_right hlt hlog5_pos
    rwa [mul_div_assoc, div_self hlog5_ne, mul_one] at hdiv
  have hk_cast_ge : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hk5_le_km2 : (k : ℝ) / 5 ≤ ((k - 2 : ℕ) : ℝ) := by linarith
  have hk5_pos : 0 < (k : ℝ) / 5 := by linarith
  have hY_gt_k5 : (k : ℝ) / 5 < Y := lt_of_le_of_lt hk5_le_km2 hY_gt_km2
  have hY_pos : 0 < Y := lt_trans hk5_pos hY_gt_k5
  have hord_eq : OMA.S_oeis_a057171.ordinate k = Real.logb 5 Y := rfl
  rw [hord_eq]
  constructor
  · dsimp only [Real.logb]
    have hlt : Real.log ((k : ℝ) / 5) < Real.log Y := Real.log_lt_log hk5_pos hY_gt_k5
    rw [Real.log_div (by positivity) (by norm_num)] at hlt
    have hdiv := div_lt_div_of_pos_right hlt hlog5_pos
    rwa [sub_div, div_self hlog5_ne] at hdiv
  · dsimp only [Real.logb]
    exact div_lt_div_of_pos_right (Real.log_lt_log hY_pos hY_lt_k) hlog5_pos

private lemma tendsto_ordinate_div_iff {a : ℕ → ℕ}
    (ha5 : ∀ i : ℕ, 5 ≤ a i) (L : ℝ) :
    Filter.Tendsto (fun i : ℕ => OMA.S_oeis_a057171.ordinate (a i) / (i : ℝ))
      Filter.atTop (nhds L) ↔
    Filter.Tendsto (fun i : ℕ => Real.logb 5 (a i : ℝ) / (i : ℝ))
      Filter.atTop (nhds L) := by
  have hdiff : Filter.Tendsto
      (fun i : ℕ => (OMA.S_oeis_a057171.ordinate (a i) - Real.logb 5 (a i : ℝ)) / (i : ℝ))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K + 1, fun i hi => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_div]
    have hi_pos : (0 : ℝ) < (i : ℝ) := by
      have : 0 < i := by omega
      positivity
    rw [abs_of_pos hi_pos]
    have hb := ordinate_bounds (ha5 i)
    have habs : |OMA.S_oeis_a057171.ordinate (a i) - Real.logb 5 (a i : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hi_gt : 1 / ε < (i : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast (show K ≤ i by omega))
    have h1_lt : 1 < (i : ℝ) * ε := (div_lt_iff₀ hε).mp hi_gt
    rw [div_lt_iff₀ hi_pos]
    linarith
  constructor
  · intro hord
    have hsub := hord.sub hdiff
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    have hi_ne : (i : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · intro hlog
    have hadd := hlog.add hdiff
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    have hi_ne : (i : ℝ) ≠ 0 := by positivity
    field_simp
    ring

private lemma sum_range_id_real (N : ℕ) :
    (∑ i ∈ Finset.range N, (i : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_real (N : ℕ) :
    (∑ i ∈ Finset.range N, (i : ℝ) ^ 2) =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma ols_denom_eq (N : ℕ) :
    (N : ℝ) * (∑ i ∈ Finset.range N, (i : ℝ) ^ 2) - (∑ i ∈ Finset.range N, (i : ℝ)) ^ 2 =
      (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 := by
  rw [sum_range_sq_real, sum_range_id_real]
  ring

private lemma tendsto_ols_slope_of_div_tendsto (y : ℕ → ℝ) (L : ℝ)
    (hy : Filter.Tendsto (fun i : ℕ => y i / (i : ℝ)) Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun N : ℕ =>
        ((N : ℝ) * (∑ i ∈ Finset.range N, (i : ℝ) * y i) -
          (∑ i ∈ Finset.range N, (i : ℝ)) * (∑ i ∈ Finset.range N, y i)) /
        ((N : ℝ) * (∑ i ∈ Finset.range N, (i : ℝ) ^ 2) -
          (∑ i ∈ Finset.range N, (i : ℝ)) ^ 2))
      Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop] at hy ⊢
  intro ε hε
  set δ : ℝ := ε / 64
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := hy δ hδ
  set r : ℕ → ℝ := fun i => y i - L * (i : ℝ)
  set K1 : ℕ := K + 1
  set C : ℝ := ∑ j ∈ Finset.range K1, |r j|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hr_bound : ∀ i : ℕ, |r i| ≤ δ * (i : ℝ) + C := by
    intro i
    by_cases hi : i < K1
    · have hleC : |r i| ≤ C :=
        Finset.single_le_sum (f := fun j => |r j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr hi)
      have hdi : 0 ≤ δ * (i : ℝ) := by positivity
      linarith
    · have hiK : K ≤ i := by omega
      have hi_pos : (0 : ℝ) < (i : ℝ) := by
        have : 0 < i := by omega
        positivity
      have hdist := hK i hiK
      rw [Real.dist_eq] at hdist
      have hquot : y i / (i : ℝ) - L = r i / (i : ℝ) := by
        dsimp only [r]
        field_simp
      rw [hquot, abs_div, abs_of_pos hi_pos, div_lt_iff₀ hi_pos] at hdist
      have hri : |r i| ≤ δ * (i : ℝ) := le_of_lt hdist
      linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (64 * C / ε + 2)
  refine ⟨M + 2, fun N hN => ?_⟩
  rw [Real.dist_eq]
  have hN2 : 2 ≤ N := by omega
  have hN_real_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  set sx : ℝ := ∑ i ∈ Finset.range N, (i : ℝ)
  set sxx : ℝ := ∑ i ∈ Finset.range N, (i : ℝ) ^ 2
  set D : ℝ := (N : ℝ) * sxx - sx ^ 2
  have hD_eq : D = (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 := ols_denom_eq N
  have hD_ge : (N : ℝ) ^ 4 / 16 ≤ D := by
    rw [hD_eq]
    nlinarith [sq_nonneg ((N : ℝ) - 2)]
  have hD_pos : 0 < D := by
    have hN4 : 0 < (N : ℝ) ^ 4 / 16 := by positivity
    linarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hsy_split : (∑ i ∈ Finset.range N, y i) =
      L * sx + ∑ i ∈ Finset.range N, r i := by
    have hy_eq : ∀ i : ℕ, y i = L * (i : ℝ) + r i := fun i => by dsimp only [r]; ring
    simp_rw [hy_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hsxy_split : (∑ i ∈ Finset.range N, (i : ℝ) * y i) =
      L * sxx + ∑ i ∈ Finset.range N, (i : ℝ) * r i := by
    have hiy_eq : ∀ i : ℕ, (i : ℝ) * y i = L * (i : ℝ) ^ 2 + (i : ℝ) * r i :=
      fun i => by dsimp only [r]; ring
    simp_rw [hiy_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hquot_diff :
      ((N : ℝ) * (∑ i ∈ Finset.range N, (i : ℝ) * y i) -
        sx * (∑ i ∈ Finset.range N, y i)) / D - L =
      ((N : ℝ) * (∑ i ∈ Finset.range N, (i : ℝ) * r i) -
        sx * (∑ i ∈ Finset.range N, r i)) / D := by
    rw [hsy_split, hsxy_split]
    have hD_def : D = (N : ℝ) * sxx - sx ^ 2 := rfl
    field_simp
    linear_combination -L * hD_def
  rw [hquot_diff, abs_div, abs_of_pos hD_pos]
  have hsum_r : |∑ i ∈ Finset.range N, r i| ≤ (N : ℝ) * (δ * (N : ℝ) + C) := by
    calc |∑ i ∈ Finset.range N, r i|
        ≤ ∑ i ∈ Finset.range N, |r i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, (δ * (N : ℝ) + C) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiN : (i : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_of_lt (Finset.mem_range.mp hi)
          linarith [hr_bound i, mul_le_mul_of_nonneg_left hiN (le_of_lt hδ)]
      _ = (N : ℝ) * (δ * (N : ℝ) + C) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_ir : |∑ i ∈ Finset.range N, (i : ℝ) * r i| ≤
      (N : ℝ) ^ 2 * (δ * (N : ℝ) + C) := by
    calc |∑ i ∈ Finset.range N, (i : ℝ) * r i|
        ≤ ∑ i ∈ Finset.range N, |(i : ℝ) * r i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, (N : ℝ) * (δ * (N : ℝ) + C) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_nonneg : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
          have hiN : (i : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_of_lt (Finset.mem_range.mp hi)
          rw [abs_mul, abs_of_nonneg hi_nonneg]
          have hri_le : |r i| ≤ δ * (N : ℝ) + C := by
            linarith [hr_bound i, mul_le_mul_of_nonneg_left hiN (le_of_lt hδ)]
          exact mul_le_mul hiN hri_le (abs_nonneg _) (le_of_lt hN_pos)
      _ = (N : ℝ) ^ 2 * (δ * (N : ℝ) + C) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hsx_nonneg : 0 ≤ sx := by
    dsimp only [sx]
    rw [sum_range_id_real]
    nlinarith
  have hsx_le : sx ≤ (N : ℝ) ^ 2 := by
    dsimp only [sx]
    rw [sum_range_id_real]
    nlinarith
  have hnum_abs :
      |(N : ℝ) * (∑ i ∈ Finset.range N, (i : ℝ) * r i) -
        sx * (∑ i ∈ Finset.range N, r i)| ≤
      2 * δ * (N : ℝ) ^ 4 + 2 * C * (N : ℝ) ^ 3 := by
    have htri := abs_sub ((N : ℝ) * (∑ i ∈ Finset.range N, (i : ℝ) * r i))
      (sx * (∑ i ∈ Finset.range N, r i))
    rw [abs_mul, abs_of_pos hN_pos, abs_mul, abs_of_nonneg hsx_nonneg] at htri
    have h1 : (N : ℝ) * |∑ i ∈ Finset.range N, (i : ℝ) * r i| ≤
        (N : ℝ) * ((N : ℝ) ^ 2 * (δ * (N : ℝ) + C)) :=
      mul_le_mul_of_nonneg_left hsum_ir (le_of_lt hN_pos)
    have h2 : sx * |∑ i ∈ Finset.range N, r i| ≤
        (N : ℝ) ^ 2 * ((N : ℝ) * (δ * (N : ℝ) + C)) :=
      mul_le_mul hsx_le hsum_r (abs_nonneg _) (by positivity)
    nlinarith
  rw [div_lt_iff₀ hD_pos]
  have hN_gt : 64 * C / ε + 2 < (N : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast (show M ≤ N by omega))
  have hCN : 64 * C < (N : ℝ) * ε := by
    have h1 : 64 * C / ε < (N : ℝ) := by linarith
    exact (div_lt_iff₀ hε).mp h1
  have hδ_def : δ = ε / 64 := rfl
  have hN3_pos : 0 < (N : ℝ) ^ 3 := by positivity
  have hCN4 : 2 * C * (N : ℝ) ^ 3 < (ε / 32) * (N : ℝ) ^ 4 := by
    have hmul := mul_lt_mul_of_pos_right hCN hN3_pos
    linarith
  have hnum_lt : 2 * δ * (N : ℝ) ^ 4 + 2 * C * (N : ℝ) ^ 3 < ε * ((N : ℝ) ^ 4 / 16) := by
    rw [hδ_def]
    linarith
  have hD_eps : ε * ((N : ℝ) ^ 4 / 16) ≤ ε * D :=
    mul_le_mul_of_nonneg_left hD_ge (le_of_lt hε)
  linarith

private lemma main_from_hyps
    (h₁ : Set.Infinite {k : ℕ | OMA.S_oeis_a057171.isExponent k})
    (h₂ : ∀ a : ℕ → ℕ, StrictMono a →
      Set.range a = {k : ℕ | OMA.S_oeis_a057171.isExponent k} →
      Filter.Tendsto (fun i : ℕ => Real.logb 5 (a i : ℝ) / (i : ℝ))
        Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))) :
    type_of% @OMA.S_oeis_a057171.main := by
  set a : ℕ → ℕ := Nat.nth OMA.S_oeis_a057171.isExponent
  have ha_mono : StrictMono a := Nat.nth_strictMono h₁
  have ha_range : Set.range a = {k : ℕ | OMA.S_oeis_a057171.isExponent k} :=
    Nat.range_nth_of_infinite h₁
  have ha_mem : ∀ i : ℕ, OMA.S_oeis_a057171.isExponent (a i) := fun i => by
    have hmem : a i ∈ Set.range a := ⟨i, rfl⟩
    rw [ha_range] at hmem
    exact hmem
  have ha_prime : ∀ i : ℕ, Nat.Prime (a i) ∧ 5 ≤ a i :=
    fun i => prime_of_isExponent (ha_mem i)
  have _ha0 : a 0 = 5 := by
    have h5_mem : (5 : ℕ) ∈ Set.range a := by
      rw [ha_range]
      exact isExponent_five
    obtain ⟨j, hj⟩ := h5_mem
    have ha0_ge5 : 5 ≤ a 0 := (ha_prime 0).2
    have ha0_le_aj : a 0 ≤ a j :=
      if hj0 : j = 0 then hj0 ▸ le_rfl else le_of_lt (ha_mono (Nat.pos_of_ne_zero hj0))
    omega
  have hlog := h₂ a ha_mono ha_range
  have hord : Filter.Tendsto (fun i : ℕ => OMA.S_oeis_a057171.ordinate (a i) / (i : ℝ))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant))) :=
    (tendsto_ordinate_div_iff (fun i => (ha_prime i).2) _).mpr hlog
  have hslope := tendsto_ols_slope_of_div_tendsto (fun i => OMA.S_oeis_a057171.ordinate (a i))
    (Real.exp (-Real.eulerMascheroniConstant)) hord
  exact ⟨a, ha_mono, ha_range, hslope⟩

namespace OMA.R_oeis_a057171_R1

/-- Infinitude of base-(-5) Wagstaff prime exponents k with (5^k + 1) / 6 prime. -/
def H1 : Prop :=
  Set.Infinite {k : ℕ | OMA.S_oeis_a057171.isExponent k}

/-- Wagstaff-Mertens exponential growth law for the strictly increasing enumeration of A057171. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a →
    Set.range a = {k : ℕ | OMA.S_oeis_a057171.isExponent k} →
    Filter.Tendsto (fun i : ℕ => Real.logb 5 (a i : ℝ) / (i : ℝ))
      Filter.atTop (nhds (Real.exp (-Real.eulerMascheroniConstant)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a057171.main :=
  main_from_hyps

private lemma necessity_of_H1
    (hmain : ∃ a : ℕ → ℕ, StrictMono a ∧
      Set.range a = {k : ℕ | OMA.S_oeis_a057171.isExponent k} ∧
      Filter.Tendsto (OMA.S_oeis_a057171.slope a) Filter.atTop
        (nhds (Real.exp (-Real.eulerMascheroniConstant)))) : H1 := by
  obtain ⟨a, ha_mono, ha_range, _⟩ := hmain
  rw [H1, ← ha_range]
  exact Set.infinite_range_of_injective ha_mono.injective

end OMA.R_oeis_a057171_R1
