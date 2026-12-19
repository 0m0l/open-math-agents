import OMAReductions.R_oeis_a369228_R1_H2_R1

namespace A369228H1

open Finset Real ArithmeticFunction Chebyshev

theorem sum_Ico_telescope (f : ℕ → ℝ) :
    ∀ {a b : ℕ}, a ≤ b → ∑ k ∈ Ico a b, (f (k + 1) - f k) = f b - f a := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ih]
    ring

theorem sum_by_parts_Icc_two (A f : ℕ → ℝ) (hA1 : A 1 = 0) :
    ∀ m : ℕ, 2 ≤ m →
      ∑ k ∈ Icc 2 m, (A k - A (k - 1)) * f k =
        A m * f m + ∑ k ∈ Ico 2 m, A k * (f k - f (k + 1)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [hA1]
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih, sum_Ico_succ_top hm]
    simp only [Nat.add_sub_cancel_right]
    ring

theorem sum_by_parts_Icc_one (D f : ℕ → ℝ) (hD0 : D 0 = 0) :
    ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Icc 1 m, (D k - D (k - 1)) * f k =
        D m * f m + ∑ k ∈ Ico 1 m, D k * (f k - f (k + 1)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [hD0]
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, sum_Ico_succ_top hm]
    simp only [Nat.add_sub_cancel_right]
    ring

theorem sum_log_eq_sum_vonMangoldt_div (m : ℕ) :
    ∑ k ∈ Icc 1 m, Real.log k = ∑ d ∈ Icc 1 m, ((m / d : ℕ) : ℝ) * Λ d := by
  have h1 : ∑ k ∈ Icc 1 m, Real.log k = ∑ k ∈ Icc 1 m, ∑ d ∈ k.divisors, Λ d :=
    sum_congr rfl fun _ _ => ArithmeticFunction.vonMangoldt_sum.symm
  rw [h1]
  have hSwap : ∑ k ∈ Icc 1 m, ∑ d ∈ k.divisors, Λ d =
      ∑ d ∈ Icc 1 m, ∑ _k ∈ (Icc 1 m).filter (fun k => d ∣ k), Λ d := by
    trans ∑ k ∈ Icc 1 m, ∑ d ∈ Icc 1 m, (if d ∣ k then Λ d else 0)
    · refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      have hkpos : 0 < k := (mem_Icc.mp hk).1
      refine ⟨fun ⟨hdk, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdk hkpos,
        (Nat.le_of_dvd hkpos hdk).trans (mem_Icc.mp hk).2⟩, hdk⟩,
        fun ⟨_, hdk⟩ => ⟨hdk, hkpos.ne'⟩⟩
    · rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [sum_filter]
  rw [hSwap]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_const, nsmul_eq_mul]
  congr 2
  have hdpos : 0 < d := (mem_Icc.mp hd).1
  have hbij : (Icc 1 m).filter (fun k => d ∣ k) = (Icc 1 (m / d)).image (d * ·) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨hk1, hkm⟩, ⟨q, rfl⟩⟩
      have hq1 : 1 ≤ q := by nlinarith
      have hqmd : q ≤ m / d := (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm]; exact hkm)
      exact ⟨q, ⟨hq1, hqmd⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hqmd⟩, rfl⟩
      have hkm : d * q ≤ m := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hdpos).mp hqmd
      exact ⟨⟨by nlinarith, hkm⟩, ⟨q, rfl⟩⟩
  rw [hbij, card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left hdpos hxy),
    Nat.card_Icc, Nat.add_sub_cancel]

theorem sum_log_bounds {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m + 1 ≤ ∑ k ∈ Icc 1 m, Real.log k ∧
      ∑ k ∈ Icc 1 m, Real.log k ≤ (m : ℝ) * Real.log m := by
  constructor
  · have hInt : (m : ℝ) * Real.log m - m + 1 = ∫ x in ((1 : ℕ) : ℝ)..m, Real.log x := by
      rw [integral_log]
      simp [Real.log_one]
    rw [hInt]
    have hmono : MonotoneOn Real.log (Set.Icc ((1 : ℕ) : ℝ) m) := by
      intro x hx y hy hxy
      exact Real.log_le_log (by linarith [hx.1, (by norm_num : (0 : ℝ) < (1 : ℕ))]) hxy
    have hcomp := hmono.integral_le_sum_Ico hm
    have hIco : ∑ k ∈ Ico 1 m, Real.log (k + 1 : ℕ) = ∑ k ∈ Icc 1 m, Real.log k := by
      have hsub : ∑ k ∈ Ico 1 m, Real.log (k + 1 : ℕ) = ∑ j ∈ Ico (1 + 1) (m + 1), Real.log j := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          sum_Ico_add' (fun j : ℕ => Real.log j) 1 m 1
      have hsub2 : ∑ j ∈ Ico (1 + 1) (m + 1), Real.log j = ∑ j ∈ Icc 2 m, Real.log j := by
        refine sum_congr ?_ fun _ _ => rfl
        ext x; simp only [mem_Ico, mem_Icc]; omega
      have hsplit : Icc 1 m = insert 1 (Icc 2 m) := by ext x; simp; omega
      rw [hsub, hsub2, hsplit, sum_insert (by simp)]
      simp [Real.log_one]
    simpa [Nat.cast_add, Nat.cast_one] using hcomp.trans_eq hIco
  · calc ∑ k ∈ Icc 1 m, Real.log k
        ≤ ∑ _k ∈ Icc 1 m, Real.log m := by
          refine sum_le_sum fun k hk => Real.log_le_log ?_ ?_
          · exact_mod_cast (mem_Icc.mp hk).1
          · exact_mod_cast (mem_Icc.mp hk).2
      _ = (m : ℝ) * Real.log m := by simp [Nat.card_Icc]

theorem mertens_log_sum :
    ∀ m : ℕ, 1 ≤ m →
      Real.log m - 1 ≤ ∑ d ∈ Icc 1 m, Λ d / d ∧
        ∑ d ∈ Icc 1 m, Λ d / d ≤ Real.log m + (Real.log 4 + 4) := by
  intro m hm
  have hmPos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hDiff : 0 ≤ (m : ℝ) * (∑ d ∈ Icc 1 m, Λ d / d) - ∑ k ∈ Icc 1 m, Real.log k ∧
      (m : ℝ) * (∑ d ∈ Icc 1 m, Λ d / d) - ∑ k ∈ Icc 1 m, Real.log k ≤ ψ m := by
    rw [sum_log_eq_sum_vonMangoldt_div, mul_sum, ← sum_sub_distrib]
    have hpsi : ψ m = ∑ d ∈ Icc 1 m, Λ d := by
      rw [Chebyshev.psi_eq_sum_Icc]
      simp only [Nat.floor_natCast]
      have h0 : Icc 0 m = insert 0 (Icc 1 m) := by ext x; simp; omega
      rw [h0, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rw [hpsi]
    constructor
    · refine sum_nonneg fun d _ => ?_
      have hle : ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / d := Nat.cast_div_le
      have hlam : 0 ≤ Λ d := vonMangoldt_nonneg
      rw [show (m : ℝ) * (Λ d / d) - ((m / d : ℕ) : ℝ) * Λ d =
        ((m : ℝ) / d - ((m / d : ℕ) : ℝ)) * Λ d by ring]
      exact mul_nonneg (sub_nonneg.mpr hle) hlam
    · refine sum_le_sum fun d hd => ?_
      have hdpos : 0 < d := (mem_Icc.mp hd).1
      have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hlt : (m : ℝ) / d - 1 < ((m / d : ℕ) : ℝ) := by
        have hnat : m < (m / d + 1) * d := by
          rw [add_mul, one_mul]
          exact Nat.lt_div_mul_add hdpos
        have hR : (m : ℝ) < (((m / d : ℕ) : ℝ) + 1) * d := by exact_mod_cast hnat
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
        linarith
      have hlam : 0 ≤ Λ d := vonMangoldt_nonneg
      rw [show (m : ℝ) * (Λ d / d) - ((m / d : ℕ) : ℝ) * Λ d =
        ((m : ℝ) / d - ((m / d : ℕ) : ℝ)) * Λ d by ring]
      exact mul_le_of_le_one_left hlam (by linarith)
  obtain ⟨hLogLo, hLogHi⟩ := sum_log_bounds hm
  have hPsi : ψ m ≤ (Real.log 4 + 4) * m := Chebyshev.psi_le_const_mul_self hmPos.le
  constructor
  · exact le_of_mul_le_mul_left (by linarith :
      (m : ℝ) * (Real.log m - 1) ≤ (m : ℝ) * ∑ d ∈ Icc 1 m, Λ d / d) hmPos
  · exact le_of_mul_le_mul_left (by linarith :
      (m : ℝ) * ∑ d ∈ Icc 1 m, Λ d / d ≤ (m : ℝ) * (Real.log m + (Real.log 4 + 4))) hmPos

theorem mertens_prime_log_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |∑ p ∈ Nat.primesLE m, Real.log p / p - Real.log m| ≤ C := by
  let D : ℕ → ℝ := fun n => ψ n - θ n
  have hD_sum (n : ℕ) : D n = ∑ d ∈ Icc 1 n, (if d.Prime then (0 : ℝ) else Λ d) := by
    dsimp [D]
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    simp only [Nat.floor_natCast]
    rw [← Icc_add_one_left_eq_Ioc, zero_add, sum_filter]
    refine sum_congr rfl fun d _ => by split_ifs <;> simp_all
  have hD_nonneg (n : ℕ) : 0 ≤ D n := sub_nonneg.mpr (Chebyshev.theta_le_psi n)
  have hD_bound (k : ℕ) (hk : 1 ≤ k) : D k ≤ 8 * (k : ℝ) ^ ((3 : ℝ) / 4) := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := by linarith
    have h1 : D k ≤ 2 * √(k : ℝ) * Real.log k := Chebyshev.psi_sub_theta_le hkR
    have h2 : Real.log k ≤ 4 * (k : ℝ) ^ ((1 : ℝ) / 4) := by
      have := Real.log_le_rpow_div hk0 (ε := 1 / 4) (by norm_num)
      linarith
    have h3 : √(k : ℝ) * (4 * (k : ℝ) ^ ((1 : ℝ) / 4)) = 4 * (k : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      calc (k : ℝ) ^ ((1 : ℝ) / 2) * (4 * (k : ℝ) ^ ((1 : ℝ) / 4))
          = 4 * ((k : ℝ) ^ ((1 : ℝ) / 2) * (k : ℝ) ^ ((1 : ℝ) / 4)) := by ring
        _ = 4 * (k : ℝ) ^ ((1 : ℝ) / 2 + (1 : ℝ) / 4) := by rw [← Real.rpow_add (by linarith)]
        _ = 4 * (k : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
    have h4 : 2 * √(k : ℝ) * Real.log k ≤ 2 * √(k : ℝ) * (4 * (k : ℝ) ^ ((1 : ℝ) / 4)) := by
      gcongr
    linarith
  have hSumm : Summable (fun k : ℕ => (k : ℝ) ^ (-((5 : ℝ) / 4))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let T : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-((5 : ℝ) / 4))
  refine ⟨8 + 8 * T + (Real.log 4 + 4), by positivity, fun m hm => ?_⟩
  have hSplit : ∑ d ∈ Icc 1 m, Λ d / d - ∑ p ∈ Nat.primesLE m, Real.log p / p =
      ∑ k ∈ Icc 1 m, (D k - D (k - 1)) * (k : ℝ)⁻¹ := by
    have hP : ∑ p ∈ Nat.primesLE m, Real.log p / p =
        ∑ d ∈ (Icc 1 m).filter Nat.Prime, Λ d / d := by
      rw [← Nat.primesLE_eq_filter_Icc_one]
      refine sum_congr rfl fun p hp => ?_
      rw [vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
    rw [hP, ← sum_filter_add_sum_filter_not (Icc 1 m) Nat.Prime (fun d => Λ d / d)]
    simp only [add_sub_cancel_left, sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    rw [hD_sum k, hD_sum (k - 1)]
    have hIcc : Icc 1 k = insert k (Icc 1 (k - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k ∉ Icc 1 (k - 1) := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot, add_sub_cancel_right]
    by_cases hpk : k.Prime
    · simp [hpk]
    · simp [hpk, div_eq_mul_inv]
  rw [sum_by_parts_Icc_one D (fun k : ℕ => (k : ℝ)⁻¹) (by simp [hD_sum]) m hm] at hSplit
  have hRemNonneg : 0 ≤ ∑ d ∈ Icc 1 m, Λ d / d - ∑ p ∈ Nat.primesLE m, Real.log p / p := by
    rw [hSplit]
    refine add_nonneg (mul_nonneg (hD_nonneg m) (by positivity)) ?_
    refine sum_nonneg fun k hk => mul_nonneg (hD_nonneg k) ?_
    have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
    have hpos : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [sub_nonneg]
    exact inv_anti₀ hpos (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k)
  have hRemUpper : ∑ d ∈ Icc 1 m, Λ d / d - ∑ p ∈ Nat.primesLE m, Real.log p / p ≤ 8 + 8 * T := by
    rw [hSplit]
    have hmPos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have h1 : D m * (m : ℝ)⁻¹ ≤ 8 := by
      calc D m * (m : ℝ)⁻¹ ≤ 8 * (m : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (hD_bound m hm) (by positivity)
        _ = 8 * ((m : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ (-1 : ℝ)) := by rw [Real.rpow_neg_one]; ring
        _ = 8 * (m : ℝ) ^ (-((1 : ℝ) / 4)) := by
            rw [← Real.rpow_add hmPos]; norm_num
        _ ≤ 8 * (1 : ℝ) := by
            gcongr
            exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm) (by norm_num)
        _ = 8 := by ring
    have h2 : ∑ k ∈ Ico 1 m, D k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) ≤ 8 * T := by
      calc ∑ k ∈ Ico 1 m, D k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)
          ≤ ∑ k ∈ Ico 1 m, 8 * (k : ℝ) ^ (-((5 : ℝ) / 4)) := by
            refine sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
            have hkPos : (0 : ℝ) < k := by exact_mod_cast hk1
            have hstep : (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ ≤ (k : ℝ) ^ (-2 : ℝ) := by
              rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
                inv_sub_inv hkPos.ne' (by linarith), add_sub_cancel_left]
              rw [Real.rpow_neg hkPos.le, Real.rpow_two, sq]
              have hden2 : (k : ℝ) * (k : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
              simpa [one_div] using
                div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (mul_pos hkPos hkPos) hden2
            have hinvNN : 0 ≤ (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹ :=
              sub_nonneg.mpr (inv_anti₀ hkPos (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k))
            have hmul := mul_le_mul (hD_bound k hk1) hstep hinvNN (by positivity)
            refine hmul.trans_eq ?_
            rw [mul_assoc, ← Real.rpow_add hkPos]
            norm_num
        _ = 8 * ∑ k ∈ Ico 1 m, (k : ℝ) ^ (-((5 : ℝ) / 4)) := by rw [← mul_sum]
        _ ≤ 8 * T := by
            gcongr
            exact hSumm.sum_le_tsum (Ico 1 m) (fun k _ => by positivity)
    linarith
  obtain ⟨hMLo, hMHi⟩ := mertens_log_sum m hm
  have hlog4 : 1 ≤ Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hTnn : 0 ≤ T := tsum_nonneg fun _ => by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem mertens_second :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 2 ≤ m →
      |∑ p ∈ Nat.primesLE m, (p : ℝ)⁻¹ - Real.log (Real.log m)| ≤ C := by
  obtain ⟨C₂, hC₂nn, hC₂⟩ := mertens_prime_log_sum
  let A : ℕ → ℝ := fun k => ∑ p ∈ Nat.primesLE k, Real.log p / p
  have hA1 : A 1 = 0 := by
    have : Nat.primesLE 1 = ∅ := by
      rw [Nat.primesLE_eq_filter_Icc_one]
      ext p; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
      rintro ⟨⟨hp1, hple1⟩, hpp⟩; have := hpp.two_le; omega
    simp [A, this]
  have hSumm2 : Summable (fun k : ℕ => (k : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  let S2 : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-2 : ℝ)
  have hS2nn : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₃ := 1 + 2 * C₂ * (Real.log 2)⁻¹ + |Real.log (Real.log 2)| + (Real.log 2)⁻¹ ^ 2 * S2
  refine ⟨C₃, by positivity, fun m hm => ?_⟩
  have hMain : ∑ p ∈ Nat.primesLE m, (p : ℝ)⁻¹ =
      A m * (Real.log m)⁻¹ + ∑ k ∈ Ico 2 m, A k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) := by
    rw [← sum_by_parts_Icc_two A (fun k : ℕ => (Real.log k)⁻¹) hA1 m hm]
    have hP : ∑ p ∈ Nat.primesLE m, (p : ℝ)⁻¹ =
        ∑ k ∈ (Icc 2 m).filter Nat.Prime, (k : ℝ)⁻¹ := by
      rw [Nat.primesLE_eq_filter_Icc_one]
      refine sum_congr ?_ fun _ _ => rfl
      ext p
      simp only [mem_filter, mem_Icc]
      exact ⟨fun ⟨⟨_, hpm⟩, hp⟩ => ⟨⟨hp.two_le, hpm⟩, hp⟩, fun ⟨⟨_, hpm⟩, hp⟩ => ⟨⟨hp.one_le, hpm⟩, hp⟩⟩
    rw [hP, sum_filter]
    refine sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hDiff : Nat.primesLE k =
        if k.Prime then insert k (Nat.primesLE (k - 1)) else Nat.primesLE (k - 1) := by
      rw [Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_eq_filter_Icc_one]
      ext p
      by_cases hpk : k.Prime
      · simp only [hpk, ↓reduceIte, mem_insert, mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨hp1, hpk'⟩, hpp⟩
          by_cases hpe : p = k
          · exact Or.inl hpe
          · exact Or.inr ⟨⟨hp1, by omega⟩, hpp⟩
        · rintro (rfl | ⟨⟨hp1, hpk'⟩, hpp⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hpk⟩
          · exact ⟨⟨hp1, by omega⟩, hpp⟩
      · simp only [hpk, ↓reduceIte, mem_filter, mem_Icc]
        refine ⟨fun ⟨⟨hp1, hpk'⟩, hpp⟩ => ⟨⟨hp1, ?_⟩, hpp⟩,
          fun ⟨⟨hp1, hpk'⟩, hpp⟩ => ⟨⟨hp1, by omega⟩, hpp⟩⟩
        by_cases hpe : p = k
        · subst hpe; exact False.elim (hpk hpp)
        · omega
    have hnot : k ∉ Nat.primesLE (k - 1) := by
      rw [Nat.primesLE_eq_filter_Icc_one]
      simp only [mem_filter, mem_Icc, not_and]; intro h; omega
    dsimp [A]
    rw [hDiff]
    by_cases hpk : k.Prime
    · simp only [hpk, ↓reduceIte, sum_insert hnot, add_sub_cancel_right]
      have hlogne : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
      field_simp [hlogne]
    · simp [hpk]
  rw [hMain]
  have hTelInv : ∑ k ∈ Ico 2 m, ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) =
      (Real.log 2)⁻¹ - (Real.log m)⁻¹ := by
    have h := sum_Ico_telescope (fun k : ℕ => -(Real.log k)⁻¹) hm
    simpa [sub_eq_add_neg, neg_add_eq_sub, Nat.cast_two] using h
  have hInvPos (k : ℕ) (hk : 2 ≤ k) : 0 < Real.log k :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hInvDiffNN (k : ℕ) (hk : 2 ≤ k) : 0 ≤ (Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹ := by
    rw [sub_nonneg]
    exact inv_anti₀ (hInvPos k hk) (Real.log_le_log (by positivity) (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k))
  have hTerm1 : |A m * (Real.log m)⁻¹| ≤ 1 + C₂ * (Real.log 2)⁻¹ := by
    have hmLog : Real.log 2 ≤ Real.log m :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm)
    have hAm : |A m| ≤ Real.log m + C₂ := by
      have hmBound := abs_le.mp (hC₂ m (by omega))
      have hlognn : 0 ≤ Real.log m := (hInvPos m hm).le
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |A m * (Real.log m)⁻¹|
        = |A m| * (Real.log m)⁻¹ := by rw [abs_mul, abs_of_pos (inv_pos.mpr (hInvPos m hm))]
      _ ≤ (Real.log m + C₂) * (Real.log m)⁻¹ := by gcongr
      _ = 1 + C₂ * (Real.log m)⁻¹ := by
          rw [add_mul, mul_inv_cancel₀ (hInvPos m hm).ne']
      _ ≤ 1 + C₂ * (Real.log 2)⁻¹ := by
          gcongr
  have hSplitSum :
      ∑ k ∈ Ico 2 m, A k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) =
        ∑ k ∈ Ico 2 m, (A k - Real.log k) * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) +
        ∑ k ∈ Ico 2 m, Real.log k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => by ring
  have hErrSum :
      |∑ k ∈ Ico 2 m, (A k - Real.log k) * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹)| ≤
        C₂ * (Real.log 2)⁻¹ := by
    calc |∑ k ∈ Ico 2 m, (A k - Real.log k) * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹)|
        ≤ ∑ k ∈ Ico 2 m, |(A k - Real.log k) * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico 2 m, C₂ * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) := by
          refine sum_le_sum fun k hk => ?_
          have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
          rw [abs_mul, abs_of_nonneg (hInvDiffNN k hk2)]
          exact mul_le_mul_of_nonneg_right (hC₂ k (by omega)) (hInvDiffNN k hk2)
      _ = C₂ * ((Real.log 2)⁻¹ - (Real.log m)⁻¹) := by rw [← mul_sum, hTelInv]
      _ ≤ C₂ * (Real.log 2)⁻¹ := by
          gcongr
          linarith [inv_nonneg.mpr (hInvPos m hm).le]
  have hMainSum :
      |∑ k ∈ Ico 2 m, Real.log k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) -
          (Real.log (Real.log m) - Real.log (Real.log 2))| ≤ (Real.log 2)⁻¹ ^ 2 * S2 := by
    have hTelLog :
        Real.log (Real.log m) - Real.log (Real.log 2) =
          ∑ k ∈ Ico 2 m, (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) := by
      have h := sum_Ico_telescope (fun k : ℕ => Real.log (Real.log k)) hm
      simpa [Nat.cast_two] using h.symm
    rw [hTelLog, ← sum_sub_distrib]
    calc |∑ k ∈ Ico 2 m, (Real.log k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) -
            (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)))|
        ≤ ∑ k ∈ Ico 2 m, |Real.log k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) -
            (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico 2 m, (Real.log 2)⁻¹ ^ 2 * (k : ℝ) ^ (-2 : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
          have hkPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          let u := Real.log k
          let v := Real.log (k + 1 : ℕ)
          have hu : 0 < u := hInvPos k hk2
          have hv : 0 < v := hInvPos (k + 1) (by omega)
          have huv : u ≤ v := Real.log_le_log hkPos (by exact_mod_cast Nat.le_succ k)
          have hvu : Real.log v - Real.log u = Real.log (v / u) := (Real.log_div hv.ne' hu.ne').symm
          have h1 : 1 - u / v ≤ Real.log v - Real.log u := by
            rw [hvu, ← inv_div v u]
            exact Real.one_sub_inv_le_log_of_pos (div_pos hv hu)
          have h2 : Real.log v - Real.log u ≤ v / u - 1 := by
            rw [hvu]
            exact Real.log_le_sub_one_of_pos (div_pos hv hu)
          have hlhs : u * (u⁻¹ - v⁻¹) = 1 - u / v := by
            field_simp [hu.ne', hv.ne']
          have hrhs : (v / u - 1) - (1 - u / v) = (v - u) ^ 2 / (u * v) := by
            field_simp [hu.ne', hv.ne']
          have hvu_diff : v - u ≤ (k : ℝ)⁻¹ := by
            have hd : v - u = Real.log (((k : ℝ) + 1) / k) := by
              dsimp [u, v]
              rw [← Real.log_div (by positivity) hkPos.ne']
              push_cast; ring_nf
            rw [hd]
            have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < k + 1) hkPos)
            refine hlog.trans_eq ?_
            field_simp [hkPos.ne']; ring
          have hdiff_nn : 0 ≤ v - u := sub_nonneg.mpr huv
          have hSq : (v - u) ^ 2 ≤ (k : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hkPos.le, Real.rpow_two, ← inv_pow]
            exact pow_le_pow_left₀ hdiff_nn hvu_diff 2
          have hUV : (Real.log 2) ^ 2 ≤ u * v := by
            have hu2 : Real.log 2 ≤ u := Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
            have hv2 : Real.log 2 ≤ v := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 1))
            rw [sq]
            exact mul_le_mul hu2 hv2 hlog2pos.le hu.le
          have hBound : (v - u) ^ 2 / (u * v) ≤ (Real.log 2)⁻¹ ^ 2 * (k : ℝ) ^ (-2 : ℝ) := by
            rw [inv_pow, div_eq_mul_inv, mul_comm ((Real.log 2 ^ 2)⁻¹)]
            exact mul_le_mul hSq (inv_anti₀ (by positivity) hUV) (by positivity) (by positivity)
          rw [hlhs, abs_of_nonpos (by linarith), neg_sub]
          linarith
      _ = (Real.log 2)⁻¹ ^ 2 * ∑ k ∈ Ico 2 m, (k : ℝ) ^ (-2 : ℝ) := by rw [← mul_sum]
      _ ≤ (Real.log 2)⁻¹ ^ 2 * S2 := by
          gcongr
          exact hSumm2.sum_le_tsum (Ico 2 m) (fun k _ => by positivity)
  rw [hSplitSum]
  have hEq :
      A m * (Real.log m)⁻¹ +
        (∑ k ∈ Ico 2 m, (A k - Real.log k) * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) +
          ∑ k ∈ Ico 2 m, Real.log k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹)) -
        Real.log (Real.log m) =
      (A m * (Real.log m)⁻¹ +
        ∑ k ∈ Ico 2 m, (A k - Real.log k) * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) +
        (∑ k ∈ Ico 2 m, Real.log k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) -
          (Real.log (Real.log m) - Real.log (Real.log 2)))) +
        (-Real.log (Real.log 2)) := by ring
  rw [hEq]
  have hTri := abs_add_le
    (A m * (Real.log m)⁻¹ +
      ∑ k ∈ Ico 2 m, (A k - Real.log k) * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) +
      (∑ k ∈ Ico 2 m, Real.log k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) -
        (Real.log (Real.log m) - Real.log (Real.log 2))))
    (-Real.log (Real.log 2))
  have hTri2 := abs_add_le
    (A m * (Real.log m)⁻¹ +
      ∑ k ∈ Ico 2 m, (A k - Real.log k) * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹))
    (∑ k ∈ Ico 2 m, Real.log k * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹) -
      (Real.log (Real.log m) - Real.log (Real.log 2)))
  have hTri3 := abs_add_le
    (A m * (Real.log m)⁻¹)
    (∑ k ∈ Ico 2 m, (A k - Real.log k) * ((Real.log k)⁻¹ - (Real.log (k + 1 : ℕ))⁻¹))
  rw [abs_neg] at hTri
  dsimp [C₃]
  linarith

section CountingAndMoments

theorem ap_div_card_le (a b m N : ℕ) (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ((range N).filter (fun t => m ∣ a * t + b)).card ≤ N / m + 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  calc ((range N).filter (fun t => m ∣ a * t + b)).card
      ≤ (range (N / m + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun t => t / m) ?_ ?_
        · intro t ht
          rw [mem_coe] at ht ⊢
          have htN : t < N := (mem_range.mp (mem_filter.mp ht).1)
          exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htN.le))
        · intro t₁ ht₁ t₂ ht₂ hdiv
          rw [mem_coe, mem_filter] at ht₁ ht₂
          dsimp only at hdiv
          have hz1 : ((a * t₁ + b : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ht₁.2
          have hz2 : ((a * t₂ + b : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ht₂.2
          let u : (ZMod m)ˣ := ZMod.unitOfCoprime a hcop
          have hu : (u : ZMod m) = (a : ZMod m) := ZMod.coe_unitOfCoprime a hcop
          have hmod : (t₁ : ZMod m) = (t₂ : ZMod m) := by
            have h1 : (u : ZMod m) * (t₁ : ZMod m) = -(b : ZMod m) := by
              push_cast at hz1
              rw [← hu] at hz1
              exact eq_neg_of_add_eq_zero_left hz1
            have h2 : (u : ZMod m) * (t₂ : ZMod m) = -(b : ZMod m) := by
              push_cast at hz2
              rw [← hu] at hz2
              exact eq_neg_of_add_eq_zero_left hz2
            have h3 : (u : ZMod m) * (t₁ : ZMod m) = (u : ZMod m) * (t₂ : ZMod m) := h1.trans h2.symm
            calc (t₁ : ZMod m)
                = (u⁻¹ : (ZMod m)ˣ) * ((u : ZMod m) * (t₁ : ZMod m)) := by
                    rw [← mul_assoc]; simp
              _ = (u⁻¹ : (ZMod m)ˣ) * ((u : ZMod m) * (t₂ : ZMod m)) := by rw [h3]
              _ = (t₂ : ZMod m) := by rw [← mul_assoc]; simp
          have hrem : t₁ % m = t₂ % m := by
            have hv := congrArg ZMod.val hmod
            simpa [ZMod.val_natCast] using hv
          calc t₁ = m * (t₁ / m) + t₁ % m := (Nat.div_add_mod t₁ m).symm
            _ = m * (t₂ / m) + t₂ % m := by rw [hdiv, hrem]
            _ = t₂ := Nat.div_add_mod t₂ m
    _ = N / m + 1 := card_range _

theorem ap_div_card_ge (a b m N : ℕ) (hm : 0 < m) (hcop : Nat.Coprime a m) :
    N / m ≤ ((range N).filter (fun t => m ∣ a * t + b)).card := by
  have : NeZero m := ⟨hm.ne'⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime a hcop
  let r : ℕ := (-(b : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)).val
  have hr : r < m := ZMod.val_lt _
  have hrmod : (r : ZMod m) = -(b : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) :=
    ZMod.natCast_zmod_val _
  have hu : (u : ZMod m) = (a : ZMod m) := ZMod.coe_unitOfCoprime a hcop
  simpa [card_range] using
    Finset.card_le_card_of_injOn (fun k => k * m + r) (s := range (N / m))
      (t := (range N).filter (fun t => m ∣ a * t + b))
      (by
        intro k hk
        rw [mem_coe, mem_range] at hk
        rw [mem_coe, mem_filter, mem_range]
        refine ⟨?_, ?_⟩
        · have hk1 : (k + 1) * m ≤ (N / m) * m := Nat.mul_le_mul_right m hk
          have hmN : (N / m) * m ≤ N := Nat.div_mul_le_self N m
          nlinarith
        · refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
          push_cast
          rw [ZMod.natCast_self m, mul_zero, zero_add, hrmod, ← hu]
          calc (u : ZMod m) * (-(b : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) + (b : ZMod m)
              = -(b : ZMod m) * ((u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)) + (b : ZMod m) := by ring
            _ = -(b : ZMod m) * 1 + (b : ZMod m) := by simp
            _ = 0 := by ring)
      (by
        intro k₁ _ k₂ _ heq
        dsimp only at heq
        have : k₁ * m = k₂ * m := Nat.add_right_cancel heq
        exact Nat.mul_right_cancel hm this)

theorem ap_div_card_real_le (a b m N : ℕ) (hm : 0 < m) (hcop : Nat.Coprime a m) :
    (((range N).filter (fun t => m ∣ a * t + b)).card : ℝ) ≤ (N : ℝ) / (m : ℝ) + 1 := by
  have hnat : (((range N).filter (fun t => m ∣ a * t + b)).card : ℝ) ≤ ((N / m + 1 : ℕ) : ℝ) := by
    exact_mod_cast ap_div_card_le a b m N hm hcop
  push_cast at hnat
  have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
    Nat.cast_div_le (m := N) (n := m) (α := ℝ)
  linarith

theorem ap_div_card_real_ge (a b m N : ℕ) (hm : 0 < m) (hcop : Nat.Coprime a m) :
    (N : ℝ) / (m : ℝ) - 1 ≤ (((range N).filter (fun t => m ∣ a * t + b)).card : ℝ) := by
  have hnat : ((N / m : ℕ) : ℝ) ≤ (((range N).filter (fun t => m ∣ a * t + b)).card : ℝ) := by
    exact_mod_cast ap_div_card_ge a b m N hm hcop
  have hEq : (N : ℝ) = (m : ℝ) * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by
    have := Nat.div_add_mod N m
    have : m * (N / m) + N % m = N := this
    exact_mod_cast this.symm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrem : ((N % m : ℕ) : ℝ) < (m : ℝ) := by
    exact_mod_cast Nat.mod_lt N hm
  have hdiv : (N : ℝ) / (m : ℝ) - 1 < ((N / m : ℕ) : ℝ) := by
    rw [hEq, add_div, mul_div_cancel_left₀ _ hmpos.ne']
    have : ((N % m : ℕ) : ℝ) / (m : ℝ) < 1 := (div_lt_one hmpos).mpr hrem
    linarith
  linarith

theorem list_length_eq_filter_add_gt (L : List ℕ) (Z : ℕ) :
    L.length = (L.filter (fun p => decide (p ≤ Z))).length +
      (L.filter (fun p => decide (Z < p))).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x ≤ Z
    · have hnot : ¬ (Z < x) := by omega
      simp [hx, hnot, ih]
      omega
    · have hgt : Z < x := by omega
      simp [hx, hgt, ih]
      omega

theorem list_length_eq_sum_count {S : Finset ℕ} {L : List ℕ} (hmem : ∀ x ∈ L, x ∈ S) :
    L.length = ∑ x ∈ S, L.count x := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ S := hmem x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ S := fun y hy => hmem y (by simp [hy])
    rw [List.length_cons, ih hxs]
    have hcnt : ∑ y ∈ S, (x :: xs).count y = ∑ y ∈ S, (xs.count y + if y = x then 1 else 0) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [List.count_cons]
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hcnt, sum_add_distrib, sum_ite_eq' S x (fun _ => 1), if_pos hx]

theorem list_count_filter_of_pos (L : List ℕ) (f : ℕ → Bool) {p : ℕ} (hp : f p = true) :
    (L.filter f).count p = L.count p := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hfx : f x = true
    · simp only [List.filter_cons, hfx, ↓reduceIte, List.count_cons, ih]
    · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
      have hne : x ≠ p := by intro heq; subst heq; exact hfx hp
      simp [hfx', ih, hne]

theorem coprime_ap_prime_not_dvd (a b p t : ℕ) (hcop : Nat.Coprime a b) (hp : p.Prime)
    (hpa : p ∣ a) : ¬ p ∣ a * t + b := by
  intro hdvd
  have hpb : p ∣ b := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpa t)).mp hdvd
  have hgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  rw [hcop.gcd_eq_one] at hgcd
  exact hp.not_dvd_one hgcd

theorem factorization_eq_sum_pow_dvd (p n K : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hK : 1 ≤ K)
    (hle : n.factorization p ≤ K) :
    (n.factorization p : ℝ) =
      (if p ∣ n then (1 : ℝ) else 0) + ∑ k ∈ Icc 2 K, (if p ^ k ∣ n then (1 : ℝ) else 0) := by
  have h1K : Icc 1 K = insert 1 (Icc 2 K) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have hnot : 1 ∉ Icc 2 K := by simp
  have hsplit : ∑ k ∈ Icc 1 K, (if p ^ k ∣ n then (1 : ℝ) else 0) =
      (if p ∣ n then (1 : ℝ) else 0) + ∑ k ∈ Icc 2 K, (if p ^ k ∣ n then (1 : ℝ) else 0) := by
    rw [h1K, sum_insert hnot, pow_one]
  rw [← hsplit]
  have hfilt : ∑ k ∈ Icc 1 K, (if p ^ k ∣ n then (1 : ℝ) else 0) =
      (((Icc 1 K).filter (fun k => p ^ k ∣ n)).card : ℝ) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hfilt]
  have hset : (Icc 1 K).filter (fun k => p ^ k ∣ n) = Icc 1 (n.factorization p) := by
    ext k
    simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization hn]
    omega
  rw [hset, Nat.card_Icc]
  simp only [Nat.add_sub_cancel]

theorem primeFactorsList_length_decomp (a b Z K N t : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (hK : 1 ≤ K)
    (ht : t < N) (hN : a * N + b < 2 ^ (K + 1)) :
    let n := a * t + b
    let P' := (Nat.primesLE Z).filter (fun p => ¬ p ∣ a)
    (n.primeFactorsList.length : ℝ) =
      (∑ p ∈ P', (if p ∣ n then (1 : ℝ) else 0)) +
      (∑ p ∈ P', ∑ k ∈ Icc 2 K, (if p ^ k ∣ n then (1 : ℝ) else 0)) +
      ((n.primeFactorsList.filter (fun p => decide (Z < p))).length : ℝ) := by
  intro n P'
  have hnpos : 0 < n := by positivity
  have hn0 : n ≠ 0 := hnpos.ne'
  have hsplit := list_length_eq_filter_add_gt n.primeFactorsList Z
  have hmem : ∀ p ∈ n.primeFactorsList.filter (fun p => decide (p ≤ Z)), p ∈ Nat.primesLE Z := by
    intro p hp
    rw [List.mem_filter] at hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList hp.1
    have hpZ : p ≤ Z := of_decide_eq_true hp.2
    rw [Nat.primesLE_eq_filter_Icc_one, mem_filter, mem_Icc]
    exact ⟨⟨hprime.one_le, hpZ⟩, hprime⟩
  have hlen1 : (n.primeFactorsList.filter (fun p => decide (p ≤ Z))).length =
      ∑ p ∈ Nat.primesLE Z, n.factorization p := by
    rw [list_length_eq_sum_count hmem]
    refine sum_congr rfl fun p hp => ?_
    rw [Nat.primesLE_eq_filter_Icc_one, mem_filter, mem_Icc] at hp
    rw [list_count_filter_of_pos _ _ (decide_eq_true hp.1.2)]
    exact Nat.primeFactorsList_count_eq
  have hsum_P' : ∑ p ∈ Nat.primesLE Z, n.factorization p = ∑ p ∈ P', n.factorization p := by
    rw [← sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => ¬ p ∣ a)]
    have hzero : ∑ p ∈ (Nat.primesLE Z).filter (fun p => ¬ ¬ p ∣ a), n.factorization p = 0 := by
      refine sum_eq_zero fun p hp => ?_
      rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp
      have hpa : p ∣ a := not_not.mp hp.2
      have hnd : ¬ p ∣ n := coprime_ap_prime_not_dvd a b p t hcop hp.1.2 hpa
      exact Nat.factorization_eq_zero_of_not_dvd hnd
    rw [hzero, add_zero]
  have hfact : ∑ p ∈ P', (n.factorization p : ℝ) =
      (∑ p ∈ P', (if p ∣ n then (1 : ℝ) else 0)) +
      (∑ p ∈ P', ∑ k ∈ Icc 2 K, (if p ^ k ∣ n then (1 : ℝ) else 0)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp
    have hpp : p.Prime := hp.1.2
    have hpow : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have h2 : 2 ^ n.factorization p ≤ n := by
      calc 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hpp.two_le _
        _ ≤ n := Nat.le_of_dvd hnpos hpow
    have hn_le : n ≤ a * N + b :=
      Nat.add_le_add_right (Nat.mul_le_mul_left a ht.le) b
    have hltK : n.factorization p < K + 1 := by
      by_contra! hge
      have : 2 ^ (K + 1) ≤ 2 ^ n.factorization p := Nat.pow_le_pow_right (by norm_num) hge
      omega
    exact factorization_eq_sum_pow_dvd p n K hpp hn0 hK (by omega)
  have hcast : ((n.primeFactorsList.filter (fun p => decide (p ≤ Z))).length : ℝ) =
      ∑ p ∈ P', (n.factorization p : ℝ) := by
    rw [hlen1, hsum_P', Nat.cast_sum]
  have hsplitR : (n.primeFactorsList.length : ℝ) =
      ((n.primeFactorsList.filter (fun p => decide (p ≤ Z))).length : ℝ) +
      ((n.primeFactorsList.filter (fun p => decide (Z < p))).length : ℝ) := by
    exact_mod_cast hsplit
  rw [hsplitR, hcast, hfact]

theorem sum_inv_pow_Icc_two (p K : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Icc 2 K, ((p : ℝ) ^ k)⁻¹ ≤ ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
  have hpPos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  by_cases hK : K < 2
  · have hEmp : Icc 2 K = ∅ := Icc_eq_empty (by omega)
    rw [hEmp, sum_empty]
    positivity
  · have h2K : 2 ≤ K := by omega
    let F : ℕ → ℝ := fun j => -(((p : ℝ) ^ (j - 1))⁻¹)
    have hTerm : ∀ k ∈ Ico 2 (K + 1),
        ((p : ℝ) ^ k)⁻¹ = ((p : ℝ) - 1)⁻¹ * (F (k + 1) - F k) := by
      intro k hk
      have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
      dsimp only [F]
      have hpow : (p : ℝ) ^ (k - 1) * (p : ℝ) = (p : ℝ) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      have hk1sub : k + 1 - 1 = k := by omega
      rw [hk1sub]
      have hpkpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hpPos k
      have hpk1pos : (0 : ℝ) < (p : ℝ) ^ (k - 1) := pow_pos hpPos (k - 1)
      field_simp [hp1.ne', hpkpos.ne', hpk1pos.ne']
      rw [← hpow]
      ring
    have hIcc : Icc 2 K = Ico 2 (K + 1) := by ext k; simp only [mem_Icc, mem_Ico]; omega
    rw [hIcc, sum_congr rfl hTerm, ← mul_sum,
      sum_Ico_telescope F (by omega : 2 ≤ K + 1)]
    dsimp only [F]
    have hKpos : (0 : ℝ) < (p : ℝ) ^ K := pow_pos hpPos K
    have hle : (p : ℝ)⁻¹ - ((p : ℝ) ^ K)⁻¹ ≤ (p : ℝ)⁻¹ := by
      have : 0 ≤ ((p : ℝ) ^ K)⁻¹ := inv_nonneg.mpr hKpos.le
      linarith
    have hmul : ((p : ℝ) - 1)⁻¹ * (-((p : ℝ) ^ K)⁻¹ - -((p : ℝ) ^ (2 - 1))⁻¹) ≤
        ((p : ℝ) - 1)⁻¹ * (p : ℝ)⁻¹ := by
      gcongr
      norm_num
    calc ((p : ℝ) - 1)⁻¹ * (-((p : ℝ) ^ (K + 1 - 1))⁻¹ - -((p : ℝ) ^ (2 - 1))⁻¹)
        = ((p : ℝ) - 1)⁻¹ * (-((p : ℝ) ^ K)⁻¹ - -((p : ℝ) ^ (2 - 1))⁻¹) := by
            simp only [Nat.add_sub_cancel]
      _ ≤ ((p : ℝ) - 1)⁻¹ * (p : ℝ)⁻¹ := hmul
      _ = ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by rw [← mul_inv, mul_comm]

theorem sum_inv_mul_sub_one_Icc_two (Z : ℕ) :
    ∑ p ∈ Icc 2 Z, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ ≤ 1 := by
  by_cases hZ : Z < 2
  · rw [Icc_eq_empty (by omega), sum_empty]; norm_num
  · have h2Z : 2 ≤ Z := by omega
    let G : ℕ → ℝ := fun j => -(((j : ℝ) - 1)⁻¹)
    have hTerm : ∀ p ∈ Ico 2 (Z + 1),
        ((p : ℝ) * ((p : ℝ) - 1))⁻¹ = G (p + 1) - G p := by
      intro p hp
      have hp2 : 2 ≤ p := (mem_Ico.mp hp).1
      have hpPos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
      have hp1Pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        linarith
      dsimp only [G]
      push_cast
      have : ((p : ℝ) + 1 - 1) = (p : ℝ) := by ring
      rw [this]
      field_simp [hpPos.ne', hp1Pos.ne']
      ring
    have hIcc : Icc 2 Z = Ico 2 (Z + 1) := by ext p; simp only [mem_Icc, mem_Ico]; omega
    rw [hIcc, sum_congr rfl hTerm,
      sum_Ico_telescope G (by omega : 2 ≤ Z + 1)]
    dsimp only [G]
    push_cast
    have hZpos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    have h1 : -(((Z : ℝ) + 1 - 1)⁻¹) - -(((2 : ℝ) - 1)⁻¹) = 1 - (Z : ℝ)⁻¹ := by ring
    rw [h1]
    have : 0 ≤ (Z : ℝ)⁻¹ := inv_nonneg.mpr hZpos.le
    linarith

theorem sum_E1_le (a b Z K N : ℕ) :
    let P' := (Nat.primesLE Z).filter (fun p => ¬ p ∣ a)
    ∑ t ∈ range N, ∑ p ∈ P', ∑ k ∈ Icc 2 K, (if p ^ k ∣ a * t + b then (1 : ℝ) else 0) ≤
      (N : ℝ) + (Z : ℝ) * (K : ℝ) := by
  intro P'
  have hSub : P' ⊆ Icc 2 Z := by
    intro p hp
    rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter, mem_Icc] at hp
    rw [mem_Icc]
    exact ⟨hp.1.2.two_le, hp.1.1.2⟩
  rw [sum_comm]
  calc ∑ p ∈ P', ∑ t ∈ range N, ∑ k ∈ Icc 2 K, (if p ^ k ∣ a * t + b then (1 : ℝ) else 0)
      = ∑ p ∈ P', ∑ k ∈ Icc 2 K, ∑ t ∈ range N, (if p ^ k ∣ a * t + b then (1 : ℝ) else 0) := by
          refine sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ p ∈ P', ((N : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))⁻¹ + (K : ℝ)) := by
          refine sum_le_sum fun p hp => ?_
          have hp' := hp
          rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp'
          have hpp : p.Prime := hp'.1.2
          have hnd : ¬ p ∣ a := hp'.2
          have hcop_ap : Nat.Coprime a p := (hpp.coprime_iff_not_dvd.mpr hnd).symm
          calc ∑ k ∈ Icc 2 K, ∑ t ∈ range N, (if p ^ k ∣ a * t + b then (1 : ℝ) else 0)
              = ∑ k ∈ Icc 2 K, (((range N).filter (fun t => p ^ k ∣ a * t + b)).card : ℝ) := by
                  refine sum_congr rfl fun k _ => ?_
                  rw [card_filter, Nat.cast_sum]
                  refine sum_congr rfl fun t _ => by split_ifs <;> simp
            _ ≤ ∑ k ∈ Icc 2 K, ((N : ℝ) / ((p : ℝ) ^ k) + 1) := by
                  refine sum_le_sum fun k _ => ?_
                  have hpkpos : 0 < p ^ k := pow_pos hpp.pos k
                  have hcopk : Nat.Coprime a (p ^ k) := hcop_ap.pow_right k
                  simpa [Nat.cast_pow] using ap_div_card_real_le a b (p ^ k) N hpkpos hcopk
            _ = (N : ℝ) * (∑ k ∈ Icc 2 K, ((p : ℝ) ^ k)⁻¹) + ((Icc 2 K).card : ℝ) := by
                  simp only [div_eq_mul_inv, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
            _ ≤ (N : ℝ) * ((p : ℝ) * ((p : ℝ) - 1))⁻¹ + (K : ℝ) := by
                  gcongr
                  · exact sum_inv_pow_Icc_two p K hpp.two_le
                  · rw [Nat.card_Icc]
                    exact_mod_cast (by omega : K + 1 - 2 ≤ K)
    _ = (N : ℝ) * (∑ p ∈ P', ((p : ℝ) * ((p : ℝ) - 1))⁻¹) + (P'.card : ℝ) * (K : ℝ) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * 1 + (Z : ℝ) * (K : ℝ) := by
          gcongr
          · calc ∑ p ∈ P', ((p : ℝ) * ((p : ℝ) - 1))⁻¹
                ≤ ∑ p ∈ Icc 2 Z, ((p : ℝ) * ((p : ℝ) - 1))⁻¹ := by
                    refine sum_le_sum_of_subset_of_nonneg hSub fun p hp _ => ?_
                    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
                    have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
                    positivity
              _ ≤ 1 := sum_inv_mul_sub_one_Icc_two Z
          · have hPZ : P'.card ≤ Z := by
              calc P'.card ≤ (Icc 2 Z).card := card_le_card hSub
                _ ≤ Z := by rw [Nat.card_Icc]; omega
            exact_mod_cast hPZ
    _ = (N : ℝ) + (Z : ℝ) * (K : ℝ) := by ring

theorem list_prod_filter_dvd (L : List ℕ) (f : ℕ → Bool) :
    (L.filter f).prod ∣ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hfx : f x = true
    · simp only [List.filter_cons, hfx, ↓reduceIte, List.prod_cons]
      exact mul_dvd_mul_left x ih
    · have hfx' : f x = false := Bool.eq_false_iff.mpr hfx
      simp only [List.filter_cons, hfx', List.prod_cons]
      exact dvd_mul_of_dvd_right ih x

theorem pow_length_le_prod (L : List ℕ) (c : ℕ) (hc : ∀ p ∈ L, c ≤ p) :
    c ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (hc x (by simp)) (ih fun y hy => hc y (by simp [hy]))

theorem E2_le_two (a b N t : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hN : (a + b + 2) ^ 2 ≤ N) (ht : t < N) :
    let Z := Nat.sqrt N
    let n := a * t + b
    ((n.primeFactorsList.filter (fun p => decide (Z < p))).length : ℝ) ≤ 2 := by
  intro Z n
  have hnpos : 0 < n := by positivity
  have hNpos : 1 ≤ N := by nlinarith
  have hZlt : N < (Z + 1) ^ 2 := Nat.lt_succ_sqrt' N
  have hZab : a + b + 2 ≤ Z := (Nat.le_sqrt).mpr (by simpa [sq] using hN)
  have hN3 : n < (Z + 1) ^ 3 := by
    have h1 : n ≤ a * N + b := Nat.add_le_add_right (Nat.mul_le_mul_left a ht.le) b
    have h2 : a * N + b ≤ (a + b) * N := by nlinarith
    have h3 : (a + b) * N < (Z + 1) * N := Nat.mul_lt_mul_of_pos_right (by omega) hNpos
    have h4 : (Z + 1) * N < (Z + 1) * (Z + 1) ^ 2 :=
      Nat.mul_lt_mul_of_pos_left hZlt (by omega)
    calc n < (Z + 1) * (Z + 1) ^ 2 := by omega
      _ = (Z + 1) ^ 3 := by ring
  let L2 := n.primeFactorsList.filter (fun p => decide (Z < p))
  have hpow : (Z + 1) ^ L2.length ≤ n := by
    calc (Z + 1) ^ L2.length
        ≤ L2.prod := pow_length_le_prod L2 (Z + 1) fun p hp => by
            rw [List.mem_filter] at hp
            exact of_decide_eq_true hp.2
      _ ≤ n.primeFactorsList.prod := Nat.le_of_dvd (by
            rw [Nat.prod_primeFactorsList hnpos.ne']; exact hnpos) (list_prod_filter_dvd _ _)
      _ = n := Nat.prod_primeFactorsList hnpos.ne'
  have hlt3 : L2.length < 3 := by
    by_contra! hge
    have : (Z + 1) ^ 3 ≤ (Z + 1) ^ L2.length := Nat.pow_le_pow_right (by omega) hge
    omega
  exact_mod_cast (by omega : L2.length ≤ 2)

theorem sum_S_ge_le (a b Z N : ℕ) :
    let P' := (Nat.primesLE Z).filter (fun p => ¬ p ∣ a)
    let S := fun t => ∑ p ∈ P', (if p ∣ a * t + b then (1 : ℝ) else 0)
    let M := ∑ p ∈ P', (p : ℝ)⁻¹
    (N : ℝ) * M - (Z : ℝ) ≤ ∑ t ∈ range N, S t ∧
      ∑ t ∈ range N, S t ≤ (N : ℝ) * M + (Z : ℝ) := by
  intro P' S M
  have hSub : P' ⊆ Icc 1 Z := by
    intro p hp
    rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp
    exact hp.1.1
  have hPcard : (P'.card : ℝ) ≤ (Z : ℝ) := by
    calc (P'.card : ℝ) ≤ ((Icc 1 Z).card : ℝ) := by exact_mod_cast card_le_card hSub
      _ = (Z : ℝ) := by rw [Nat.card_Icc]; simp
  have hSwap : ∑ t ∈ range N, S t =
      ∑ p ∈ P', (((range N).filter (fun t => p ∣ a * t + b)).card : ℝ) := by
    dsimp only [S]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun t _ => by split_ifs <;> simp
  rw [hSwap]
  constructor
  · calc (N : ℝ) * M - (Z : ℝ)
        ≤ (N : ℝ) * M - (P'.card : ℝ) := by linarith
      _ = ∑ p ∈ P', ((N : ℝ) / (p : ℝ) - 1) := by
            dsimp only [M]
            simp only [div_eq_mul_inv, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ p ∈ P', (((range N).filter (fun t => p ∣ a * t + b)).card : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp
            exact ap_div_card_real_ge a b p N hp.1.2.pos (hp.1.2.coprime_iff_not_dvd.mpr hp.2).symm
  · calc ∑ p ∈ P', (((range N).filter (fun t => p ∣ a * t + b)).card : ℝ)
        ≤ ∑ p ∈ P', ((N : ℝ) / (p : ℝ) + 1) := by
            refine sum_le_sum fun p hp => ?_
            rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp
            exact ap_div_card_real_le a b p N hp.1.2.pos (hp.1.2.coprime_iff_not_dvd.mpr hp.2).symm
      _ = (N : ℝ) * M + (P'.card : ℝ) := by
            dsimp only [M]
            simp only [div_eq_mul_inv, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (N : ℝ) * M + (Z : ℝ) := by linarith

theorem sum_S_sq_le (a b Z N : ℕ) :
    let P' := (Nat.primesLE Z).filter (fun p => ¬ p ∣ a)
    let S := fun t => ∑ p ∈ P', (if p ∣ a * t + b then (1 : ℝ) else 0)
    let M := ∑ p ∈ P', (p : ℝ)⁻¹
    ∑ t ∈ range N, (S t) ^ 2 ≤ (N : ℝ) * M ^ 2 + (N : ℝ) * M + (Z : ℝ) ^ 2 + (Z : ℝ) := by
  intro P' S M
  have hSub : P' ⊆ Icc 1 Z := by
    intro p hp
    rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp
    exact hp.1.1
  have hPcard : (P'.card : ℝ) ≤ (Z : ℝ) := by
    calc (P'.card : ℝ) ≤ ((Icc 1 Z).card : ℝ) := by exact_mod_cast card_le_card hSub
      _ = (Z : ℝ) := by rw [Nat.card_Icc]; simp
  have hExp : ∀ t : ℕ, (S t) ^ 2 =
      (∑ p ∈ P', (if p ∣ a * t + b then (1 : ℝ) else 0)) +
      (∑ p ∈ P', ∑ q ∈ P', if p = q then (0 : ℝ) else if p * q ∣ a * t + b then 1 else 0) := by
    intro t
    dsimp only [S]
    rw [sq, sum_mul_sum]
    have hPoint : ∀ p ∈ P', ∀ q ∈ P',
        (if p ∣ a * t + b then (1 : ℝ) else 0) * (if q ∣ a * t + b then (1 : ℝ) else 0) =
          (if p = q then if p ∣ a * t + b then (1 : ℝ) else 0 else 0) +
          (if p = q then 0 else if p * q ∣ a * t + b then 1 else 0) := by
      intro p hp q hq
      rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp hq
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, add_zero]
        split_ifs <;> simp
      · have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp.1.2 hq.1.2).mpr hpq
        have hdvd_iff : p ∣ a * t + b ∧ q ∣ a * t + b ↔ p * q ∣ a * t + b :=
          ⟨fun ⟨h1, h2⟩ => hcop_pq.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
        simp only [hpq, ↓reduceIte, zero_add]
        by_cases hpd : p ∣ a * t + b <;> by_cases hqd : q ∣ a * t + b
        · have hpqd : p * q ∣ a * t + b := hdvd_iff.mp ⟨hpd, hqd⟩
          simp [hpd, hqd, hpqd]
        · have nh : ¬ p * q ∣ a * t + b := fun h => hqd (hdvd_iff.mpr h).2
          simp [hpd, hqd, nh]
        · have nh : ¬ p * q ∣ a * t + b := fun h => hpd (hdvd_iff.mpr h).1
          simp [hpd, hqd, nh]
        · have nh : ¬ p * q ∣ a * t + b := fun h => hpd (hdvd_iff.mpr h).1
          simp [hpd, hqd, nh]
    rw [sum_congr rfl fun p hp => sum_congr rfl fun q hq => hPoint p hp q hq]
    rw [sum_congr rfl fun p _ => sum_add_distrib, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ rfl
    refine sum_congr rfl fun p hp => by simp [hp]
  calc ∑ t ∈ range N, (S t) ^ 2
      = (∑ t ∈ range N, S t) +
        ∑ p ∈ P', ∑ q ∈ P', ∑ t ∈ range N,
          (if p = q then (0 : ℝ) else if p * q ∣ a * t + b then 1 else 0) := by
            rw [sum_congr rfl fun t _ => hExp t, sum_add_distrib]
            refine congrArg₂ (· + ·) rfl ?_
            rw [sum_comm]
            refine sum_congr rfl fun p _ => sum_comm
    _ ≤ ((N : ℝ) * M + (Z : ℝ)) +
        ∑ p ∈ P', ∑ q ∈ P', ((N : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) := by
          refine add_le_add (sum_S_ge_le a b Z N).2 ?_
          refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
          by_cases hpq : p = q
          · simp only [hpq, ↓reduceIte, sum_const_zero]
            positivity
          · simp only [hpq, ↓reduceIte]
            rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp hq
            have hpp : p.Prime := hp.1.2
            have hqp : q.Prime := hq.1.2
            have hcop_a : Nat.Coprime a (p * q) :=
              (hpp.coprime_iff_not_dvd.mpr hp.2).symm.mul_right (hqp.coprime_iff_not_dvd.mpr hq.2).symm
            have hEq : ∑ t ∈ range N, (if p * q ∣ a * t + b then (1 : ℝ) else 0) =
                (((range N).filter (fun t => p * q ∣ a * t + b)).card : ℝ) := by
              rw [card_filter, Nat.cast_sum]
              refine sum_congr rfl fun t _ => by split_ifs <;> simp
            rw [hEq]
            simpa [Nat.cast_mul] using ap_div_card_real_le a b (p * q) N (mul_pos hpp.pos hqp.pos) hcop_a
    _ = ((N : ℝ) * M + (Z : ℝ)) + ((N : ℝ) * M ^ 2 + (P'.card : ℝ) ^ 2) := by
          refine congrArg₂ (· + ·) rfl ?_
          rw [sum_congr rfl fun p _ => sum_add_distrib, sum_add_distrib]
          have h1 : ∑ p ∈ P', ∑ q ∈ P', (N : ℝ) / ((p : ℝ) * (q : ℝ)) = (N : ℝ) * M ^ 2 := by
            dsimp only [M]
            rw [sq, sum_mul_sum, mul_sum]
            refine sum_congr rfl fun p _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun q _ => by rw [div_eq_mul_inv, mul_inv]
          have h2 : ∑ _p ∈ P', ∑ _q ∈ P', (1 : ℝ) = (P'.card : ℝ) ^ 2 := by
            simp [sq]
          rw [h1, h2]
    _ ≤ (N : ℝ) * M ^ 2 + (N : ℝ) * M + (Z : ℝ) ^ 2 + (Z : ℝ) := by
          have : (P'.card : ℝ) ^ 2 ≤ (Z : ℝ) ^ 2 := by gcongr
          linarith

theorem centered_second_moment_le (a b Z N : ℕ) :
    let P' := (Nat.primesLE Z).filter (fun p => ¬ p ∣ a)
    let S := fun t => ∑ p ∈ P', (if p ∣ a * t + b then (1 : ℝ) else 0)
    let M := ∑ p ∈ P', (p : ℝ)⁻¹
    ∑ t ∈ range N, (S t - M) ^ 2 ≤ (N : ℝ) * M + (Z : ℝ) ^ 2 + (2 * M + 1) * (Z : ℝ) := by
  intro P' S M
  have hM0 : 0 ≤ M := sum_nonneg fun p _ => by positivity
  have h1 := (sum_S_ge_le a b Z N).1
  have h2 := sum_S_sq_le a b Z N
  have hExp : ∑ t ∈ range N, (S t - M) ^ 2 =
      (∑ t ∈ range N, (S t) ^ 2) - 2 * M * (∑ t ∈ range N, S t) + (N : ℝ) * M ^ 2 := by
    calc ∑ t ∈ range N, (S t - M) ^ 2
        = ∑ t ∈ range N, ((S t) ^ 2 + (-(2 * M * S t) + M ^ 2)) :=
            sum_congr rfl fun t _ => by ring
      _ = (∑ t ∈ range N, (S t) ^ 2) + ∑ t ∈ range N, (-(2 * M * S t) + M ^ 2) := sum_add_distrib
      _ = (∑ t ∈ range N, (S t) ^ 2) + (-(2 * M * ∑ t ∈ range N, S t) + (N : ℝ) * M ^ 2) := by
            rw [sum_add_distrib, sum_neg_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      _ = (∑ t ∈ range N, (S t) ^ 2) - 2 * M * (∑ t ∈ range N, S t) + (N : ℝ) * M ^ 2 := by ring
  rw [hExp]
  nlinarith

theorem sum_P'_le_one_add_log (a Z N : ℕ) (hZN : Z ≤ N) (hZpos : 1 ≤ Z) :
    ∑ p ∈ (Nat.primesLE Z).filter (fun p => ¬ p ∣ a), (p : ℝ)⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  have hSub : (Nat.primesLE Z).filter (fun p => ¬ p ∣ a) ⊆ Icc 1 Z := by
    intro p hp
    rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp
    exact hp.1.1
  calc ∑ p ∈ (Nat.primesLE Z).filter (fun p => ¬ p ∣ a), (p : ℝ)⁻¹
      ≤ ∑ k ∈ Icc 1 Z, (k : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by positivity
    _ = (harmonic Z : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ 1 + Real.log (Z : ℝ) := harmonic_le_one_add_log Z
    _ ≤ 1 + Real.log (N : ℝ) := by
          gcongr

theorem centered_second_moment_nice (a b N : ℕ) (hN : 15000 ≤ N) :
    let Z := Nat.sqrt N
    let P' := (Nat.primesLE Z).filter (fun p => ¬ p ∣ a)
    let S := fun t => ∑ p ∈ P', (if p ∣ a * t + b then (1 : ℝ) else 0)
    let M := ∑ p ∈ P', (p : ℝ)⁻¹
    ∑ t ∈ range N, (S t - M) ^ 2 ≤ (N : ℝ) * (M + 2) := by
  intro Z P' S M
  have hZpos : 1 ≤ Z := (Nat.le_sqrt).mpr (by omega)
  have hZN : Z ≤ N := Nat.sqrt_le_self N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hM : M ≤ 1 + Real.log (N : ℝ) := sum_P'_le_one_add_log a Z N hZN hZpos
  have hLog : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div hNpos.le (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hZsq : (Z : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have hZle : (Z : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have : (Z : ℝ) ≤ Real.sqrt (N : ℝ) := (Real.le_sqrt (by positivity) hNpos.le).mpr hZsq
    simpa [Real.sqrt_eq_rpow] using this
  let u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hu11 : (11 : ℝ) ≤ u := by
    have h1 : (11 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) := by
      have : (14641 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 14641 ≤ N)
      norm_num at this ⊢
      exact this
    have hu4 : u ^ (4 : ℝ) = (N : ℝ) := by
      dsimp only [u]
      rw [← Real.rpow_mul hNpos.le]
      norm_num
    rw [← hu4] at h1
    exact (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)).mp h1
  have hu2 : u ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hu4 : u ^ 4 = (N : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hErr : (Z : ℝ) ^ 2 + (2 * M + 1) * (Z : ℝ) ≤ 2 * (N : ℝ) := by
    have hM2 : 2 * M + 1 ≤ 3 + 8 * u := by linarith
    have h1 : (2 * M + 1) * (Z : ℝ) ≤ (3 + 8 * u) * u ^ 2 := by
      rw [hu2]
      exact mul_le_mul hM2 hZle (by positivity) (by positivity)
    have h2 : (3 + 8 * u) * u ^ 2 ≤ u ^ 4 := by
      have : u ^ 2 * (u - 9) ≥ 0 := by nlinarith
      nlinarith
    linarith
  have hBase := centered_second_moment_le a b Z N
  linarith

theorem h1_of_mertens (hMertens : ∃ C₃ ≥ 0, ∀ m ≥ 2,
    |∑ p ∈ Nat.primesLE m, (p : ℝ)⁻¹ - Real.log (Real.log m)| ≤ C₃) :
    ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (∑ t ∈ range N, |((a * t + b).primeFactorsList.length : ℝ) - Real.log (Real.log N)|) ≤
          N * (2 * (1 + Real.sqrt (Real.log (Real.log N)))) := by
  intro a b ha hb hcop
  rcases hMertens with ⟨C₃, hC₃, hMert⟩
  let C_M : ℝ := C₃ + (a : ℝ) + Real.log 4
  have hCM : 0 ≤ C_M := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  let C₀ : ℝ := Real.sqrt (C_M + 2) + C_M + 4
  have hC₀ : 0 ≤ C₀ := by positivity
  let N₀ : ℕ := max (max 65536 ((a + b + 2) ^ 2)) (Nat.ceil (Real.exp (Real.exp (C₀ ^ 2))))
  refine ⟨N₀, fun N hN => ?_⟩
  have hN65 : 65536 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNab : (a + b + 2) ^ 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNC0 : Nat.ceil (Real.exp (Real.exp (C₀ ^ 2))) ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let Z : ℕ := Nat.sqrt N
  let K : ℕ := Nat.log 2 (a * N + b)
  let P' := (Nat.primesLE Z).filter (fun p => ¬ p ∣ a)
  let S := fun t => ∑ p ∈ P', (if p ∣ a * t + b then (1 : ℝ) else 0)
  let E₁ := fun t => ∑ p ∈ P', ∑ k ∈ Icc 2 K, (if p ^ k ∣ a * t + b then (1 : ℝ) else 0)
  let E₂ := fun t => (((a * t + b).primeFactorsList.filter (fun p => decide (Z < p))).length : ℝ)
  let M := ∑ p ∈ P', (p : ℝ)⁻¹
  let L := Real.log (Real.log N)
  have hZ10 : 10 ≤ Z := (Nat.le_sqrt).mpr (by omega)
  have hK1 : 1 ≤ K := by
    apply Nat.le_log_of_pow_le (by norm_num)
    nlinarith
  have haNb_lt : a * N + b < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hMertZ : |∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹ - Real.log (Real.log Z)| ≤ C₃ :=
    hMert Z (by omega)
  have hDiffP : |∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹ - M| ≤ (a : ℝ) := by
    have hEq : ∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹ - M =
        ∑ p ∈ (Nat.primesLE Z).filter (fun p => p ∣ a), (p : ℝ)⁻¹ := by
      dsimp only [M, P']
      have hSplit := sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => ¬ p ∣ a) (fun p => (p : ℝ)⁻¹)
      have hNotNot : (Nat.primesLE Z).filter (fun p => ¬ ¬ p ∣ a) =
          (Nat.primesLE Z).filter (fun p => p ∣ a) := by
        ext p; simp
      rw [hNotNot] at hSplit
      linarith
    rw [hEq]
    have hNonneg : 0 ≤ ∑ p ∈ (Nat.primesLE Z).filter (fun p => p ∣ a), (p : ℝ)⁻¹ :=
      sum_nonneg fun _ _ => by positivity
    rw [abs_of_nonneg hNonneg]
    have hSub_a : (Nat.primesLE Z).filter (fun p => p ∣ a) ⊆ Icc 1 a := by
      intro p hp
      rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp
      rw [mem_Icc]
      exact ⟨hp.1.2.one_le, Nat.le_of_dvd ha hp.2⟩
    calc ∑ p ∈ (Nat.primesLE Z).filter (fun p => p ∣ a), (p : ℝ)⁻¹
        ≤ ∑ p ∈ (Nat.primesLE Z).filter (fun p => p ∣ a), (1 : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            rw [mem_filter, Nat.primesLE_eq_filter_Icc_one, mem_filter] at hp
            have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.2.one_le
            exact inv_le_one_of_one_le₀ this
      _ = (((Nat.primesLE Z).filter (fun p => p ∣ a)).card : ℝ) := by simp
      _ ≤ ((Icc 1 a).card : ℝ) := by exact_mod_cast card_le_card hSub_a
      _ = (a : ℝ) := by rw [Nat.card_Icc]; simp
  have hDiffLog : |Real.log (Real.log Z) - L| ≤ Real.log 4 := by
    have hZ2 : (2 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 2 < Z)
    have hZposR : (0 : ℝ) < (Z : ℝ) := by linarith
    have hLogZpos : 0 < Real.log (Z : ℝ) := Real.log_pos (by linarith)
    have hLog2lt : Real.log 2 < Real.log (Z : ℝ) := Real.log_lt_log (by norm_num) hZ2
    have hZN : (Z : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le_self N
    have hLogLe : Real.log (Z : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hZposR hZN
    have hLogLogLe : Real.log (Real.log (Z : ℝ)) ≤ L := Real.log_le_log hLogZpos hLogLe
    have hNlt : (N : ℝ) < (2 * (Z : ℝ)) ^ 2 := by
      have h1 : (N : ℝ) < ((Z : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' N
      have h2 : (Z : ℝ) + 1 ≤ 2 * (Z : ℝ) := by linarith
      nlinarith
    have hLogUp : Real.log (N : ℝ) ≤ 4 * Real.log (Z : ℝ) := by
      have h1 : Real.log (N : ℝ) ≤ Real.log ((2 * (Z : ℝ)) ^ 2) :=
        Real.log_le_log hNpos hNlt.le
      rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hZposR.ne'] at h1
      linarith
    have hLogLogUp : L ≤ Real.log 4 + Real.log (Real.log (Z : ℝ)) := by
      have h1 : L ≤ Real.log (4 * Real.log (Z : ℝ)) := Real.log_le_log (by linarith) hLogUp
      rw [Real.log_mul (by norm_num) hLogZpos.ne'] at h1
      exact h1
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hML : |M - L| ≤ C_M := by
    have hTri := abs_add_le (M - ∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹)
      ((∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹ - Real.log (Real.log Z)) + (Real.log (Real.log Z) - L))
    have hTri2 := abs_add_le (∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹ - Real.log (Real.log Z))
      (Real.log (Real.log Z) - L)
    rw [abs_sub_comm M] at hTri
    have hEq : M - L = (M - ∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹) +
        ((∑ p ∈ Nat.primesLE Z, (p : ℝ)⁻¹ - Real.log (Real.log Z)) + (Real.log (Real.log Z) - L)) := by ring
    rw [hEq]
    dsimp only [C_M]
    linarith
  have hZK_le_N : (Z : ℝ) * (K : ℝ) ≤ (N : ℝ) := by
    have hZsq : (Z : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
    have hZle : (Z : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have : (Z : ℝ) ≤ Real.sqrt (N : ℝ) := (Real.le_sqrt (by positivity) hNpos.le).mpr hZsq
      simpa [Real.sqrt_eq_rpow] using this
    have hKle : (K : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      have h2K : (2 : ℝ) ^ K ≤ (N : ℝ) ^ 2 := by
        have h1 : 2 ^ K ≤ a * N + b := Nat.pow_log_le_self 2 (by positivity)
        have h2 : a + b ≤ N := by nlinarith
        have h3 : a * N + b ≤ N ^ 2 := by nlinarith
        exact_mod_cast le_trans h1 h3
      have hLog2K : (K : ℝ) * Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
        have h1 : Real.log ((2 : ℝ) ^ K) ≤ Real.log ((N : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) h2K
        rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at h1
      have hLog2gt : (1 : ℝ) / 2 < Real.log 2 := by
        have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hlog : 1 < Real.log 4 := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) hexp
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h4, Real.log_pow, Nat.cast_ofNat] at hlog
        linarith
      have hLogN : Real.log (N : ℝ) ≤ 4 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have := Real.log_le_rpow_div hNpos.le (by norm_num : (0 : ℝ) < 1 / 4)
        linarith
      have h16 : (16 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (16 : ℝ) ^ (4 : ℝ) ≤ (N : ℝ) := by
          have : (65536 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN65
          norm_num at this ⊢
          exact this
        have h2 : ((N : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_mul hNpos.le]; norm_num
        rw [← h2] at h1
        exact (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)).mp h1
      have hK16 : (K : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 4) := by nlinarith
      have h16N : 16 * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
        gcongr
      have hHalf : (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hNpos]
        norm_num
      linarith
    calc (Z : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul hZle hKle (by positivity) (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hSumE1 : ∑ t ∈ range N, E₁ t ≤ 2 * (N : ℝ) := by
    have := sum_E1_le a b Z K N
    linarith
  have hPointwise : ∀ t ∈ range N,
      |((a * t + b).primeFactorsList.length : ℝ) - L| ≤ |S t - M| + C_M + E₁ t + 2 := by
    intro t ht
    have htN : t < N := mem_range.mp ht
    have hDec := primeFactorsList_length_decomp a b Z K N t ha hb hcop hK1 htN haNb_lt
    dsimp only at hDec
    have hE1_nonneg : 0 ≤ E₁ t := by
      dsimp only [E₁]
      refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hE2_nonneg : 0 ≤ E₂ t := by positivity
    have hE2_le : E₂ t ≤ 2 := E2_le_two a b N t ha hb hNab htN
    have hEq : ((a * t + b).primeFactorsList.length : ℝ) - L =
        (S t - M) + (M - L) + (E₁ t + E₂ t) := by
      dsimp only [S, E₁, E₂]
      linarith
    rw [hEq]
    have hTri1 := abs_add_le ((S t - M) + (M - L)) (E₁ t + E₂ t)
    have hTri2 := abs_add_le (S t - M) (M - L)
    rw [abs_of_nonneg (add_nonneg hE1_nonneg hE2_nonneg)] at hTri1
    linarith [abs_le.mp hML]
  have hSumPoint : ∑ t ∈ range N, |((a * t + b).primeFactorsList.length : ℝ) - L| ≤
      (∑ t ∈ range N, |S t - M|) + (N : ℝ) * (C_M + 4) := by
    calc ∑ t ∈ range N, |((a * t + b).primeFactorsList.length : ℝ) - L|
        ≤ ∑ t ∈ range N, (|S t - M| + (C_M + 2) + E₁ t) := by
            refine sum_le_sum fun t ht => ?_
            have := hPointwise t ht
            linarith
      _ = (∑ t ∈ range N, |S t - M|) + (N : ℝ) * (C_M + 2) + ∑ t ∈ range N, E₁ t := by
            rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      _ ≤ (∑ t ∈ range N, |S t - M|) + (N : ℝ) * (C_M + 4) := by linarith
  have hL_ge : C₀ ^ 2 ≤ L := by
    have h1 : Real.exp (Real.exp (C₀ ^ 2)) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp (Real.exp (C₀ ^ 2)))
      have hcast : ((Nat.ceil (Real.exp (Real.exp (C₀ ^ 2))) : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hNC0
      exact le_trans hceil hcast
    have h2 : Real.exp (C₀ ^ 2) ≤ Real.log (N : ℝ) := by
      rw [← Real.log_exp (Real.exp (C₀ ^ 2))]
      exact Real.log_le_log (Real.exp_pos _) h1
    rw [← Real.log_exp (C₀ ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) h2
  have hL0 : 0 ≤ L := le_trans (sq_nonneg C₀) hL_ge
  have hCS : ∑ t ∈ range N, |S t - M| ≤ (N : ℝ) * (Real.sqrt L + Real.sqrt (C_M + 2)) := by
    have hCauchy := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun t => |S t - M|)
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, sq_abs] at hCauchy
    have hMom : ∑ t ∈ range N, (S t - M) ^ 2 ≤ (N : ℝ) * (M + 2) :=
      centered_second_moment_nice a b N (by omega)
    have hM_le : M + 2 ≤ L + (C_M + 2) := by
      have := (abs_le.mp hML).2
      linarith
    have hSq : (∑ t ∈ range N, |S t - M|) ^ 2 ≤ ((N : ℝ) * Real.sqrt (L + (C_M + 2))) ^ 2 := by
      calc (∑ t ∈ range N, |S t - M|) ^ 2
          ≤ (N : ℝ) * ∑ t ∈ range N, (S t - M) ^ 2 := hCauchy
        _ ≤ (N : ℝ) * ((N : ℝ) * (M + 2)) := by gcongr
        _ ≤ (N : ℝ) * ((N : ℝ) * (L + (C_M + 2))) := by gcongr
        _ = (N : ℝ) ^ 2 * (L + (C_M + 2)) := by ring
        _ = ((N : ℝ) * Real.sqrt (L + (C_M + 2))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hSqrt1 : ∑ t ∈ range N, |S t - M| ≤ (N : ℝ) * Real.sqrt (L + (C_M + 2)) :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hSq
    have hSqrt2 : Real.sqrt (L + (C_M + 2)) ≤ Real.sqrt L + Real.sqrt (C_M + 2) := by
      have hsq : L + (C_M + 2) ≤ (Real.sqrt L + Real.sqrt (C_M + 2)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hL0, Real.sq_sqrt (by linarith)]
        have : 0 ≤ 2 * Real.sqrt L * Real.sqrt (C_M + 2) := by positivity
        linarith
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
    calc ∑ t ∈ range N, |S t - M| ≤ (N : ℝ) * Real.sqrt (L + (C_M + 2)) := hSqrt1
      _ ≤ (N : ℝ) * (Real.sqrt L + Real.sqrt (C_M + 2)) := by gcongr
  have hC₀_le : C₀ ≤ Real.sqrt L := (Real.le_sqrt hC₀ hL0).mpr hL_ge
  calc ∑ t ∈ range N, |((a * t + b).primeFactorsList.length : ℝ) - L|
      ≤ (N : ℝ) * (Real.sqrt L + Real.sqrt (C_M + 2)) + (N : ℝ) * (C_M + 4) := by linarith
    _ = (N : ℝ) * (Real.sqrt L + C₀) := by dsimp only [C₀]; ring
    _ ≤ (N : ℝ) * (2 * (1 + Real.sqrt L)) := by gcongr; linarith

end CountingAndMoments

end A369228H1

theorem OMA.solution : OMA.R_oeis_a369228_R1_H2_R1.H1 :=
  A369228H1.h1_of_mertens A369228H1.mertens_second
