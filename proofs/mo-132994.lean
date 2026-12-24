import OMAStatements.S_mo_132994
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_132994

lemma lift_swap (k D : ℕ) (χ : ℕ → ℂ) (a : ℕ → ℂ) (n : ℕ) :
    liftCoeff k D χ a n = ∑ e ∈ n.divisors,
      a (e ^ 2 * D) * (χ (n / e) * ((n / e : ℕ) : ℂ) ^ (k - 1)) := by
  unfold liftCoeff
  rw [← Nat.sum_divisorsAntidiagonal (fun x y => χ x * (x : ℂ) ^ (k - 1) * a (y ^ 2 * D)),
    ← Nat.sum_divisorsAntidiagonal' (fun x y => a (y ^ 2 * D) * (χ x * (x : ℂ) ^ (k - 1)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma filter_dvd (p n : ℕ) (hp : p ≠ 0) :
    (p * n).divisors.filter (fun e => p ∣ e) = n.divisors.image (fun e => p * e) := by
  ext e
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hd, hpn⟩, ⟨e', rfl⟩⟩
    refine ⟨e', ⟨(Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hp)).mp hd, ?_⟩, rfl⟩
    intro h; exact hpn (by simp [h])
  · rintro ⟨e', ⟨hd, hn⟩, rfl⟩
    exact ⟨⟨Nat.mul_dvd_mul_left p hd, mul_ne_zero hp hn⟩, dvd_mul_right _ _⟩

lemma filter_ndvd (p n : ℕ) (hp : p.Prime) :
    (p * n).divisors.filter (fun e => ¬ p ∣ e) = n.divisors.filter (fun e => ¬ p ∣ e) := by
  ext e
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hpn⟩, h⟩
    have hc : Nat.Coprime e p := ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm
    exact ⟨⟨hc.dvd_of_dvd_mul_left hd, fun h0 => hpn (by simp [h0])⟩, h⟩
  · rintro ⟨⟨hd, hn⟩, h⟩
    exact ⟨⟨Dvd.dvd.mul_left hd p, mul_ne_zero hp.ne_zero hn⟩, h⟩

lemma hecke (k D : ℕ) (χ : ℕ → ℂ) (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (a : ℕ → ℂ) (p : ℕ) (hp : p.Prime) (ev : ℂ)
    (h : ∀ m : ℕ, m ≠ 0 →
        a (p ^ 2 * m ^ 2 * D) +
          (if p ∣ m then 0 else χ p * (p : ℂ) ^ (k - 1) * a (m ^ 2 * D)) +
          (if p ∣ m then (p : ℂ) ^ (2 * k - 1) * a ((m / p) ^ 2 * D) else 0) =
        ev * a (m ^ 2 * D))
    (n : ℕ) (hn : n ≠ 0) :
    liftCoeff k D χ a (p * n) +
      (if p ∣ n then (p : ℂ) ^ (2 * k - 1) * liftCoeff k D χ a (n / p) else 0) =
    ev * liftCoeff k D χ a n := by
  set F : ℕ → ℂ := fun d => χ d * (d : ℂ) ^ (k - 1) with hF
  set B : ℕ → ℂ := fun e => a (e ^ 2 * D) with hB
  set P : ℂ := (p : ℂ) ^ (2 * k - 1) with hP
  have hFm : ∀ x y : ℕ, F (x * y) = F x * F y := by
    intro x y; simp only [hF, hmul]; push_cast; ring
  have hc : ∀ m, liftCoeff k D χ a m = ∑ e ∈ m.divisors, B e * F (m / e) := fun m => lift_swap k D χ a m
  set T1 := ∑ e ∈ n.divisors, (if p ∣ e then 0 else B e * F (n / e)) with hT1
  set T2 := ∑ e ∈ n.divisors, (if p ∣ e then B (e / p) * F (n / e) else 0) with hT2
  have hA : liftCoeff k D χ a (p * n) = ∑ e ∈ n.divisors, B (p * e) * F (n / e) + F p * T1 := by
    rw [hc, ← Finset.sum_filter_add_sum_filter_not _ (fun e => p ∣ e), filter_dvd p n hp.ne_zero,
      Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp.pos hxy),
      filter_ndvd p n hp, Finset.sum_filter, hT1, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Nat.mul_div_mul_left _ _ hp.pos]
    · refine Finset.sum_congr rfl fun e he => ?_
      split_ifs
      · ring
      · rw [Nat.mul_div_assoc _ (Nat.dvd_of_mem_divisors he), hFm]; ring
  have hBsum : ∑ e ∈ n.divisors, B (p * e) * F (n / e) =
      ev * liftCoeff k D χ a n - F p * T1 - P * T2 := by
    have : ∀ e ∈ n.divisors, B (p * e) * F (n / e) =
        ev * (B e * F (n / e)) - F p * (if p ∣ e then 0 else B e * F (n / e)) -
          P * (if p ∣ e then B (e / p) * F (n / e) else 0) := by
      intro e he
      have he0 : e ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors he)
      have h1 := h e he0
      have h2 : B (p * e) = a (p ^ 2 * e ^ 2 * D) := by simp only [hB]; ring_nf
      rw [h2]
      simp only [hB, hF, hP] at h1 ⊢
      split_ifs at h1 ⊢ <;> linear_combination (χ (n / e) * ((n / e : ℕ) : ℂ) ^ (k - 1)) * h1
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hc]
  have hC : (if p ∣ n then P * liftCoeff k D χ a (n / p) else 0) = P * T2 := by
    split_ifs with hpn
    · obtain ⟨m, rfl⟩ := hpn
      rw [Nat.mul_div_cancel_left _ hp.pos, hT2, ← Finset.sum_filter, filter_dvd p m hp.ne_zero,
        Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp.pos hxy), hc]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Nat.mul_div_mul_left _ _ hp.pos, Nat.mul_div_cancel_left _ hp.pos]
    · rw [hT2, Finset.sum_eq_zero, mul_zero]
      intro e he
      rw [if_neg]
      intro hpe
      exact hpn (hpe.trans (Nat.dvd_of_mem_divisors he))
  rw [hA, hBsum, hC]
  ring

lemma coeff_bound (k D : ℕ) (hk : 1 ≤ k) (χ : ℕ → ℂ) (hχ : ∀ d, ‖χ d‖ ≤ 1)
    (a : ℕ → ℂ) (C : ℝ) (A : ℕ) (hC : 0 ≤ C) (ha : ∀ m : ℕ, ‖a m‖ ≤ C * ((m : ℝ) + 1) ^ A)
    (n : ℕ) (hn : n ≠ 0) :
    ‖liftCoeff k D χ a n‖ ≤ C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (k + 2 * A) := by
  unfold liftCoeff
  have hterm : ∀ d ∈ n.divisors, ‖χ d * (d : ℂ) ^ (k - 1) * a ((n / d) ^ 2 * D)‖ ≤
      (n : ℝ) ^ (k - 1) * (C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (2 * A)) := by
    intro d hd
    have hdn : d ≤ n := Nat.divisor_le hd
    have h1 : ((n / d) ^ 2 * D + 1 : ℕ) ≤ (D + 1) * n ^ 2 := by
      have : n / d ≤ n := Nat.div_le_self n d
      have : (n / d) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left this 2
      have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hn)
      nlinarith
    have h2 : (((n / d) ^ 2 * D : ℕ) : ℝ) + 1 ≤ ((D : ℝ) + 1) * (n : ℝ) ^ 2 := by
      exact_mod_cast h1
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have h3 : ‖a ((n / d) ^ 2 * D)‖ ≤ C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (2 * A) := by
      calc ‖a ((n / d) ^ 2 * D)‖ ≤ C * ((((n / d) ^ 2 * D : ℕ) : ℝ) + 1) ^ A := ha _
        _ ≤ C * (((D : ℝ) + 1) * (n : ℝ) ^ 2) ^ A := by
          gcongr
        _ = C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (2 * A) := by rw [mul_pow, ← pow_mul]; ring
    have h4 : (d : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (k - 1) := by
      gcongr
    calc ‖χ d‖ * (d : ℝ) ^ (k - 1) * ‖a ((n / d) ^ 2 * D)‖
        ≤ 1 * (n : ℝ) ^ (k - 1) * (C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (2 * A)) := by
          gcongr
          exact hχ d
      _ = _ := by ring
  calc _ ≤ ∑ d ∈ n.divisors, ‖χ d * (d : ℂ) ^ (k - 1) * a ((n / d) ^ 2 * D)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ n.divisors, (n : ℝ) ^ (k - 1) * (C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (2 * A)) :=
        Finset.sum_le_sum hterm
    _ = (n.divisors.card : ℝ) * ((n : ℝ) ^ (k - 1) * (C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (2 * A))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((n : ℝ) ^ (k - 1) * (C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (2 * A))) := by
        gcongr
        exact_mod_cast Nat.card_divisors_le_self n
    _ = C * ((D : ℝ) + 1) ^ A * (n : ℝ) ^ (k + 2 * A) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring

lemma norm_exp_term (n : ℕ) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)‖ =
      Real.exp (-(2 * Real.pi * z.im) * ((n : ℝ) + 1)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma summable_part (k D : ℕ) (hk : 1 ≤ k) (χ : ℕ → ℂ) (hχ : ∀ d, ‖χ d‖ ≤ 1)
    (a : ℕ → ℂ) (C : ℝ) (A : ℕ) (hC : 0 ≤ C) (ha : ∀ m : ℕ, ‖a m‖ ≤ C * ((m : ℝ) + 1) ^ A)
    (z : ℂ) (hz : 0 < z.im) :
    Summable (fun n : ℕ ↦ ‖liftCoeff k D χ a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * z)‖) := by
  have hr : 0 < 2 * Real.pi * z.im := by positivity
  have hs := Real.summable_pow_mul_exp_neg_nat_mul (k + 2 * A) hr
  have hs' : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (k + 2 * A) *
      Real.exp (-(2 * Real.pi * z.im) * ((n : ℝ) + 1))) := by
    have := (summable_nat_add_iff 1).mpr hs
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (hs'.mul_left (C * ((D : ℝ) + 1) ^ A))
  rw [norm_mul, norm_exp_term]
  have := coeff_bound k D hk χ hχ a C A hC ha (n + 1) (Nat.succ_ne_zero n)
  push_cast at this
  calc _ ≤ C * ((D : ℝ) + 1) ^ A * ((n : ℝ) + 1) ^ (k + 2 * A) *
        Real.exp (-(2 * Real.pi * z.im) * ((n:ℝ) + 1)) := by gcongr
    _ = _ := by ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_132994.main := by
  intro k D hk hD χ hχ0 hχ1 hmul hχ L0 a C A hC ha
  have hsum := summable_part k D hk χ hχ a C A hC ha
  refine ⟨hsum, ?_, ?_, ?_, fun p hp ev h n hn => hecke k D χ hmul a p hp ev h n hn⟩
  · intro z
    unfold OMA.S_mo_132994.shimuraLift
    congr 1
    refine tsum_congr fun n => ?_
    congr 1
    rw [mul_add, Complex.exp_add]
    have : Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * 1) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨(n + 1 : ℕ), by push_cast; ring⟩
    rw [this, mul_one]
  · intro x
    have hb := hsum Complex.I (by simp)
    have h0 : Filter.Tendsto (fun y : ℝ => ∑' n : ℕ,
        OMA.S_mo_132994.liftCoeff k D χ a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)))
        Filter.atTop (nhds (∑' n : ℕ, (0 : ℂ))) := by
      refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_) ?_
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_mul, norm_exp_term]
        have hr : 0 < 2 * Real.pi * ((n : ℝ) + 1) := by positivity
        have : Filter.Tendsto (fun y : ℝ => Real.exp (-(2 * Real.pi * y) * ((n : ℝ) + 1)))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun y : ℝ => -(2 * Real.pi * ((n : ℝ) + 1)) * y)
              Filter.atTop Filter.atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
          have := Real.tendsto_exp_atBot.comp h1
          refine this.congr fun y => ?_
          simp only [Function.comp]
          ring_nf
        simpa using this.const_mul ‖OMA.S_mo_132994.liftCoeff k D χ a (n + 1)‖
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy n
        simp only [norm_mul, norm_exp_term]
        gcongr
        simpa using hy
    unfold OMA.S_mo_132994.shimuraLift
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℂ) * L0 * a 0)).add h0
  · intro s hs
    have hs1 : 2 * (A:ℝ) + 2 < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hs2 : (k:ℝ) + 1 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    set F : ℕ → ℂ := fun d => χ d * (d : ℂ) ^ (k - 1) with hF
    set G : ℕ → ℂ := fun m => a (m ^ 2 * D) with hG
    have hFs : LSeriesSummable F s := by
      refine LSeriesSummable_of_le_const_mul_rpow (x := (k:ℝ)) (by linarith) ⟨1, fun n hn => ?_⟩
      have : (n:ℝ) ^ ((k:ℝ) - 1) = (n:ℝ) ^ (k - 1) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast [Nat.cast_sub hk]; ring
      rw [this]
      simp only [hF, norm_mul, norm_pow, Complex.norm_natCast]
      calc ‖χ n‖ * (n:ℝ)^(k-1) ≤ 1 * (n:ℝ)^(k-1) := by gcongr; exact hχ n
        _ = _ := by ring
    have hGs : LSeriesSummable G s := by
      refine LSeriesSummable_of_le_const_mul_rpow (x := 2 * (A:ℝ) + 1) (by linarith)
        ⟨C * ((D:ℝ)+1)^A, fun n hn => ?_⟩
      have : (n:ℝ) ^ (2 * (A:ℝ) + 1 - 1) = (n:ℝ) ^ (2 * A) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [this]
      have h1 : (n ^ 2 * D + 1 : ℕ) ≤ (D + 1) * n ^ 2 := by
        have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hn)
        nlinarith
      have h2 : (((n ^ 2 * D : ℕ) : ℝ)) + 1 ≤ ((D : ℝ) + 1) * (n : ℝ) ^ 2 := by
        exact_mod_cast h1
      calc ‖G n‖ ≤ C * (((n ^ 2 * D : ℕ) : ℝ) + 1) ^ A := ha _
        _ ≤ C * (((D:ℝ)+1) * (n:ℝ)^2) ^ A := by gcongr
        _ = _ := by rw [mul_pow, ← pow_mul]; ring
    have hFG := hFs.convolution hGs
    have key : ∀ n : ℕ, LSeries.term (LSeries.convolution F G) s (n+1) =
        OMA.S_mo_132994.liftCoeff k D χ a (n+1) / ((n+1:ℕ):ℂ)^s := by
      intro n
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.convolution_def]
      congr 1
      exact Nat.sum_divisorsAntidiagonal (fun x y => F x * G y)
    have keyF : ∀ n : ℕ, LSeries.term F s (n+1) =
        χ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (k - 1) / ((n + 1 : ℕ) : ℂ) ^ s := by
      intro n
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
    have keyG : ∀ n : ℕ, LSeries.term G s (n+1) =
        a ((n + 1) ^ 2 * D) / ((n + 1 : ℕ) : ℂ) ^ s := by
      intro n
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
    have sFG := (summable_nat_add_iff 1).mpr hFG
    have sF := (summable_nat_add_iff 1).mpr hFs
    have sG := (summable_nat_add_iff 1).mpr hGs
    simp only [key] at sFG
    simp only [keyF] at sF
    simp only [keyG] at sG
    refine ⟨sFG.norm, sF.norm, sG.norm, ?_⟩
    have e1 := LSeries_convolution' hFs hGs
    simp only [LSeries] at e1
    rw [hFG.tsum_eq_zero_add, hFs.tsum_eq_zero_add, hGs.tsum_eq_zero_add] at e1
    simp only [LSeries.term_zero, zero_add, key, keyF, keyG] at e1
    exact e1
