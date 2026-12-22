import OMAReductions.R_arxiv_2509_07792_R1_H2_R1_H4_R1

namespace OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1

open Complex Filter Asymptotics Topology MeasureTheory

def H1 : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
    ‖2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
        cos (Real.pi * (5 / 4 - t * I) / 2) -
      (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I))‖ ≤
      C * t ^ (-(1 / 4) : ℝ)

def H2 : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ T : ℝ, 8 ≤ T →
    ‖(∫ t : ℝ in (2 : ℝ)..T, (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)) *
          (n : ℂ) ^ (-(5 / 4 - t * I)) * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) -
        (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0)‖ ≤
      C * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))

def H3 : Prop :=
  ∀ k m : ℕ, ∃ C : ℝ, ∀ T : ℝ, 8 ≤ T →
    Summable (fun n : ℕ => (1 + Real.log n) ^ k *
      ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))) ∧
    ∑' n : ℕ, (1 + Real.log n) ^ k *
      ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0)) ≤
      C * (T ^ (3 / 4 : ℝ) * Real.log T ^ m)

theorem logpow_le (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n →
    (1 + Real.log n) ^ k ≤ A * (n : ℝ) ^ (1 / 8 : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun n hn => ?_⟩
    rw [pow_zero, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set ε : ℝ := 1 / (8 * k) with hε
    have hε0 : 0 < ε := by positivity
    refine ⟨(1 + 1 / ε) ^ k, by positivity, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have h1 : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε0.le
    have h2 : Real.log n ≤ (n : ℝ) ^ ε / ε := Real.log_le_rpow_div hn0 hε0
    have h3 : 1 + Real.log n ≤ (1 + 1 / ε) * (n : ℝ) ^ ε := by
      have : (n : ℝ) ^ ε / ε = 1 / ε * (n : ℝ) ^ ε := by ring
      nlinarith
    have hl0 : 0 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
    calc (1 + Real.log n) ^ k ≤ ((1 + 1 / ε) * (n : ℝ) ^ ε) ^ k := pow_le_pow_left₀ hl0 h3 k
      _ = (1 + 1 / ε) ^ k * (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul hn0]
        congr 2
        rw [hε]
        field_simp

theorem summable_b {b : ℕ → ℂ} {C : ℝ} {k : ℕ} (hb : ∀ n : ℕ, ‖b n‖ ≤ C * (1 + Real.log n) ^ k)
    {s : ℂ} (hs : 9 / 8 < s.re) : LSeriesSummable b s := by
  obtain ⟨A, _, hA⟩ := logpow_le k
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 1)
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨C * A, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  calc ‖b n‖ ≤ C * (1 + Real.log n) ^ k := hb n
    _ ≤ C * (A * (n : ℝ) ^ (1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left (hA n hn1) hC
    _ = C * A * (n : ℝ) ^ ((9 / 8 : ℝ) - 1) := by
      rw [show (9 / 8 : ℝ) - 1 = 1 / 8 by norm_num]
      ring

theorem G_cont : Continuous (fun t : ℝ => 2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) *
    Gamma (5 / 4 - t * I) * cos (Real.pi * (5 / 4 - t * I) / 2)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hre : (0 : ℝ) < (5 / 4 - t * I : ℂ).re := by norm_num
  have hd := (OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.G_diff
    (fun w : ℂ => 2 * (2 * Real.pi : ℂ) ^ (-w) * Gamma w * cos (Real.pi * w / 2)) rfl).differentiableAt
    ((isOpen_lt continuous_const continuous_re).mem_nhds hre)
  exact hd.continuousAt.comp (f := fun t : ℝ => (5 / 4 - t * I : ℂ)) (by fun_prop)

theorem log_contAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun t : ℝ => Real.log (t / (2 * Real.pi))) t :=
  ContinuousAt.log (by fun_prop) (by positivity)

theorem M_contOn : ContinuousOn (fun t : ℝ => (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
    Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)))
    (Set.Ioi 0) := by
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  apply ContinuousAt.continuousWithinAt
  have hlog := log_contAt ht0
  have h1 : ContinuousAt (fun t : ℝ => (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuous_rpow_const (by norm_num)).continuousAt.comp
        (f := fun t : ℝ => t / (2 * Real.pi)) (by fun_prop))
  have h2 : ContinuousAt
      (fun t : ℝ => (((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ))) t :=
    Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_id.mul hlog).sub continuousAt_id).sub continuousAt_const)
  exact h1.mul (Complex.continuous_exp.continuousAt.comp ((h2.mul continuousAt_const).neg))

theorem L_contOn (m : ℕ) :
    ContinuousOn (fun t : ℝ => (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) (Set.Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  exact (Complex.continuous_ofReal.continuousAt.comp (log_contAt ht)).pow m

theorem cpow_cont (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun t : ℝ => (n : ℂ) ^ (-(5 / 4 - t * I))) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact Continuous.const_cpow (by fun_prop) (Or.inl hn0)

theorem term_cont (b : ℕ → ℂ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term b (5 / 4 - t * I) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [LSeries.term_zero]
    exact continuous_const
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have e : (fun t : ℝ => LSeries.term b (5 / 4 - t * I) n) =
        fun t : ℝ => b n / (n : ℂ) ^ (5 / 4 - t * I) := by
      funext t
      rw [LSeries.term_of_ne_zero (by omega)]
    rw [e]
    refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn0)) fun t => ?_
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)

theorem norm_cpow_n (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(5 / 4 - t * I))‖ = (n : ℝ) ^ (-(5 / 4) : ℝ) := by
  rw [norm_natCast_cpow_of_pos (by omega)]
  congr 1
  simp

theorem log_le_T {t T : ℝ} (ht : 2 ≤ t) (htT : t ≤ T) :
    ‖(Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤ 2 + Real.log T := by
  have h := OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.log_ratio_le ht
  have h2 : Real.log t ≤ Real.log T := Real.log_le_log (by linarith) htT
  linarith

theorem stir_err (Gt Mt : ℝ → ℂ) (C1 : ℝ)
    (hC1 : ∀ t : ℝ, 2 ≤ t → ‖Gt t - Mt t‖ ≤ C1 * t ^ (-(1 / 4) : ℝ)) (hC10 : 0 ≤ C1)
    (m n : ℕ) (hn : 1 ≤ n) {T : ℝ} (hT : 2 ≤ T) :
    ‖∫ t : ℝ in (2 : ℝ)..T, (Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m‖ ≤
      4 / 3 * C1 * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) := by
  have hlT : 0 ≤ 2 + Real.log T := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)]
  set c : ℝ := C1 * (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log T) ^ m with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ t ∈ Set.Ioc (2 : ℝ) T, ‖(Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ m‖ ≤ c * t ^ (-(1 / 4) : ℝ) := by
    intro t ht
    have ht2 : 2 ≤ t := ht.1.le
    rw [norm_mul, norm_mul, norm_pow, norm_cpow_n n hn]
    have h1 := hC1 t ht2
    have h2 := log_le_T ht2 ht.2
    have h3 : ‖(Real.log (t / (2 * Real.pi)) : ℂ)‖ ^ m ≤ (2 + Real.log T) ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) h2 m
    have hnp : 0 ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) := by positivity
    calc ‖Gt t - Mt t‖ * (n : ℝ) ^ (-(5 / 4) : ℝ) * ‖(Real.log (t / (2 * Real.pi)) : ℂ)‖ ^ m
        ≤ C1 * t ^ (-(1 / 4) : ℝ) * (n : ℝ) ^ (-(5 / 4) : ℝ) * (2 + Real.log T) ^ m := by
          gcongr
      _ = c * t ^ (-(1 / 4) : ℝ) := by rw [hc]; ring
  have hint : IntervalIntegrable (fun t : ℝ => c * t ^ (-(1 / 4) : ℝ)) volume 2 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hle := intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ hpt) hint
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))] at hle
  have h34 : (-(1 / 4) : ℝ) + 1 = 3 / 4 := by norm_num
  rw [h34] at hle
  have h2p : 0 ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hq : (T ^ (3 / 4 : ℝ) - 2 ^ (3 / 4 : ℝ)) / (3 / 4) ≤ 4 / 3 * T ^ (3 / 4 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  calc _ ≤ c * ((T ^ (3 / 4 : ℝ) - 2 ^ (3 / 4 : ℝ)) / (3 / 4)) := hle
    _ ≤ c * (4 / 3 * T ^ (3 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hq hc0
    _ = 4 / 3 * C1 * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m) := by
      rw [hc]; ring

theorem key (b : ℕ → ℂ) (C : ℝ) (k m : ℕ) (hb : ∀ n : ℕ, ‖b n‖ ≤ C * (1 + Real.log n) ^ k)
    (Gt Mt : ℝ → ℂ)
    (hGt : Gt = fun t : ℝ => 2 * (2 * Real.pi : ℂ) ^ (-(5 / 4 - t * I)) * Gamma (5 / 4 - t * I) *
      cos (Real.pi * (5 / 4 - t * I) / 2))
    (hMt : Mt = fun t : ℝ => (((t / (2 * Real.pi)) ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-(((t * Real.log (t / (2 * Real.pi)) - t - Real.pi / 4 : ℝ) : ℂ) * I)))
    (C1 : ℝ) (hC1 : ∀ t : ℝ, 2 ≤ t → ‖Gt t - Mt t‖ ≤ C1 * t ^ (-(1 / 4) : ℝ))
    (T : ℝ) (hT : 8 ≤ T) (E : ℕ → ℝ) (hE0 : ∀ n, 0 ≤ E n) (C2 : ℝ)
    (hC2 : ∀ n : ℕ, 1 ≤ n →
      ‖(∫ t : ℝ in (2 : ℝ)..T, Mt t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) -
        (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0)‖ ≤ C2 * E n)
    (hEge : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m ≤ E n)
    (hsum : Summable fun n : ℕ => (1 + Real.log n) ^ k * E n) :
    ‖(∫ t : ℝ in (2 : ℝ)..T, LSeries b (5 / 4 - t * I) * Gt t *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) -
        ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, b n * (Real.log n : ℂ) ^ m‖ ≤
      C * (|C2| + 4 / 3 * C1) * ∑' n : ℕ, (1 + Real.log n) ^ k * E n := by
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 1)
  have hC10 : 0 ≤ C1 := by
    have h := (norm_nonneg _).trans (hC1 2 le_rfl)
    have h2 : (0 : ℝ) < 2 ^ (-(1 / 4) : ℝ) := by positivity
    by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (not_le.mp hneg) h2]
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hsub : Set.uIcc (2 : ℝ) T ⊆ Set.Ioi 0 := by
    intro t ht
    rw [Set.uIcc_of_le hT2] at ht
    exact lt_of_lt_of_le (by norm_num) ht.1
  have hGc : Continuous Gt := hGt ▸ G_cont
  have hMc : ContinuousOn Mt (Set.Ioi 0) := hMt ▸ M_contOn
  have hLc := L_contOn m
  have hFc : ∀ n : ℕ, ContinuousOn (fun t : ℝ => LSeries.term b (5 / 4 - t * I) n * Gt t *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) (Set.Ioi 0) := fun n =>
    (((term_cont b n).continuousOn).mul hGc.continuousOn).mul hLc
  have hLS : ∀ t : ℝ, LSeriesSummable b (5 / 4 - t * I) := fun t =>
    summable_b hb (by norm_num)
  have hGLc : ContinuousOn (fun t : ℝ => Gt t * (Real.log (t / (2 * Real.pi)) : ℂ) ^ m)
      (Set.Icc 2 T) :=
    (hGc.continuousOn.mul hLc).mono fun t ht => lt_of_lt_of_le (by norm_num) ht.1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hGLc
  have hHS : HasSum (fun n : ℕ => ∫ t : ℝ in (2 : ℝ)..T, LSeries.term b (5 / 4 - t * I) n * Gt t *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ m)
      (∫ t : ℝ in (2 : ℝ)..T, LSeries b (5 / 4 - t * I) * Gt t *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖LSeries.term b (5 / 4 : ℂ) n‖ * B) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · refine ((hFc n).mono ?_).aestronglyMeasurable measurableSet_uIoc
      intro t ht
      rw [Set.uIoc_of_le hT2] at ht
      exact lt_trans (by norm_num) ht.1
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hT2] at ht
      have hB' := hB t ⟨ht.1.le, ht.2⟩
      rw [mul_assoc, norm_mul]
      have he : ‖LSeries.term b (5 / 4 - t * I) n‖ = ‖LSeries.term b (5 / 4 : ℂ) n‖ := by
        simp only [LSeries.norm_term_eq]
        norm_num
      rw [he]
      exact mul_le_mul_of_nonneg_left hB' (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun t _ => ?_
      have hs : LSeriesSummable b (5 / 4 : ℂ) := summable_b hb (by norm_num)
      exact (summable_norm_iff.mpr hs).mul_right B
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun t _ => ?_
      exact ((hLS t).LSeriesHasSum.mul_right _).mul_right _
  set f : ℕ → ℂ := fun n => if n = 0 then 0 else
    b n * (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0) with hf
  have hfS : HasSum f (∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, b n * (Real.log n : ℂ) ^ m) := by
    have hmem : ∀ n : ℕ, n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊ ↔ 1 ≤ n ∧ 2 * Real.pi * n ≤ T := by
      intro n
      rw [Finset.mem_Icc, Nat.le_floor_iff (div_nonneg (by linarith) hpi.le), le_div_iff₀ hpi,
        mul_comm]
    have h1 : HasSum f (∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, f n) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [hf]
      · have hn' : ¬ (2 * Real.pi * n ≤ T) := fun h => hn ((hmem n).mpr ⟨hn0, h⟩)
        simp [hf, hn', Nat.pos_iff_ne_zero.mp hn0]
    have h2 : ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, f n =
        ∑ n ∈ Finset.Icc 1 ⌊T / (2 * Real.pi)⌋₊, b n * (Real.log n : ℂ) ^ m := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := (hmem n).mp hn
      simp [hf, hn'.2, Nat.pos_iff_ne_zero.mp hn'.1]
    rw [h2] at h1
    exact h1
  have hint_n : ∀ n : ℕ, 1 ≤ n → ∀ g : ℝ → ℂ, ContinuousOn g (Set.Ioi 0) →
      IntervalIntegrable (fun t => g t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) volume 2 T := by
    intro n hn g hg
    exact (((hg.mul (cpow_cont n hn).continuousOn).mul hLc).mono hsub).intervalIntegrable
  have hdecomp : ∀ n : ℕ, 1 ≤ n →
      (∫ t : ℝ in (2 : ℝ)..T, LSeries.term b (5 / 4 - t * I) n * Gt t *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) =
      b n * ((∫ t : ℝ in (2 : ℝ)..T, Mt t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) +
        ∫ t : ℝ in (2 : ℝ)..T, (Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) := by
    intro n hn
    have h1 : IntervalIntegrable (fun t : ℝ => Mt t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) volume 2 T := hint_n n hn Mt hMc
    have h2 : IntervalIntegrable (fun t : ℝ => (Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
        (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) volume 2 T :=
      hint_n n hn (fun t => Gt t - Mt t) (hGc.continuousOn.sub hMc)
    rw [← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_neg, div_eq_mul_inv]
    ring
  have hbound : ∀ n : ℕ, ‖(∫ t : ℝ in (2 : ℝ)..T, LSeries.term b (5 / 4 - t * I) n * Gt t *
      (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) - f n‖ ≤
      C * (|C2| + 4 / 3 * C1) * ((1 + Real.log n) ^ k * E n) := by
    intro n
    have hl0 : 0 ≤ (1 + Real.log n) ^ k :=
      pow_nonneg (by linarith [Real.log_natCast_nonneg n]) k
    have hKC : 0 ≤ C * (|C2| + 4 / 3 * C1) :=
      mul_nonneg hC0 (add_nonneg (abs_nonneg _) (by linarith))
    have hK0 : 0 ≤ C * (|C2| + 4 / 3 * C1) * ((1 + Real.log n) ^ k * E n) :=
      mul_nonneg hKC (mul_nonneg hl0 (hE0 n))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (∫ t : ℝ in (2 : ℝ)..T, LSeries.term b (5 / 4 - t * I) 0 * Gt t *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) / (2 * Real.pi) - f 0 = 0 := by
        simp [hf, LSeries.term_zero]
      rw [h0, norm_zero]
      exact hK0
    · have hn1 : 1 ≤ n := hn
      rw [hdecomp n hn1]
      have hfn : f n = b n * (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0) := by
        simp [hf, Nat.pos_iff_ne_zero.mp hn]
      rw [hfn]
      set J := (∫ t : ℝ in (2 : ℝ)..T, Mt t * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m) with hJ
      set S := ∫ t : ℝ in (2 : ℝ)..T, (Gt t - Mt t) * (n : ℂ) ^ (-(5 / 4 - t * I)) *
          (Real.log (t / (2 * Real.pi)) : ℂ) ^ m with hS
      set μn := (if 2 * Real.pi * n ≤ T then (Real.log n : ℂ) ^ m else 0) with hμ
      have e : b n * (J + S) / (2 * Real.pi) - b n * μn =
          b n * ((J / (2 * Real.pi) - μn) + S / (2 * Real.pi)) := by ring
      rw [e, norm_mul]
      have h1 : ‖J / (2 * Real.pi) - μn‖ ≤ |C2| * E n :=
        (hC2 n hn1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hE0 n))
      have h2 : ‖S / (2 * Real.pi)‖ ≤ 4 / 3 * C1 * E n := by
        rw [norm_div]
        have hS' := stir_err Gt Mt C1 hC1 hC10 m n hn1 hT2
        have hpi1 : 1 ≤ ‖(2 * Real.pi : ℂ)‖ := by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
          linarith [Real.pi_gt_three]
        calc ‖S‖ / ‖(2 * Real.pi : ℂ)‖ ≤ ‖S‖ := div_le_self (norm_nonneg _) hpi1
          _ ≤ 4 / 3 * C1 * ((n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) *
              (2 + Real.log T) ^ m) := hS'
          _ ≤ 4 / 3 * C1 * E n :=
              mul_le_mul_of_nonneg_left (hEge n hn1) (by linarith)
      have h3 := norm_add_le (J / (2 * Real.pi) - μn) (S / (2 * Real.pi))
      have hbn := hb n
      have hE1 : 0 ≤ |C2| * E n + 4 / 3 * C1 * E n :=
        add_nonneg (mul_nonneg (abs_nonneg _) (hE0 n)) (mul_nonneg (by linarith) (hE0 n))
      calc ‖b n‖ * ‖J / (2 * Real.pi) - μn + S / (2 * Real.pi)‖
          ≤ (C * (1 + Real.log n) ^ k) * (|C2| * E n + 4 / 3 * C1 * E n) :=
            mul_le_mul hbn (h3.trans (add_le_add h1 h2)) (norm_nonneg _) (mul_nonneg hC0 hl0)
        _ = C * (|C2| + 4 / 3 * C1) * ((1 + Real.log n) ^ k * E n) := by ring
  have hHS2 := (hHS.div_const (2 * Real.pi : ℂ)).sub hfS
  have hg := hsum.hasSum.mul_left (C * (|C2| + 4 / 3 * C1))
  exact hHS2.norm_le_of_bounded hg hbound

theorem if_nonneg' (m n : ℕ) (T : ℝ) : 0 ≤ (if Real.pi * n ≤ T then
    (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
      (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0) := by
  have hl : 0 ≤ 2 + Real.log n := by linarith [Real.log_natCast_nonneg n]
  split_ifs
  · apply add_nonneg
    · exact mul_nonneg (by positivity) (pow_nonneg hl _)
    · apply div_nonneg (pow_nonneg hl _)
      have := Real.sqrt_nonneg (n : ℝ)
      have := abs_nonneg (Real.log (T / (2 * Real.pi * n)))
      nlinarith
  · exact le_rfl

theorem first_nonneg (m n : ℕ) {T : ℝ} (hT : 8 ≤ T) :
    0 ≤ (n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m := by
  have : 0 ≤ 2 + Real.log T := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)]
  exact mul_nonneg (by positivity) (pow_nonneg this _)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 b C k m hb
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2 m
  obtain ⟨C3, hC3⟩ := h3 k m
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hb 1)
  have hC10 : 0 ≤ C1 := by
    have h := (norm_nonneg _).trans (hC1 2 le_rfl)
    have h2 : (0 : ℝ) < 2 ^ (-(1 / 4) : ℝ) := by positivity
    by_contra hneg
    nlinarith [mul_neg_of_neg_of_pos (not_le.mp hneg) h2]
  have hKC : 0 ≤ C * (|C2| + 4 / 3 * C1) :=
    mul_nonneg hC0 (add_nonneg (abs_nonneg _) (by linarith))
  refine IsBigO.of_bound (C * (|C2| + 4 / 3 * C1) * C3) ?_
  filter_upwards [eventually_ge_atTop 8] with T hT
  have hk := key b C k m hb _ _ rfl rfl C1 hC1 T hT
    (fun n : ℕ => (n : ℝ) ^ (-(5 / 4) : ℝ) * T ^ (3 / 4 : ℝ) * (2 + Real.log T) ^ m +
        (if Real.pi * n ≤ T then (n : ℝ) ^ (-(1 / 2) : ℝ) * (2 + Real.log n) ^ (m + 1) +
          (2 + Real.log n) ^ m / (1 + Real.sqrt n * |Real.log (T / (2 * Real.pi * n))|) else 0))
    (fun n => add_nonneg (first_nonneg m n hT) (if_nonneg' m n T)) C2 (fun n hn => hC2 n hn T hT)
    (fun n _ => le_add_of_nonneg_right (if_nonneg' m n T)) (hC3 T hT).1
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hR : ‖T ^ (3 / 4 : ℝ) * Real.log T ^ m‖ = T ^ (3 / 4 : ℝ) * Real.log T ^ m :=
    Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hlT _))
  rw [hR]
  refine le_trans hk ?_
  rw [mul_assoc (C * (|C2| + 4 / 3 * C1)) C3]
  exact mul_le_mul_of_nonneg_left (hC3 T hT).2 hKC

end OMA.R_arxiv_2509_07792_R1_H2_R1_H4_R1_H1_R1
