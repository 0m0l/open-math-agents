import OMAStatements.S_mo_222534
import Mathlib

open OMA.S_mo_222534
open MeasureTheory
open scoped ENNReal

lemma mo222534_cs_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2)
    Real.HolderConjugate.two_two hf hg
  have h2 : (∫⁻ a, (f * g) a ∂μ) ^ 2 ≤
      ((∫⁻ a, f a ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ)) * (∫⁻ a, g a ^ (2:ℝ) ∂μ) ^ (1 / (2:ℝ))) ^ 2 :=
    pow_le_pow_left' h 2
  have e1 : ∀ x : ℝ≥0∞, (x ^ (1 / (2:ℝ))) ^ 2 = x := by
    intro x
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, e1, e1] at h2
  simpa [ENNReal.rpow_two] using h2

lemma mo222534_lint_rpow {r T : ℝ} (hr : -1 < r) (hT : 0 < T) :
    ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (T ^ (r + 1) / (r + 1)) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ r) (Set.Ioc 0 T) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hr)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp this
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl hr)]
    have : (0:ℝ) ^ (r + 1) = 0 := Real.zero_rpow (by linarith)
    simp [this]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le r

lemma mo222534_sq {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ENNReal.ofReal (t ^ a) ^ 2 = ENNReal.ofReal (t ^ (2 * a)) := by
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg ht.le a), ← Real.rpow_natCast,
    ← Real.rpow_mul ht.le]
  norm_num
  ring_nf

lemma mo222534_add_sq (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  by_cases hx : x = ∞
  · simp [hx]
  by_cases hy : y = ∞
  · simp [hy]
  lift x to NNReal using hx
  lift y to NNReal using hy
  have := add_sq_le (a := x) (b := y)
  exact_mod_cast this

lemma mo222534_key {s T : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2) (hT : 0 < T)
    (u v : ℝ → ℂ) (hu : Measurable u) (hv : Measurable v)
    (h : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable v volume 0 b ∧
      u b = u 0 + ∫ t in (0 : ℝ)..b, v t) :
    ENNReal.ofReal (T ^ (2 * s + 1) / (2 * s + 1)) * ‖u 0‖ₑ ^ 2 ≤
      2 * (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) * ‖u t‖ₑ ^ 2) +
      2 * (ENNReal.ofReal (T ^ (2 * s + 1) / (2 * s + 1)) *
        ENNReal.ofReal (T ^ (1 - 2 * s) / (1 - 2 * s)) *
        ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) * ‖v t‖ₑ ^ 2) := by
  set W : ℝ≥0∞ := ENNReal.ofReal (T ^ (2 * s + 1) / (2 * s + 1)) with hW
  set Z : ℝ≥0∞ := ENNReal.ofReal (T ^ (1 - 2 * s) / (1 - 2 * s)) with hZ
  set EU : ℝ≥0∞ := ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) * ‖u t‖ₑ ^ 2 with hEU
  set EV : ℝ≥0∞ := ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) * ‖v t‖ₑ ^ 2 with hEV
  set J : ℝ≥0∞ := ∫⁻ r in Set.Ioc 0 T, ‖v r‖ₑ with hJ
  set P : ℝ≥0∞ := ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) * ‖u t‖ₑ with hP
  have hq : 0 < 2 * s + 1 := by linarith
  have hp : 0 < 1 - 2 * s := by linarith
  have hWint : ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) = W :=
    mo222534_lint_rpow (by linarith) hT
  have hZint : ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (-(2 * s))) = Z := by
    have := mo222534_lint_rpow (r := -(2 * s)) (by linarith) hT
    rw [this, hZ]
    congr 2 <;> ring_nf
  have hWne : W ≠ ∞ := ENNReal.ofReal_ne_top
  have hW0 : W ≠ 0 := by
    rw [hW]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  -- Step A
  have hA : ∀ t ∈ Set.Ioc (0 : ℝ) T, ‖u 0‖ₑ ≤ ‖u t‖ₑ + J := by
    intro t ht
    have h1 := (h t ht.1.le).2
    have h2 : u 0 = u t - ∫ r in (0 : ℝ)..t, v r := by rw [h1]; ring
    have h3 : ‖∫ r in (0 : ℝ)..t, v r‖ₑ ≤ J := by
      rw [intervalIntegral.integral_of_le ht.1.le]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      exact lintegral_mono_set (Set.Ioc_subset_Ioc_right ht.2)
    calc ‖u 0‖ₑ = ‖u t - ∫ r in (0 : ℝ)..t, v r‖ₑ := by rw [← h2]
      _ ≤ ‖u t‖ₑ + ‖∫ r in (0 : ℝ)..t, v r‖ₑ := enorm_sub_le
      _ ≤ ‖u t‖ₑ + J := by gcongr
  -- Step B
  have hB : W * ‖u 0‖ₑ ≤ P + W * J := by
    calc W * ‖u 0‖ₑ = ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) * ‖u 0‖ₑ := by
          rw [lintegral_mul_const'' _ (by fun_prop), hWint]
      _ ≤ ∫⁻ t in Set.Ioc 0 T, (ENNReal.ofReal (t ^ (2 * s)) * ‖u t‖ₑ +
            ENNReal.ofReal (t ^ (2 * s)) * J) := by
          refine setLIntegral_mono' measurableSet_Ioc (fun t ht => ?_)
          rw [← mul_add]
          gcongr
          exact hA t ht
      _ = P + W * J := by
          rw [lintegral_add_right _ (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (2 * s)) * J),
            lintegral_mul_const'' _ (by fun_prop), hWint]
  -- Step C
  have hC : P ^ 2 ≤ W * EU := by
    have e1 : P = ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ s) *
        (ENNReal.ofReal (t ^ s) * ‖u t‖ₑ) := by
      refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le s),
        ← Real.rpow_add ht.1]
      congr 3
      ring
    have e2 : ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ s) ^ 2 = W := by
      rw [← hWint]
      refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      rw [mo222534_sq ht.1]
    have e3 : ∫⁻ t in Set.Ioc 0 T, (ENNReal.ofReal (t ^ s) * ‖u t‖ₑ) ^ 2 = EU := by
      refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      rw [mul_pow, mo222534_sq ht.1]
    have := mo222534_cs_sq (volume.restrict (Set.Ioc (0 : ℝ) T))
      (f := fun t => ENNReal.ofReal (t ^ s))
      (g := fun t => ENNReal.ofReal (t ^ s) * ‖u t‖ₑ) (by fun_prop)
      (by have := hu.enorm; fun_prop)
    rw [← e1, e2, e3] at this
    exact this
  -- Step D
  have hD : J ^ 2 ≤ Z * EV := by
    have e1 : J = ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (-s)) *
        (ENNReal.ofReal (t ^ s) * ‖v t‖ₑ) := by
      refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _),
        ← Real.rpow_add ht.1]
      simp
    have e2 : ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (-s)) ^ 2 = Z := by
      rw [← hZint]
      refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      rw [mo222534_sq ht.1]
      congr 3
      ring
    have e3 : ∫⁻ t in Set.Ioc 0 T, (ENNReal.ofReal (t ^ s) * ‖v t‖ₑ) ^ 2 = EV := by
      refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
      rw [mul_pow, mo222534_sq ht.1]
    have := mo222534_cs_sq (volume.restrict (Set.Ioc (0 : ℝ) T))
      (f := fun t => ENNReal.ofReal (t ^ (-s)))
      (g := fun t => ENNReal.ofReal (t ^ s) * ‖v t‖ₑ) (by fun_prop)
      (by have := hv.enorm; fun_prop)
    rw [← e1, e2, e3] at this
    exact this
  -- Step E
  have hsq : W * (W * ‖u 0‖ₑ ^ 2) ≤ W * (2 * EU + 2 * (W * Z * EV)) := by
    calc W * (W * ‖u 0‖ₑ ^ 2) = (W * ‖u 0‖ₑ) ^ 2 := by ring
      _ ≤ (P + W * J) ^ 2 := by gcongr
      _ ≤ 2 * (P ^ 2 + (W * J) ^ 2) := mo222534_add_sq _ _
      _ ≤ 2 * (W * EU + W ^ 2 * (Z * EV)) := by
          gcongr
          rw [mul_pow]
          gcongr
      _ = W * (2 * EU + 2 * (W * Z * EV)) := by ring
  exact (ENNReal.mul_le_mul_iff_right hW0 hWne).mp hsq

lemma mo222534_real {q p lam : ℝ} (hq : 0 < q) (hp : 0 < p) (hqp : q + p = 2) (hl : 0 ≤ lam) :
    (1 + lam ^ p) * (2 + 2 * ((1 + lam ^ 2) * (((1 / (1 + lam)) ^ q) / q) *
      (((1 / (1 + lam)) ^ p) / p))) ≤
      (4 * q * (2 + 2 / (q * p))) * ((1 + lam ^ 2) * (((1 / (1 + lam)) ^ q) / q)) := by
  set c := 1 + lam with hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hCq : 0 < c ^ q := Real.rpow_pos_of_pos hc0 q
  have hCp : 0 < c ^ p := Real.rpow_pos_of_pos hc0 p
  have hprod : c ^ q * c ^ p = c ^ 2 := by
    rw [← Real.rpow_add hc0, hqp]
    norm_num
  have hTq : (1 / c) ^ q = 1 / c ^ q := by
    rw [Real.div_rpow zero_le_one hc0.le, Real.one_rpow]
  have hTp : (1 / c) ^ p = 1 / c ^ p := by
    rw [Real.div_rpow zero_le_one hc0.le, Real.one_rpow]
  rw [hTq, hTp]
  have f1 : 1 + lam ^ p ≤ 2 * c ^ p := by
    have h1 : lam ^ p ≤ c ^ p := Real.rpow_le_rpow hl (by linarith) hp.le
    have h2 : 1 ≤ c ^ p := Real.one_le_rpow hc1 hp.le
    linarith
  have f3 : 1 + lam ^ 2 ≤ c ^ 2 := by rw [hc]; nlinarith
  have f4 : c ^ 2 ≤ 2 * (1 + lam ^ 2) := by rw [hc]; nlinarith [sq_nonneg (lam - 1)]
  have hN : 0 < 2 + 2 / (q * p) := by positivity
  have hA : (1 + lam ^ 2) * (1 / c ^ q / q) * (1 / c ^ p / p) ≤ 1 / (q * p) := by
    have e : (1 + lam ^ 2) * (1 / c ^ q / q) * (1 / c ^ p / p) =
        (1 + lam ^ 2) / (c ^ 2 * (q * p)) := by
      rw [← hprod]
      field_simp
    rw [e]
    calc (1 + lam ^ 2) / (c ^ 2 * (q * p)) ≤ c ^ 2 / (c ^ 2 * (q * p)) := by
          apply div_le_div_of_nonneg_right f3
          positivity
      _ = 1 / (q * p) := by field_simp
  have hR : 2 * c ^ p * (2 + 2 / (q * p)) ≤
      (4 * q * (2 + 2 / (q * p))) * ((1 + lam ^ 2) * (1 / c ^ q / q)) := by
    have e : (4 * q * (2 + 2 / (q * p))) * ((1 + lam ^ 2) * (1 / c ^ q / q)) =
        4 * (2 + 2 / (q * p)) * (1 + lam ^ 2) / c ^ q := by
      field_simp
    rw [e, le_div_iff₀ hCq]
    have : 2 * c ^ p * (2 + 2 / (q * p)) * c ^ q = 2 * (2 + 2 / (q * p)) * (c ^ q * c ^ p) := by
      ring
    rw [this, hprod]
    nlinarith [mul_le_mul_of_nonneg_left f4 hN.le]
  calc (1 + lam ^ p) * (2 + 2 * ((1 + lam ^ 2) * (1 / c ^ q / q) * (1 / c ^ p / p)))
      ≤ (2 * c ^ p) * (2 + 2 * (1 / (q * p))) := by
        apply mul_le_mul f1 _ (by positivity) (by positivity)
        linarith
    _ = 2 * c ^ p * (2 + 2 / (q * p)) := by ring
    _ ≤ _ := hR

lemma mo222534_ptwise {s : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ lam : ℝ, 0 ≤ lam → ∀ u v : ℝ → ℂ, Measurable u → Measurable v →
      (∀ b : ℝ, 0 ≤ b → IntervalIntegrable v volume 0 b ∧
        u b = u 0 + ∫ t in (0 : ℝ)..b, v t) →
      ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) * ‖u 0‖ ^ 2) ≤ ENNReal.ofReal C0 *
        ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ^ 2) * ‖u t‖ ^ 2 + ‖v t‖ ^ 2)) := by
  have hq : 0 < 2 * s + 1 := by linarith
  have hp : 0 < 1 - 2 * s := by linarith
  refine ⟨4 * (2 * s + 1) * (2 + 2 / ((2 * s + 1) * (1 - 2 * s))), by positivity, ?_⟩
  intro lam hl u v hu hv h
  have hc0 : 0 < 1 + lam := by linarith
  have hT : 0 < 1 / (1 + lam) := by positivity
  have key := mo222534_key hs1 hs2 hT u v hu hv h
  set T : ℝ := 1 / (1 + lam) with hTdef
  set E : ℝ≥0∞ := ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (2 * s) *
    ((1 + lam ^ 2) * ‖u t‖ ^ 2 + ‖v t‖ ^ 2)) with hE
  set EU : ℝ≥0∞ := ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) * ‖u t‖ₑ ^ 2 with hEU
  set EV : ℝ≥0∞ := ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) * ‖v t‖ₑ ^ 2 with hEV
  have hi : ENNReal.ofReal (1 + lam ^ 2) * EU + EV ≤ E := by
    calc ENNReal.ofReal (1 + lam ^ 2) * EU + EV
        = (∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (1 + lam ^ 2) *
            (ENNReal.ofReal (t ^ (2 * s)) * ‖u t‖ₑ ^ 2)) +
          ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s)) * ‖v t‖ₑ ^ 2 := by
          rw [lintegral_const_mul'' _ (by have := hu.enorm; fun_prop)]
      _ ≤ ∫⁻ t in Set.Ioc 0 T, (ENNReal.ofReal (1 + lam ^ 2) *
            (ENNReal.ofReal (t ^ (2 * s)) * ‖u t‖ₑ ^ 2) +
            ENNReal.ofReal (t ^ (2 * s)) * ‖v t‖ₑ ^ 2) := le_lintegral_add _ _
      _ = ∫⁻ t in Set.Ioc 0 T, ENNReal.ofReal (t ^ (2 * s) *
            ((1 + lam ^ 2) * ‖u t‖ ^ 2 + ‖v t‖ ^ 2)) := by
          refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
          have ht0 : 0 < t := ht.1
          have hx : ‖u t‖ₑ ^ 2 = ENNReal.ofReal (‖u t‖ ^ 2) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          have hy : ‖v t‖ₑ ^ 2 = ENNReal.ofReal (‖v t‖ ^ 2) := by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          have n1 : 0 ≤ 1 + lam ^ 2 := by positivity
          have n2 : 0 ≤ t ^ (2 * s) := by positivity
          have n3 : 0 ≤ ‖u t‖ ^ 2 := by positivity
          have n4 : 0 ≤ ‖v t‖ ^ 2 := by positivity
          rw [hx, hy, ← ENNReal.ofReal_mul n2, ← ENNReal.ofReal_mul n1,
            ← ENNReal.ofReal_mul n2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
      _ ≤ E := lintegral_mono_set Set.Ioc_subset_Ioi_self
  have hEUle : ENNReal.ofReal (1 + lam ^ 2) * EU ≤ E := le_trans le_self_add hi
  have hEVle : EV ≤ E := le_trans le_add_self hi
  set Wr : ℝ := T ^ (2 * s + 1) / (2 * s + 1) with hWr
  set Zr : ℝ := T ^ (1 - 2 * s) / (1 - 2 * s) with hZr
  have hWr0 : 0 < Wr := by rw [hWr]; positivity
  have hZr0 : 0 < Zr := by rw [hZr]; positivity
  have hA0 : 0 < 1 + lam ^ 2 := by positivity
  have hmain : ENNReal.ofReal ((1 + lam ^ 2) * Wr) * ‖u 0‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 + 2 * ((1 + lam ^ 2) * Wr * Zr)) * E := by
    have e1 : ENNReal.ofReal ((1 + lam ^ 2) * Wr) = ENNReal.ofReal (1 + lam ^ 2) *
        ENNReal.ofReal Wr := ENNReal.ofReal_mul hA0.le
    have e2 : ENNReal.ofReal (2 + 2 * ((1 + lam ^ 2) * Wr * Zr)) = 2 +
        2 * (ENNReal.ofReal (1 + lam ^ 2) * ENNReal.ofReal Wr * ENNReal.ofReal Zr) := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hA0.le]
      simp
    rw [e1, e2]
    calc ENNReal.ofReal (1 + lam ^ 2) * ENNReal.ofReal Wr * ‖u 0‖ₑ ^ 2
        = ENNReal.ofReal (1 + lam ^ 2) * (ENNReal.ofReal Wr * ‖u 0‖ₑ ^ 2) := by ring
      _ ≤ ENNReal.ofReal (1 + lam ^ 2) * (2 * EU + 2 * (ENNReal.ofReal Wr *
            ENNReal.ofReal Zr * EV)) := by gcongr
      _ = 2 * (ENNReal.ofReal (1 + lam ^ 2) * EU) + 2 * (ENNReal.ofReal (1 + lam ^ 2) *
            ENNReal.ofReal Wr * ENNReal.ofReal Zr) * EV := by ring
      _ ≤ 2 * E + 2 * (ENNReal.ofReal (1 + lam ^ 2) *
            ENNReal.ofReal Wr * ENNReal.ofReal Zr) * E := by gcongr
      _ = (2 + 2 * (ENNReal.ofReal (1 + lam ^ 2) * ENNReal.ofReal Wr * ENNReal.ofReal Zr)) *
            E := by ring
  have hreal := mo222534_real (q := 2 * s + 1) (p := 1 - 2 * s) (lam := lam) hq hp (by ring) hl
  set m : ℝ := (1 + lam ^ 2) * Wr with hm
  set n : ℝ := 2 + 2 * ((1 + lam ^ 2) * Wr * Zr) with hn
  have hm0 : 0 < m := by rw [hm]; positivity
  have hn0 : 0 < n := by rw [hn]; positivity
  have hR0 : 0 ≤ 1 + lam ^ (1 - 2 * s) := by positivity
  have hrn : (1 + lam ^ (1 - 2 * s)) / m * n ≤ 4 * (2 * s + 1) *
      (2 + 2 / ((2 * s + 1) * (1 - 2 * s))) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
    exact hreal
  have hX : ENNReal.ofReal (‖u 0‖ ^ 2) = ‖u 0‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) * ‖u 0‖ ^ 2)
      = ENNReal.ofReal (1 + lam ^ (1 - 2 * s)) * ‖u 0‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_mul hR0, hX]
    _ = ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) / m) * (ENNReal.ofReal m * ‖u 0‖ₑ ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hR0 hm0.le),
          div_mul_cancel₀ _ hm0.ne']
    _ ≤ ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) / m) * (ENNReal.ofReal n * E) := by
        gcongr
    _ = ENNReal.ofReal ((1 + lam ^ (1 - 2 * s)) / m * n) * E := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by gcongr

lemma mo222534_real2 {q p lam : ℝ} (hq : 0 < q) (hp : 0 < p) (hqp : q + p = 2) (hl : 0 ≤ lam) :
    (1 + lam ^ 2 + (1 + lam) ^ 2) * (1 / (2 * (1 + lam))) ^ q ≤ 2 * 2 ^ p * (1 + lam ^ p) := by
  have hc0 : 0 < 1 + lam := by linarith
  have hCq : 0 < (1 + lam) ^ q := Real.rpow_pos_of_pos hc0 q
  have hprod : (1 + lam) ^ q * (1 + lam) ^ p = (1 + lam) ^ 2 := by
    rw [← Real.rpow_add hc0, hqp]
    norm_num
  have h1 : (1 / (2 * (1 + lam))) ^ q ≤ 1 / (1 + lam) ^ q := by
    rw [one_div, Real.inv_rpow (by positivity), one_div]
    apply inv_anti₀ hCq
    exact Real.rpow_le_rpow hc0.le (by linarith) hq.le
  have h2 : 1 + lam ^ 2 + (1 + lam) ^ 2 ≤ 2 * (1 + lam) ^ 2 := by nlinarith
  have h3 : (1 + lam) ^ p ≤ 2 ^ p * (1 + lam ^ p) := by
    have hlp : 0 ≤ lam ^ p := Real.rpow_nonneg hl p
    have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    by_cases hle : lam ≤ 1
    · have : (1 + lam) ^ p ≤ 2 ^ p := Real.rpow_le_rpow hc0.le (by linarith) hp.le
      nlinarith
    · push Not at hle
      have : (1 + lam) ^ p ≤ (2 * lam) ^ p := Real.rpow_le_rpow hc0.le (by linarith) hp.le
      rw [Real.mul_rpow (by norm_num) hl] at this
      nlinarith
  calc (1 + lam ^ 2 + (1 + lam) ^ 2) * (1 / (2 * (1 + lam))) ^ q
      ≤ 2 * (1 + lam) ^ 2 * (1 / (1 + lam) ^ q) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = 2 * (1 + lam) ^ p := by
        rw [← hprod]
        field_simp
    _ ≤ 2 * (2 ^ p * (1 + lam ^ p)) := by gcongr
    _ = 2 * 2 ^ p * (1 + lam ^ p) := by ring

lemma mo222534_gam {s c : ℝ} (hs : -(1 / 2 : ℝ) < s) (hc : 0 < c) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (2 * s) * Real.exp (-(c * t))) =
      ENNReal.ofReal ((1 / c) ^ (2 * s + 1) * Real.Gamma (2 * s + 1)) := by
  have hq : 0 < 2 * s + 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ (2 * s) * Real.exp (-(c * t))) (Set.Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 * s) (b := c)
      (by linarith) one_pos hc
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]
    ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · have := Real.integral_rpow_mul_exp_neg_mul_Ioi hq hc
    simp only [add_sub_cancel_right] at this
    rw [this]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

lemma mo222534_ext {s : ℝ} (hs1 : -(1 / 2 : ℝ) < s) (hs2 : s < 1 / 2) :
    ∃ C1 : ℝ, 0 < C1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (lam : Ω → ℝ),
        Measurable lam → (∀ ω, 0 ≤ lam ω) → ∀ f : Ω → ℂ, Measurable f →
          ∃ U V : ℝ → Ω → ℂ,
            Measurable (Function.uncurry U) ∧ Measurable (Function.uncurry V) ∧
            IsACWithDeriv μ U V ∧ U 0 = f ∧
            energyW μ lam s U V ≤ ENNReal.ofReal C1 * traceNormSq μ lam s f := by
  have hq : 0 < 2 * s + 1 := by linarith
  have hp : 0 < 1 - 2 * s := by linarith
  refine ⟨2 * 2 ^ (1 - 2 * s) * Real.Gamma (2 * s + 1), by positivity, ?_⟩
  intro Ω _ μ _ lam hlam hnn f hf
  refine ⟨fun t ω => ((Real.exp (-(t * (1 + lam ω))) : ℝ) : ℂ) * f ω,
    fun t ω => (((-(1 + lam ω)) * Real.exp (-(t * (1 + lam ω))) : ℝ) : ℂ) * f ω,
    ?_, ?_, ?_, ?_, ?_⟩
  · change Measurable (fun p : ℝ × Ω => ((Real.exp (-(p.1 * (1 + lam p.2))) : ℝ) : ℂ) * f p.2)
    fun_prop
  · change Measurable (fun p : ℝ × Ω =>
      (((-(1 + lam p.2)) * Real.exp (-(p.1 * (1 + lam p.2))) : ℝ) : ℂ) * f p.2)
    fun_prop
  · refine Filter.Eventually.of_forall (fun ω => ?_)
    intro b hb
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((Real.exp (-(t * (1 + lam ω))) : ℝ) : ℂ) * f ω)
        ((((-(1 + lam ω)) * Real.exp (-(t * (1 + lam ω))) : ℝ) : ℂ) * f ω) t := by
      intro t
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(t * (1 + lam ω))))
          ((-(1 + lam ω)) * Real.exp (-(t * (1 + lam ω)))) t := by
        have := ((hasDerivAt_id t).mul_const (1 + lam ω)).neg.exp
        refine this.congr_deriv ?_
        simp
        ring
      exact (h1.ofReal_comp).mul_const (f ω)
    have hint : IntervalIntegrable (fun t : ℝ =>
        (((-(1 + lam ω)) * Real.exp (-(t * (1 + lam ω))) : ℝ) : ℂ) * f ω) volume 0 b := by
      apply Continuous.intervalIntegrable
      fun_prop
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
    ring
  · funext ω
    simp
  · have hU' : Measurable (fun p : ℝ × Ω =>
        ((Real.exp (-(p.1 * (1 + lam p.2))) : ℝ) : ℂ) * f p.2) := by fun_prop
    have hV' : Measurable (fun p : ℝ × Ω =>
        (((-(1 + lam p.2)) * Real.exp (-(p.1 * (1 + lam p.2))) : ℝ) : ℂ) * f p.2) := by
      fun_prop
    have hmeas : AEMeasurable (Function.uncurry fun (t : ℝ) (ω : Ω) =>
        ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) *
          ‖((Real.exp (-(t * (1 + lam ω))) : ℝ) : ℂ) * f ω‖ ^ 2 +
          ‖(((-(1 + lam ω)) * Real.exp (-(t * (1 + lam ω))) : ℝ) : ℂ) * f ω‖ ^ 2)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) := by
      apply Measurable.aemeasurable
      change Measurable (fun p : ℝ × Ω => ENNReal.ofReal (p.1 ^ (2 * s) * ((1 + lam p.2 ^ 2) *
          ‖((Real.exp (-(p.1 * (1 + lam p.2))) : ℝ) : ℂ) * f p.2‖ ^ 2 +
          ‖(((-(1 + lam p.2)) * Real.exp (-(p.1 * (1 + lam p.2))) : ℝ) : ℂ) * f p.2‖ ^ 2)))
      fun_prop
    unfold energyW traceNormSq
    rw [lintegral_lintegral_swap hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono (fun ω => ?_)
    set c : ℝ := 1 + lam ω with hc
    have hc0 : 0 < c := by have := hnn ω; linarith
    have hpt : ∀ t : ℝ, ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) *
        ‖((Real.exp (-(t * c)) : ℝ) : ℂ) * f ω‖ ^ 2 +
        ‖(((-c) * Real.exp (-(t * c)) : ℝ) : ℂ) * f ω‖ ^ 2)) =
        ENNReal.ofReal ((1 + lam ω ^ 2 + c ^ 2) * ‖f ω‖ ^ 2) *
          ENNReal.ofReal (t ^ (2 * s) * Real.exp (-((2 * c) * t))) := by
      intro t
      have hexp : Real.exp (-(t * c)) ^ 2 = Real.exp (-((2 * c) * t)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hc0]
      simp only [abs_of_pos (Real.exp_pos _)]
      have : ‖f ω‖ ≥ 0 := norm_nonneg _
      calc t ^ (2 * s) * ((1 + lam ω ^ 2) * (Real.exp (-(t * c)) * ‖f ω‖) ^ 2 +
            (c * Real.exp (-(t * c)) * ‖f ω‖) ^ 2)
          = (1 + lam ω ^ 2 + c ^ 2) * ‖f ω‖ ^ 2 *
            (t ^ (2 * s) * Real.exp (-(t * c)) ^ 2) := by ring
        _ = _ := by rw [hexp]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mo222534_gam hs1 (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hr := mo222534_real2 (q := 2 * s + 1) (p := 1 - 2 * s) (lam := lam ω) hq hp
      (by ring) (hnn ω)
    have hG : 0 < Real.Gamma (2 * s + 1) := Real.Gamma_pos_of_pos hq
    have hf2 : 0 ≤ ‖f ω‖ ^ 2 := by positivity
    calc (1 + lam ω ^ 2 + c ^ 2) * ‖f ω‖ ^ 2 * ((1 / (2 * c)) ^ (2 * s + 1) *
          Real.Gamma (2 * s + 1))
        = ((1 + lam ω ^ 2 + c ^ 2) * (1 / (2 * c)) ^ (2 * s + 1)) * (‖f ω‖ ^ 2 *
          Real.Gamma (2 * s + 1)) := by ring
      _ ≤ (2 * 2 ^ (1 - 2 * s) * (1 + lam ω ^ (1 - 2 * s))) * (‖f ω‖ ^ 2 *
          Real.Gamma (2 * s + 1)) := by
          apply mul_le_mul_of_nonneg_right hr
          positivity
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_222534.main := by
  intro s hs1 hs2
  obtain ⟨C0, hC0, hpt⟩ := mo222534_ptwise hs1 hs2
  obtain ⟨C1, hC1, hext⟩ := mo222534_ext hs1 hs2
  refine ⟨max C0 C1, lt_max_of_lt_left hC0, ?_⟩
  intro Ω _ μ _ lam hlam hnn
  refine ⟨?_, ?_⟩
  · intro U V hU hV hAC
    have hU' : Measurable (fun p : ℝ × Ω => U p.1 p.2) := hU
    have hV' : Measurable (fun p : ℝ × Ω => V p.1 p.2) := hV
    have hmeas : AEMeasurable (Function.uncurry fun (t : ℝ) (ω : Ω) =>
        ENNReal.ofReal (t ^ (2 * s) * ((1 + lam ω ^ 2) * ‖U t ω‖ ^ 2 + ‖V t ω‖ ^ 2)))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod μ) := by
      apply Measurable.aemeasurable
      change Measurable (fun p : ℝ × Ω => ENNReal.ofReal (p.1 ^ (2 * s) *
        ((1 + lam p.2 ^ 2) * ‖U p.1 p.2‖ ^ 2 + ‖V p.1 p.2‖ ^ 2)))
      fun_prop
    unfold energyW traceNormSq
    rw [lintegral_lintegral_swap hmeas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hAC] with ω hω
    refine (hpt (lam ω) (hnn ω) (fun t => U t ω) (fun t => V t ω) ?_ ?_ hω).trans ?_
    · exact hU.comp (measurable_id.prodMk measurable_const)
    · exact hV.comp (measurable_id.prodMk measurable_const)
    · gcongr
      exact le_max_left _ _
  · intro f hf
    obtain ⟨U, V, h1, h2, h3, h4, h5⟩ := hext μ lam hlam hnn f hf
    refine ⟨U, V, h1, h2, h3, h4, h5.trans ?_⟩
    gcongr
    exact le_max_right _ _
