import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the effective Siegel-Walfisz bound for non-real primitive characters
of conductor below log X:
- H1: the truncated explicit formula. If a non-real primitive character of conductor d
  has no zero with real part above 1 - η and height at most T (with 2 ≤ T ≤ y),
  then its twisted von Mangoldt sum up to y is at most
  A (y^(1-η) (log dy)^3 / η + y (log dy)^2 / T).
  This is the non-real twin of the explicit-formula leaf of the real-character branch.
- H2: the classical zero-free strip for non-real primitive characters (no exceptional
  zero can occur): no zero with 1 - c / log(d (|t| + 2)) < Re s < 1.
  This is word for word the zero-free strip leaf of the twin branch.
For Re s ≥ 1, Mathlib's `LFunction_ne_zero_of_one_le_re` gives non-vanishing.
The proof takes T = exp(√(log y)) and η = min(1/2, d^(-1/2), c / log(d (T + 2))),
so η ≥ κ / √(log y) and each character sum is at most δ y / (log y)^2. There are at most
log X conductors, at most d characters for conductor d, and log X ≤ 20 log y.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Truncated explicit formula with a zero-free box of width η and height T.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
      ∀ y : ℝ, 2 ≤ y → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ T : ℝ, 2 ≤ T → T ≤ y →
        (∀ s : ℂ, 1 - η < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0) →
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ)‖ ≤
            A * (y ^ (1 - η) * (log ((d : ℝ) * y)) ^ 3 / η +
              y * (log ((d : ℝ) * y)) ^ 2 / T)

-- Zero-free strip for non-real primitive characters.
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d], 1 < d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
        ∀ s : ℂ, 1 - c / Real.log ((d : ℝ) * (|s.im| + 2)) < s.re → s.re < 1 →
          χ.LFunction s ≠ 0

lemma poly_exp_small (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ U : ℝ, ∀ u ≥ U, u ^ 11 * exp (-(κ * u)) ≤ ε := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 11
  have h2 : Tendsto (fun u : ℝ => (κ * u) ^ 11 * exp (-(κ * u))) atTop (𝓝 0) :=
    h.comp (tendsto_id.const_mul_atTop hκ)
  have hk : 0 < κ ^ 11 := by positivity
  have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε * κ ^ 11 by positivity))
  obtain ⟨U, hU⟩ := eventually_atTop.mp h3
  refine ⟨U, fun u hu => ?_⟩
  have h4 : (κ * u) ^ 11 * exp (-(κ * u)) < ε * κ ^ 11 := hU u hu
  have h5 : κ ^ 11 * (u ^ 11 * exp (-(κ * u))) < κ ^ 11 * ε := by
    rw [mul_pow] at h4
    linarith
  exact le_of_lt (lt_of_mul_lt_mul_left h5 hk.le)

set_option maxHeartbeats 1000000 in
theorem per_char : H1 → H2 →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℝ in atTop,
      ∀ (d : ℕ) [NeZero d], 2 < d → (d : ℝ) ≤ 20 * log y →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ)‖ ≤ δ * y / (log y) ^ 2 := by
  rintro ⟨A, hA0, hA⟩ ⟨c, hc0, hzf⟩
  intro δ hδ
  set C : ℝ := 1 with hCdef
  have hC : (0 : ℝ) < C := one_pos
  set κ : ℝ := min (1 / 2) (min (C / Real.sqrt 20) (c / 8)) with hκdef
  have hs20 : 0 < Real.sqrt 20 := Real.sqrt_pos.mpr (by norm_num)
  have hκ : 0 < κ := lt_min (by norm_num) (lt_min (div_pos hC hs20) (by positivity))
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ ≤ C / Real.sqrt 20 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ c / 8 := (min_le_right _ _).trans (min_le_right _ _)
  set K : ℝ := A * (8 / κ + 4) with hKdef
  have hK : 0 < K := by positivity
  obtain ⟨U, hU⟩ := poly_exp_small κ (δ / K) hκ (by positivity)
  set M : ℝ := max U 6 with hMdef
  have hM6 : 6 ≤ M := le_max_right _ _
  filter_upwards [eventually_ge_atTop (exp (M ^ 2))] with y hy
  intro d hNZ hd2 hdy χ hprim hreal
  have hy0 : 0 < y := lt_of_lt_of_le (exp_pos _) hy
  have hlogy : M ^ 2 ≤ log y := by
    rw [← Real.log_exp (M ^ 2)]
    exact Real.log_le_log (exp_pos _) hy
  have hlog0 : 0 ≤ log y := le_trans (sq_nonneg _) hlogy
  set u : ℝ := Real.sqrt (log y) with hudef
  have hu2 : u ^ 2 = log y := Real.sq_sqrt hlog0
  have huM : M ≤ u := (Real.le_sqrt (by linarith) hlog0).mpr hlogy
  have hu6 : 6 ≤ u := le_trans hM6 huM
  have huU : U ≤ u := le_trans (le_max_left _ _) huM
  have hu0 : 0 < u := by linarith
  have hyexp : y = exp (u ^ 2) := by rw [hu2, Real.exp_log hy0]
  set T : ℝ := exp u with hTdef
  have hT0 : 0 < T := exp_pos _
  have hTu : u + 1 ≤ T := Real.add_one_le_exp u
  have hT2 : 2 ≤ T := by linarith
  have huu : u ≤ u ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left hu0.le (by linarith)
  have hu6u : 6 * u ≤ u ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hu6 hu0.le
  have hTy : T ≤ y := by
    rw [hyexp]
    exact exp_le_exp.mpr huu
  have hy2 : 2 ≤ y := le_trans hT2 hTy
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd0 : (0 : ℝ) < d := by linarith
  have hdu : (d : ℝ) ≤ 20 * u ^ 2 := by rw [hu2]; exact hdy
  -- logarithm bounds
  have hlogu : log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have hlog20 : log (20 : ℝ) ≤ 19 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 by norm_num)
    linarith
  have hlogd : log (d : ℝ) ≤ 19 + 2 * (u - 1) := by
    have h1 : log (d : ℝ) ≤ log (20 * u ^ 2) := Real.log_le_log hd0 hdu
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlog2 : log (2 : ℝ) < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hlogT2 : log (T + 2) ≤ 1 + u := by
    have h1 : log (T + 2) ≤ log (2 * T) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hT0.ne', hTdef, Real.log_exp] at h1
    linarith
  have hlogdT : log ((d : ℝ) * (T + 2)) ≤ 8 * u := by
    rw [Real.log_mul hd0.ne' (by linarith)]
    linarith
  have hlogdT0 : 0 < log ((d : ℝ) * (T + 2)) := by
    apply Real.log_pos
    have := mul_le_mul hd3 (show (4 : ℝ) ≤ T + 2 by linarith) (by norm_num) hd0.le
    linarith
  set L : ℝ := log ((d : ℝ) * y) with hLdef
  have hL0 : 0 ≤ L := by
    apply Real.log_nonneg
    have := mul_le_mul hd3 hy2 (by norm_num) hd0.le
    linarith
  have hL : L ≤ 2 * u ^ 2 := by
    rw [hLdef, Real.log_mul hd0.ne' hy0.ne', ← hu2]
    linarith
  -- the width η
  set η : ℝ := min (1 / 2) (min (C * (d : ℝ) ^ (-(1 / 2 : ℝ))) (c / log ((d : ℝ) * (T + 2))))
    with hηdef
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : η ≤ C * (d : ℝ) ^ (-(1 / 2 : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ c / log ((d : ℝ) * (T + 2)) := (min_le_right _ _).trans (min_le_right _ _)
  have hdrp : (d : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt d)⁻¹ := by
    rw [Real.rpow_neg hd0.le, Real.sqrt_eq_rpow]
  have hsqd : Real.sqrt d ≤ Real.sqrt 20 * u := by
    rw [← Real.sqrt_sq hu0.le, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hdu
  have hsqd0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hκη : κ / u ≤ η := by
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ hu0]; linarith
    · rw [hdrp, div_le_iff₀ hu0]
      have h1 : C * (Real.sqrt d)⁻¹ * u ≥ C / Real.sqrt 20 := by
        rw [ge_iff_le, div_le_iff₀ hs20]
        have h2 : (Real.sqrt d)⁻¹ * Real.sqrt d = 1 := inv_mul_cancel₀ hsqd0.ne'
        have h3 : 0 ≤ C * (Real.sqrt d)⁻¹ := by positivity
        calc C = C * ((Real.sqrt d)⁻¹ * Real.sqrt d) := by rw [h2, mul_one]
          _ = C * (Real.sqrt d)⁻¹ * Real.sqrt d := by ring
          _ ≤ C * (Real.sqrt d)⁻¹ * (Real.sqrt 20 * u) := mul_le_mul_of_nonneg_left hsqd h3
          _ = C * (Real.sqrt d)⁻¹ * u * Real.sqrt 20 := by ring
      linarith
    · rw [div_le_iff₀ hu0]
      have h1 : c / 8 ≤ c / log ((d : ℝ) * (T + 2)) * u := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlogdT0]
        have := mul_le_mul_of_nonneg_left hlogdT hc0.le
        linarith
      linarith
  have hη0 : 0 < η := lt_of_lt_of_le (div_pos hκ hu0) hκη
  -- the zero-free box
  have hbox : ∀ s : ℂ, 1 - η < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0 := by
    intro s hs hsT
    by_cases hre : 1 ≤ s.re
    · apply DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl ?_) hre
      intro h1
      apply hreal
      rw [h1, one_pow]
    · push_neg at hre
      apply hzf d (by omega) χ hprim hreal s ?_ hre
      have hpos : 0 < log ((d : ℝ) * (|s.im| + 2)) := by
        apply Real.log_pos
        have := mul_le_mul hd3 (show (2 : ℝ) ≤ |s.im| + 2 by linarith [abs_nonneg s.im])
          (by norm_num) hd0.le
        linarith
      have hle : log ((d : ℝ) * (|s.im| + 2)) ≤ log ((d : ℝ) * (T + 2)) :=
        Real.log_le_log (by positivity) (by gcongr)
      have h1 : c / log ((d : ℝ) * (T + 2)) ≤ c / log ((d : ℝ) * (|s.im| + 2)) :=
        div_le_div_of_nonneg_left hc0.le hpos hle
      linarith
  have hmain := hA d hd2 χ hprim hreal y hy2 η hη0 hη1 T hT2 hTy hbox
  -- estimate the two error terms
  set E : ℝ := exp (-(κ * u)) with hEdef
  have hE0 : 0 < E := exp_pos _
  have hrp : y ^ (1 - η) ≤ y * E := by
    rw [Real.rpow_def_of_pos hy0, hEdef]
    have h1 : log y * (1 - η) = log y + -(η * u ^ 2) := by rw [← hu2]; ring
    rw [h1, Real.exp_add, Real.exp_log hy0]
    apply mul_le_mul_of_nonneg_left _ hy0.le
    apply exp_le_exp.mpr
    have h2 : κ ≤ η * u := by
      have := mul_le_mul_of_nonneg_right hκη hu0.le
      rwa [div_mul_cancel₀ _ hu0.ne'] at this
    have := mul_le_mul_of_nonneg_right h2 hu0.le
    have h3 : η * u * u = η * u ^ 2 := by ring
    linarith
  have hL3 : L ^ 3 ≤ (2 * u ^ 2) ^ 3 := pow_le_pow_left₀ hL0 hL 3
  have hL2 : L ^ 2 ≤ (2 * u ^ 2) ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have hrp0 : 0 ≤ y ^ (1 - η) := Real.rpow_nonneg hy0.le _
  have ht1 : y ^ (1 - η) * L ^ 3 / η ≤ 8 / κ * (y * u ^ 7 * E) := by
    have h1 : y ^ (1 - η) * L ^ 3 / η ≤ (y * E) * (2 * u ^ 2) ^ 3 / (κ / u) := by
      gcongr
    calc _ ≤ _ := h1
      _ = 8 / κ * (y * u ^ 7 * E) := by field_simp; ring
  have hTE : T⁻¹ ≤ E := by
    rw [hTdef, hEdef, ← Real.exp_neg]
    apply exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hκ1 hu0.le
    linarith
  have hu47 : u ^ 4 ≤ u ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have ht2 : y * L ^ 2 / T ≤ 4 * (y * u ^ 7 * E) := by
    rw [div_eq_mul_inv]
    have h1 : y * L ^ 2 * T⁻¹ ≤ y * (2 * u ^ 2) ^ 2 * E := by
      gcongr
    calc _ ≤ _ := h1
      _ = 4 * (y * u ^ 4 * E) := by ring
      _ ≤ 4 * (y * u ^ 7 * E) := by gcongr
  have hfin : ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ)‖ ≤ K * (y * u ^ 7 * E) := by
    calc _ ≤ _ := hmain
      _ ≤ A * (8 / κ * (y * u ^ 7 * E) + 4 * (y * u ^ 7 * E)) := by gcongr
      _ = K * (y * u ^ 7 * E) := by rw [hKdef]; ring
  have hUu := hU u huU
  have hKu : K * (u ^ 11 * E) ≤ δ := by
    have := mul_le_mul_of_nonneg_left hUu hK.le
    rwa [mul_div_cancel₀ _ hK.ne'] at this
  rw [← hu2]
  have hu4 : 0 < (u ^ 2) ^ 2 := by positivity
  rw [le_div_iff₀ hu4]
  calc ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ)‖ * (u ^ 2) ^ 2
      ≤ K * (y * u ^ 7 * E) * (u ^ 2) ^ 2 := by gcongr
    _ = y * (K * (u ^ 11 * E)) := by ring
    _ ≤ y * δ := by gcongr
    _ = δ * y := by ring


lemma card_prim_le (q : ℕ) :
    ((univ.filter (fun χ : DirichletCharacter ℂ (q + 1) =>
        χ.IsPrimitive ∧ ¬ χ ^ 2 = 1)).card : ℝ) ≤ (q : ℝ) + 1 := by
  have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ (q + 1)))
    (fun χ => χ.IsPrimitive ∧ ¬ χ ^ 2 = 1)
  have h2 : (univ : Finset (DirichletCharacter ℂ (q + 1))).card = (q + 1).totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (q + 1)
  have h3 := Nat.totient_le (q + 1)
  have h4 := h1.trans (h2.le.trans h3)
  have h5 : (((univ.filter (fun χ : DirichletCharacter ℂ (q + 1) =>
      χ.IsPrimitive ∧ ¬ χ ^ 2 = 1)).card : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
    exact_mod_cast h4
  push_cast at h5
  exact h5

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  have hpc := per_char h1 h2
  intro δ hδ
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp (hpc (δ / 400) (by positivity))
  have hrp : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hrp.eventually_ge_atTop (max y₀ 2), eventually_ge_atTop 1] with X hX hX1
  intro y hy1 _hy2
  have hyy₀ : y₀ ≤ y := (le_max_left _ _).trans (hX.trans hy1)
  have hy2' : 2 ≤ y := (le_max_right _ _).trans (hX.trans hy1)
  have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < log y := Real.log_pos (by linarith)
  have hlogX0 : 0 ≤ log (X : ℝ) := Real.log_natCast_nonneg X
  have hlogX : log (X : ℝ) ≤ 20 * log y := by
    have h := Real.log_le_log (by positivity) hy1
    rw [Real.log_rpow hXpos] at h
    linarith
  set B : ℝ := δ / 400 * y / (log y) ^ 2 with hB
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  have hterm : ∀ q ∈ Ico 2 ⌊log (X : ℝ)⌋₊,
      (∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) => χ.IsPrimitive ∧ ¬ χ ^ 2 = 1),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖) ≤ log (X : ℝ) * B := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq1 : ((q + 1 : ℕ) : ℝ) ≤ log (X : ℝ) := by
      have hqf : q + 1 ≤ ⌊log (X : ℝ)⌋₊ := hq.2
      calc ((q + 1 : ℕ) : ℝ) ≤ (⌊log (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hqf
        _ ≤ log (X : ℝ) := Nat.floor_le hlogX0
    have hd : ((q + 1 : ℕ) : ℝ) ≤ 20 * log y := hq1.trans hlogX
    have hχ : ∀ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q + 1) =>
        χ.IsPrimitive ∧ ¬ χ ^ 2 = 1),
        ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod (q + 1)) * (Λ n : ℂ)‖ ≤ B := by
      intro χ hχ
      obtain ⟨hp, hs⟩ := (Finset.mem_filter.mp hχ).2
      exact hy₀ y hyy₀ (q + 1) (by omega) hd χ hp hs
    have hsum := Finset.sum_le_card_nsmul _ _ B hχ
    rw [nsmul_eq_mul] at hsum
    have hq1' : (q : ℝ) + 1 ≤ log (X : ℝ) := by
      push_cast at hq1
      exact hq1
    calc _ ≤ _ := hsum
      _ ≤ ((q : ℝ) + 1) * B := mul_le_mul_of_nonneg_right (card_prim_le q) hB0
      _ ≤ log (X : ℝ) * B := mul_le_mul_of_nonneg_right hq1' hB0
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [nsmul_eq_mul] at hsum
  have hcard : ((Ico 2 ⌊log (X : ℝ)⌋₊).card : ℝ) ≤ log (X : ℝ) := by
    rw [Nat.card_Ico]
    calc ((⌊log (X : ℝ)⌋₊ - 2 : ℕ) : ℝ) ≤ (⌊log (X : ℝ)⌋₊ : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
      _ ≤ log (X : ℝ) := Nat.floor_le hlogX0
  have hL0 : (log y) ^ 2 ≠ 0 := pow_ne_zero 2 hLpos.ne'
  have hinv : (log y) ^ 2 * ((log y) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hL0
  calc _ ≤ _ := hsum
    _ ≤ log (X : ℝ) * (log (X : ℝ) * B) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg hlogX0 hB0)
    _ = (log (X : ℝ) * log (X : ℝ)) * B := by ring
    _ ≤ (20 * log y) * (20 * log y) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul hlogX hlogX hlogX0 (by linarith)) hB0
    _ = δ * y * ((log y) ^ 2 * ((log y) ^ 2)⁻¹) := by rw [hB]; ring
    _ = δ * y := by rw [hinv, mul_one]

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
