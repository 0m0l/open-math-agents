import OMAStatements.S_mo_219827
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter Topology Real
open scoped BigOperators

namespace OMA.P_mo_219827

open OMA.S_mo_219827

private abbrev R2 := Fin 2 → ℝ

/-! ### Section 1: Explicit conformally flat metric `g` and graph Lagrangian torus `α` on `𝕋²` -/

/-- Conformal factor `w(y) = 1 + (1 - cos y)^2 ≥ 1`. -/
private noncomputable def w (y : ℝ) : ℝ :=
  1 + (1 - Real.cos y) ^ 2

private lemma w_pos (y : ℝ) : 0 < w y := by
  dsimp [w]; positivity

private lemma w_ge_one (y : ℝ) : 1 ≤ w y := by
  dsimp [w]; linarith [sq_nonneg (1 - Real.cos y)]

private lemma w_contDiff : ContDiff ℝ (⊤ : ℕ∞) w :=
  contDiff_const.add ((contDiff_const.sub Real.contDiff_cos).pow 2)

private lemma w_periodic (y : ℝ) (k : ℤ) : w (y + (k : ℝ) * (2 * Real.pi)) = w y := by
  dsimp [w]; rw [Real.cos_add_int_mul_two_pi]

private lemma hasDerivAt_w (y : ℝ) :
    HasDerivAt w (2 * (1 - Real.cos y) * Real.sin y) y := by
  have h1 : HasDerivAt (fun u => 1 - Real.cos u) (Real.sin y) y := by
    have := (Real.hasDerivAt_cos y).const_sub 1
    simpa using this
  have h2 := (h1.pow 2).const_add 1
  have hd : (2 : ℕ) * (1 - Real.cos y) ^ (2 - 1) * Real.sin y = 2 * (1 - Real.cos y) * Real.sin y := by
    norm_num
  rw [← hd]
  exact h2

/-- Conformally flat metric `g(x, y) = w(y) · I₂`. -/
private noncomputable def g0 (q : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then w (q 1) else 0

/-- Inverse metric `gInv(x, y) = (w(y))⁻¹ · I₂`. -/
private noncomputable def gInv0 (q : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then (w (q 1))⁻¹ else 0

/-- Closed 1-form `α(x, y) = (1, 1 - cos y)` whose graph lies in `S*_g 𝕋²`. -/
private noncomputable def α0 (q : R2) : R2 :=
  ![1, 1 - Real.cos (q 1)]

private lemma hasDerivAt_coord_0 {f : R2 → ℝ} {q : R2} (hf : DifferentiableAt ℝ f q) :
    HasDerivAt (fun s => f ![s, q 1]) (partialDeriv 0 f q) (q 0) := by
  have hc : HasDerivAt (fun s : ℝ => (![s, q 1] : R2)) (Pi.single (0 : Fin 2) (1 : ℝ)) (q 0) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : ContinuousLinearMap.toSpanSingleton ℝ (Pi.single (0 : Fin 2) (1 : ℝ) : R2) =
        ContinuousLinearMap.pi fun j : Fin 2 =>
          ContinuousLinearMap.toSpanSingleton ℝ ((Pi.single (0 : Fin 2) (1 : ℝ) : R2) j) := by
      ext x; simp
    rw [hpi]
    refine hasFDerivAt_pi.mpr fun j => ?_
    fin_cases j
    · simpa [Pi.single_apply] using (hasDerivAt_id' (q 0)).hasFDerivAt
    · simpa [Pi.single_apply] using (hasDerivAt_const (q 0) (q 1)).hasFDerivAt
  have heq : (![q 0, q 1] : R2) = q := by ext j; fin_cases j <;> rfl
  have hf' : HasFDerivAt f (fderiv ℝ f q) ![q 0, q 1] := heq ▸ hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (q 0) hc

private lemma hasDerivAt_coord_1 {f : R2 → ℝ} {q : R2} (hf : DifferentiableAt ℝ f q) :
    HasDerivAt (fun s => f ![q 0, s]) (partialDeriv 1 f q) (q 1) := by
  have hc : HasDerivAt (fun s : ℝ => (![q 0, s] : R2)) (Pi.single (1 : Fin 2) (1 : ℝ)) (q 1) := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : ContinuousLinearMap.toSpanSingleton ℝ (Pi.single (1 : Fin 2) (1 : ℝ) : R2) =
        ContinuousLinearMap.pi fun j : Fin 2 =>
          ContinuousLinearMap.toSpanSingleton ℝ ((Pi.single (1 : Fin 2) (1 : ℝ) : R2) j) := by
      ext x; simp
    rw [hpi]
    refine hasFDerivAt_pi.mpr fun j => ?_
    fin_cases j
    · simpa [Pi.single_apply] using (hasDerivAt_const (q 1) (q 0)).hasFDerivAt
    · simpa [Pi.single_apply] using (hasDerivAt_id' (q 1)).hasFDerivAt
  have heq : (![q 0, q 1] : R2) = q := by ext j; fin_cases j <;> rfl
  have hf' : HasFDerivAt f (fderiv ℝ f q) ![q 0, q 1] := heq ▸ hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (q 1) hc

private lemma g0_isRiemannianMetricT2 : IsRiemannianMetricT2 g0 gInv0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q k; ext i j; simp [g0, w_periodic]
  · intro q k; ext i j; simp [gInv0, w_periodic]
  · intro i j
    by_cases h : i = j
    · subst h
      have heq : (fun q : R2 => g0 q i i) = fun q => w (q 1) := by funext q; simp [g0]
      rw [heq]; exact w_contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))
    · have heq : (fun q : R2 => g0 q i j) = fun _ => 0 := by funext q; simp [g0, h]
      rw [heq]; exact contDiff_const
  · intro i j
    by_cases h : i = j
    · subst h
      have heq : (fun q : R2 => gInv0 q i i) = fun q => (w (q 1))⁻¹ := by funext q; simp [gInv0]
      rw [heq]; exact (w_contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))).inv fun q => (w_pos _).ne'
    · have heq : (fun q : R2 => gInv0 q i j) = fun _ => 0 := by funext q; simp [gInv0, h]
      rw [heq]; exact contDiff_const
  · intro q i j
    constructor
    · by_cases h : i = j <;> simp [g0, h, eq_comm]
    · by_cases h : i = j <;> simp [gInv0, h, eq_comm]
  · intro q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g0, gInv0, Matrix.mul_apply, mul_inv_cancel₀ (w_pos (q 1)).ne']
  · intro q v hv
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, g0 q i j * v i * v j) =
        w (q 1) * (v 0 ^ 2 + v 1 ^ 2) := by
      simp only [Fin.sum_univ_two, g0, Matrix.of_apply]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h01, h10, zero_mul, add_zero, zero_add]
      ring
    rw [hsum]
    have hvsq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      apply hv; ext j; fin_cases j <;> assumption
    exact mul_pos (w_pos (q 1)) hvsq

private lemma α0_isGraphLagrangian : IsGraphLagrangianTorusInUnitCotangent gInv0 α0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q k; ext i; fin_cases i
    · rfl
    · simp [α0, Real.cos_add_int_mul_two_pi]
  · intro i; fin_cases i
    · exact contDiff_const
    · exact contDiff_const.sub (Real.contDiff_cos.comp (contDiff_apply ℝ ℝ (1 : Fin 2)))
  · intro q
    have hd0 : partialDeriv 0 (fun x => α0 x 1) q = 0 := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => α0 x 1) :=
        contDiff_const.sub (Real.contDiff_cos.comp (contDiff_apply ℝ ℝ (1 : Fin 2)))
      exact (hasDerivAt_coord_0 (hcd.differentiable (by simp) q)).unique
        (by simpa [α0] using hasDerivAt_const (q 0) (1 - Real.cos (q 1)))
    have hd1 : partialDeriv 1 (fun x => α0 x 0) q = 0 := by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 => α0 x 0) := contDiff_const
      exact (hasDerivAt_coord_1 (hcd.differentiable (by simp) q)).unique
        (by simpa [α0] using hasDerivAt_const (q 1) (1 : ℝ))
    rw [hd0, hd1]
  · intro q
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, gInv0, α0, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, h01, h10, zero_mul, add_zero, zero_add]
    have hne : w (q 1) ≠ 0 := (w_pos (q 1)).ne'
    dsimp [w] at hne ⊢
    field_simp [hne]

private lemma partialDeriv_gInv0_0 (q : R2) (j k : Fin 2) :
    partialDeriv 0 (fun x => gInv0 x j k) q = 0 := by
  have hdiff : DifferentiableAt ℝ (fun x => gInv0 x j k) q :=
    (g0_isRiemannianMetricT2.2.2.2.1 j k).differentiable (by simp) q
  exact (hasDerivAt_coord_0 hdiff).unique
    (by simpa [gInv0] using hasDerivAt_const (q 0) (gInv0 q j k))

private lemma partialDeriv_gInv0_1 (q : R2) (j k : Fin 2) :
    partialDeriv 1 (fun x => gInv0 x j k) q =
      if j = k then -(2 * (1 - Real.cos (q 1)) * Real.sin (q 1)) / w (q 1) ^ 2 else 0 := by
  have hdiff : DifferentiableAt ℝ (fun x => gInv0 x j k) q :=
    (g0_isRiemannianMetricT2.2.2.2.1 j k).differentiable (by simp) q
  by_cases hjk : j = k
  · subst hjk
    have hd : HasDerivAt (fun s => gInv0 ![q 0, s] j j)
        (-(2 * (1 - Real.cos (q 1)) * Real.sin (q 1)) / w (q 1) ^ 2) (q 1) := by
      have heq : (fun s => gInv0 ![q 0, s] j j) = fun s => (w s)⁻¹ := by
        funext s; simp [gInv0]
      rw [heq]
      exact (hasDerivAt_w (q 1)).inv (w_pos (q 1)).ne'
    simpa using (hasDerivAt_coord_1 hdiff).unique hd
  · have hd : HasDerivAt (fun s => gInv0 ![q 0, s] j k) 0 (q 1) := by
      simpa [gInv0, hjk] using hasDerivAt_const (q 1) (0 : ℝ)
    simpa [hjk] using (hasDerivAt_coord_1 hdiff).unique hd

/-! ### Section 2: Periodic orbit of period `2π` on `L` -/

private noncomputable def qPer (t : ℝ) : R2 := ![t, 0]
private noncomputable def pPer (_ : ℝ) : R2 := ![1, 0]

private lemma qPer_orbit : IsGeodesicFlowOrbitOnGraph gInv0 α0 qPer pPer := by
  refine ⟨?_, ?_, ?_⟩
  · intro t; ext i; fin_cases i <;> simp [pPer, α0, qPer]
  · intro t i; match i with
    | 0 =>
      have hval : (∑ j : Fin 2, gInv0 (qPer t) 0 j * pPer t j) = 1 := by
        simp [gInv0, qPer, pPer, w]
      rw [hval]
      exact hasDerivAt_id' t
    | 1 =>
      have hval : (∑ j : Fin 2, gInv0 (qPer t) 1 j * pPer t j) = 0 := by
        simp [gInv0, qPer, pPer]
      rw [hval]
      exact hasDerivAt_const t (0 : ℝ)
  · intro t i; match i with
    | 0 =>
      have hval : (-(1 / 2 : ℝ) * ∑ j : Fin 2, ∑ k : Fin 2,
          partialDeriv 0 (fun x => gInv0 x j k) (qPer t) * pPer t j * pPer t k) = 0 := by
        simp [partialDeriv_gInv0_0]
      rw [hval]
      exact hasDerivAt_const t (1 : ℝ)
    | 1 =>
      have hval : (-(1 / 2 : ℝ) * ∑ j : Fin 2, ∑ k : Fin 2,
          partialDeriv 1 (fun x => gInv0 x j k) (qPer t) * pPer t j * pPer t k) = 0 := by
        simp [partialDeriv_gInv0_1, qPer]
      rw [hval]
      exact hasDerivAt_const t (0 : ℝ)

private lemma qPer_periodic : IsPeriodicOnT2 qPer (2 * Real.pi) := by
  refine ⟨![1, 0], fun t i => ?_⟩
  fin_cases i <;> simp [qPer]

/-! ### Section 3: Explicit non-periodic orbit on `L` via closed-form time function `F(y)` -/

/-- Closed-form time map `F(y) = -cos(y/2)/sin(y/2) + y - sin y - π` on `(0, 2π)`. -/
private noncomputable def F (y : ℝ) : ℝ :=
  -(Real.cos (y / 2) / Real.sin (y / 2)) + y - Real.sin y - Real.pi

private lemma sin_half_pos {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    0 < Real.sin (y / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])

private lemma one_sub_cos_eq_two_sin_sq (y : ℝ) :
    1 - Real.cos y = 2 * Real.sin (y / 2) ^ 2 := by
  have h := Real.cos_two_mul' (y / 2)
  have h2 : 2 * (y / 2) = y := by ring
  rw [h2] at h
  have hsc := Real.sin_sq_add_cos_sq (y / 2)
  linarith

private lemma hasDerivAt_F {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    HasDerivAt F (w y / (1 - Real.cos y)) y := by
  have hsp : 0 < Real.sin (y / 2) := sin_half_pos hy
  have hsne : Real.sin (y / 2) ≠ 0 := hsp.ne'
  have hhalf : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) y := (hasDerivAt_id' y).div_const 2
  have hcos : HasDerivAt (fun u : ℝ => Real.cos (u / 2)) (-Real.sin (y / 2) * (1 / 2)) y := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (y / 2)).comp y hhalf
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (u / 2)) (Real.cos (y / 2) * (1 / 2)) y := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (y / 2)).comp y hhalf
  have hquot : HasDerivAt (fun u : ℝ => -(Real.cos (u / 2) / Real.sin (u / 2)))
      (-(((-Real.sin (y / 2) * (1 / 2)) * Real.sin (y / 2) -
        Real.cos (y / 2) * (Real.cos (y / 2) * (1 / 2))) / Real.sin (y / 2) ^ 2)) y :=
    (hcos.div hsin hsne).neg
  have htot := ((hquot.add (hasDerivAt_id' y)).sub (Real.hasDerivAt_sin y)).sub_const Real.pi
  have hval : -(((-Real.sin (y / 2) * (1 / 2)) * Real.sin (y / 2) -
        Real.cos (y / 2) * (Real.cos (y / 2) * (1 / 2))) / Real.sin (y / 2) ^ 2) +
      1 - Real.cos y = w y / (1 - Real.cos y) := by
    have hsc := Real.sin_sq_add_cos_sq (y / 2)
    have h1c := one_sub_cos_eq_two_sin_sq y
    dsimp [w]
    rw [h1c]
    field_simp [hsne]
    nlinarith [hsc]
  rw [hval] at htot
  exact htot

private lemma F_deriv_pos {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    0 < w y / (1 - Real.cos y) := by
  have h1c : 0 < 1 - Real.cos y := by
    rw [one_sub_cos_eq_two_sin_sq]; exact mul_pos two_pos (sq_pos_of_pos (sin_half_pos hy))
  exact div_pos (w_pos y) h1c

private lemma F_continuousOn : ContinuousOn F (Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
  fun _ hy => (hasDerivAt_F hy).continuousAt.continuousWithinAt

private lemma F_strictMono : StrictMonoOn F (Set.Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro x hx y hy hxy
  have hsub : Set.Icc x y ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun u hu =>
    ⟨lt_of_lt_of_le hx.1 hu.1, lt_of_le_of_lt hu.2 hy.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun u => w u / (1 - Real.cos u)) hxy
    (F_continuousOn.mono hsub) (fun u hu => hasDerivAt_F (hsub (Set.Ioo_subset_Icc_self hu)))
  have hpos : 0 < w c / (1 - Real.cos c) := F_deriv_pos (hsub (Set.Ioo_subset_Icc_self hc))
  rw [hslope, div_pos_iff_of_pos_right (sub_pos.mpr hxy)] at hpos
  linarith

private lemma F_pi : F Real.pi = 0 := by
  dsimp [F]
  rw [Real.cos_pi_div_two, zero_div, neg_zero, zero_add, Real.sin_pi, sub_zero, sub_self]

private lemma F_surjective (t : ℝ) : ∃ y ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), F y = t := by
  -- Find `a ∈ (0, π)` with `F a ≤ t` and `b ∈ (π, 2π)` with `t ≤ F b`
  have hex_a : ∃ a ∈ Set.Ioo (0 : ℝ) Real.pi, F a ≤ t := by
    let M : ℝ := max (|t| + 2 * Real.pi + 2) 2
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    let a : ℝ := min (Real.pi / 2) (1 / (2 * M))
    have ha_pos : 0 < a := lt_min (by positivity) (by positivity)
    have ha_lt_pi : a < Real.pi := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
    refine ⟨a, ⟨ha_pos, ha_lt_pi⟩, ?_⟩
    have ha_le_pi2 : a / 2 ≤ Real.pi / 4 := by linarith [min_le_left (Real.pi / 2) (1 / (2 * M))]
    have hcos_ge : 1 / 2 ≤ Real.cos (a / 2) := by
      have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (a / 2) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ ha_le_pi2
      rw [Real.cos_pi_div_four] at h1
      have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hsin_pos : 0 < Real.sin (a / 2) := sin_half_pos ⟨ha_pos, by linarith⟩
    have hsin_le : Real.sin (a / 2) ≤ 1 / (4 * M) := by
      have h1 : Real.sin (a / 2) ≤ a / 2 := Real.sin_le (by positivity)
      have h2 : a / 2 ≤ 1 / (4 * M) :=
        calc a / 2 ≤ (1 / (2 * M)) / 2 := by linarith [min_le_right (Real.pi / 2) (1 / (2 * M))]
          _ = 1 / (4 * M) := by ring
      exact h1.trans h2
    have hcot_ge : 2 * M ≤ Real.cos (a / 2) / Real.sin (a / 2) := by
      rw [le_div_iff₀ hsin_pos]
      calc 2 * M * Real.sin (a / 2) ≤ 2 * M * (1 / (4 * M)) :=
            mul_le_mul_of_nonneg_left hsin_le (by positivity)
        _ = 1 / 2 := by field_simp [hM_pos.ne']; ring
        _ ≤ Real.cos (a / 2) := hcos_ge
    have hM_ge : |t| + 2 * Real.pi + 2 ≤ M := le_max_left _ _
    have hsin_a : -1 ≤ Real.sin a := (abs_le.mp (Real.abs_sin_le_one a)).1
    have ht_lo : -|t| ≤ t := neg_abs_le t
    dsimp [F]
    linarith
  have hex_b : ∃ b ∈ Set.Ioo Real.pi (2 * Real.pi), t ≤ F b := by
    let M : ℝ := max (|t| + 2 * Real.pi + 2) 2
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    let δ : ℝ := min (Real.pi / 2) (1 / (2 * M))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    let b : ℝ := 2 * Real.pi - δ
    have hb_gt_pi : Real.pi < b := by
      dsimp [b]; linarith [min_le_left (Real.pi / 2) (1 / (2 * M)), Real.pi_pos]
    have hb_lt_2pi : b < 2 * Real.pi := by dsimp [b]; linarith
    refine ⟨b, ⟨hb_gt_pi, hb_lt_2pi⟩, ?_⟩
    have hcos_eq : Real.cos (b / 2) = -Real.cos (δ / 2) := by
      have : b / 2 = Real.pi - δ / 2 := by dsimp [b]; ring
      rw [this, Real.cos_pi_sub]
    have hsin_eq : Real.sin (b / 2) = Real.sin (δ / 2) := by
      have : b / 2 = Real.pi - δ / 2 := by dsimp [b]; ring
      rw [this, Real.sin_pi_sub]
    have hδ_le_pi4 : δ / 2 ≤ Real.pi / 4 := by linarith [min_le_left (Real.pi / 2) (1 / (2 * M))]
    have hcos_ge : 1 / 2 ≤ Real.cos (δ / 2) := by
      have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (δ / 2) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hδ_le_pi4
      rw [Real.cos_pi_div_four] at h1
      have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hsin_pos : 0 < Real.sin (δ / 2) := sin_half_pos ⟨hδ_pos, by linarith [min_le_left (Real.pi / 2) (1 / (2 * M)), Real.pi_pos]⟩
    have hsin_le : Real.sin (δ / 2) ≤ 1 / (4 * M) := by
      have h1 : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (by positivity)
      have h2 : δ / 2 ≤ 1 / (4 * M) :=
        calc δ / 2 ≤ (1 / (2 * M)) / 2 := by linarith [min_le_right (Real.pi / 2) (1 / (2 * M))]
          _ = 1 / (4 * M) := by ring
      exact h1.trans h2
    have hcot_ge : 2 * M ≤ Real.cos (δ / 2) / Real.sin (δ / 2) := by
      rw [le_div_iff₀ hsin_pos]
      calc 2 * M * Real.sin (δ / 2) ≤ 2 * M * (1 / (4 * M)) :=
            mul_le_mul_of_nonneg_left hsin_le (by positivity)
        _ = 1 / 2 := by field_simp [hM_pos.ne']; ring
        _ ≤ Real.cos (δ / 2) := hcos_ge
    have hM_ge : |t| + 2 * Real.pi + 2 ≤ M := le_max_left _ _
    have hsin_b : Real.sin b ≤ 1 := (abs_le.mp (Real.abs_sin_le_one b)).2
    have ht_hi : t ≤ |t| := le_abs_self t
    dsimp [F]
    rw [hcos_eq, hsin_eq, neg_div, neg_neg]
    linarith
  obtain ⟨a, ha, hFa⟩ := hex_a
  obtain ⟨b, hb, hFb⟩ := hex_b
  have hsub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) := fun u hu =>
    ⟨lt_of_lt_of_le ha.1 hu.1, lt_of_le_of_lt hu.2 hb.2⟩
  obtain ⟨y, hy_Icc, hy_eq⟩ := intermediate_value_Icc (by linarith [ha.2, hb.1] : a ≤ b)
    (F_continuousOn.mono hsub) ⟨hFa, hFb⟩
  exact ⟨y, hsub hy_Icc, hy_eq⟩

/-- Global inverse `ySol = F⁻¹ : ℝ → (0, 2π)`. -/
private noncomputable def ySol (t : ℝ) : ℝ :=
  Classical.choose (F_surjective t)

private lemma ySol_mem (t : ℝ) : ySol t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
  (Classical.choose_spec (F_surjective t)).1

private lemma F_ySol (t : ℝ) : F (ySol t) = t :=
  (Classical.choose_spec (F_surjective t)).2

private lemma ySol_zero : ySol 0 = Real.pi := by
  have h1 : F (ySol 0) = F Real.pi := by rw [F_ySol, F_pi]
  exact F_strictMono.injOn (ySol_mem 0) ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ h1

private lemma ySol_strictMono : StrictMono ySol := by
  intro t₁ t₂ hlt
  by_contra hle
  have h1 := F_strictMono.monotoneOn (ySol_mem t₂) (ySol_mem t₁) (not_lt.mp hle)
  rw [F_ySol, F_ySol] at h1
  linarith

private lemma ySol_continuousAt (t : ℝ) : ContinuousAt ySol t := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hm := ySol_mem t
  let η : ℝ := min ε (min (ySol t / 2) ((2 * Real.pi - ySol t) / 2))
  have hη_pos : 0 < η := lt_min hε (lt_min (half_pos hm.1) (half_pos (by linarith [hm.2])))
  have hlo_mem : ySol t - η ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [min_le_right ε (min (ySol t / 2) ((2 * Real.pi - ySol t) / 2)),
      min_le_left (ySol t / 2) ((2 * Real.pi - ySol t) / 2), hm.1],
     by linarith [hm.2]⟩
  have hhi_mem : ySol t + η ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [hm.1],
     by linarith [min_le_right ε (min (ySol t / 2) ((2 * Real.pi - ySol t) / 2)),
      min_le_right (ySol t / 2) ((2 * Real.pi - ySol t) / 2), hm.2]⟩
  have ht1 : F (ySol t - η) < t :=
    calc F (ySol t - η) < F (ySol t) := F_strictMono hlo_mem hm (by linarith)
      _ = t := F_ySol t
  have ht2 : t < F (ySol t + η) :=
    calc t = F (ySol t) := (F_ySol t).symm
      _ < F (ySol t + η) := F_strictMono hm hhi_mem (by linarith)
  let δ : ℝ := min (t - F (ySol t - η)) (F (ySol t + η) - t)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ_pos, fun s hs => ?_⟩
  rw [Real.dist_eq, abs_lt] at hs ⊢
  have hlt1 : F (ySol t - η) < F (ySol s) := by
    rw [F_ySol]; linarith [min_le_left (t - F (ySol t - η)) (F (ySol t + η) - t)]
  have hlt2 : F (ySol s) < F (ySol t + η) := by
    rw [F_ySol]; linarith [min_le_right (t - F (ySol t - η)) (F (ySol t + η) - t)]
  have hy1 : ySol t - η < ySol s := by
    by_contra hle
    exact not_lt_of_ge (F_strictMono.monotoneOn (ySol_mem s) hlo_mem (not_lt.mp hle)) hlt1
  have hy2 : ySol s < ySol t + η := by
    by_contra hle
    exact not_lt_of_ge (F_strictMono.monotoneOn hhi_mem (ySol_mem s) (not_lt.mp hle)) hlt2
  exact ⟨by linarith [min_le_left ε (min (ySol t / 2) ((2 * Real.pi - ySol t) / 2))],
    by linarith [min_le_left ε (min (ySol t / 2) ((2 * Real.pi - ySol t) / 2))]⟩

private lemma ySol_continuous : Continuous ySol :=
  continuous_iff_continuousAt.mpr ySol_continuousAt

private lemma hasDerivAt_ySol (t : ℝ) :
    HasDerivAt ySol ((1 - Real.cos (ySol t)) / w (ySol t)) t := by
  have hinv := HasDerivAt.of_local_left_inverse (ySol_continuousAt t)
    (hasDerivAt_F (ySol_mem t)) (F_deriv_pos (ySol_mem t)).ne'
    (Eventually.of_forall F_ySol)
  rwa [inv_div] at hinv

/-- Horizontal coordinate `xSol(t) = ∫_0^t (w (ySol s))⁻¹ ds`. -/
private noncomputable def xSol (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (w (ySol s))⁻¹

private lemma hasDerivAt_xSol (t : ℝ) : HasDerivAt xSol ((w (ySol t))⁻¹) t := by
  have hcont : Continuous (fun s => (w (ySol s))⁻¹) :=
    (w_contDiff.continuous.comp ySol_continuous).inv₀ fun s => (w_pos _).ne'
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt

private noncomputable def qNonPer (t : ℝ) : R2 := ![xSol t, ySol t]
private noncomputable def pNonPer (t : ℝ) : R2 := α0 (qNonPer t)

private lemma qNonPer_orbit : IsGeodesicFlowOrbitOnGraph gInv0 α0 qNonPer pNonPer := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro t i; match i with
    | 0 =>
      have hval : (∑ j : Fin 2, gInv0 (qNonPer t) 0 j * pNonPer t j) = (w (ySol t))⁻¹ := by
        simp [gInv0, pNonPer, α0, qNonPer]
      rw [hval]
      exact hasDerivAt_xSol t
    | 1 =>
      have hval : (∑ j : Fin 2, gInv0 (qNonPer t) 1 j * pNonPer t j) =
          (1 - Real.cos (ySol t)) / w (ySol t) := by
        simp [gInv0, pNonPer, α0, qNonPer, div_eq_inv_mul]
      rw [hval]
      exact hasDerivAt_ySol t
  · intro t i; match i with
    | 0 =>
      have hval : (-(1 / 2 : ℝ) * ∑ j : Fin 2, ∑ k : Fin 2,
          partialDeriv 0 (fun x => gInv0 x j k) (qNonPer t) * pNonPer t j * pNonPer t k) = 0 := by
        simp [partialDeriv_gInv0_0]
      rw [hval]
      exact hasDerivAt_const t (1 : ℝ)
    | 1 =>
      have hval : (-(1 / 2 : ℝ) * ∑ j : Fin 2, ∑ k : Fin 2,
          partialDeriv 1 (fun x => gInv0 x j k) (qNonPer t) * pNonPer t j * pNonPer t k) =
          Real.sin (ySol t) * ((1 - Real.cos (ySol t)) / w (ySol t)) := by
        simp only [Fin.sum_univ_two, partialDeriv_gInv0_1, pNonPer, α0, qNonPer,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, h01, h10,
          zero_mul, add_zero, zero_add]
        have hne : w (ySol t) ≠ 0 := (w_pos (ySol t)).ne'
        have hwdef : 1 + (1 - Real.cos (ySol t)) ^ 2 = w (ySol t) := rfl
        field_simp [hne]
        rw [← hwdef]
        ring
      rw [hval]
      have h1 : HasDerivAt (fun s => 1 - Real.cos (ySol s))
          (Real.sin (ySol t) * ((1 - Real.cos (ySol t)) / w (ySol t))) t := by
        have hcos : HasDerivAt (fun s => Real.cos (ySol s))
            (-Real.sin (ySol t) * ((1 - Real.cos (ySol t)) / w (ySol t))) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_cos (ySol t)).comp t (hasDerivAt_ySol t)
        simpa [neg_mul] using hcos.const_sub 1
      exact h1

private lemma qNonPer_not_periodic : ¬ IsPeriodicOnT2 qNonPer (2 * Real.pi) := by
  rintro ⟨k, hk⟩
  have h1 := hk 0 1
  simp only [qNonPer, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add, ySol_zero] at h1
  have hgt : Real.pi < ySol (2 * Real.pi) :=
    calc Real.pi = ySol 0 := ySol_zero.symm
      _ < ySol (2 * Real.pi) := ySol_strictMono (mul_pos two_pos Real.pi_pos)
  have hlt : ySol (2 * Real.pi) < 2 * Real.pi := (ySol_mem (2 * Real.pi)).2
  have hk_gt : (0 : ℝ) < (k 1 : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt : (k 1 : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk_ge1 : (1 : ℤ) ≤ k 1 := by
    have : (0 : ℤ) < k 1 := by exact_mod_cast hk_gt
    omega
  have hk_ge1_r : (1 : ℝ) ≤ (k 1 : ℝ) := by exact_mod_cast hk_ge1
  linarith

private lemma not_main : ¬ (type_of% @OMA.S_mo_219827.main) := by
  intro hmain
  have hper := hmain g0 gInv0 α0 (2 * Real.pi)
    g0_isRiemannianMetricT2 α0_isGraphLagrangian (by positivity)
    ⟨qPer, pPer, qPer_orbit, qPer_periodic⟩
    qNonPer pNonPer qNonPer_orbit
  exact qNonPer_not_periodic hper

end OMA.P_mo_219827

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219827.main) :=
  OMA.P_mo_219827.not_main
