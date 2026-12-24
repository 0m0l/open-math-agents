import OMAStatements.S_mo_375855
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.Order.OrderDual
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Relation
import Mathlib.Tactic

namespace OMA

open scoped ContDiff Topology
open Set Filter

section Calc

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- second derivative -/
noncomputable abbrev D2 (f : V → ℝ) (y v w : V) : ℝ := fderiv ℝ (fderiv ℝ f) y v w

theorem cda_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F} {y : V}
    (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
  hf.fderiv_right (m := ∞) (by simp)

theorem cda_ev {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F} {y : V}
    (hf : ContDiffAt ℝ ∞ f y) : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 1 f z :=
  (hf.of_le (by exact_mod_cast le_top)).eventually (by simp)

theorem cda_diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V → F} {y : V}
    (hf : ContDiffAt ℝ ∞ f y) : DifferentiableAt ℝ f y :=
  hf.differentiableAt (by simp)

theorem D2_congr {f g : V → ℝ} {y : V} (h : f =ᶠ[𝓝 y] g) (v w : V) : D2 f y v w = D2 g y v w := by
  unfold D2
  rw [h.fderiv.fderiv_eq]

theorem D2_add {f g : V → ℝ} {y : V} (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) (v w : V) :
    D2 (fun z => f z + g z) y v w = D2 f y v w + D2 g y v w := by
  have h : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [cda_ev hf, cda_ev hg] with z h1 h2
    exact fderiv_fun_add (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
  unfold D2
  rw [h.fderiv_eq, fderiv_fun_add (cda_diff (cda_fderiv hf)) (cda_diff (cda_fderiv hg))]
  rfl

theorem D2_mul {f g : V → ℝ} {y : V} (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) (v w : V) :
    D2 (fun z => f z * g z) y v w = f y * D2 g y v w + fderiv ℝ f y v * fderiv ℝ g y w
      + g y * D2 f y v w + fderiv ℝ g y v * fderiv ℝ f y w := by
  have h : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    filter_upwards [cda_ev hf, cda_ev hg] with z h1 h2
    exact fderiv_fun_mul (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
  have h1 := cda_diff hf
  have h2 := cda_diff hg
  have h3 := cda_diff (cda_fderiv hf)
  have h4 := cda_diff (cda_fderiv hg)
  unfold D2
  have h5 := (h1.hasFDerivAt.smul h4.hasFDerivAt).add (h2.hasFDerivAt.smul h3.hasFDerivAt)
  have h6 : fderiv ℝ (fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z) y = _ := h5.fderiv
  rw [h.fderiv_eq, h6]
  simp
  ring

theorem D2_const_mul {f : V → ℝ} {y : V} (hf : ContDiffAt ℝ ∞ f y) (c : ℝ) (v w : V) :
    D2 (fun z => c * f z) y v w = c * D2 f y v w := by
  rw [D2_mul contDiffAt_const hf]
  have : D2 (fun _ : V => c) y v w = 0 := by
    unfold D2
    have : fderiv ℝ (fun _ : V => c) = fun _ => 0 := by
      ext z; simp
    rw [this]; simp
  rw [this]
  simp

theorem fderiv_cos_lin (l : V →L[ℝ] ℝ) (A k : ℝ) :
    fderiv ℝ (fun y => A * Real.cos (k * l y)) = fun y => (-(A * k * Real.sin (k * l y))) • l := by
  ext y v
  have h1 : HasFDerivAt (fun y => k * l y) (k • l) y := l.hasFDerivAt.const_mul k
  have h2 := (h1.cos).const_mul A
  rw [h2.fderiv]
  simp
  ring

theorem D2_cos_lin (l : V →L[ℝ] ℝ) (A k : ℝ) (y v w : V) :
    D2 (fun y => A * Real.cos (k * l y)) y v w = -(A * k ^ 2 * Real.cos (k * l y)) * l v * l w := by
  unfold D2
  rw [fderiv_cos_lin]
  have h1 : HasFDerivAt (fun y => k * l y) (k • l) y := l.hasFDerivAt.const_mul k
  have h2 := (((h1.sin).const_mul (A * k)).neg).smul_const l
  have h3 : fderiv ℝ (fun y => (-(A * k * Real.sin (k * l y))) • l) y = _ := h2.fderiv
  rw [h3]
  simp [-mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  ring

theorem cd_cos_lin (l : V →L[ℝ] ℝ) (A k : ℝ) :
    ContDiff ℝ ∞ (fun y => A * Real.cos (k * l y)) := by
  fun_prop

theorem D2_comp {Φ : W → ℝ} {G : V → W} {y : V} (hΦ : ContDiffAt ℝ ∞ Φ (G y))
    (hG : ContDiffAt ℝ ∞ G y) (v w : V) :
    D2 (fun z => Φ (G z)) y v w = D2 Φ (G y) (fderiv ℝ G y v) (fderiv ℝ G y w)
      + fderiv ℝ Φ (G y) (fderiv ℝ (fderiv ℝ G) y v w) := by
  have h : fderiv ℝ (fun z => Φ (G z)) =ᶠ[𝓝 y]
      fun z => (fderiv ℝ Φ (G z)).comp (fderiv ℝ G z) := by
    filter_upwards [cda_ev hG, hG.continuousAt.eventually (cda_ev hΦ)] with z h1 h2
    exact fderiv_comp z (h2.differentiableAt (by simp)) (h1.differentiableAt (by simp))
  have h1 := cda_diff hG
  have h2 := cda_diff (cda_fderiv hG)
  have h3 := cda_diff (cda_fderiv hΦ)
  unfold D2
  have h4 : DifferentiableAt ℝ (fun z => fderiv ℝ Φ (G z)) y := h3.comp y h1
  rw [h.fderiv_eq, fderiv_clm_comp h4 h2]
  have h5 : fderiv ℝ (fun z => fderiv ℝ Φ (G z)) y = (fderiv ℝ (fderiv ℝ Φ) (G y)).comp (fderiv ℝ G y) :=
    fderiv_comp y h3 h1
  rw [h5]
  simp
  ring

end Calc

theorem cpt_bd {V G : Type*} [NormedAddCommGroup V] [NormedAddCommGroup G] {K : Set V}
    (hK : IsCompact K) {F : V → G} (hF : Continuous F) : ∃ C, ∀ y ∈ K, ‖F y‖ ≤ C :=
  hK.exists_bound_of_continuousOn hF.continuousOn

section Core

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- wiggled graph with a small function whose second derivative dominates q -/
def CoreP (μ : V →L[ℝ] ℝ) (e : V) (c : ℝ) (q : V → ℝ) : Prop :=
  ∀ ε > 0, ∀ R : ℝ, ∃ h θ : V → ℝ, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ θ ∧
    (∀ y (s : ℝ), h (y + s • e) = h y) ∧ (∀ y, |h y - c| ≤ ε) ∧
    ∀ y, ‖y‖ ≤ R → μ y = h y →
      |θ y| ≤ ε ∧ ‖fderiv ℝ θ y‖ ≤ ε ∧ ∀ v, q v - ε * ‖v‖ ^ 2 ≤ D2 θ y v v

theorem core_zero (μ : V →L[ℝ] ℝ) (e : V) (c : ℝ) : CoreP μ e c (fun v => (μ v) ^ 2) := by
  intro ε hε R
  have h1 : ∀ y, HasFDerivAt (fun y => (1 / 2 : ℝ) * (μ y - c) ^ 2) ((μ y - c) • μ) y := by
    intro y
    have := ((μ.hasFDerivAt (x := y)).sub_const c).pow 2
    have := this.const_mul (1 / 2 : ℝ)
    refine this.congr_fderiv ?_
    ext v
    simp
    ring
  have h2 : fderiv ℝ (fun y => (1 / 2 : ℝ) * (μ y - c) ^ 2) = fun y => (μ y - c) • μ := by
    ext y v
    rw [(h1 y).fderiv]
  refine ⟨fun _ => c, fun y => (1 / 2 : ℝ) * (μ y - c) ^ 2, contDiff_const, by fun_prop,
    fun _ _ => rfl, fun y => by simpa using hε.le, fun y _ hy => ⟨by simp [hy, hε.le], ?_, fun v => ?_⟩⟩
  · rw [h2]
    simp [hy, hε.le]
  · unfold D2
    rw [h2]
    have h3 : HasFDerivAt (fun y => (μ y - c) • μ) (μ.smulRight μ) y :=
      ((μ.hasFDerivAt (x := y)).sub_const c).smul_const μ
    rw [h3.fderiv]
    simp
    nlinarith [sq_nonneg ‖v‖]

set_option maxHeartbeats 2000000 in
theorem core_step [ProperSpace V] {μ l : V →L[ℝ] ℝ} {e : V} {c : ℝ} {q : V → ℝ} (hμ : μ e = 1)
    (hl : l e = 0) (H : CoreP μ e c q) : CoreP μ e c (fun v => q v + (l v) ^ 2) := by
  intro ε hε R
  obtain ⟨h, θ, hh, hθ, hinv, hc, hb⟩ := H (ε / 4) (by positivity) (R + ‖e‖)
  have hK := isCompact_closedBall (0 : V) (R + ‖e‖)
  have hc0 : Continuous θ := hθ.continuous
  have hθ1 : ContDiff ℝ ∞ (fderiv ℝ θ) := hθ.fderiv_right (by simp)
  have hθ2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ θ)) := hθ1.fderiv_right (by simp)
  obtain ⟨d0, hd0, H0⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hc0.continuousOn) (ε / 4) (by positivity)
  obtain ⟨d1, hd1, H1⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hθ1.continuous.continuousOn) (ε / 4) (by positivity)
  obtain ⟨d2, hd2, H2⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hθ2.continuous.continuousOn) (ε / 4) (by positivity)
  obtain ⟨δ, hδ, hδ1, hδε, hδ0⟩ : ∃ δ > 0, δ ≤ 1 ∧ δ ≤ ε / 4 ∧ δ * ‖e‖ < min d0 (min d1 d2) := by
    have hm : 0 < min d0 (min d1 d2) := by positivity
    refine ⟨min (min 1 (ε / 4)) (min d0 (min d1 d2) / (‖e‖ + 1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    calc _ ≤ min d0 (min d1 d2) / (‖e‖ + 1) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < min d0 (min d1 d2) := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg e]
  set W : V → ℝ := fun y => μ y - h y with hW
  have hWs : ContDiff ℝ ∞ W := by fun_prop
  have hW1 : ContDiff ℝ ∞ (fderiv ℝ W) := hWs.fderiv_right (by simp)
  have hW2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ W)) := hW1.fderiv_right (by simp)
  obtain ⟨C1, hC1⟩ := cpt_bd (isCompact_closedBall (0 : V) R) hW1.continuous
  obtain ⟨C2, hC2⟩ := cpt_bd (isCompact_closedBall (0 : V) R) hW2.continuous
  set C := max (max C1 C2) 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC1' : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2' : C2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  set N := ‖l‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  set M := 9 / 4 + 5 / 2 * N + (4 * C + 4 * N * C) / δ with hM
  have hM0 : 0 < M := by positivity
  obtain ⟨τ, hτ, hτ1, hτM⟩ : ∃ τ > 0, τ ≤ 1 ∧ τ * M ≤ ε / 2 := by
    refine ⟨min 1 (ε / 2 / M), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ ε / 2 / M * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0.le
      _ = ε / 2 := by field_simp
  have hττ : τ ^ 2 ≤ τ := by nlinarith
  have hsum : 9 / 4 * τ + 5 / 2 * N * τ + (4 * C / δ) * τ + 4 * N * C / δ * τ ≤ ε / 2 := by
    calc _ = τ * M := by rw [hM]; ring
      _ ≤ _ := hτM
  have p1 : 0 ≤ 9 / 4 * τ := by positivity
  have p2 : 0 ≤ 5 / 2 * N * τ := by positivity
  have p3 : 0 ≤ 4 * C / δ * τ := by positivity
  have p4 : 0 ≤ 4 * N * C / δ * τ := by positivity
  set a : V → ℝ := fun y => (τ ^ 2 / 4) * Real.cos ((2 * τ⁻¹) * l y) with ha
  set b : V → ℝ := fun y => (2 * τ ^ 2 / δ) * Real.cos (τ⁻¹ * l y) with hb'
  have has : ContDiff ℝ ∞ a := cd_cos_lin l _ _
  have hbs : ContDiff ℝ ∞ b := cd_cos_lin l _ _
  have hbW : ContDiff ℝ ∞ (fun y => b y * W y) := hbs.mul hWs
  refine ⟨fun y => h y - δ * Real.cos (τ⁻¹ * l y), fun y => θ y + (a y + b y * W y),
    hh.sub (cd_cos_lin l _ _), hθ.add (has.add hbW), ?_, ?_, ?_⟩
  · intro y s
    simp [hinv, hl]
  · intro y
    have h1 := hc y
    have h2 : |δ * Real.cos (τ⁻¹ * l y)| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ]
      nlinarith [Real.abs_cos_le_one (τ⁻¹ * l y)]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · intro y hy hgr
    simp only at hgr
    set ξ := τ⁻¹ * l y with hξ
    have hcos : |Real.cos ξ| ≤ 1 := Real.abs_cos_le_one ξ
    have hsin : |Real.sin ξ| ≤ 1 := Real.abs_sin_le_one ξ
    have hWy : W y = -(δ * Real.cos ξ) := by simp only [hW]; rw [hgr]; ring
    have hWa : |W y| ≤ δ := by
      rw [hWy, abs_neg, abs_mul, abs_of_pos hδ]
      nlinarith
    have hbya : |b y| ≤ 2 * τ ^ 2 / δ := by
      simp only [hb']
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * τ ^ 2 / δ)]
      exact mul_le_of_le_one_right (by positivity) hcos
    set z := y + (δ * Real.cos ξ) • e with hz
    have hse : ‖(δ * Real.cos ξ) • e‖ ≤ δ * ‖e‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
      have := mul_le_mul_of_nonneg_left hcos hδ.le
      nlinarith [norm_nonneg e]
    have hzK : z ∈ Metric.closedBall (0 : V) (R + ‖e‖) := by
      rw [mem_closedBall_zero_iff]
      calc ‖z‖ ≤ ‖y‖ + ‖(δ * Real.cos ξ) • e‖ := norm_add_le _ _
        _ ≤ R + ‖e‖ := by nlinarith [norm_nonneg e]
    have hyK : y ∈ Metric.closedBall (0 : V) (R + ‖e‖) := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_nonneg e]
    have hdist : dist y z < min d0 (min d1 d2) := by
      rw [hz, dist_self_add_right]
      exact hse.trans_lt hδ0
    have hzg : μ z = h z := by
      rw [hz, hinv, map_add, hgr, map_smul, hμ]
      simp
    obtain ⟨b1, b2, b3⟩ := hb z (by simpa using hzK) hzg
    have c1 := H0 y hyK z hzK (hdist.trans_le (min_le_left _ _))
    have c2 := H1 y hyK z hzK (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have c3 := H2 y hyK z hzK (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hyR : y ∈ Metric.closedBall (0 : V) R := by simpa using hy
    have d1' := (hC1 y hyR).trans hC1'
    have d2' := (hC2 y hyR).trans hC2'
    have hfa : fderiv ℝ a y = (-(τ ^ 2 / 4 * (2 * τ⁻¹) * Real.sin (2 * τ⁻¹ * l y))) • l := by
      rw [ha, fderiv_cos_lin]
    have hfb : fderiv ℝ b y = (-(2 * τ ^ 2 / δ * τ⁻¹ * Real.sin ξ)) • l := by
      rw [hb', fderiv_cos_lin]
    have hfan : ‖fderiv ℝ a y‖ ≤ τ / 2 * N := by
      rw [hfa, norm_smul, Real.norm_eq_abs, abs_neg]
      have : τ ^ 2 / 4 * (2 * τ⁻¹) = τ / 2 := by field_simp; ring
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < τ / 2)]
      have := Real.abs_sin_le_one (2 * τ⁻¹ * l y)
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ τ / 2)
      nlinarith
    have hfbn : ‖fderiv ℝ b y‖ ≤ 2 * τ / δ * N := by
      rw [hfb, norm_smul, Real.norm_eq_abs, abs_neg]
      have : 2 * τ ^ 2 / δ * τ⁻¹ = 2 * τ / δ := by field_simp
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < 2 * τ / δ)]
      have := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ 2 * τ / δ)
      nlinarith
    refine ⟨?_, ?_, fun v => ?_⟩
    · have e1 : |a y| ≤ τ ^ 2 / 4 := by
        simp only [ha]
        rw [abs_mul, abs_of_pos (by positivity : 0 < τ ^ 2 / 4)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      have e2 : |b y * W y| ≤ 2 * τ ^ 2 := by
        rw [abs_mul]
        calc _ ≤ 2 * τ ^ 2 / δ * δ := mul_le_mul hbya hWa (abs_nonneg _) (by positivity)
          _ = _ := by field_simp
      rw [Real.dist_eq] at c1
      have e3 : |θ y| ≤ ε / 2 := by
        rw [abs_lt] at c1
        rw [abs_le] at b1 ⊢
        constructor <;> linarith [c1.1, c1.2, b1.1, b1.2]
      calc |θ y + (a y + b y * W y)| ≤ |θ y| + (|a y| + |b y * W y|) :=
            (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
        _ ≤ ε := by linarith
    · have e0 : fderiv ℝ (fun y => θ y + (a y + b y * W y)) y
          = fderiv ℝ θ y + (fderiv ℝ a y + (b y • fderiv ℝ W y + W y • fderiv ℝ b y)) := by
        rw [fderiv_fun_add (hθ.differentiable (by simp) y) ((has.add hbW).differentiable (by simp) y),
          fderiv_fun_add (has.differentiable (by simp) y) (hbW.differentiable (by simp) y),
          fderiv_fun_mul (hbs.differentiable (by simp) y) (hWs.differentiable (by simp) y)]
      rw [e0]
      have e1 : ‖fderiv ℝ θ y‖ ≤ ε / 2 := by
        rw [dist_eq_norm] at c2
        have := norm_le_norm_add_norm_sub' (fderiv ℝ θ y) (fderiv ℝ θ z)
        linarith
      have e2 : ‖b y • fderiv ℝ W y‖ ≤ 2 * τ ^ 2 / δ * C := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hbya d1' (norm_nonneg _) (by positivity)
      have e3 : ‖W y • fderiv ℝ b y‖ ≤ 2 * τ * N := by
        rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ δ * (2 * τ / δ * N) := mul_le_mul hWa hfbn (norm_nonneg _) hδ.le
          _ = _ := by field_simp
      have e4 : 2 * τ ^ 2 / δ * C ≤ 4 * C / δ * τ := by
        have : 2 * τ ^ 2 / δ * C = 2 * C / δ * τ ^ 2 := by ring
        rw [this]
        have h1 := mul_le_mul_of_nonneg_left hττ (by positivity : 0 ≤ 2 * C / δ)
        have h2 : 4 * C / δ * τ = 2 * (2 * C / δ * τ) := by ring
        have h3 : 0 ≤ 2 * C / δ * τ := by positivity
        linarith
      calc _ ≤ ‖fderiv ℝ θ y‖ + (‖fderiv ℝ a y‖ + (‖b y • fderiv ℝ W y‖ + ‖W y • fderiv ℝ b y‖)) :=
            (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
              (add_le_add_right (norm_add_le _ _) _)) _)
        _ ≤ ε := by linarith
    · rw [D2_add hθ.contDiffAt (has.add hbW).contDiffAt, D2_add has.contDiffAt hbW.contDiffAt,
        D2_mul hbs.contDiffAt hWs.contDiffAt]
      have e1 : D2 a y v v = -(Real.cos (2 * ξ)) * l v * l v := by
        rw [ha, D2_cos_lin]
        have : τ ^ 2 / 4 * (2 * τ⁻¹) ^ 2 = 1 := by field_simp; norm_num
        rw [this, one_mul, hξ, mul_assoc 2]
      have e2 : W y * D2 b y v v = 2 * Real.cos ξ ^ 2 * l v * l v := by
        rw [hb', D2_cos_lin, hWy, ← hξ]
        field_simp
      have e3 : |D2 W y v v| ≤ C * ‖v‖ ^ 2 := by
        have := (fderiv ℝ (fderiv ℝ W) y).le_opNorm₂ v v
        rw [Real.norm_eq_abs] at this
        refine this.trans ?_
        have h2 := mul_le_mul_of_nonneg_right d2' (sq_nonneg ‖v‖)
        nlinarith
      have e4 : |b y * D2 W y v v| ≤ 2 * τ ^ 2 / δ * (C * ‖v‖ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul hbya e3 (abs_nonneg _) (by positivity)
      have e5 : |fderiv ℝ b y v| ≤ 2 * τ / δ * N * ‖v‖ := by
        have := (fderiv ℝ b y).le_opNorm v
        rw [Real.norm_eq_abs] at this
        exact this.trans (mul_le_mul_of_nonneg_right hfbn (norm_nonneg _))
      have e6 : |fderiv ℝ W y v| ≤ C * ‖v‖ := by
        have := (fderiv ℝ W y).le_opNorm v
        rw [Real.norm_eq_abs] at this
        exact this.trans (mul_le_mul_of_nonneg_right d1' (norm_nonneg _))
      have e7 : |fderiv ℝ b y v * fderiv ℝ W y v| ≤ 2 * τ / δ * N * ‖v‖ * (C * ‖v‖) := by
        rw [abs_mul]
        exact mul_le_mul e5 e6 (abs_nonneg _) (by positivity)
      have e8 : D2 θ z v v - ε / 4 * ‖v‖ ^ 2 ≤ D2 θ y v v := by
        rw [dist_eq_norm] at c3
        have := (fderiv ℝ (fderiv ℝ θ) y - fderiv ℝ (fderiv ℝ θ) z).le_opNorm₂ v v
        rw [Real.norm_eq_abs] at this
        have h2 := (abs_le.1 this).1
        simp only [_root_.sub_apply] at h2
        have h3 := mul_le_mul_of_nonneg_right c3.le (sq_nonneg ‖v‖)
        unfold D2
        nlinarith
      have e9 := b3 v
      have e10 : Real.cos (2 * ξ) = 2 * Real.cos ξ ^ 2 - 1 := Real.cos_two_mul ξ
      have e11 : 2 * τ ^ 2 / δ * (C * ‖v‖ ^ 2) ≤ 2 * C / δ * τ * ‖v‖ ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hττ (by positivity : 0 ≤ 2 * C / δ * ‖v‖ ^ 2)
        calc _ = 2 * C / δ * ‖v‖ ^ 2 * τ ^ 2 := by ring
          _ ≤ _ := h1
          _ = _ := by ring
      have e12 : (4 * C / δ * τ + 4 * N * C / δ * τ) * ‖v‖ ^ 2 ≤ ε / 2 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have e13 : 0 ≤ 2 * C / δ * τ * ‖v‖ ^ 2 := by positivity
      have e14 := (abs_le.1 e4).1
      have e15 := (abs_le.1 e7).1
      have e16 : 2 * τ / δ * N * ‖v‖ * (C * ‖v‖) = 1 / 2 * (4 * N * C / δ * τ * ‖v‖ ^ 2) := by ring
      have e17 : 4 * C / δ * τ * ‖v‖ ^ 2 = 2 * (2 * C / δ * τ * ‖v‖ ^ 2) := by ring
      rw [e1, e2, e10]
      have e18 : fderiv ℝ W y v * fderiv ℝ b y v = fderiv ℝ b y v * fderiv ℝ W y v := mul_comm _ _
      rw [e18]
      have e19 : -(2 * Real.cos ξ ^ 2 - 1) * l v * l v
          = -(2 * Real.cos ξ ^ 2 * l v * l v) + l v ^ 2 := by ring
      rw [e19]
      rw [add_mul] at e12
      linarith

theorem core_fin {m : ℕ} (i0 : Fin m) (c : ℝ) (s : Finset (Fin m)) (hs : i0 ∉ s) :
    CoreP (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i0) (Pi.single i0 (1 : ℝ)) c
      (fun v => (v i0) ^ 2 + ∑ j ∈ s, (v j) ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using core_zero (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i0) (Pi.single i0 (1 : ℝ)) c
  | insert k s hk ih =>
    have h1 : i0 ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    have h2 : k ≠ i0 := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    have h3 := core_step (l := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k)
      (by simp) (by simp [h2]) (ih h1)
    convert h3 using 2 with v
    rw [Finset.sum_insert hk]
    simp
    ring

theorem core {m : ℕ} (i0 : Fin m) (c : ℝ) (ε : ℝ) (hε : 0 < ε) (R : ℝ) :
    ∃ h θ : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ θ ∧
    (∀ y (s : ℝ), h (y + s • Pi.single i0 (1 : ℝ)) = h y) ∧ (∀ y, |h y - c| ≤ ε) ∧
    ∀ y, ‖y‖ ≤ R → y i0 = h y →
      |θ y| ≤ ε ∧ ‖fderiv ℝ θ y‖ ≤ ε ∧ ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ D2 θ y v v := by
  classical
  obtain ⟨h, θ, h1, h2, h3, h4, h5⟩ := core_fin i0 c (Finset.univ.erase i0) (by simp)
    (min ε (1 / 2)) (by positivity) R
  refine ⟨h, θ, h1, h2, h3, fun y => (h4 y).trans (min_le_left _ _), fun y hy hg => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h5 y hy hg
  refine ⟨g1.trans (min_le_left _ _), g2.trans (min_le_left _ _), fun v => ?_⟩
  have g4 := g3 v
  beta_reduce at g4
  rw [Finset.add_sum_erase _ (fun j => (v j) ^ 2) (Finset.mem_univ i0)] at g4
  have g5 : ‖v‖ ^ 2 ≤ ∑ j, (v j) ^ 2 := by
    have h0 : 0 ≤ ∑ j, (v j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : ‖v‖ ≤ Real.sqrt (∑ j, (v j) ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro j
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (v j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    calc ‖v‖ ^ 2 ≤ Real.sqrt (∑ j, (v j) ^ 2) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt h0
  have g6 := mul_le_mul_of_nonneg_right (min_le_right ε (1 / 2)) (sq_nonneg ‖v‖)
  linarith

end Core

end OMA

namespace OMA

open scoped ContDiff Topology
open Set Filter
open OMA.S_mo_375855

section Germs

variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- regular state at a point of a vector space -/
structure RegE {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : Atlas n X)
    (f : V → X) (φ : V → ℝ) (y : V) : Prop where
  cont : ContinuousAt f y
  sm : ContDiffAt ℝ ∞ φ y
  ch : ∀ b, f y ∈ (A b).source → ContDiffAt ℝ ∞ (fun z => A b (f z)) y ∧
    Function.Injective (fderiv ℝ (fun z => A b (f z)) y)

noncomputable def Lv (Φ : Coordinate n → ℝ) (u v : Coordinate n) : ℝ :=
  D2 Φ u v v + D2 Φ u (Complex.I • v) (Complex.I • v)

/-- the function is strictly plurisubharmonic at a point -/
def GoodE {V : Type*} [TopologicalSpace V] (A : Atlas n X) (f : V → X) (φ : V → ℝ) (y : V) : Prop :=
  ∃ b, f y ∈ (A b).source ∧ ∃ Φ : Coordinate n → ℝ,
    (∀ᶠ u in 𝓝 (A b (f y)), ContDiffAt ℝ ∞ Φ u) ∧ (∀ᶠ z in 𝓝 y, φ z = Φ (A b (f z))) ∧
    ∀ v, v ≠ 0 → 0 < Lv Φ (A b (f y)) v

theorem inj_equiv {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ V = Module.finrank ℝ E) (T : V →L[ℝ] E) (hT : Function.Injective T) :
    ∃ e : V ≃L[ℝ] E, (e : V →L[ℝ] E) = T := by
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (T : V →ₗ[ℝ] E) hT hd).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

theorem nsub_self {G : Type*} [NormedAddCommGroup G] (a : G) : ‖a - a‖ = 0 := by simp

theorem norm_I_smul (v : Coordinate n) : ‖Complex.I • v‖ = ‖v‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem LL0 (hd : Module.finrank ℝ V = Module.finrank ℝ (Coordinate n)) (A : Atlas n X)
    {f : V → X} {φ : V → ℝ} {y0 : V} (hr : ∀ᶠ y in 𝓝 y0, RegE A f φ y) {b : X}
    (hb : f y0 ∈ (A b).source) :
    ∃ (G : Coordinate n → V) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧ ContDiffAt ℝ ∞ G (A b (f y0)) ∧
      G (A b (f y0)) = y0 ∧
      ∀ᶠ y in 𝓝 y0, f y ∈ (A b).source ∧ G (A b (f y)) = y ∧ (∀ᶠ z in 𝓝 y, G (A b (f z)) = z) ∧
        (∀ᶠ u in 𝓝 (A b (f y)), ContDiffAt ℝ ∞ G u) ∧
        ∀ η : V → ℝ, ContDiffAt ℝ ∞ η y → ∀ ε l : ℝ, ‖fderiv ℝ η y‖ ≤ ε →
          (∀ w, l * ‖w‖ ^ 2 ≤ D2 η y w w) → ∀ v, ∃ t, c * ‖v‖ ^ 2 ≤ t ∧ t ≤ C * ‖v‖ ^ 2 ∧
            l * t - C * ε * ‖v‖ ^ 2 ≤ Lv (fun u => η (G u)) (A b (f y)) v := by
  have hr0 := hr.self_of_nhds
  set g : V → Coordinate n := fun z => A b (f z) with hg
  obtain ⟨hg0, hi0⟩ := hr0.ch b hb
  obtain ⟨e, he⟩ := inj_equiv hd _ hi0
  have hfd : HasFDerivAt g (e : V →L[ℝ] Coordinate n) y0 := by
    rw [he]; exact (cda_diff hg0).hasFDerivAt
  set P := hg0.toOpenPartialHomeomorph g hfd (by simp) with hP
  have hPc : ∀ z, P z = g z := fun z => rfl
  have hyP : y0 ∈ P.source := hg0.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hsrc : ∀ᶠ y in 𝓝 y0, f y ∈ (A b).source :=
    hr0.cont.eventually ((A b).open_source.mem_nhds hb)
  -- local inverse is smooth at good points
  have key : ∀ y ∈ P.source, f y ∈ (A b).source → RegE A f φ y → ContDiffAt ℝ ∞ P.symm (g y) := by
    intro y hy hs hR
    obtain ⟨h1, h2⟩ := hR.ch b hs
    obtain ⟨e', he'⟩ := inj_equiv hd _ h2
    have h3 : P.symm (g y) = y := P.left_inv hy
    refine P.contDiffAt_symm (f₀' := e') (P.map_source hy) ?_ ?_
    · rw [h3, he']; exact (cda_diff h1).hasFDerivAt
    · rw [h3]; exact h1
  have hall : ∀ᶠ y in 𝓝 y0, y ∈ P.source ∧ f y ∈ (A b).source ∧ RegE A f φ y :=
    (P.open_source.eventually_mem hyP).and (hsrc.and hr)
  have key2 : ∀ᶠ y in 𝓝 y0, ∀ᶠ u in 𝓝 (g y), ContDiffAt ℝ ∞ P.symm u := by
    filter_upwards [hall.eventually_nhds, P.open_source.mem_nhds hyP] with y h1 h2
    have h3 : ContinuousAt P.symm (g y) := P.continuousAt_symm (P.map_source h2)
    have h4 : P.symm (g y) = y := P.left_inv h2
    have h5 : ∀ᶠ u in 𝓝 (g y), P.symm u ∈ P.source ∧ f (P.symm u) ∈ (A b).source ∧
        RegE A f φ (P.symm u) := by
      have h1' : ∀ᶠ z in 𝓝 (P.symm (g y)), z ∈ P.source ∧ f z ∈ (A b).source ∧ RegE A f φ z := by
        rw [h4]; exact h1
      exact h3.tendsto.eventually h1'
    filter_upwards [h5, P.open_target.mem_nhds (P.map_source h2)] with u h6 h7
    have h8 : g (P.symm u) = u := P.right_inv h7
    have := key _ h6.1 h6.2.1 h6.2.2
    rwa [h8] at this
  have hG0 : ContDiffAt ℝ ∞ P.symm (g y0) := key y0 hyP hb hr0
  have hgc : ContinuousAt g y0 := hg0.continuousAt
  -- bounds
  have b1 : ∀ᶠ y in 𝓝 y0, ‖fderiv ℝ g y‖ < ‖fderiv ℝ g y0‖ + 1 :=
    (cda_fderiv hg0).continuousAt.norm.eventually (gt_mem_nhds (by linarith))
  have b2 : ∀ᶠ y in 𝓝 y0, ‖fderiv ℝ P.symm (g y)‖ < ‖fderiv ℝ P.symm (g y0)‖ + 1 :=
    hgc.eventually ((cda_fderiv hG0).continuousAt.norm.eventually (gt_mem_nhds (by linarith)))
  have b3 : ∀ᶠ y in 𝓝 y0, ‖fderiv ℝ (fderiv ℝ P.symm) (g y)‖ < ‖fderiv ℝ (fderiv ℝ P.symm) (g y0)‖ + 1 :=
    hgc.eventually ((cda_fderiv (cda_fderiv hG0)).continuousAt.norm.eventually
      (gt_mem_nhds (by linarith)))
  set C1 := ‖fderiv ℝ g y0‖ + 1 with hC1
  set C2 := ‖fderiv ℝ P.symm (g y0)‖ + 1 with hC2
  set C3 := ‖fderiv ℝ (fderiv ℝ P.symm) (g y0)‖ + 1 with hC3
  have p1 : 0 < C1 := by positivity
  have p2 : 0 < C2 := by positivity
  have p3 : 0 < C3 := by positivity
  refine ⟨P.symm, 2 / C1 ^ 2, 2 * C2 ^ 2 + 2 * C3, by positivity, by positivity, hG0,
    P.left_inv hyP, ?_⟩
  filter_upwards [hall, key2, b1, b2, b3] with y h1 h2 h3 h4 h5
  have hy : P.symm (g y) = y := P.left_inv h1.1
  refine ⟨h1.2.1, hy, ?_, h2, ?_⟩
  · filter_upwards [P.open_source.mem_nhds h1.1] with z hz using P.left_inv hz
  intro η hη ε l hε hl v
  have hGy := h2.self_of_nhds
  -- the derivative of the inverse is bounded below
  have hlow : ∀ v, ‖v‖ ≤ C1 * ‖fderiv ℝ P.symm (g y) v‖ := by
    intro v
    have q1 : HasFDerivAt g (fderiv ℝ g y) (P.symm (g y)) := by
      rw [hy]; exact (cda_diff (h1.2.2.ch b h1.2.1).1).hasFDerivAt
    have q2 := q1.comp (g y) (cda_diff hGy).hasFDerivAt
    have q3 : (fun u => g (P.symm u)) =ᶠ[𝓝 (g y)] fun u => u := by
      filter_upwards [P.open_target.mem_nhds (P.map_source h1.1)] with u hu using P.right_inv hu
    have q4 : HasFDerivAt (fun u => g (P.symm u)) (ContinuousLinearMap.id ℝ (Coordinate n)) (g y) :=
      (hasFDerivAt_id (g y)).congr_of_eventuallyEq q3
    have q5 := q2.unique q4
    have q6 : fderiv ℝ g y (fderiv ℝ P.symm (g y) v) = v := by
      have := congrArg (fun T => T v) q5
      simpa using this
    calc ‖v‖ = ‖fderiv ℝ g y (fderiv ℝ P.symm (g y) v)‖ := by rw [q6]
      _ ≤ ‖fderiv ℝ g y‖ * ‖fderiv ℝ P.symm (g y) v‖ := (fderiv ℝ g y).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right h3.le (norm_nonneg _)
  have hup : ∀ v, ‖fderiv ℝ P.symm (g y) v‖ ≤ C2 * ‖v‖ := fun v =>
    ((fderiv ℝ P.symm (g y)).le_opNorm v).trans (mul_le_mul_of_nonneg_right h4.le (norm_nonneg _))
  have hsec : ∀ v, |fderiv ℝ η y (fderiv ℝ (fderiv ℝ P.symm) (g y) v v)| ≤ ε * (C3 * ‖v‖ ^ 2) := by
    intro v
    have r1 := (fderiv ℝ η y).le_opNorm (fderiv ℝ (fderiv ℝ P.symm) (g y) v v)
    rw [Real.norm_eq_abs] at r1
    refine r1.trans (mul_le_mul hε ?_ (norm_nonneg _) ((norm_nonneg _).trans hε))
    refine ((fderiv ℝ (fderiv ℝ P.symm) (g y)).le_opNorm₂ v v).trans ?_
    have := mul_le_mul_of_nonneg_right h5.le (sq_nonneg ‖v‖)
    nlinarith
  have hD : ∀ v, l * ‖fderiv ℝ P.symm (g y) v‖ ^ 2 - ε * (C3 * ‖v‖ ^ 2)
      ≤ D2 (fun u => η (P.symm u)) (g y) v v := by
    intro v
    rw [D2_comp (by rw [hy]; exact hη) hGy, hy]
    have := (abs_le.1 (hsec v)).1
    linarith [hl (fderiv ℝ P.symm (g y) v)]
  have hsq : ∀ v, 1 / C1 ^ 2 * ‖v‖ ^ 2 ≤ ‖fderiv ℝ P.symm (g y) v‖ ^ 2 ∧
      ‖fderiv ℝ P.symm (g y) v‖ ^ 2 ≤ C2 ^ 2 * ‖v‖ ^ 2 := by
    intro v
    constructor
    · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      calc ‖v‖ ^ 2 ≤ (C1 * ‖fderiv ℝ P.symm (g y) v‖) ^ 2 := by gcongr; exact hlow v
        _ = _ := by ring
    · calc _ ≤ (C2 * ‖v‖) ^ 2 := by gcongr; exact hup v
        _ = _ := by ring
  have s1 := hsq v
  have s2 := hsq (Complex.I • v)
  have s3 := hD v
  have s4 := hD (Complex.I • v)
  rw [norm_I_smul] at s2 s4
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  refine ⟨‖fderiv ℝ P.symm (g y) v‖ ^ 2 + ‖fderiv ℝ P.symm (g y) (Complex.I • v)‖ ^ 2, ?_, ?_, ?_⟩
  · have : 2 / C1 ^ 2 * ‖v‖ ^ 2 = 1 / C1 ^ 2 * ‖v‖ ^ 2 + 1 / C1 ^ 2 * ‖v‖ ^ 2 := by ring
    linarith [s1.1, s2.1]
  · have : 0 ≤ 2 * C3 * ‖v‖ ^ 2 := by positivity
    linarith [s1.2, s2.2]
  · unfold Lv
    have : 0 ≤ 2 * C2 ^ 2 * ε * ‖v‖ ^ 2 := by positivity
    change _ ≤ D2 (fun u => η (P.symm u)) (g y) v v +
      D2 (fun u => η (P.symm u)) (g y) (Complex.I • v) (Complex.I • v)
    linarith

theorem Lv_add {Φ Ψ : Coordinate n → ℝ} {u : Coordinate n} (h1 : ContDiffAt ℝ ∞ Φ u)
    (h2 : ContDiffAt ℝ ∞ Ψ u) (v : Coordinate n) :
    Lv (fun z => Φ z + Ψ z) u v = Lv Φ u v + Lv Ψ u v := by
  unfold Lv
  rw [D2_add h1 h2, D2_add h1 h2]
  ring

theorem LL1 (hd : Module.finrank ℝ V = Module.finrank ℝ (Coordinate n)) (A : Atlas n X)
    (hA : ∀ a, a ∈ (A a).source) {f : V → X} {φ : V → ℝ} {y0 : V}
    (hr : ∀ᶠ y in 𝓝 y0, RegE A f φ y) :
    ∃ M0 > 0, ∃ ε0 > 0, ∀ᶠ y in 𝓝 y0, ∀ M ≥ M0, ∀ η : V → ℝ, ContDiff ℝ ∞ η →
      ‖fderiv ℝ η y‖ ≤ ε0 → (∀ w, 1 / 2 * ‖w‖ ^ 2 ≤ D2 η y w w) →
      GoodE A f (fun z => φ z + M * η z) y := by
  obtain ⟨G, c, C, hc, hC, hG, hG0, hev⟩ := LL0 hd A hr (hA (f y0))
  set b := f y0
  set g : V → Coordinate n := fun z => A b (f z) with hg
  have hr0 := hr.self_of_nhds
  have hgc : ContinuousAt g y0 := (hr0.ch b (hA _)).1.continuousAt
  have hΦ : ContDiffAt ℝ ∞ (fun u => φ (G u)) (g y0) := by
    refine ContDiffAt.comp (g y0) ?_ hG
    rw [hG0]; exact hr0.sm
  set K := ‖fderiv ℝ (fderiv ℝ (fun u => φ (G u))) (g y0)‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have b3 : ∀ᶠ y in 𝓝 y0, ‖fderiv ℝ (fderiv ℝ (fun u => φ (G u))) (g y)‖ < K :=
    hgc.eventually ((cda_fderiv (cda_fderiv hΦ)).continuousAt.norm.eventually
      (gt_mem_nhds (by linarith)))
  refine ⟨(8 * K + 8) / c, by positivity, c / (4 * (C + 1)), by positivity, ?_⟩
  filter_upwards [hev, hr.eventually_nhds, b3] with y h1 h2 h3 M hM η hη hη1 hη2
  obtain ⟨k1, k2, k3, k4, k5⟩ := h1
  have hφG : ∀ᶠ u in 𝓝 (g y), ContDiffAt ℝ ∞ (fun u => φ (G u)) u := by
    have q1 : ContinuousAt G (g y) := k4.self_of_nhds.continuousAt
    have q2 : ∀ᶠ u in 𝓝 (g y), RegE A f φ (G u) := by
      apply q1.eventually
      change ∀ᶠ z in 𝓝 (G (A b (f y))), _
      rw [k2]; exact h2
    filter_upwards [q2, k4] with u h5 h6 using h5.sm.comp u h6
  have hηG : ∀ᶠ u in 𝓝 (g y), ContDiffAt ℝ ∞ (fun u => M * η (G u)) u := by
    filter_upwards [k4] with u h6 using contDiffAt_const.mul (hη.contDiffAt.comp u h6)
  have hηG' : ContDiffAt ℝ ∞ (fun u => η (G u)) (g y) := hη.contDiffAt.comp _ k4.self_of_nhds
  refine ⟨b, k1, fun u => φ (G u) + M * η (G u), hφG.and hηG |>.mono fun u hu => hu.1.add hu.2,
    ?_, ?_⟩
  · filter_upwards [k3] with z hz
    simp only [hz]
  · intro v hv
    have hv0 : 0 < ‖v‖ ^ 2 := by positivity
    rw [Lv_add hφG.self_of_nhds hηG.self_of_nhds]
    have hm : Lv (fun u => M * η (G u)) (A b (f y)) v = M * Lv (fun u => η (G u)) (A b (f y)) v := by
      unfold Lv
      rw [D2_const_mul hηG', D2_const_mul hηG']
      ring
    rw [hm]
    obtain ⟨t, t1, t2, t3⟩ := k5 η hη.contDiffAt _ _ hη1 hη2 v
    have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
    have hlow : -(2 * K * ‖v‖ ^ 2) ≤ Lv (fun u => φ (G u)) (A b (f y)) v := by
      have w1 : ∀ v : Coordinate n, -(K * ‖v‖ ^ 2) ≤ D2 (fun u => φ (G u)) (A b (f y)) v v := by
        intro v
        have r1 := (fderiv ℝ (fderiv ℝ (fun u => φ (G u))) (g y)).le_opNorm₂ v v
        rw [Real.norm_eq_abs] at r1
        have r2 := (abs_le.1 r1).1
        have r3 := mul_le_mul_of_nonneg_right h3.le (sq_nonneg ‖v‖)
        change _ ≤ fderiv ℝ (fderiv ℝ (fun u => φ (G u))) (g y) v v
        nlinarith
      have w2 := w1 v
      have w3 := w1 (Complex.I • v)
      rw [norm_I_smul] at w3
      unfold Lv
      linarith
    have hCε : C * (c / (4 * (C + 1))) ≤ c / 4 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hL : c / 4 * ‖v‖ ^ 2 ≤ Lv (fun u => η (G u)) (A b (f y)) v := by
      have := mul_le_mul_of_nonneg_right hCε hv0.le
      linarith
    have hMc : 2 * K + 2 ≤ M * (c / 4) := by
      have := (div_le_iff₀ hc).1 hM
      linarith
    have q1 := mul_le_mul_of_nonneg_left hL hM0.le
    have q2 := mul_le_mul_of_nonneg_right hMc hv0.le
    nlinarith

theorem pos_quad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (q : E → ℝ) (hq : Continuous q) (hh : ∀ (s : ℝ) v, q (s • v) = s ^ 2 * q v)
    (hp : ∀ v, v ≠ 0 → 0 < q v) : ∃ κ > 0, ∀ v, κ * ‖v‖ ^ 2 ≤ q v := by
  have hS := isCompact_sphere (0 : E) 1
  rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      have := hh 0 0
      simp at this
      simp [this]
    · exfalso
      have : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      rw [he] at this
      exact this
  · obtain ⟨w, hw, hmin⟩ := hS.exists_isMinOn hne hq.continuousOn
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    refine ⟨q w, hp w hw0, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      have := hh 0 0
      simp at this
      simp [this]
    · have h1 : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
      have h2 : q w ≤ q (‖v‖⁻¹ • v) := hmin h1
      rw [hh] at h2
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 hv
      calc q w * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * q v * ‖v‖ ^ 2 := by gcongr
        _ = q v := by field_simp

theorem Lv_smul (Φ : Coordinate n → ℝ) (u v : Coordinate n) (s : ℝ) :
    Lv Φ u (s • v) = s ^ 2 * Lv Φ u v := by
  unfold Lv D2
  rw [smul_comm Complex.I s v]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

theorem LL2 (hd : Module.finrank ℝ V = Module.finrank ℝ (Coordinate n)) (A : Atlas n X)
    {f : V → X} {φ : V → ℝ} {y0 : V}
    (hr : ∀ᶠ y in 𝓝 y0, RegE A f φ y) (hgood : GoodE A f φ y0) :
    ∃ κ > 0, ∀ᶠ y in 𝓝 y0, ∀ η : V → ℝ, ContDiff ℝ ∞ η →
      ‖fderiv ℝ η y‖ ≤ κ → (∀ w, -κ * ‖w‖ ^ 2 ≤ D2 η y w w) →
      GoodE A f (fun z => φ z + η z) y := by
  obtain ⟨b, hb, Φ, hΦ, hφ, hpos⟩ := hgood
  obtain ⟨G, c, C, hc, hC, hG, hG0, hev⟩ := LL0 hd A hr hb
  set g : V → Coordinate n := fun z => A b (f z) with hg
  have hr0 := hr.self_of_nhds
  have hgc : ContinuousAt g y0 := (hr0.ch b hb).1.continuousAt
  obtain ⟨κ0, hκ0, hκ⟩ := pos_quad (fun v => Lv Φ (g y0) v)
    (by unfold Lv D2; fun_prop) (fun s v => Lv_smul Φ (g y0) v s) hpos
  have hΦ0 := hΦ.self_of_nhds
  have b3 : ∀ᶠ y in 𝓝 y0, ‖fderiv ℝ (fderiv ℝ Φ) (g y) - fderiv ℝ (fderiv ℝ Φ) (g y0)‖ < κ0 / 4 := by
    have h : ContinuousAt (fun u => ‖fderiv ℝ (fderiv ℝ Φ) u - fderiv ℝ (fderiv ℝ Φ) (g y0)‖) (g y0) :=
      ((cda_fderiv (cda_fderiv hΦ0)).continuousAt.sub continuousAt_const).norm
    have h0 : ‖fderiv ℝ (fderiv ℝ Φ) (g y0) - fderiv ℝ (fderiv ℝ Φ) (g y0)‖ < κ0 / 4 := by
      exact (nsub_self (fderiv ℝ (fderiv ℝ Φ) (g y0))).trans_lt (by positivity)
    exact hgc.eventually (h.eventually (gt_mem_nhds h0))
  refine ⟨κ0 / (8 * (C + 1)), by positivity, ?_⟩
  filter_upwards [hev, hgc.eventually hΦ.eventually_nhds, hφ.eventually_nhds, b3] with y h1 h2 h3 h4 η hη hη1 hη2
  obtain ⟨k1, k2, k3, k4, k5⟩ := h1
  have hηG : ∀ᶠ u in 𝓝 (g y), ContDiffAt ℝ ∞ (fun u => η (G u)) u := by
    filter_upwards [k4] with u h6 using hη.contDiffAt.comp u h6
  refine ⟨b, k1, fun u => Φ u + η (G u), h2.and hηG |>.mono fun u hu => hu.1.add hu.2, ?_, ?_⟩
  · filter_upwards [k3, h3] with z hz hz'
    simp only [hz, hz']
  · intro v hv
    have hv0 : 0 < ‖v‖ ^ 2 := by positivity
    rw [Lv_add h2.self_of_nhds hηG.self_of_nhds]
    obtain ⟨t, t1, t2, t3⟩ := k5 η hη.contDiffAt _ _ hη1 hη2 v
    have hlow : κ0 / 2 * ‖v‖ ^ 2 ≤ Lv Φ (A b (f y)) v := by
      have w1 : ∀ v : Coordinate n, D2 Φ (g y0) v v - κ0 / 4 * ‖v‖ ^ 2 ≤ D2 Φ (g y) v v := by
        intro v
        have r1 := (fderiv ℝ (fderiv ℝ Φ) (g y) - fderiv ℝ (fderiv ℝ Φ) (g y0)).le_opNorm₂ v v
        rw [Real.norm_eq_abs] at r1
        have r2 := (abs_le.1 r1).1
        simp only [_root_.sub_apply] at r2
        have r3 := mul_le_mul_of_nonneg_right h4.le (sq_nonneg ‖v‖)
        unfold D2
        nlinarith
      have w2 := w1 v
      have w3 := w1 (Complex.I • v)
      rw [norm_I_smul] at w3
      have w4 := hκ v
      unfold Lv at w4 ⊢
      change _ ≤ D2 Φ (g y) v v + D2 Φ (g y) (Complex.I • v) (Complex.I • v)
      linarith
    have hCκ : C * (κ0 / (8 * (C + 1))) ≤ κ0 / 8 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have q1 := mul_le_mul_of_nonneg_right hCκ hv0.le
    have q2 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ κ0 / (8 * (C + 1)))
    have q3 : κ0 / (8 * (C + 1)) * (C * ‖v‖ ^ 2) = C * (κ0 / (8 * (C + 1))) * ‖v‖ ^ 2 := by ring
    nlinarith

end Germs

end OMA

namespace OMA

open scoped ContDiff Topology
open Set Filter
open OMA.S_mo_375855

section Moves

variable {n : ℕ} {X : Type} [TopologicalSpace X]

theorem RegE.congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Atlas n X}
    {f f' : V → X} {φ φ' : V → ℝ} {y : V} (h : RegE A f φ y) (h1 : ∀ᶠ z in 𝓝 y, f' z = f z)
    (h2 : ∀ᶠ z in 𝓝 y, φ' z = φ z) : RegE A f' φ' y := by
  have h1' : f' =ᶠ[𝓝 y] f := h1
  have h2' : φ' =ᶠ[𝓝 y] φ := h2
  refine ⟨h.cont.congr h1'.symm, h.sm.congr_of_eventuallyEq h2', fun b hb => ?_⟩
  rw [h1.self_of_nhds] at hb
  obtain ⟨k1, k2⟩ := h.ch b hb
  have h3 : (fun z => A b (f' z)) =ᶠ[𝓝 y] fun z => A b (f z) := by
    filter_upwards [h1] with z hz
    rw [hz]
  exact ⟨k1.congr_of_eventuallyEq h3, by rw [h3.fderiv_eq]; exact k2⟩

theorem RegE.comp {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {A : Atlas n X} {f : V → X} {φ : V → ℝ} {T : V' → V} {y : V'}
    (h : RegE A f φ (T y)) (hT : ContDiffAt ℝ ∞ T y) (hi : Function.Injective (fderiv ℝ T y)) :
    RegE A (fun z => f (T z)) (fun z => φ (T z)) y := by
  refine ⟨ContinuousAt.comp (f := T) h.cont hT.continuousAt, h.sm.comp y hT, fun b hb => ?_⟩
  obtain ⟨k1, k2⟩ := h.ch b hb
  refine ⟨k1.comp y hT, ?_⟩
  have h1 : fderiv ℝ (fun z => A b (f (T z))) y
      = (fderiv ℝ (fun z => A b (f z)) (T y)).comp (fderiv ℝ T y) :=
    fderiv_comp y (cda_diff k1) (cda_diff hT)
  rw [h1]
  exact k2.comp hi

theorem GoodE.congr {V : Type*} [TopologicalSpace V] {A : Atlas n X}
    {f f' : V → X} {φ φ' : V → ℝ} {y : V} (h : GoodE A f φ y) (h1 : ∀ᶠ z in 𝓝 y, f' z = f z)
    (h2 : ∀ᶠ z in 𝓝 y, φ' z = φ z) : GoodE A f' φ' y := by
  obtain ⟨b, hb, Φ, k1, k2, k3⟩ := h
  have h0 := h1.self_of_nhds
  refine ⟨b, by rw [h0]; exact hb, Φ, by rw [h0]; exact k1, ?_, by rw [h0]; exact k3⟩
  filter_upwards [h1, h2, k2] with z a1 a2 a3
  rw [a1, a2, a3]

theorem GoodE.comp {V V' : Type*} [TopologicalSpace V] [TopologicalSpace V'] {A : Atlas n X}
    {f : V → X} {φ : V → ℝ} {T : V' → V} {y : V'} (h : GoodE A f φ (T y)) (hT : ContinuousAt T y) :
    GoodE A (fun z => f (T z)) (fun z => φ (T z)) y := by
  obtain ⟨b, hb, Φ, k1, k2, k3⟩ := h
  exact ⟨b, hb, Φ, k1, hT.tendsto.eventually k2, k3⟩

theorem RegE.add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Atlas n X}
    {f : V → X} {φ η : V → ℝ} {y : V} (h : RegE A f φ y) (hη : ContDiffAt ℝ ∞ η y) :
    RegE A f (fun z => φ z + η z) y := ⟨h.cont, h.sm.add hη, h.ch⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GoodE.eventually (hd : Module.finrank ℝ V = Module.finrank ℝ (Coordinate n)) {A : Atlas n X}
    {f : V → X} {φ : V → ℝ} {y0 : V} (hr : ∀ᶠ y in 𝓝 y0, RegE A f φ y) (hgood : GoodE A f φ y0) :
    ∀ᶠ y in 𝓝 y0, GoodE A f φ y := by
  obtain ⟨κ, hκ, h⟩ := LL2 hd A hr hgood
  filter_upwards [h] with y hy
  have h1 := hy (fun _ => 0) contDiff_const (by simp [hκ.le]) (fun w => by
    have : D2 (fun _ : V => (0 : ℝ)) y w w = 0 := by
      unfold D2
      have : fderiv ℝ (fun _ : V => (0 : ℝ)) = fun _ => 0 := by ext z; simp
      rw [this]; simp
    rw [this]
    have : 0 ≤ κ * ‖w‖ ^ 2 := by positivity
    linarith)
  simpa using h1

theorem bump {s t : Set V} (hs : IsClosed s) (ht : IsOpen t) (hst : s ⊆ t) :
    ∃ ρ : V → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ y ∈ s, ∀ᶠ z in 𝓝 y, ρ z = 1) ∧
      (∀ y ∉ t, ∀ᶠ z in 𝓝 y, ρ z = 0) ∧ ∀ y, 0 ≤ ρ y ∧ ρ y ≤ 1 := by
  obtain ⟨f, h0, h1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ V) ht.isClosed_compl hs (by
      rw [Set.disjoint_left]; intro x hx hx'; exact hx (hst hx'))
  refine ⟨f, f.contMDiff.contDiff, eventually_nhdsSet_iff_forall.1 h1,
    fun y hy => eventually_nhdsSet_iff_forall.1 h0 y hy, fun y => ⟨(hf y).1, (hf y).2⟩⟩

/-- compactness version of LL1 -/
theorem LL1c (hd : Module.finrank ℝ V = Module.finrank ℝ (Coordinate n)) (A : Atlas n X)
    (hA : ∀ a, a ∈ (A a).source) {f : V → X} {φ : V → ℝ} {Q : Set V} (hQ : IsCompact Q)
    (hr : ∀ y0 ∈ Q, ∀ᶠ y in 𝓝 y0, RegE A f φ y) :
    ∃ M0 > 0, ∃ ε0 > 0, ∀ y ∈ Q, ∀ M ≥ M0, ∀ η : V → ℝ, ContDiff ℝ ∞ η →
      ‖fderiv ℝ η y‖ ≤ ε0 → (∀ w, 1 / 2 * ‖w‖ ^ 2 ≤ D2 η y w w) →
      GoodE A f (fun z => φ z + M * η z) y := by
  refine hQ.induction_on (p := fun s => ∃ M0 > 0, ∃ ε0 > 0, ∀ y ∈ s, ∀ M ≥ M0, ∀ η : V → ℝ,
      ContDiff ℝ ∞ η → ‖fderiv ℝ η y‖ ≤ ε0 → (∀ w, 1 / 2 * ‖w‖ ^ 2 ≤ D2 η y w w) →
      GoodE A f (fun z => φ z + M * η z) y) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => hy.elim⟩
  · rintro s t hst ⟨M0, h1, ε0, h2, h3⟩
    exact ⟨M0, h1, ε0, h2, fun y hy => h3 y (hst hy)⟩
  · rintro s t ⟨M0, h1, ε0, h2, h3⟩ ⟨M1, k1, ε1, k2, k3⟩
    refine ⟨max M0 M1, by positivity, min ε0 ε1, by positivity, ?_⟩
    rintro y (hy | hy) M hM η hη e1 e2
    · exact h3 y hy M ((le_max_left _ _).trans hM) η hη (e1.trans (min_le_left _ _)) e2
    · exact k3 y hy M ((le_max_right _ _).trans hM) η hη (e1.trans (min_le_right _ _)) e2
  · intro y0 hy0
    obtain ⟨M0, h1, ε0, h2, h3⟩ := LL1 hd A hA (hr y0 hy0)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h3, M0, h1, ε0, h2, fun y hy => hy⟩

theorem LL2c (hd : Module.finrank ℝ V = Module.finrank ℝ (Coordinate n)) (A : Atlas n X)
    {f : V → X} {φ : V → ℝ} {Q : Set V} (hQ : IsCompact Q)
    (hr : ∀ y0 ∈ Q, ∀ᶠ y in 𝓝 y0, RegE A f φ y) (hgood : ∀ y0 ∈ Q, GoodE A f φ y0) :
    ∃ κ > 0, ∃ δ > 0, ∀ y ∈ Q, ∀ z, dist z y < δ → ∀ η : V → ℝ, ContDiff ℝ ∞ η →
      ‖fderiv ℝ η z‖ ≤ κ → (∀ w, -κ * ‖w‖ ^ 2 ≤ D2 η z w w) →
      GoodE A f (fun z => φ z + η z) z := by
  refine hQ.induction_on (p := fun s => ∃ κ > 0, ∃ δ > 0, ∀ y ∈ s, ∀ z, dist z y < δ →
      ∀ η : V → ℝ, ContDiff ℝ ∞ η →
      ‖fderiv ℝ η z‖ ≤ κ → (∀ w, -κ * ‖w‖ ^ 2 ≤ D2 η z w w) →
      GoodE A f (fun z => φ z + η z) z) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => hy.elim⟩
  · rintro s t hst ⟨M0, h1, ε0, h2, h3⟩
    exact ⟨M0, h1, ε0, h2, fun y hy => h3 y (hst hy)⟩
  · rintro s t ⟨κ0, h1, ε0, h2, h3⟩ ⟨κ1, k1, ε1, k2, k3⟩
    refine ⟨min κ0 κ1, by positivity, min ε0 ε1, by positivity, ?_⟩
    rintro y (hy | hy) z hz η hη e1 e2
    · refine h3 y hy z (hz.trans_le (min_le_left _ _)) η hη (e1.trans (min_le_left _ _)) fun w => ?_
      have := mul_le_mul_of_nonneg_right (min_le_left κ0 κ1) (sq_nonneg ‖w‖)
      linarith [e2 w]
    · refine k3 y hy z (hz.trans_le (min_le_right _ _)) η hη (e1.trans (min_le_right _ _)) fun w => ?_
      have := mul_le_mul_of_nonneg_right (min_le_right κ0 κ1) (sq_nonneg ‖w‖)
      linarith [e2 w]
  · intro y0 hy0
    obtain ⟨κ, h1, h3⟩ := LL2 hd A (hr y0 hy0) (hgood y0 hy0)
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨Metric.ball y0 (δ / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)),
      κ, h1, δ / 2, by positivity, fun y hy z hz => h4 ?_⟩
    have := dist_triangle z y y0
    rw [Metric.mem_ball] at hy
    linarith

end Moves

section LemmaA

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

theorem near_thick {E : Type*} [PseudoMetricSpace E] {S : Set E} {a b c : ℝ} {y z : E}
    (hz : z ∈ Metric.thickening a S) (h : dist y z ≤ b) (hc : a + b ≤ c) :
    y ∈ Metric.thickening c S := by
  rw [Metric.mem_thickening_iff] at hz ⊢
  obtain ⟨p, hp, h1⟩ := hz
  exact ⟨p, hp, by linarith [dist_triangle y z p]⟩

set_option maxHeartbeats 1000000 in
theorem lemA (hd : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (Coordinate n)) (A : Atlas n X)
    (hA : ∀ a, a ∈ (A a).source) {Ω N : Set (Fin m → ℝ)} (hΩ : IsOpen Ω) (hN : IsOpen N)
    (hNΩ : N ⊆ Ω) {f : (Fin m → ℝ) → X} {φ : (Fin m → ℝ) → ℝ} (hR : ∀ y ∈ Ω, RegE A f φ y)
    (i0 : Fin m) (c : ℝ) {C : Set (Fin m → ℝ)} (hC : IsCompact C) (hCΩ : C ⊆ Ω)
    (hCc : ∀ y ∈ C, y i0 = c) (hCN : ∀ y ∈ C, y ∈ N ∨ GoodE A f φ y) :
    ∃ (f' : (Fin m → ℝ) → X) (φ' : (Fin m → ℝ) → ℝ) (K : Set (Fin m → ℝ)), IsCompact K ∧ K ⊆ N ∧
      (∀ y ∉ K, f' y = f y ∧ φ' y = φ y) ∧ (∀ y ∈ Ω, RegE A f' φ' y) ∧
      ∀ y ∈ C, GoodE A f' φ' y := by
  have hRe : ∀ y ∈ Ω, ∀ᶠ z in 𝓝 y, RegE A f φ z := fun y hy => by
    filter_upwards [hΩ.mem_nhds hy] with z hz using hR z hz
  set Gs : Set (Fin m → ℝ) := {y | y ∈ Ω ∧ GoodE A f φ y} with hGs
  have hGo : IsOpen Gs := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hΩ.mem_nhds hy.1, hy.2.eventually hd (hRe y hy.1)] with z h1 h2 using ⟨h1, h2⟩
  set C0 := C \ Gs with hC0
  have hC0c : IsCompact C0 := hC.diff hGo
  have hC0N : C0 ⊆ N := by
    rintro y ⟨h1, h2⟩
    rcases hCN y h1 with h | h
    · exact h
    · exact (h2 ⟨hCΩ h1, h⟩).elim
  obtain ⟨d5, hd5, hd5N⟩ := hC0c.exists_cthickening_subset_open hN hC0N
  obtain ⟨d, hdef⟩ : ∃ d, d5 = 5 * d := ⟨d5 / 5, by ring⟩
  have hd0 : 0 < d := by linarith
  subst hdef
  have ct : ∀ a b : ℝ, 0 < b → a < b → Metric.cthickening a C0 ⊆ Metric.thickening b C0 :=
    fun a b h1 h2 => Metric.cthickening_subset_thickening' h1 h2 C0
  have tc : ∀ a : ℝ, Metric.thickening a C0 ⊆ Metric.cthickening a C0 :=
    fun a => Metric.thickening_subset_cthickening a C0
  obtain ⟨ρ, hρ, hρ1, hρ0, hρb⟩ := bump (Metric.isClosed_cthickening (δ := d) (E := C0))
    (Metric.isOpen_thickening (δ := 2 * d) (E := C0)) (ct _ _ (by linarith) (by linarith))
  obtain ⟨χ, hχ, hχ1, hχ0, hχb⟩ := bump (Metric.isClosed_cthickening (δ := 3 * d) (E := C0))
    (Metric.isOpen_thickening (δ := 4 * d) (E := C0)) (ct _ _ (by linarith) (by linarith))
  have hK3 : IsCompact (Metric.cthickening (3 * d) C0) := hC0c.cthickening
  have hK4 : IsCompact (Metric.cthickening (4 * d) C0) := hC0c.cthickening
  have hρ' : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ.fderiv_right (by simp)
  have hρ'' : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ ρ)) := hρ'.fderiv_right (by simp)
  have hχ' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  obtain ⟨C1', hC1'⟩ := cpt_bd hK3 hρ'.continuous
  obtain ⟨C2', hC2'⟩ := cpt_bd hK3 hρ''.continuous
  obtain ⟨C3', hC3'⟩ := cpt_bd hK4 hχ'.continuous
  obtain ⟨C1, hC10, hC1⟩ : ∃ C1, 0 ≤ C1 ∧ ∀ y ∈ Metric.cthickening (3 * d) C0, ‖fderiv ℝ ρ y‖ ≤ C1 :=
    ⟨max C1' 0, le_max_right _ _, fun y hy => (hC1' y hy).trans (le_max_left _ _)⟩
  obtain ⟨C2, hC20, hC2⟩ : ∃ C2, 0 ≤ C2 ∧ ∀ y ∈ Metric.cthickening (3 * d) C0,
      ‖fderiv ℝ (fderiv ℝ ρ) y‖ ≤ C2 :=
    ⟨max C2' 0, le_max_right _ _, fun y hy => (hC2' y hy).trans (le_max_left _ _)⟩
  obtain ⟨C3, hC30, hC3⟩ : ∃ C3, 0 ≤ C3 ∧ ∀ y, ‖fderiv ℝ χ y‖ ≤ C3 := by
    refine ⟨max C3' 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Metric.thickening (4 * d) C0
    · exact (hC3' y (tc _ hy)).trans (le_max_left _ _)
    · have : χ =ᶠ[𝓝 y] fun _ => 0 := hχ0 y hy
      rw [this.fderiv_eq]
      simp
  -- constants
  have hQ1Ω : Metric.cthickening d C0 ⊆ Ω :=
    ((ct d (5 * d) (by linarith) (by linarith)).trans (tc _)).trans (hd5N.trans hNΩ)
  obtain ⟨M, hM, ε0, hε0, L1⟩ := LL1c hd A hA (Q := Metric.cthickening d C0) hC0c.cthickening
    (fun y hy => hRe y (hQ1Ω hy))
  have hQ2c : IsCompact (C \ Metric.thickening (d / 2) C0) := hC.diff Metric.isOpen_thickening
  have hQ2g : ∀ y ∈ C \ Metric.thickening (d / 2) C0, GoodE A f φ y := by
    rintro y ⟨h1, h2⟩
    by_contra h3
    exact h2 (Metric.self_subset_thickening (by linarith) C0 ⟨h1, fun h4 => h3 h4.2⟩)
  obtain ⟨κ, hκ, δ, hδ, L2⟩ := LL2c hd A hQ2c (fun y hy => hRe y (hCΩ hy.1)) hQ2g
  obtain ⟨R0, hR0⟩ := hC.isBounded.subset_closedBall (0 : Fin m → ℝ)
  obtain ⟨ε, hε, e1, e2, e3, e4, e5, e6⟩ : ∃ ε > 0, ε ≤ d / 2 ∧ ε ≤ δ / 2 ∧ ε ≤ 1 ∧ ε ≤ ε0 ∧
      ε * (M * (1 + 2 * C1 + C2)) ≤ κ ∧ ε * C3 ≤ 1 / 2 := by
    refine ⟨min (min (d / 2) (δ / 2)) (min (min 1 ε0) (min (κ / (M * (1 + 2 * C1 + C2))) (1 / (2 * (C3 + 1))))),
      by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · rw [← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · have h1 : min (min (d / 2) (δ / 2)) (min (min 1 ε0) (min (κ / (M * (1 + 2 * C1 + C2))) (1 / (2 * (C3 + 1)))))
          ≤ 1 / (2 * (C3 + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      refine (mul_le_mul_of_nonneg_right h1 hC30).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  obtain ⟨h, θ, hh, hθ, hinv, hhc, hg⟩ := core i0 c ε hε (R0 + 1)
  set e : Fin m → ℝ := Pi.single i0 (1 : ℝ) with he
  have hen : ‖e‖ = 1 := by rw [he, Pi.norm_single]; simp
  set ψ : (Fin m → ℝ) → ℝ := fun y => χ y * (h y - c) with hψ
  have hψs : ContDiff ℝ ∞ ψ := hχ.mul (hh.sub contDiff_const)
  set H : (Fin m → ℝ) → (Fin m → ℝ) := fun y => y + ψ y • e with hH
  have hHs : ContDiff ℝ ∞ H := contDiff_id.add (hψs.smul contDiff_const)
  have hψb : ∀ y, |ψ y| ≤ ε := by
    intro y
    simp only [hψ]
    rw [abs_mul, abs_of_nonneg (hχb y).1]
    calc _ ≤ 1 * ε := mul_le_mul (hχb y).2 (hhc y) (abs_nonneg _) zero_le_one
      _ = ε := one_mul _
  have hHd : ∀ y, dist (H y) y ≤ ε := by
    intro y
    simp only [hH]
    rw [dist_self_add_left, norm_smul, hen, mul_one, Real.norm_eq_abs]
    exact hψb y
  have hHid : ∀ y ∉ Metric.thickening (4 * d) C0, H y = y := by
    intro y hy
    simp only [hH, hψ]
    rw [(hχ0 y hy).self_of_nhds]
    simp
  set θ' : (Fin m → ℝ) → ℝ := fun z => M * (ρ z * θ z) with hθ'
  have hθ's : ContDiff ℝ ∞ θ' := contDiff_const.mul (hρ.mul hθ)
  have hHΩ : ∀ y ∈ Ω, H y ∈ Ω := by
    intro y hy
    by_cases h4 : y ∈ Metric.thickening (4 * d) C0
    · exact hNΩ (hd5N (tc _ (near_thick h4 (hHd y) (by linarith))))
    · rw [hHid y h4]; exact hy
  have hHinj : ∀ y, Function.Injective (fderiv ℝ H y) := by
    intro y
    have h1 : HasFDerivAt H (ContinuousLinearMap.id ℝ _ + (fderiv ℝ ψ y).smulRight e) y :=
      (hasFDerivAt_id y).add ((hψs.differentiable (by simp) y).hasFDerivAt.smul_const e)
    rw [h1.fderiv, injective_iff_map_eq_zero]
    intro v hv
    have h2 : v = -(fderiv ℝ ψ y v) • e := by
      have : v + (fderiv ℝ ψ y v) • e = 0 := by simpa using hv
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left this
    have h3 : fderiv ℝ ψ y e = (h y - c) * fderiv ℝ χ y e := by
      have k1 : HasFDerivAt ψ (χ y • fderiv ℝ h y + (h y - c) • fderiv ℝ χ y) y :=
        (hχ.differentiable (by simp) y).hasFDerivAt.mul
          ((hh.differentiable (by simp) y).hasFDerivAt.sub_const c)
      have k2 : fderiv ℝ h y e = 0 := by
        have k3 : HasDerivAt (fun s : ℝ => h (y + s • e)) (fderiv ℝ h y e) 0 := by
          have k4 : HasDerivAt (fun s : ℝ => y + s • e) e 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
          have k5 : HasFDerivAt h (fderiv ℝ h y) (y + (0 : ℝ) • e) := by
            simpa using (hh.differentiable (by simp) y).hasFDerivAt
          exact k5.comp_hasDerivAt (0 : ℝ) k4
        have k6 : (fun s : ℝ => h (y + s • e)) = fun _ => h y := by
          ext s; exact hinv y s
        rw [k6] at k3
        exact k3.unique (hasDerivAt_const _ _)
      rw [k1.fderiv]
      simp [k2]
    have h4 : |fderiv ℝ ψ y e| ≤ 1 / 2 := by
      rw [h3, abs_mul]
      have k1 := (fderiv ℝ χ y).le_opNorm e
      rw [hen, mul_one, Real.norm_eq_abs] at k1
      calc _ ≤ ε * C3 := mul_le_mul (hhc y) (k1.trans (hC3 y)) (abs_nonneg _) hε.le
        _ ≤ _ := e6
    set s := fderiv ℝ ψ y v with hs
    have h5 : s = -s * fderiv ℝ ψ y e := by
      conv_lhs => rw [hs, h2]
      simp
    have h6 : s * (1 + fderiv ℝ ψ y e) = 0 := by linarith
    have h7 : 1 + fderiv ℝ ψ y e ≠ 0 := by
      have := (abs_le.1 h4).1
      intro h8
      linarith
    have h8 : s = 0 := (mul_eq_zero.1 h6).resolve_right h7
    rw [h2, h8]
    simp
  refine ⟨fun y => f (H y), fun y => φ (H y) + θ' (H y), Metric.cthickening (4 * d) C0, hK4,
    ((ct _ (5 * d) (by linarith) (by linarith)).trans (tc _)).trans hd5N, ?_, ?_, ?_⟩
  · intro y hy
    have h1 : y ∉ Metric.thickening (4 * d) C0 := fun h => hy (tc _ h)
    have h2 : y ∉ Metric.thickening (2 * d) C0 := fun h =>
      h1 (Metric.thickening_mono (by linarith) _ h)
    show f (H y) = f y ∧ φ (H y) + θ' (H y) = φ y
    rw [hHid y h1]
    refine ⟨rfl, ?_⟩
    simp only [hθ']
    rw [(hρ0 y h2).self_of_nhds]
    simp
  · intro y hy
    exact ((hR _ (hHΩ y hy)).add hθ's.contDiffAt).comp hHs.contDiffAt (hHinj y)
  · intro y hy
    refine GoodE.comp (T := H) (φ := fun z => φ z + θ' z) ?_ hHs.continuous.continuousAt
    -- points of the wiggled graph
    have graph : H y ∈ Metric.thickening (2 * d) C0 → |θ (H y)| ≤ ε ∧ ‖fderiv ℝ θ (H y)‖ ≤ ε ∧
        ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ D2 θ (H y) v v := by
      intro hz
      have h1 : y ∈ Metric.thickening (3 * d) C0 :=
        near_thick (b := ε) hz (by rw [dist_comm]; exact hHd y) (by linarith)
      have h2 : χ y = 1 := (hχ1 y (tc _ h1)).self_of_nhds
      apply hg
      · have h3 : ‖y‖ ≤ R0 := by simpa using hR0 hy
        have h4 := hHd y
        rw [dist_eq_norm] at h4
        have h5 := norm_le_norm_add_norm_sub' (H y) y
        linarith
      · have h3 : H y = y + (h y - c) • e := by simp only [hH, hψ]; rw [h2, one_mul]
        rw [h3, hinv, Pi.add_apply, Pi.smul_apply, he, Pi.single_eq_same, hCc y hy]
        simp
    by_cases hz : H y ∈ Metric.thickening d C0
    · obtain ⟨g1, g2, g3⟩ := graph (Metric.thickening_mono (by linarith) _ hz)
      have h1 := L1 (H y) (tc _ hz) M le_rfl θ hθ (g2.trans e4) g3
      refine h1.congr (Eventually.of_forall fun _ => rfl) ?_
      filter_upwards [hρ1 (H y) (tc _ hz)] with z hz1
      simp only [hθ']
      rw [hz1, one_mul]
    · have hy2 : y ∈ C \ Metric.thickening (d / 2) C0 :=
        ⟨hy, fun h1 => hz (near_thick h1 (hHd y) (by linarith))⟩
      refine L2 y hy2 (H y) (by linarith [hHd y]) θ' hθ's ?_ ?_
      · by_cases hz2 : H y ∈ Metric.thickening (2 * d) C0
        · obtain ⟨g1, g2, g3⟩ := graph hz2
          have h3 : H y ∈ Metric.cthickening (3 * d) C0 :=
            tc _ (Metric.thickening_mono (by linarith) _ hz2)
          have h4 : HasFDerivAt θ' (M • (ρ (H y) • fderiv ℝ θ (H y) + θ (H y) • fderiv ℝ ρ (H y))) (H y) :=
            ((hρ.differentiable (by simp) _).hasFDerivAt.mul
              (hθ.differentiable (by simp) _).hasFDerivAt).const_mul M
          rw [h4.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hM]
          have h5 : ‖ρ (H y) • fderiv ℝ θ (H y) + θ (H y) • fderiv ℝ ρ (H y)‖ ≤ ε + ε * C1 := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρb _).1]
              calc _ ≤ 1 * ε := mul_le_mul (hρb _).2 g2 (norm_nonneg _) zero_le_one
                _ = ε := one_mul _
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul g1 (hC1 _ h3) (norm_nonneg _) hε.le
          have h6 := mul_le_mul_of_nonneg_left h5 hM.le
          have h7 : 0 ≤ ε * (M * (C1 + C2)) := by positivity
          linarith
        · have : θ' =ᶠ[𝓝 (H y)] fun _ => 0 := by
            filter_upwards [hρ0 _ hz2] with z hz3
            simp only [hθ']; rw [hz3]; simp
          rw [this.fderiv_eq]
          simp [hκ.le]
      · intro w
        by_cases hz2 : H y ∈ Metric.thickening (2 * d) C0
        · obtain ⟨g1, g2, g3⟩ := graph hz2
          have h3 : H y ∈ Metric.cthickening (3 * d) C0 :=
            tc _ (Metric.thickening_mono (by linarith) _ hz2)
          rw [hθ', D2_const_mul (hρ.mul hθ).contDiffAt, D2_mul hρ.contDiffAt hθ.contDiffAt]
          have k1 : 0 ≤ ρ (H y) * D2 θ (H y) w w :=
            mul_nonneg (hρb _).1 ((by positivity : 0 ≤ 1 / 2 * ‖w‖ ^ 2).trans (g3 w))
          have k2 : |fderiv ℝ ρ (H y) w| ≤ C1 * ‖w‖ :=
            ((fderiv ℝ ρ (H y)).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hC1 _ h3) (norm_nonneg _))
          have k3 : |fderiv ℝ θ (H y) w| ≤ ε * ‖w‖ :=
            ((fderiv ℝ θ (H y)).le_opNorm w).trans (mul_le_mul_of_nonneg_right g2 (norm_nonneg _))
          have k4 : |fderiv ℝ ρ (H y) w * fderiv ℝ θ (H y) w| ≤ C1 * ‖w‖ * (ε * ‖w‖) := by
            rw [abs_mul]
            exact mul_le_mul k2 k3 (abs_nonneg _) (by positivity)
          have k5 : |D2 ρ (H y) w w| ≤ C2 * ‖w‖ * ‖w‖ :=
            ((fderiv ℝ (fderiv ℝ ρ) (H y)).le_opNorm₂ w w).trans (by gcongr; exact hC2 _ h3)
          have k6 : |θ (H y) * D2 ρ (H y) w w| ≤ ε * (C2 * ‖w‖ * ‖w‖) := by
            rw [abs_mul]
            exact mul_le_mul g1 k5 (abs_nonneg _) hε.le
          have k7 : fderiv ℝ θ (H y) w * fderiv ℝ ρ (H y) w = fderiv ℝ ρ (H y) w * fderiv ℝ θ (H y) w :=
            mul_comm _ _
          rw [k7]
          have k8 := (abs_le.1 k4).1
          have k9 := (abs_le.1 k6).1
          have k10 : -(ε * (2 * C1 + C2) * ‖w‖ ^ 2) ≤ ρ (H y) * D2 θ (H y) w w
              + fderiv ℝ ρ (H y) w * fderiv ℝ θ (H y) w + θ (H y) * D2 ρ (H y) w w
              + fderiv ℝ ρ (H y) w * fderiv ℝ θ (H y) w := by
            have : ε * (2 * C1 + C2) * ‖w‖ ^ 2 = 2 * (C1 * ‖w‖ * (ε * ‖w‖)) + ε * (C2 * ‖w‖ * ‖w‖) := by
              ring
            linarith
          have k11 := mul_le_mul_of_nonneg_left k10 hM.le
          have k12 := mul_le_mul_of_nonneg_right e5 (sq_nonneg ‖w‖)
          have k13 : 0 ≤ ε * M * ‖w‖ ^ 2 := by positivity
          have k14 : ε * (M * (1 + 2 * C1 + C2)) * ‖w‖ ^ 2
              = ε * M * ‖w‖ ^ 2 + M * (ε * (2 * C1 + C2) * ‖w‖ ^ 2) := by ring
          linarith
        · have : θ' =ᶠ[𝓝 (H y)] fun _ => 0 := by
            filter_upwards [hρ0 _ hz2] with z hz3
            simp only [hθ']; rw [hz3]; simp
          rw [D2_congr this]
          have h9 : D2 (fun _ : Fin m → ℝ => (0 : ℝ)) (H y) w w = 0 := by
            unfold D2
            have : fderiv ℝ (fun _ : Fin m → ℝ => (0 : ℝ)) = fun _ => 0 := by ext z; simp
            rw [this]; simp
          rw [h9]
          have : 0 ≤ κ * ‖w‖ ^ 2 := by positivity
          linarith

end LemmaA

end OMA

namespace OMA

open scoped ContDiff Topology
open Set Filter
open OMA.S_mo_375855

section Osgood

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

theorem cauchy_bd {f : E → F} {x0 : E} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hd : ∀ y ∈ Metric.ball x0 (2 * r), DifferentiableAt ℂ f y)
    (hb : ∀ y ∈ Metric.ball x0 (2 * r), ‖f y‖ ≤ C) :
    ∀ x ∈ Metric.ball x0 r, ‖fderiv ℂ f x‖ ≤ 2 * C / r := by
  intro x hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hin : ∀ z : ℂ, ‖z‖ ≤ r / (2 * ‖w‖) → x + z • w ∈ Metric.ball x0 (2 * r) := by
    intro z hz
    have h1 : ‖z • w‖ ≤ r / 2 := by
      rw [norm_smul]
      calc _ ≤ r / (2 * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right hz hw'.le
        _ = r / 2 := by field_simp
    have h2 := dist_triangle (x + z • w) x x0
    rw [dist_self_add_left] at h2
    rw [Metric.mem_ball] at hx ⊢
    linarith
  have hda : ∀ z : ℂ, ‖z‖ ≤ r / (2 * ‖w‖) →
      HasDerivAt (fun z : ℂ => f (x + z • w)) (fderiv ℂ f (x + z • w) w) z := by
    intro z hz
    have h1 : HasDerivAt (fun z : ℂ => x + z • w) w z := by
      simpa using ((hasDerivAt_id z).smul_const w).const_add x
    exact (hd _ (hin z hz)).hasFDerivAt.comp_hasDerivAt z h1
  have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r / (2 * ‖w‖)) (C := C)
    (f := fun z : ℂ => f (x + z • w)) (by positivity) (by
      refine DifferentiableOn.diffContOnCl fun z hz => ?_
      have : z ∈ Metric.closedBall (0 : ℂ) (r / (2 * ‖w‖)) := Metric.closure_ball_subset_closedBall hz
      exact (hda z (by simpa using this)).differentiableAt.differentiableWithinAt)
    (fun z hz => hb _ (hin z (by simpa using (Metric.sphere_subset_closedBall hz))))
  rw [(hda 0 (by simp; positivity)).deriv] at h1
  simp only [zero_smul, add_zero] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem diff_dir {f : E → F} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (v : E) :
    DifferentiableOn ℂ (fun x => fderiv ℂ f x v) U := by
  intro x0 hx0
  refine DifferentiableAt.differentiableWithinAt ?_
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hfa : ∀ y ∈ U, DifferentiableAt ℂ f y := fun y hy => hf.differentiableAt (hU.mem_nhds hy)
  have hev : ∀ᶠ y in 𝓝 x0, y ∈ U ∧ ‖f y‖ ≤ ‖f x0‖ + 1 := by
    refine Filter.Eventually.and (hU.mem_nhds hx0) ?_
    exact ((hfa x0 hx0).continuousAt.norm.eventually_lt continuousAt_const (by linarith)).mono
      fun y hy => le_of_lt hy
  obtain ⟨r0, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨r, hrdef⟩ : ∃ r, r0 = 4 * r := ⟨r0 / 4, by ring⟩
  subst hrdef
  have hr : 0 < r := by linarith
  set C := ‖f x0‖ + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  have hbd := cauchy_bd (f := f) (x0 := x0) (r := 2 * r) (C := C) (by linarith) hC0
    (fun y hy => hfa y (hball y (by convert hy using 2; ring)).1)
    (fun y hy => (hball y (by convert hy using 2; ring)).2)
  set ρ := r / (‖v‖ + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρv : ρ * ‖v‖ < r := by
    rw [hρ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hin : ∀ x ∈ Metric.ball x0 r, ∀ z : ℂ, ‖z‖ ≤ ρ → x + z • v ∈ Metric.ball x0 (2 * r) := by
    intro x hx z hz
    have h1 : ‖z • v‖ < r := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_lt hρv
    have h2 := dist_triangle (x + z • v) x x0
    rw [dist_self_add_left] at h2
    rw [Metric.mem_ball] at hx ⊢
    linarith
  have hinU : ∀ y ∈ Metric.ball x0 (2 * r), y ∈ U := fun y hy =>
    (hball y (Metric.ball_subset_ball (by linarith) hy)).1
  have hcm : ∀ θ, ‖circleMap 0 ρ θ‖ = ρ := by
    intro θ
    rw [norm_circleMap_zero, abs_of_pos hρ0]
  set k : ℝ → ℂ := fun θ => deriv (circleMap 0 ρ) θ * ((circleMap 0 ρ θ - 0) ^ 2)⁻¹ with hk
  have hkc : Continuous k := by
    simp only [hk, deriv_circleMap]
    refine ((continuous_circleMap 0 ρ).mul continuous_const).mul
      ((((continuous_circleMap 0 ρ).sub continuous_const).pow 2).inv₀ fun θ h => ?_)
    have := hcm θ
    have h1 : circleMap 0 ρ θ = 0 := by simpa using h
    rw [h1, norm_zero] at this
    linarith
  have hform : ∀ x ∈ Metric.ball x0 r, fderiv ℂ f x v
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, k θ • f (x + circleMap 0 ρ θ • v) := by
    intro x hx
    have hl : Continuous fun z : ℂ => x + z • v := by fun_prop
    have h1 := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      (U := (fun z : ℂ => x + z • v) ⁻¹' U) (hU.preimage hl) (c := 0) (w₀ := 0) (R := ρ)
      (f := fun z : ℂ => f (x + z • v))
      (fun z hz => hinU _ (hin x hx z (by simpa using hz)))
      (fun z hz => by
        have h2 : DifferentiableAt ℂ (fun z : ℂ => x + z • v) z := by fun_prop
        exact ((hfa _ hz).comp z h2).differentiableWithinAt)
      (Metric.mem_ball_self hρ0)
    have h3 : deriv (fun z : ℂ => f (x + z • v)) 0 = fderiv ℂ f x v := by
      have h4 : HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
      have h5 : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • v) := by
        have h6 : x ∈ U := hinU x (Metric.ball_subset_ball (by linarith) hx)
        simpa using (hfa x h6).hasFDerivAt
      exact (h5.comp_hasDerivAt (0 : ℂ) h4).deriv
    rw [← h3, ← h1, circleIntegral]
    simp only [hk, mul_smul]
  have hcont : ∀ x ∈ Metric.ball x0 r, Continuous fun θ => k θ • f (x + circleMap 0 ρ θ • v) := by
    intro x hx
    refine hkc.smul ?_
    refine hf.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
    exact hinU _ (hin x hx _ (hcm θ).le)
  have hx0b : x0 ∈ Metric.ball x0 r := Metric.mem_ball_self hr
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨Bk, hBk⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hkc.continuousOn
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
    (F := fun x θ => k θ • f (x + circleMap 0 ρ θ • v))
    (F' := fun x θ => k θ • fderiv ℂ f (x + circleMap 0 ρ θ • v)) (x₀ := x0)
    (s := Metric.ball x0 r) (bound := fun θ => Bk * (2 * C / (2 * r))) (Metric.ball_mem_nhds _ hr)
    (by
      filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
      exact (hcont x hx).aestronglyMeasurable)
    ((hcont x0 hx0b).intervalIntegrable _ _)
    (by
      refine Measurable.aestronglyMeasurable ?_
      refine hkc.measurable.smul ?_
      refine (measurable_fderiv ℂ f).comp ?_
      exact (by fun_prop : Continuous fun θ => x0 + circleMap 0 ρ θ • v).measurable)
    (by
      refine Eventually.of_forall fun θ hθ x hx => ?_
      rw [norm_smul]
      have h1 := hBk θ (uIoc_subset_uIcc hθ)
      exact mul_le_mul h1 (hbd _ (hin x hx _ (hcm θ).le)) (norm_nonneg _) ((norm_nonneg _).trans h1))
    intervalIntegrable_const
    (by
      refine Eventually.of_forall fun θ hθ x hx => ?_
      refine HasFDerivAt.const_smul ?_ _
      have h1 := (hfa _ (hinU _ (hin x hx _ (hcm θ).le))).hasFDerivAt
      have h2 : HasFDerivAt (fun x : E => x + circleMap 0 ρ θ • v) (ContinuousLinearMap.id ℂ E) x :=
        (hasFDerivAt_id x).add_const _
      have h3 := h1.comp x h2
      rw [ContinuousLinearMap.comp_id] at h3
      exact h3)
  have h9 := (hmain.differentiableAt.const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹))
  refine h9.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x0 hr] with x hx
  exact hform x hx

theorem osgood_nat (k : ℕ) : ∀ {f : E → F} {U : Set E}, IsOpen U → DifferentiableOn ℂ f U →
    ContDiffOn ℂ k f U := by
  induction k with
  | zero => intro f U hU hf; exact contDiffOn_zero.2 hf.continuousOn
  | succ k ih =>
    intro f U hU hf
    have : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by norm_cast
    rw [this, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hf, by simp, ?_⟩
    rw [contDiffOn_clm_apply]
    exact fun v => ih hU (diff_dir hU hf v)

theorem osgood {f : E → F} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ∞ f U := contDiffOn_infty.2 fun k => osgood_nat k hU hf

end Osgood

section Trans

variable {n : ℕ} {X : Type} [TopologicalSpace X]

theorem trans_ev {A : Atlas n X} (hA : ComplexAtlas A) {a b : X} {x : X} (ha : x ∈ (A a).source)
    (hb : x ∈ (A b).source) :
    ∀ᶠ u in 𝓝 (A a x), u ∈ (A a).target ∧ (A a).symm u ∈ (A b).source ∧
      DifferentiableAt ℂ (fun u => A b ((A a).symm u)) u := by
  have h1 : (A a).target ∈ 𝓝 (A a x) := (A a).open_target.mem_nhds ((A a).map_source ha)
  have h2 : ∀ᶠ u in 𝓝 (A a x), (A a).symm u ∈ (A b).source := by
    refine ((A a).continuousAt_symm ((A a).map_source ha)).eventually_mem ?_
    rw [(A a).left_inv ha]
    exact (A b).open_source.mem_nhds hb
  filter_upwards [h1, h2] with u hu1 hu2
  refine ⟨hu1, hu2, ?_⟩
  have := hA.2 a b ((A a).symm u) ((A a).map_target hu1) hu2
  rwa [(A a).right_inv hu1] at this

theorem trans_smoothC {A : Atlas n X} (hA : ComplexAtlas A) {a b : X} {x : X}
    (ha : x ∈ (A a).source) (hb : x ∈ (A b).source) :
    ContDiffAt ℂ ∞ (fun u => A b ((A a).symm u)) (A a x) := by
  obtain ⟨U, hU1, hU, hxU⟩ := eventually_nhds_iff.1 (trans_ev hA ha hb)
  exact (osgood hU fun u hu => (hU1 u hu).2.2.differentiableWithinAt).contDiffAt (hU.mem_nhds hxU)

theorem trans_smooth {A : Atlas n X} (hA : ComplexAtlas A) {a b : X} {x : X}
    (ha : x ∈ (A a).source) (hb : x ∈ (A b).source) :
    ContDiffAt ℝ ∞ (fun u => A b ((A a).symm u)) (A a x) :=
  (trans_smoothC hA ha hb).restrict_scalars ℝ

theorem trans_inj {A : Atlas n X} (hA : ComplexAtlas A) {a b : X} {x : X}
    (ha : x ∈ (A a).source) (hb : x ∈ (A b).source) :
    Function.Injective (fderiv ℝ (fun u => A b ((A a).symm u)) (A a x)) := by
  have h1 := cda_diff (trans_smooth hA ha hb)
  have h2 := cda_diff (trans_smooth hA hb ha)
  have h3 : (fun u => A a ((A b).symm (A b ((A a).symm u)))) =ᶠ[𝓝 (A a x)] id := by
    filter_upwards [trans_ev hA ha hb] with u hu
    rw [(A b).left_inv hu.2.1, (A a).right_inv hu.1]
    rfl
  have h4 : HasFDerivAt (fun u => A a ((A b).symm (A b ((A a).symm u))))
      ((fderiv ℝ (fun u => A a ((A b).symm u)) (A b x)).comp
        (fderiv ℝ (fun u => A b ((A a).symm u)) (A a x))) (A a x) := by
    have h5 : HasFDerivAt (fun u => A a ((A b).symm u)) (fderiv ℝ (fun u => A a ((A b).symm u)) (A b x))
        ((fun u => A b ((A a).symm u)) (A a x)) := by
      show HasFDerivAt _ _ (A b ((A a).symm (A a x)))
      rw [(A a).left_inv ha]
      exact h2.hasFDerivAt
    exact h5.comp (A a x) h1.hasFDerivAt
  have h6 := h4.unique (h3.symm.hasFDerivAt_iff.1 (hasFDerivAt_id _))
  intro v w hvw
  have h7 := congrArg (fun T : Coordinate n →L[ℝ] Coordinate n => T v) h6
  have h8 := congrArg (fun T : Coordinate n →L[ℝ] Coordinate n => T w) h6
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h7 h8
  rw [← h7, hvw, h8]

end Trans

end OMA

namespace OMA

open scoped ContDiff Topology
open Set Filter
open OMA.S_mo_375855

section State

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def RegX (A : Atlas n X) (S : X → X × ℝ) (x : X) : Prop :=
  ∀ a, x ∈ (A a).source →
    RegE A (fun u => (S ((A a).symm u)).1) (fun u => (S ((A a).symm u)).2) (A a x)

def GoodX (A : Atlas n X) (S : X → X × ℝ) (x : X) : Prop :=
  ∀ a, x ∈ (A a).source →
    GoodE A (fun u => (S ((A a).symm u)).1) (fun u => (S ((A a).symm u)).2) (A a x)

theorem symm_ev {E : Type*} [TopologicalSpace E] (e : OpenPartialHomeomorph X E) {x : X}
    (hx : x ∈ e.source) {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) : ∀ᶠ u in 𝓝 (e x), p (e.symm u) := by
  refine (e.continuousAt_symm (e.map_source hx)).eventually ?_
  rwa [e.left_inv hx]

theorem RegX.congr {A : Atlas n X} {S S' : X → X × ℝ} {x : X} (h : RegX A S x)
    (h1 : ∀ᶠ y in 𝓝 x, S' y = S y) : RegX A S' x := by
  intro a ha
  refine (h a ha).congr ?_ ?_ <;>
  · filter_upwards [symm_ev (A a) ha h1] with u hu
    rw [hu]

theorem GoodX.congr {A : Atlas n X} {S S' : X → X × ℝ} {x : X} (h : GoodX A S x)
    (h1 : ∀ᶠ y in 𝓝 x, S' y = S y) : GoodX A S' x := by
  intro a ha
  refine (h a ha).congr ?_ ?_ <;>
  · filter_upwards [symm_ev (A a) ha h1] with u hu
    rw [hu]

theorem regX_of {A : Atlas n X} (hA : ComplexAtlas A) {S : X → X × ℝ} {a x : X}
    (hx : x ∈ (A a).source)
    (h : RegE A (fun u => (S ((A a).symm u)).1) (fun u => (S ((A a).symm u)).2) (A a x)) :
    RegX A S x := by
  intro b hb
  have h0 : A a ((A b).symm (A b x)) = A a x := by rw [(A b).left_inv hb]
  rw [← h0] at h
  have h1 := RegE.comp (T := fun u => A a ((A b).symm u)) h (trans_smooth hA hb hx)
    (trans_inj hA hb hx)
  refine h1.congr ?_ ?_ <;>
  · filter_upwards [trans_ev hA hb hx] with u hu
    rw [(A a).left_inv hu.2.1]

theorem goodX_of {A : Atlas n X} (hA : ComplexAtlas A) {S : X → X × ℝ} {a x : X}
    (hx : x ∈ (A a).source)
    (h : GoodE A (fun u => (S ((A a).symm u)).1) (fun u => (S ((A a).symm u)).2) (A a x)) :
    GoodX A S x := by
  intro b hb
  have h0 : A a ((A b).symm (A b x)) = A a x := by rw [(A b).left_inv hb]
  rw [← h0] at h
  have h1 := GoodE.comp (T := fun u => A a ((A b).symm u)) h (trans_smooth hA hb hx).continuousAt
  refine h1.congr ?_ ?_ <;>
  · filter_upwards [trans_ev hA hb hx] with u hu
    rw [(A a).left_inv hu.2.1]

theorem regX_id {A : Atlas n X} (hA : ComplexAtlas A) (x : X) : RegX A (fun y => (y, 0)) x := by
  intro a ha
  refine ⟨(A a).continuousAt_symm ((A a).map_source ha), contDiffAt_const, fun b hb => ?_⟩
  simp only [(A a).left_inv ha] at hb
  exact ⟨trans_smooth hA ha hb, trans_inj hA ha hb⟩

theorem goodX_open {A : Atlas n X} (hA : ComplexAtlas A) {S : X → X × ℝ} (hS : ∀ x, RegX A S x) :
    IsOpen {x | GoodX A S x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxa := hA.1 x
  have h1 : ∀ᶠ u in 𝓝 (A x x), RegE A (fun u => (S ((A x).symm u)).1)
      (fun u => (S ((A x).symm u)).2) u := by
    filter_upwards [(A x).open_target.mem_nhds ((A x).map_source hxa)] with u hu
    have := hS _ x ((A x).map_target hu)
    rwa [(A x).right_inv hu] at this
  have h2 := GoodE.eventually rfl h1 (hx x hxa)
  have h3 := ((A x).continuousAt hxa).eventually h2
  filter_upwards [h3, (A x).open_source.mem_nhds hxa] with y hy hys
  exact goodX_of hA hys hy

variable {m : ℕ}

/-- real chart -/
noncomputable def ch (A : Atlas n X) (L : (Fin m → ℝ) ≃L[ℝ] Coordinate n) (a : X) :
    OpenPartialHomeomorph X (Fin m → ℝ) :=
  (A a).transHomeomorph L.symm.toHomeomorph

variable {A : Atlas n X} {L : (Fin m → ℝ) ≃L[ℝ] Coordinate n}

theorem ch_apply (a x : X) : ch A L a x = L.symm (A a x) := rfl
theorem ch_symm (a : X) (u) : (ch A L a).symm u = (A a).symm (L u) := rfl
theorem ch_source (a : X) : (ch A L a).source = (A a).source := rfl

theorem linj {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (T : V ≃L[ℝ] W) (v : V) : Function.Injective (fderiv ℝ (fun x => T x) v) := by
  have : HasFDerivAt (fun x => T x) (T : V →L[ℝ] W) v := T.hasFDerivAt
  rw [this.fderiv]
  exact T.injective

theorem RegX.toV {S : X → X × ℝ} {x a : X} (h : RegX A S x) (hx : x ∈ (ch A L a).source) :
    RegE A (fun u => (S ((ch A L a).symm u)).1) (fun u => (S ((ch A L a).symm u)).2) (ch A L a x) := by
  have h1 := h a hx
  have h0 : L (ch A L a x) = A a x := by rw [ch_apply]; simp
  rw [← h0] at h1
  exact RegE.comp (T := fun u => L u) h1 L.contDiff.contDiffAt (linj L _)

theorem GoodX.toV {S : X → X × ℝ} {x a : X} (h : GoodX A S x) (hx : x ∈ (ch A L a).source) :
    GoodE A (fun u => (S ((ch A L a).symm u)).1) (fun u => (S ((ch A L a).symm u)).2) (ch A L a x) := by
  have h1 := h a hx
  have h0 : L (ch A L a x) = A a x := by rw [ch_apply]; simp
  rw [← h0] at h1
  exact GoodE.comp (T := fun u => L u) h1 L.continuous.continuousAt

theorem regX_ofV (hA : ComplexAtlas A) {S : X → X × ℝ} {x a : X} (hx : x ∈ (ch A L a).source)
    (h : RegE A (fun u => (S ((ch A L a).symm u)).1) (fun u => (S ((ch A L a).symm u)).2)
      (ch A L a x)) : RegX A S x := by
  refine regX_of hA (a := a) hx ?_
  have h1 := RegE.comp (T := fun u => L.symm u) (y := A a x) h L.symm.contDiff.contDiffAt (linj L.symm _)
  simpa [ch_symm] using h1

theorem goodX_ofV (hA : ComplexAtlas A) {S : X → X × ℝ} {x a : X} (hx : x ∈ (ch A L a).source)
    (h : GoodE A (fun u => (S ((ch A L a).symm u)).1) (fun u => (S ((ch A L a).symm u)).2)
      (ch A L a x)) : GoodX A S x := by
  refine goodX_of hA (a := a) hx ?_
  have h1 := GoodE.comp (T := fun u => L.symm u) (y := A a x) h L.symm.continuous.continuousAt
  simpa [ch_symm] using h1

theorem img_compact {E : Type*} [TopologicalSpace E] (e : OpenPartialHomeomorph X E) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ e.target) : IsCompact (e.symm '' K) :=
  hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)

theorem img_open {E : Type*} [TopologicalSpace E] (e : OpenPartialHomeomorph X E) {K : Set E}
    (hK : IsOpen K) (hKt : K ⊆ e.target) : IsOpen (e.symm '' K) :=
  e.symm.isOpen_image_of_subset_source hK hKt

theorem mem_img {E : Type*} [TopologicalSpace E] (e : OpenPartialHomeomorph X E) {K : Set E}
    (hKt : K ⊆ e.target) {x : X} : x ∈ e.symm '' K ↔ x ∈ e.source ∧ e x ∈ K := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e.map_target (hKt hu), by rw [e.right_inv (hKt hu)]; exact hu⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e x, h2, e.left_inv h1⟩

/-- transplanting a modification -/
theorem glue [T2Space X] (hA : ComplexAtlas A) {S : X → X × ℝ} (hS : ∀ x, RegX A S x) (a : X)
    {K : Set (Fin m → ℝ)} (hK : IsCompact K) (hKt : K ⊆ (ch A L a).target)
    (Sh : (Fin m → ℝ) → X × ℝ) (h1 : ∀ u ∉ K, Sh u = S ((ch A L a).symm u))
    (h2 : ∀ u ∈ (ch A L a).target, RegE A (fun u => (Sh u).1) (fun u => (Sh u).2) u) :
    ∃ S' : X → X × ℝ, (∀ x ∉ (ch A L a).symm '' K, S' x = S x) ∧ (∀ x, RegX A S' x) ∧
      ∀ u ∈ (ch A L a).target, GoodE A (fun u => (Sh u).1) (fun u => (Sh u).2) u →
        GoodX A S' ((ch A L a).symm u) := by
  classical
  set e := ch A L a with he
  set S' : X → X × ℝ := fun x => if x ∈ e.source then Sh (e x) else S x with hS'
  have k1 : ∀ x ∉ e.symm '' K, S' x = S x := by
    intro x hx
    simp only [hS']
    split_ifs with hs
    · rw [h1, e.left_inv hs]
      intro h; exact hx ⟨_, h, e.left_inv hs⟩
    · rfl
  have k2 : ∀ u ∈ e.target, ∀ᶠ z in 𝓝 u, S' (e.symm z) = Sh z := by
    intro u hu
    filter_upwards [e.open_target.mem_nhds hu] with z hz
    simp only [hS']
    rw [if_pos (e.map_target hz), e.right_inv hz]
  refine ⟨S', k1, fun x => ?_, fun u hu hg => ?_⟩
  · by_cases hx : x ∈ e.source
    · refine regX_ofV hA hx ?_
      refine (h2 (e x) (e.map_source hx)).congr ?_ ?_ <;>
      · filter_upwards [k2 (e x) (e.map_source hx)] with z hz
        rw [← he, hz]
    · refine (hS x).congr ?_
      have h3 : IsClosed (e.symm '' K) := (img_compact e hK hKt).isClosed
      have h4 : x ∉ e.symm '' K := by
        rintro ⟨u, hu, rfl⟩
        exact hx (e.map_target (hKt hu))
      filter_upwards [h3.isOpen_compl.mem_nhds h4] with y hy using k1 y hy
  · refine goodX_ofV hA (e.map_target hu) ?_
    rw [← he, e.right_inv hu]
    refine hg.congr ?_ ?_ <;>
    · filter_upwards [k2 u hu] with z hz
      rw [hz]

theorem good_keep [T2Space X] {S S' : X → X × ℝ} {K : Set X} (hK : IsClosed K)
    (h : ∀ x ∉ K, S' x = S x) {x : X} (hx : x ∉ K) : (GoodX A S' x ↔ GoodX A S x) := by
  have h1 : ∀ᶠ y in 𝓝 x, S' y = S y := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using h y hy
  exact ⟨fun h2 => h2.congr (h1.mono fun y hy => hy.symm), fun h2 => h2.congr h1⟩

theorem fr (L : (Fin m → ℝ) ≃L[ℝ] Coordinate n) :
    Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (Coordinate n) := L.toLinearEquiv.finrank_eq

theorem face_step [T2Space X] (hA : ComplexAtlas A) {S : X → X × ℝ} (hS : ∀ x, RegX A S x) (a : X)
    {W : Set (Fin m → ℝ)} (hW : IsOpen W) (hWt : W ⊆ (ch A L a).target) (i0 : Fin m) (c : ℝ)
    {C : Set (Fin m → ℝ)} (hC : IsCompact C) (hCW : C ⊆ W) (hCc : ∀ y ∈ C, y i0 = c)
    {Z : Set X} (hZ : IsClosed Z) (hZg : ∀ x ∈ Z, GoodX A S x) :
    ∃ S' : X → X × ℝ, (∀ x ∉ (ch A L a).symm '' W, S' x = S x) ∧ (∀ x, RegX A S' x) ∧
      (∀ x ∈ Z, GoodX A S' x) ∧ ∀ x ∈ (ch A L a).symm '' C, GoodX A S' x := by
  set e := ch A L a with he
  have hN : IsOpen (W ∩ e.symm ⁻¹' Zᶜ) :=
    (e.continuousOn_symm.mono hWt).isOpen_inter_preimage hW hZ.isOpen_compl
  obtain ⟨f', φ', K, hK, hKN, h1, h2, h3⟩ := lemA (fr L) A hA.1 (Ω := e.target)
    (N := W ∩ e.symm ⁻¹' Zᶜ) e.open_target hN (fun y hy => hWt hy.1)
    (f := fun u => (S (e.symm u)).1) (φ := fun u => (S (e.symm u)).2) (fun y hy => by
      have := (hS (e.symm y)).toV (L := L) (a := a) (e.map_target hy)
      rw [← he, e.right_inv hy] at this
      exact this) i0 c hC (fun y hy => hWt (hCW hy)) hCc (fun y hy => by
      by_cases hz : e.symm y ∈ Z
      · right
        have := (hZg _ hz).toV (L := L) (a := a) (e.map_target (hWt (hCW hy)))
        rw [← he, e.right_inv (hWt (hCW hy))] at this
        exact this
      · exact Or.inl ⟨hCW hy, hz⟩)
  have hKt : K ⊆ e.target := fun y hy => hWt (hKN hy).1
  obtain ⟨S', k1, k2, k3⟩ := glue hA hS a hK hKt (fun u => (f' u, φ' u)) (fun u hu => by
    obtain ⟨g1, g2⟩ := h1 u hu
    exact Prod.ext g1 g2) h2
  refine ⟨S', fun x hx => k1 x fun hx' => hx (image_mono (fun y hy => (hKN hy).1) hx'), k2, ?_, ?_⟩
  · intro x hx
    refine (good_keep (img_compact e hK hKt).isClosed k1 ?_).2 (hZg x hx)
    rintro ⟨u, hu, rfl⟩
    exact (hKN hu).2 hx
  · rintro x ⟨u, hu, rfl⟩
    exact k3 u (hWt (hCW hu)) (h3 u hu)

theorem sphere_step [T2Space X] (hA : ComplexAtlas A) {S : X → X × ℝ} (hS : ∀ x, RegX A S x) (a : X)
    {p : Fin m → ℝ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hWt : Metric.ball p R ⊆ (ch A L a).target)
    {Z : Set X} (hZ : IsClosed Z) (hZg : ∀ x ∈ Z, GoodX A S x) :
    ∃ S' : X → X × ℝ, (∀ x ∉ (ch A L a).symm '' Metric.ball p R, S' x = S x) ∧ (∀ x, RegX A S' x) ∧
      (∀ x ∈ Z, GoodX A S' x) ∧ ∀ x ∈ (ch A L a).symm '' Metric.sphere p r, GoodX A S' x := by
  classical
  set e := ch A L a with he
  let C : Fin m × Bool → Set (Fin m → ℝ) := fun q =>
    Metric.sphere p r ∩ {y | y q.1 = p q.1 + if q.2 then r else -r}
  have hsW : Metric.sphere p r ⊆ Metric.ball p R := Metric.sphere_subset_ball hrR
  have hCc : ∀ q, IsCompact (C q) := fun q =>
    (isCompact_sphere p r).inter_right (isClosed_eq (continuous_apply _) continuous_const)
  have key : ∀ s : Finset (Fin m × Bool), ∃ S' : X → X × ℝ,
      (∀ x ∉ e.symm '' Metric.ball p R, S' x = S x) ∧ (∀ x, RegX A S' x) ∧
      (∀ x ∈ Z, GoodX A S' x) ∧ ∀ q ∈ s, ∀ x ∈ e.symm '' C q, GoodX A S' x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨S, fun _ _ => rfl, hS, hZg, by simp⟩
    | insert q s hq ih =>
      obtain ⟨S1, h1, h2, h3, h4⟩ := ih
      have hcl : IsClosed (Z ∪ ⋃ q ∈ s, e.symm '' C q) := by
        refine hZ.union (s.finite_toSet.isClosed_biUnion fun q _ => ?_)
        exact (img_compact e (hCc q) (fun y hy => hWt (hsW hy.1))).isClosed
      obtain ⟨S2, k1, k2, k3, k4⟩ := face_step hA h2 a Metric.isOpen_ball hWt q.1
        (p q.1 + if q.2 then r else -r) (hCc q) (fun y hy => hsW hy.1) (fun y hy => hy.2) hcl
        (by
          rintro x (hx | hx)
          · exact h3 x hx
          · simp only [mem_iUnion] at hx
            obtain ⟨q', hq', hx⟩ := hx
            exact h4 q' hq' x hx)
      refine ⟨S2, fun x hx => (k1 x hx).trans (h1 x hx), k2, fun x hx => k3 x (Or.inl hx), ?_⟩
      intro q' hq' x hx
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact k4 x hx
      · refine k3 x (Or.inr ?_)
        simp only [mem_iUnion]
        exact ⟨q', hq', hx⟩
  obtain ⟨S', h1, h2, h3, h4⟩ := key Finset.univ
  refine ⟨S', h1, h2, h3, ?_⟩
  rintro x ⟨u, hu, rfl⟩
  have : ∃ i, |u i - p i| = r := by
    by_contra hcon
    push Not at hcon
    have h5 : dist u p < r := by
      rw [dist_pi_lt_iff hr]
      intro i
      have h6 : dist (u i) (p i) ≤ r := (dist_le_pi_dist u p i).trans (le_of_eq hu)
      rw [Real.dist_eq] at h6 ⊢
      exact lt_of_le_of_ne h6 (hcon i)
    rw [Metric.mem_sphere] at hu
    linarith
  obtain ⟨i, hi⟩ := this
  rcases (abs_eq hr.le).1 hi with h | h
  · exact h4 (i, true) (Finset.mem_univ _) _ ⟨u, ⟨hu, by simp; linarith⟩, rfl⟩
  · exact h4 (i, false) (Finset.mem_univ _) _ ⟨u, ⟨hu, by simp; linarith⟩, rfl⟩

end State

end OMA

namespace OMA

open scoped ContDiff Topology
open Set Filter
open OMA.S_mo_375855

theorem scheme {α X Y : Type*} [TopologicalSpace X] (code : α → ℕ) (hc : Function.Injective code)
    (M : α → Set X) (hM : LocallyFinite M) (P : ℕ → (X → Y) → Prop) (S0 : X → Y) (h0 : P 0 S0)
    (step : ∀ i S, P (code i) S → ∃ S', (∀ x ∉ M i, S' x = S x) ∧ P (code i + 1) S')
    (skip : ∀ t S, (∀ i, code i ≠ t) → P t S → P (t + 1) S) :
    ∃ (S : ℕ → X → Y) (Sl : X → Y), (∀ t, P t (S t)) ∧
      ∀ x, ∃ U ∈ 𝓝 x, ∃ T, ∀ t ≥ T, ∀ y ∈ U, S t y = Sl y := by
  classical
  have h1 : ∀ t S, P t S → ∃ S', P (t + 1) S' ∧ ∀ x, S' x ≠ S x → ∃ i, code i = t ∧ x ∈ M i := by
    intro t S hS
    by_cases h : ∃ i, code i = t
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨S', k1, k2⟩ := step i S hS
      exact ⟨S', k2, fun x hx => ⟨i, rfl, by by_contra h3; exact hx (k1 x h3)⟩⟩
    · push Not at h
      exact ⟨S, skip t S h hS, fun x hx => (hx rfl).elim⟩
  choose! nxt k1 k2 using h1
  let Q : (t : ℕ) → {S : X → Y // P t S} := fun t =>
    Nat.rec ⟨S0, h0⟩ (fun t S => ⟨nxt t S.1, k1 t S.1 S.2⟩) t
  let S : ℕ → X → Y := fun t => (Q t).1
  have hS : ∀ t, P t (S t) := fun t => (Q t).2
  have hSs : ∀ t, S (t + 1) = nxt t (S t) := fun t => rfl
  have h2 : ∀ x, ∃ U ∈ 𝓝 x, ∃ T, ∀ t ≥ T, ∀ y ∈ U, S t y = S T y := by
    intro x
    obtain ⟨U, hU, hf⟩ := hM x
    obtain ⟨T, hT⟩ := (hf.image code).bddAbove
    refine ⟨U, hU, T + 1, fun t ht y hy => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [← ih]
      by_contra hne
      rw [hSs] at hne
      obtain ⟨i, hi, hyi⟩ := k2 t (S t) (hS t) y hne
      have := hT ⟨i, ⟨y, hyi, hy⟩, rfl⟩
      omega
  choose U hU T hT using h2
  refine ⟨S, fun x => S (T x) x, hS, fun x => ⟨U x, hU x, T x, fun t ht y hy => ?_⟩⟩
  rw [hT x t ht y hy, ← hT x (max (T x) (T y)) (le_max_left _ _) y hy,
    hT y (max (T x) (T y)) (le_max_right _ _) y (mem_of_mem_nhds (hU y))]

theorem cpt_ball {E : Type*} [PseudoMetricSpace E] {K : Set E} (hK : IsCompact K) {p : E} {R : ℝ}
    (hR : 0 < R) (h : K ⊆ Metric.ball p R) : ∃ r, 0 < r ∧ r < R ∧ K ⊆ Metric.ball p r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨R / 2, by linarith, by linarith, empty_subset _⟩
  · obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne (continuous_id.dist (continuous_const (y := p))).continuousOn
    have h1 : dist y p < R := h hy
    have h2 : 0 ≤ dist y p := dist_nonneg
    refine ⟨(dist y p + R) / 2, by linarith, by linarith, fun z hz => ?_⟩
    have h3 : dist z p ≤ dist y p := hmax hz
    rw [Metric.mem_ball]
    linarith

section Cover

variable {n : ℕ} {X : Type} [TopologicalSpace X] {m : ℕ}

theorem loc_cpt {A : Atlas n X} (hA : ComplexAtlas A) : LocallyCompactSpace X := by
  let _ : ChartedSpace (Coordinate n) X :=
    { atlas := range A
      chartAt := A
      mem_chart_source := hA.1
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  exact ChartedSpace.locallyCompactSpace (Coordinate n) X

structure Cov (A : Atlas n X) (L : (Fin m → ℝ) ≃L[ℝ] Coordinate n) (α : Type) where
  k : α → X
  p : α → (Fin m → ℝ)
  r : α → ℝ
  R : α → ℝ
  hr : ∀ i, 0 < r i
  hrR : ∀ i, r i < R i
  tgt : ∀ i, Metric.closedBall (p i) (R i) ⊆ (ch A L (k i)).target
  lf : LocallyFinite fun i => (ch A L (k i)).symm '' Metric.closedBall (p i) (R i)
  cov : ∀ x, ∃ i, x ∈ (ch A L (k i)).symm '' Metric.ball (p i) (r i)
  cnt : Countable α

theorem cover [T2Space X] [SecondCountableTopology X] {A : Atlas n X} (hA : ComplexAtlas A)
    (L : (Fin m → ℝ) ≃L[ℝ] Coordinate n) : ∃ α : Type, Nonempty (Cov A L α) := by
  have := loc_cpt hA
  have hB : ∀ x : X, (𝓝 x).HasBasis
      (fun r : ℝ => 0 < r ∧ Metric.closedBall (ch A L x x) r ⊆ (ch A L x).target)
      (fun r => (ch A L x).symm '' Metric.ball (ch A L x x) r) := by
    intro x
    set e := ch A L x with he
    have hx : x ∈ e.source := hA.1 x
    refine ⟨fun t => ⟨fun ht => ?_, ?_⟩⟩
    · have h1 : ∀ᶠ u in 𝓝 (e x), e.symm u ∈ t := symm_ev e hx ht
      have h2 : ∀ᶠ u in 𝓝 (e x), u ∈ e.target := e.open_target.mem_nhds (e.map_source hx)
      obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
      refine ⟨ε / 2, ⟨by linarith, fun u hu => ?_⟩, ?_⟩
      · exact (h3 u (Metric.closedBall_subset_ball (by linarith) hu)).2
      · rintro _ ⟨u, hu, rfl⟩
        exact (h3 u (Metric.ball_subset_ball (by linarith) hu)).1
    · rintro ⟨r, ⟨hr, hrt⟩, hs⟩
      refine mem_of_superset ?_ hs
      refine (img_open e Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hrt)).mem_nhds ?_
      exact ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩
  obtain ⟨α, k, R, h1, h2, h3⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis hB
  set p : α → (Fin m → ℝ) := fun i => ch A L (k i) (k i) with hp
  have htb : ∀ i, Metric.ball (p i) (R i) ⊆ (ch A L (k i)).target := fun i =>
    Metric.ball_subset_closedBall.trans (h1 i).2
  have hcnt : Countable α := by
    have := h3.countable_univ fun i => ⟨_, p i, Metric.mem_ball_self (h1 i).1, rfl⟩
    exact countable_univ_iff.1 this
  obtain ⟨v, hv1, hv2⟩ := exists_iUnion_eq_closed_subset
    (fun i => img_open (ch A L (k i)) Metric.isOpen_ball (htb i)) (fun x => h3.point_finite x) h2
  have hr : ∀ i, ∃ r, 0 < r ∧ r < R i ∧ v i ⊆ (ch A L (k i)).symm '' Metric.ball (p i) r := by
    intro i
    set e := ch A L (k i) with he
    have hK : IsCompact (Metric.closedBall (p i) (R i) ∩ e.symm ⁻¹' v i) := by
      refine (isCompact_closedBall _ _).of_isClosed_subset ?_ inter_subset_left
      exact (e.continuousOn_symm.mono (h1 i).2).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
        (hv2.1 i)
    obtain ⟨r, hr1, hr2, hr3⟩ := cpt_ball hK (h1 i).1 (p := p i) (by
      rintro u ⟨hu1, hu2⟩
      have := (mem_img e (htb i)).1 (hv2.2 i hu2)
      rw [e.right_inv ((h1 i).2 hu1)] at this
      exact this.2)
    refine ⟨r, hr1, hr2, fun x hx => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hv2.2 i hx
    exact ⟨u, hr3 ⟨Metric.ball_subset_closedBall hu, hx⟩, rfl⟩
  choose r hr1 hr2 hr3 using hr
  refine ⟨α, ⟨⟨k, p, r, R, hr1, hr2, fun i => (h1 i).2, ?_, ?_, hcnt⟩⟩⟩
  · refine h3.closure.subset fun i => ?_
    rintro _ ⟨u, hu, rfl⟩
    have h4 : u ∈ closure (Metric.ball (p i) (R i)) := by
      rw [closure_ball _ (h1 i).1.ne']; exact hu
    have h5 : ContinuousAt (ch A L (k i)).symm u := (ch A L (k i)).continuousAt_symm ((h1 i).2 hu)
    exact mem_closure_image h5 h4
  · intro x
    have : x ∈ ⋃ i, v i := by rw [hv1]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact ⟨i, hr3 i hi⟩

variable {A : Atlas n X} {L : (Fin m → ℝ) ≃L[ℝ] Coordinate n} {α : Type}

theorem Cov.btgt (V : Cov A L α) (i : α) : Metric.closedBall (V.p i) (V.r i) ⊆ (ch A L (V.k i)).target :=
  (Metric.closedBall_subset_closedBall (V.hrR i).le).trans (V.tgt i)

theorem Cov.sph_cpt (V : Cov A L α) (i : α) :
    IsCompact ((ch A L (V.k i)).symm '' Metric.sphere (V.p i) (V.r i)) :=
  img_compact _ (isCompact_sphere _ _) (Metric.sphere_subset_closedBall.trans (V.btgt i))

theorem phaseA [T2Space X] (hA : ComplexAtlas A) (V : Cov A L α) :
    ∃ S : X → X × ℝ, (∀ x, RegX A S x) ∧
      ∀ i, ∀ x ∈ (ch A L (V.k i)).symm '' Metric.sphere (V.p i) (V.r i), GoodX A S x := by
  have := V.cnt
  obtain ⟨code, hcode⟩ := exists_injective_nat α
  obtain ⟨S, Sl, h1, h2⟩ := scheme code hcode _ V.lf
    (fun t S => (∀ x, RegX A S x) ∧ ∀ i, code i < t →
      ∀ x ∈ (ch A L (V.k i)).symm '' Metric.sphere (V.p i) (V.r i), GoodX A S x)
    (fun y => (y, (0 : ℝ))) ⟨regX_id hA, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    (by
      rintro i S ⟨hS1, hS2⟩
      have hZ : IsClosed (⋃ j ∈ {j | code j < code i},
          (ch A L (V.k j)).symm '' Metric.sphere (V.p j) (V.r j)) := by
        refine Set.Finite.isClosed_biUnion ?_ fun j _ => (V.sph_cpt j).isClosed
        exact (finite_Iio (code i)).preimage hcode.injOn
      obtain ⟨S', k1, k2, k3, k4⟩ := sphere_step hA hS1 (V.k i) (V.hr i) (V.hrR i)
        (Metric.ball_subset_closedBall.trans (V.tgt i)) hZ (by
          intro x hx
          simp only [mem_iUnion] at hx
          obtain ⟨j, hj, hx⟩ := hx
          exact hS2 j hj x hx)
      refine ⟨S', fun x hx => k1 x fun h => hx (image_mono Metric.ball_subset_closedBall h), k2, ?_⟩
      intro j hj x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · refine k3 x ?_
        simp only [mem_iUnion]
        exact ⟨j, h, hx⟩
      · rw [hcode h] at hx
        exact k4 x hx)
    (by
      rintro t S hne ⟨hS1, hS2⟩
      refine ⟨hS1, fun i hi => hS2 i ?_⟩
      have := hne i
      omega)
  refine ⟨Sl, fun x => ?_, fun i x hx => ?_⟩
  · obtain ⟨U, hU, T, hT⟩ := h2 x
    refine ((h1 T).1 x).congr ?_
    filter_upwards [hU] with y hy using (hT T le_rfl y hy).symm
  · obtain ⟨U, hU, T, hT⟩ := h2 x
    refine ((h1 (max T (code i + 1))).2 i (by omega) x hx).congr ?_
    filter_upwards [hU] with y hy using (hT _ (le_max_left _ _) y hy).symm

end Cover

end OMA

namespace OMA

open Set

section Graph

open Relation

variable {α : Type*} (code : α → ℕ) (r : α → α → Prop)

def Rn (N : ℕ) (a b : α) : Prop := r a b ∧ N ≤ code a ∧ N ≤ code b

def Un (N : ℕ) : Set α := {i | N ≤ code i ∧ {j | ReflTransGen (Rn code r N) i j}.Infinite}

def Pth (N : ℕ) : ℕ → α → Prop
  | 0, i => code i = N
  | k + 1, i => ∃ j, Rn code r N i j ∧ Pth N k j

variable {code r}

theorem Rn_symm (hs : ∀ a b, r a b → r b a) {N : ℕ} {a b : α} (h : ReflTransGen (Rn code r N) a b) :
    ReflTransGen (Rn code r N) b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail h1 h2 ih => exact ReflTransGen.head ⟨hs _ _ h2.1, h2.2.2, h2.2.1⟩ ih

theorem Rn_inf (hs : ∀ a b, r a b → r b a) {N : ℕ} {a b : α} (h : ReflTransGen (Rn code r N) a b)
    (hi : {j | ReflTransGen (Rn code r N) a j}.Infinite) :
    {j | ReflTransGen (Rn code r N) b j}.Infinite :=
  hi.mono fun j hj => (Rn_symm hs h).trans hj

theorem Rn_code {N : ℕ} {a b : α} (h : ReflTransGen (Rn code r N) a b) (ha : N ≤ code a) :
    N ≤ code b := by
  cases h with
  | refl => exact ha
  | tail h1 h2 => exact h2.2.2

theorem Un_succ {N : ℕ} {i : α} (h : i ∈ Un code r (N + 1)) : i ∈ Un code r N := by
  refine ⟨(Nat.le_succ N).trans h.1, h.2.mono fun j hj => ?_⟩
  exact ReflTransGen.mono (fun a b hab => ⟨hab.1, (Nat.le_succ N).trans hab.2.1,
    (Nat.le_succ N).trans hab.2.2⟩) _ _ hj

theorem Un_anti {N M : ℕ} (h : N ≤ M) {i : α} (hi : i ∈ Un code r M) : i ∈ Un code r N := by
  induction M, h using Nat.le_induction with
  | base => exact hi
  | succ M _ ih => exact ih (Un_succ hi)

theorem step1 (hc : Function.Injective code) {N : ℕ} {v w : α} (hv : code v = N)
    (h : ReflTransGen (Rn code r N) v w) :
    w = v ∨ ∃ j, r v j ∧ N + 1 ≤ code j ∧ ReflTransGen (Rn code r (N + 1)) j w := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail w w' h1 h2 ih =>
    by_cases hw' : w' = v
    · exact Or.inl hw'
    have h3 : N + 1 ≤ code w' := by
      have := h2.2.2
      have h4 : code w' ≠ N := fun h => hw' (hc (h.trans hv.symm))
      omega
    right
    rcases ih with rfl | ⟨j, hj1, hj2, hj3⟩
    · exact ⟨w', h2.1, h3, ReflTransGen.refl⟩
    · exact ⟨j, hj1, hj2, hj3.tail ⟨h2.1, Rn_code hj3 hj2, h3⟩⟩

theorem step2 {N : ℕ} {i : α} (h1 : i ∈ Un code r N) (h2 : i ∉ Un code r (N + 1)) :
    ∃ v, code v = N ∧ ReflTransGen (Rn code r N) i v := by
  by_contra hcon
  push Not at hcon
  refine h2 ⟨?_, h1.2.mono fun w hw => ?_⟩
  · have := h1.1
    have h3 : code i ≠ N := fun h => hcon i h ReflTransGen.refl
    omega
  · have hw' : ReflTransGen (Rn code r N) i w := hw
    show ReflTransGen (Rn code r (N + 1)) i w
    clear hw
    induction hw' with
    | refl => exact ReflTransGen.refl
    | @tail w w' k1 k2 ih =>
      refine ih.tail ⟨k2.1, ?_, ?_⟩
      · have := k2.2.1
        have h3 : code w ≠ N := fun h => hcon w h k1
        omega
      · have := k2.2.2
        have h3 : code w' ≠ N := fun h => hcon w' h (k1.tail k2)
        omega

theorem fin_diff (hc : Function.Injective code) (hs : ∀ a b, r a b → r b a)
    (hfin : ∀ i, {j | r i j}.Finite) (N : ℕ) :
    {i | i ∈ Un code r N ∧ i ∉ Un code r (N + 1)}.Finite := by
  by_cases hv : ∃ v, code v = N
  · obtain ⟨v, hv⟩ := hv
    have hf : ({v} ∪ ⋃ j ∈ {j | r v j ∧ {w | ReflTransGen (Rn code r (N + 1)) j w}.Finite},
        {w | ReflTransGen (Rn code r (N + 1)) j w}).Finite := by
      refine (finite_singleton v).union (Finite.biUnion ((hfin v).subset fun j hj => hj.1) ?_)
      exact fun j hj => hj.2
    refine hf.subset ?_
    rintro i ⟨h1, h2⟩
    obtain ⟨v', hv', h3⟩ := step2 h1 h2
    obtain rfl : v' = v := hc (hv'.trans hv.symm)
    rcases step1 hc hv (Rn_symm hs h3) with rfl | ⟨j, hj1, hj2, hj3⟩
    · exact Or.inl rfl
    · right
      simp only [mem_iUnion]
      refine ⟨j, ⟨hj1, ?_⟩, hj3⟩
      by_contra h4
      exact h2 ⟨Rn_code hj3 hj2, Rn_inf hs hj3 h4⟩
  · convert finite_empty
    rw [eq_empty_iff_forall_notMem]
    rintro i ⟨h1, h2⟩
    obtain ⟨v, h3, -⟩ := step2 h1 h2
    exact hv ⟨v, h3⟩

theorem compl_fin (hc : Function.Injective code) (hs : ∀ a b, r a b → r b a)
    (hfin : ∀ i, {j | r i j}.Finite) (hinf : ∀ i, {j | ReflTransGen r i j}.Infinite) (N : ℕ) :
    {i | i ∉ Un code r N}.Finite := by
  induction N with
  | zero =>
    convert finite_empty
    rw [eq_empty_iff_forall_notMem]
    intro i hi
    refine hi ⟨Nat.zero_le _, (hinf i).mono fun j hj => ?_⟩
    exact ReflTransGen.mono (fun a b hab => ⟨hab, Nat.zero_le _, Nat.zero_le _⟩) _ _ hj
  | succ N ih =>
    refine (ih.union (fin_diff hc hs hfin N)).subset fun i hi => ?_
    by_cases h : i ∈ Un code r N
    · exact Or.inr ⟨h, hi⟩
    · exact Or.inl h

theorem pth_ex {N : ℕ} {i v : α} (hv : code v = N) (h : ReflTransGen (Rn code r N) i v) :
    ∃ k, Pth code r N k i := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hv⟩
  | head h1 h2 ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, _, h1, hk⟩

theorem graph_order (hc : Function.Injective code) (hs : ∀ a b, r a b → r b a)
    (hfin : ∀ i, {j | r i j}.Finite) (hinf : ∀ i, {j | ReflTransGen r i j}.Infinite) :
    ∃ ρ : α → ℕ, Function.Injective ρ ∧ ∀ i, ∃ j, r i j ∧ ρ i < ρ j := by
  classical
  have hex : ∀ i, ∃ N, i ∉ Un code r N := fun i => ⟨code i + 1, fun h => by have := h.1; omega⟩
  have h0 : ∀ i, i ∈ Un code r 0 := by
    intro i
    refine ⟨Nat.zero_le _, (hinf i).mono fun j hj => ?_⟩
    exact ReflTransGen.mono (fun a b hab => ⟨hab, Nat.zero_le _, Nat.zero_le _⟩) _ _ hj
  have hlev : ∀ i, ∃ N, i ∈ Un code r N ∧ i ∉ Un code r (N + 1) := by
    intro i
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := hex i
    refine hN ?_
    clear hN
    induction N with
    | zero => exact h0 i
    | succ N ih => exact hcon N ih
  choose lev l1 l2 using hlev
  have l3 : ∀ i N, i ∈ Un code r N → N ≤ lev i := by
    intro i N h
    by_contra hlt
    exact l2 i (Un_anti (by omega) h)
  have hd : ∀ i, {k | Pth code r (lev i) k i}.Nonempty := by
    intro i
    obtain ⟨v, h1, h2⟩ := step2 (l1 i) (l2 i)
    exact pth_ex h1 h2
  let d : α → ℕ := fun i => sInf {k | Pth code r (lev i) k i}
  let key : α → ℕ ×ₗ ℕᵒᵈ ×ₗ ℕ := fun i => toLex (lev i, toLex (OrderDual.toDual (d i), code i))
  have key_inj : Function.Injective key := by
    intro i j h
    simp only [key] at h
    have h1 := congrArg (fun z => (ofLex (ofLex z).2).2) h
    exact hc h1
  have key_fin : ∀ i, {j | key j < key i}.Finite := by
    intro i
    refine (compl_fin hc hs hfin hinf (lev i + 1)).subset fun j hj h => ?_
    have h1 := l3 j _ h
    have h2 : lev j ≤ lev i := by
      have h3 : key j < key i := hj
      rw [Prod.Lex.lt_iff] at h3
      rcases h3 with h3 | h3
      · exact le_of_lt h3
      · exact le_of_eq h3.1
    omega
  have key_next : ∀ i, ∃ j, r i j ∧ key i < key j := by
    intro i
    have h1 : Pth code r (lev i) (d i) i := Nat.sInf_mem (hd i)
    rcases hk : d i with _ | k
    · rw [hk] at h1
      have hv : code i = lev i := h1
      have h2 := (l1 i).2
      have h3 : ∃ j, r i j ∧ lev i + 1 ≤ code j ∧
          {w | ReflTransGen (Rn code r (lev i + 1)) j w}.Infinite := by
        by_contra hcon
        push Not at hcon
        refine h2 ?_
        have hf : ({i} ∪ ⋃ j ∈ {j | r i j ∧ lev i + 1 ≤ code j},
            {w | ReflTransGen (Rn code r (lev i + 1)) j w}).Finite := by
          refine (finite_singleton i).union (Finite.biUnion ((hfin i).subset fun j hj => hj.1) ?_)
          intro j hj
          exact not_infinite.1 (by simpa using hcon j hj.1 hj.2)
        refine hf.subset fun w hw => ?_
        rcases step1 hc hv hw with rfl | ⟨j, hj1, hj2, hj3⟩
        · exact Or.inl rfl
        · right
          simp only [mem_iUnion]
          exact ⟨j, ⟨hj1, hj2⟩, hj3⟩
      obtain ⟨j, hj1, hj2, hj3⟩ := h3
      refine ⟨j, hj1, ?_⟩
      have h4 := l3 j _ ⟨hj2, hj3⟩
      rw [Prod.Lex.lt_iff]
      left
      show lev i < lev j
      omega
    · rw [hk] at h1
      obtain ⟨j, hj1, hj2⟩ := h1
      refine ⟨j, hj1.1, ?_⟩
      have h3 : j ∈ Un code r (lev i) := ⟨hj1.2.2, Rn_inf hs (ReflTransGen.single hj1) (l1 i).2⟩
      have h4 := l3 j _ h3
      rw [Prod.Lex.lt_iff]
      rcases Nat.lt_or_eq_of_le h4 with h5 | h5
      · exact Or.inl h5
      · refine Or.inr ⟨h5, ?_⟩
        rw [Prod.Lex.lt_iff]
        left
        show d j < d i
        have h6 : d j ≤ k := Nat.sInf_le (by
          show Pth code r (lev j) k j
          rw [← h5]; exact hj2)
        omega
  have mono : ∀ i j, key i < key j → {l | key l < key i}.ncard < {l | key l < key j}.ncard := by
    intro i j h
    refine ncard_lt_ncard ?_ (key_fin j)
    refine ⟨fun l hl => lt_trans hl h, fun hsub => ?_⟩
    exact lt_irrefl (key i) (hsub h)
  refine ⟨fun i => {j | key j < key i}.ncard, fun i j h => ?_, fun i => ?_⟩
  · rcases lt_trichotomy (key i) (key j) with h1 | h1 | h1
    · exact absurd h (mono _ _ h1).ne
    · exact key_inj h1
    · exact absurd h (mono _ _ h1).ne'
  · obtain ⟨j, h1, h2⟩ := key_next i
    exact ⟨j, h1, mono _ _ h2⟩

end Graph

end OMA

namespace OMA

open scoped ContDiff Topology
open Set Filter
open OMA.S_mo_375855

section PushV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem push1 (p q : V) {r r' : ℝ} (hr' : 0 < r') (hrr : r' < r) (hq : q ∈ Metric.ball p r') :
    ∃ (G : V → V) (K : Set V) (κ : ℝ), 0 < κ ∧ IsCompact K ∧ K ⊆ Metric.ball p r ∧
      (∀ y ∉ K, G y = y) ∧ ContDiff ℝ ∞ G ∧ (∀ y, Function.Injective (fderiv ℝ G y)) ∧
      (∀ y ∈ Metric.ball p r, G y ∈ Metric.ball p r) ∧
      (∀ y ∉ Metric.closedBall p r', G y ∉ Metric.closedBall p r') ∧
      ∀ y ∈ Metric.closedBall p r', ‖G y - q‖ = (1 + κ) * ‖y - q‖ := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨r2, h1, h2⟩ : ∃ r2, r' < r2 ∧ r2 < r := exists_between hrr
  obtain ⟨b, hb, hb1, hb0, hbb⟩ := bump (Metric.isClosed_closedBall (x := p) (ε := r'))
    (Metric.isOpen_ball (x := p) (ε := r2)) (Metric.closedBall_subset_ball h1)
  have hb' : ContDiff ℝ ∞ (fderiv ℝ b) := hb.fderiv_right (by simp)
  obtain ⟨C', hC'⟩ := cpt_bd (isCompact_closedBall p r2) hb'.continuous
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall p r2, ‖fderiv ℝ b y‖ ≤ C :=
    ⟨max C' 0, le_max_right _ _, fun y hy => (hC' y hy).trans (le_max_left _ _)⟩
  have hr : 0 < r := hr'.trans hrr
  obtain ⟨κ, hκ, k1, k2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * (2 * r) ≤ r - r2 ∧ κ * (1 + 2 * r * C) ≤ 1 / 2 := by
    have a1 : 0 < r - r2 := by linarith
    refine ⟨min ((r - r2) / (2 * r)) (1 / 2 / (1 + 2 * r * C)), by positivity, ?_, ?_⟩
    · rw [← le_div_iff₀ (by positivity)]; exact min_le_left _ _
    · rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hyq : ∀ y ∈ Metric.closedBall p r2, ‖y - q‖ < 2 * r := by
    intro y hy
    rw [← dist_eq_norm]
    have := dist_triangle_right y q p
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball] at hq
    linarith
  set G : V → V := fun y => y + (κ * b y) • (y - q) with hG
  have hGs : ContDiff ℝ ∞ G :=
    contDiff_id.add ((contDiff_const.mul hb).smul (contDiff_id.sub contDiff_const))
  have hout : ∀ y ∉ Metric.ball p r2, G y = y := by
    intro y hy
    simp only [hG]
    rw [(hb0 y hy).self_of_nhds]
    simp
  refine ⟨G, Metric.closedBall p r2, κ, hκ, isCompact_closedBall _ _, Metric.closedBall_subset_ball h2,
    fun y hy => hout y fun h => hy (Metric.ball_subset_closedBall h), hGs, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ Metric.ball p r2
    · have hy' := Metric.ball_subset_closedBall hy
      have h3 : HasFDerivAt G (ContinuousLinearMap.id ℝ V + ((κ * b y) • ContinuousLinearMap.id ℝ V
          + (κ • fderiv ℝ b y).smulRight (y - q))) y := by
        refine (hasFDerivAt_id y).add (HasFDerivAt.smul ?_ ?_)
        · exact (hb.differentiable (by simp) y).hasFDerivAt.const_mul κ
        · exact (hasFDerivAt_id y).sub_const q
      rw [h3.fderiv, injective_iff_map_eq_zero]
      intro v hv
      have h4 : v = -((κ * b y) • v + (κ * fderiv ℝ b y v) • (y - q)) := by
        have : v + ((κ * b y) • v + (κ * fderiv ℝ b y v) • (y - q)) = 0 := by simpa using hv
        exact eq_neg_of_add_eq_zero_left this
      have h5 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
        calc ‖v‖ = ‖(κ * b y) • v + (κ * fderiv ℝ b y v) • (y - q)‖ := by
              conv_lhs => rw [h4, norm_neg]
          _ ≤ ‖(κ * b y) • v‖ + ‖(κ * fderiv ℝ b y v) • (y - q)‖ := norm_add_le _ _
          _ ≤ κ * 1 * ‖v‖ + κ * (C * ‖v‖) * (2 * r) := by
              refine add_le_add ?_ ?_
              · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hκ.le (hbb y).1)]
                gcongr
                exact (hbb y).2
              · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hκ]
                have h6 : |fderiv ℝ b y v| ≤ C * ‖v‖ :=
                  ((fderiv ℝ b y).le_opNorm v).trans
                    (mul_le_mul_of_nonneg_right (hC y hy') (norm_nonneg _))
                exact mul_le_mul (mul_le_mul_of_nonneg_left h6 hκ.le) (hyq y hy').le (norm_nonneg _)
                  (by positivity)
          _ = κ * (1 + 2 * r * C) * ‖v‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right k2 (norm_nonneg _)
      have h6 : ‖v‖ = 0 := le_antisymm (by linarith [norm_nonneg v]) (norm_nonneg _)
      exact norm_eq_zero.1 h6
    · have h3 : G =ᶠ[𝓝 y] id := by
        filter_upwards [hb0 y hy] with z hz
        simp only [hG]
        rw [hz]
        simp
      rw [h3.fderiv_eq, fderiv_id]
      exact fun a b h => h
  · intro y hy
    by_cases hy2 : y ∈ Metric.ball p r2
    · have h3 : dist (G y) y < r - r2 := by
        simp only [hG]
        rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hκ.le (hbb y).1)]
        have h4 := hyq y (Metric.ball_subset_closedBall hy2)
        calc _ ≤ κ * ‖y - q‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              calc _ ≤ κ * 1 := mul_le_mul_of_nonneg_left (hbb y).2 hκ.le
                _ = κ := mul_one _
          _ < κ * (2 * r) := mul_lt_mul_of_pos_left h4 hκ
          _ ≤ _ := k1
      have h4 := dist_triangle (G y) y p
      rw [Metric.mem_ball] at hy2 ⊢
      linarith
    · rw [hout y hy2]; exact hy
  · intro y hy hGy
    apply hy
    have hc : (0 : ℝ) < 1 + κ * b y := by
      have := mul_nonneg hκ.le (hbb y).1
      linarith
    have h3 : y = (1 - (1 + κ * b y)⁻¹) • q + (1 + κ * b y)⁻¹ • G y := by
      have h4 : G y = q + (1 + κ * b y) • (y - q) := by
        simp only [hG]
        module
      rw [h4, smul_add, smul_smul, inv_mul_cancel₀ hc.ne']
      module
    rw [h3]
    refine convex_closedBall p r' (Metric.ball_subset_closedBall hq) hGy ?_ (by positivity) (by ring)
    have : (1 + κ * b y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
      have := mul_nonneg hκ.le (hbb y).1
      linarith)
    linarith
  · intro y hy
    have h3 : b y = 1 := (hb1 y hy).self_of_nhds
    have h4 : G y - q = (1 + κ) • (y - q) := by
      simp only [hG]
      rw [h3]
      module
    rw [h4, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]

theorem push (p q : V) {r r' s : ℝ} (hr' : 0 < r') (hrr : r' < r) (hq : q ∈ Metric.ball p r')
    (hs : 0 < s) :
    ∃ (G : V → V) (K : Set V), IsCompact K ∧ K ⊆ Metric.ball p r ∧
      (∀ y ∉ K, G y = y) ∧ ContDiff ℝ ∞ G ∧ (∀ y, Function.Injective (fderiv ℝ G y)) ∧
      (∀ y ∈ Metric.ball p r, G y ∈ Metric.ball p r) ∧
      ∀ y ∉ Metric.ball q s, G y ∉ Metric.closedBall p r' := by
  obtain ⟨G, K, κ, hκ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := push1 p q hr' hrr hq
  have main : ∀ k : ℕ, (∀ y ∉ K, G^[k] y = y) ∧ ContDiff ℝ ∞ G^[k] ∧
      (∀ y, Function.Injective (fderiv ℝ G^[k] y)) ∧
      (∀ y ∈ Metric.ball p r, G^[k] y ∈ Metric.ball p r) ∧
      ∀ y ∉ Metric.ball q s, G^[k] y ∈ Metric.closedBall p r' → (1 + κ) ^ k * s ≤ ‖G^[k] y - q‖ := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ _ => rfl, contDiff_id, fun y => ?_, fun _ h => h, fun y hy _ => ?_⟩
      · rw [Function.iterate_zero, fderiv_id]
        exact fun a b h => h
      · rw [Metric.mem_ball, not_lt, dist_eq_norm] at hy
        simpa using hy
    | succ k ih =>
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      rw [Function.iterate_succ']
      refine ⟨fun y hy => ?_, h4.comp i2, fun y => ?_, fun y hy => h6 _ (i4 y hy), fun y hy hy' => ?_⟩
      · rw [Function.comp_apply, i1 y hy, h3 y hy]
      · rw [fderiv_comp y (h4.differentiable (by simp) _) (i2.differentiable (by simp) _)]
        exact (h5 _).comp (i3 y)
      · have h9 : G^[k] y ∈ Metric.closedBall p r' := by
          by_contra h
          exact h7 _ h hy'
        rw [Function.comp_apply, h8 _ h9, pow_succ']
        have := i5 y hy h9
        have h10 := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 1 + κ)
        linarith
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * r' / s) (by linarith : (1 : ℝ) < 1 + κ)
  rw [div_lt_iff₀ hs] at hN
  obtain ⟨i1, i2, i3, i4, i5⟩ := main N
  refine ⟨G^[N], K, h1, h2, i1, i2, i3, i4, fun y hy hy' => ?_⟩
  have h9 := i5 y hy hy'
  have h10 := dist_triangle_right (G^[N] y) q p
  rw [dist_eq_norm] at h10
  rw [Metric.mem_closedBall] at hy'
  rw [Metric.mem_ball] at hq
  linarith

end PushV

section PhaseB

variable {n : ℕ} {X : Type} [TopologicalSpace X] {m : ℕ}
variable {A : Atlas n X} {L : (Fin m → ℝ) ≃L[ℝ] Coordinate n} {α : Type}

/-- open cube -/
def Cov.I (V : Cov A L α) (i : α) : Set X := (ch A L (V.k i)).symm '' Metric.ball (V.p i) (V.r i)
/-- closed cube -/
def Cov.c (V : Cov A L α) (i : α) : Set X :=
  (ch A L (V.k i)).symm '' Metric.closedBall (V.p i) (V.r i)
/-- boundary of the cube -/
def Cov.s (V : Cov A L α) (i : α) : Set X := (ch A L (V.k i)).symm '' Metric.sphere (V.p i) (V.r i)

theorem Cov.I_open (V : Cov A L α) (i : α) : IsOpen (V.I i) :=
  img_open _ Metric.isOpen_ball (Metric.ball_subset_closedBall.trans (V.btgt i))

theorem Cov.I_sub (V : Cov A L α) (i : α) : V.I i ⊆ V.c i := image_mono Metric.ball_subset_closedBall

theorem Cov.c_cpt (V : Cov A L α) (i : α) : IsCompact (V.c i) :=
  img_compact _ (isCompact_closedBall _ _) (V.btgt i)

theorem Cov.c_lf (V : Cov A L α) : LocallyFinite V.c :=
  V.lf.subset fun i => image_mono (Metric.closedBall_subset_closedBall (V.hrR i).le)

theorem Cov.s_lf (V : Cov A L α) : LocallyFinite V.s :=
  V.c_lf.subset fun i => image_mono Metric.sphere_subset_closedBall

theorem Cov.enum [T2Space X] (hcomp : ∀ x : X, ¬ IsCompact (connectedComponent x)) (V : Cov A L α) :
    ∃ ρ : α → ℕ, Function.Injective ρ ∧ ∀ i, ∃ j, (V.I i ∩ V.I j).Nonempty ∧ ρ i < ρ j := by
  have := V.cnt
  obtain ⟨code, hcode⟩ := exists_injective_nat α
  refine graph_order (r := fun i j => (V.I i ∩ V.I j).Nonempty) hcode
    (fun a b h => by rwa [inter_comm]) (fun i => ?_) fun i hJ => ?_
  · refine (V.c_lf.finite_nonempty_inter_compact (V.c_cpt i)).subset fun j hj => ?_
    obtain ⟨x, h1, h2⟩ := hj
    exact ⟨x, V.I_sub j h2, V.I_sub i h1⟩
  · set J := {j | Relation.ReflTransGen (fun i j => (V.I i ∩ V.I j).Nonempty) i j} with hJdef
    have h1 : (⋃ j ∈ J, V.c j) = ⋃ j ∈ J, V.I j := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion₂_mono fun j _ => V.I_sub j)
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨j, hj, u, hu, rfl⟩ := hx
      obtain ⟨k, hk⟩ := V.cov ((ch A L (V.k j)).symm u)
      have h2 : ContinuousAt (ch A L (V.k j)).symm u :=
        (ch A L (V.k j)).continuousAt_symm (V.btgt j hu)
      have h3 := h2.preimage_mem_nhds ((V.I_open k).mem_nhds hk)
      have h4 : u ∈ closure (Metric.ball (V.p j) (V.r j)) := by
        rw [closure_ball _ (V.hr j).ne']; exact hu
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 h4 _ h3
      exact ⟨k, Relation.ReflTransGen.tail hj ⟨_, ⟨w, hw2, rfl⟩, hw1⟩, hk⟩
    have h2 : IsCompact (⋃ j ∈ J, V.c j) := hJ.isCompact_biUnion fun j _ => V.c_cpt j
    have h3 : IsClopen (⋃ j ∈ J, V.c j) :=
      ⟨h2.isClosed, by rw [h1]; exact isOpen_biUnion fun j _ => V.I_open j⟩
    have h4 : (ch A L (V.k i)).symm (V.p i) ∈ ⋃ j ∈ J, V.c j := by
      simp only [mem_iUnion]
      exact ⟨i, Relation.ReflTransGen.refl, _, Metric.mem_closedBall_self (V.hr i).le, rfl⟩
    exact hcomp _ (h2.of_isClosed_subset isClosed_connectedComponent (h3.connectedComponent_subset h4))

theorem Cov.s_dense [T2Space X] (hA : ComplexAtlas A) (V : Cov A L α) : Dense (⋂ i, (V.s i)ᶜ) := by
  have := V.cnt
  have := loc_cpt hA
  refine dense_iInter_of_isOpen (fun i => (V.sph_cpt i).isClosed.isOpen_compl) fun i => ?_
  rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro x hx
  set e := ch A L (V.k i) with he
  obtain ⟨u, hu, hux⟩ := interior_subset hx
  have hut : u ∈ e.target := V.btgt i (Metric.sphere_subset_closedBall hu)
  have h1 : e.symm ⁻¹' interior (V.s i) ∈ 𝓝 u := by
    refine (e.continuousAt_symm hut).preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
    rw [hux]; exact hx
  have h2 : Metric.sphere (V.p i) (V.r i) ∈ 𝓝 u := by
    filter_upwards [h1, e.open_target.mem_nhds hut] with w hw1 hw2
    have := (mem_img e (Metric.sphere_subset_closedBall.trans (V.btgt i))).1 (interior_subset hw1)
    rw [e.right_inv hw2] at this
    exact this.2
  have h3 := mem_interior_iff_mem_nhds.2 h2
  rw [interior_sphere _ (V.hr i).ne'] at h3
  exact h3

theorem push_step [T2Space X] (hA : ComplexAtlas A) (V : Cov A L α) {S : X → X × ℝ}
    (hS : ∀ x, RegX A S x) (hsp : ∀ i, ∀ x ∈ V.s i, GoodX A S x) {i j : α}
    (hij : (V.I i ∩ V.I j).Nonempty) :
    ∃ S' : X → X × ℝ, (∀ x ∉ V.c i, S' x = S x) ∧ (∀ x, RegX A S' x) ∧
      (∀ i, ∀ x ∈ V.s i, GoodX A S' x) ∧
      ∀ x, ¬ GoodX A S' x → (x ∈ V.c i → x ∈ V.I j) ∧ (x ∉ V.c i → ¬ GoodX A S x) := by
  set e := ch A L (V.k i) with he
  set p := V.p i with hp
  set r := V.r i with hrd
  have hr : 0 < r := V.hr i
  have hbt : Metric.closedBall p r ⊆ e.target := V.btgt i
  have hbt' : Metric.ball p r ⊆ e.target := Metric.ball_subset_closedBall.trans hbt
  -- the bad set in the chart
  have hBc : IsClosed {x | ¬ GoodX A S x} := by
    have := (goodX_open hA hS).isClosed_compl
    exact this
  have hKb : IsCompact (Metric.closedBall p r ∩ e.symm ⁻¹' {x | ¬ GoodX A S x}) := by
    refine (isCompact_closedBall _ _).of_isClosed_subset ?_ inter_subset_left
    exact (e.continuousOn_symm.mono hbt).preimage_isClosed_of_isClosed Metric.isClosed_closedBall hBc
  obtain ⟨r1, hr1, hr1r, hKb1⟩ := cpt_ball hKb hr (p := p) (by
    rintro u ⟨hu1, hu2⟩
    rcases (Metric.mem_closedBall.1 hu1).lt_or_eq with h | h
    · exact h
    · exact (hu2 (hsp i _ ⟨u, h, rfl⟩)).elim)
  -- the target ball
  have hOo : IsOpen ((V.I i ∩ V.I j) \ ⋃ k, V.s k) :=
    ((V.I_open i).inter (V.I_open j)).sdiff (V.s_lf.isClosed_iUnion fun k => (V.sph_cpt k).isClosed)
  obtain ⟨x0, hx0, hx0'⟩ := (V.s_dense hA).inter_open_nonempty _ ((V.I_open i).inter (V.I_open j)) hij
  have hx0O : x0 ∈ (V.I i ∩ V.I j) \ ⋃ k, V.s k := by
    refine ⟨hx0, fun h => ?_⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact mem_iInter.1 hx0' k hk
  obtain ⟨q, hq, hqx⟩ := hx0.1
  have hO' : e.symm ⁻¹' ((V.I i ∩ V.I j) \ ⋃ k, V.s k) ∈ 𝓝 q := by
    refine (e.continuousAt_symm (hbt' hq)).preimage_mem_nhds (hOo.mem_nhds ?_)
    rw [hqx]; exact hx0O
  obtain ⟨s, hs, hsO⟩ := Metric.mem_nhds_iff.1 hO'
  have hq' : dist q p < r := hq
  have hq2 : (dist q p + r) / 2 < r := by linarith
  have hq3 : q ∈ Metric.ball p (max r1 ((dist q p + r) / 2)) := by
    have h : dist q p < (dist q p + r) / 2 := by linarith
    exact Metric.mem_ball.2 (lt_max_of_lt_right h)
  obtain ⟨G, K, hK, hKb2, g1, g2, g3, g4, g5⟩ := push p q (r := r) (r' := max r1 ((dist q p + r) / 2))
    (s := s) (lt_max_of_lt_left hr1) (max_lt hr1r hq2) hq3 hs
  have hKt : K ⊆ e.target := hKb2.trans hbt'
  have hGt : ∀ u ∈ e.target, G u ∈ e.target := by
    intro u hu
    by_cases h : u ∈ K
    · exact hbt' (g4 u (hKb2 h))
    · rw [g1 u h]; exact hu
  have hGb : ∀ u ∈ Metric.closedBall p r, G u ∈ Metric.closedBall p r := by
    intro u hu
    by_cases h : u ∈ K
    · exact Metric.ball_subset_closedBall (g4 u (hKb2 h))
    · rw [g1 u h]; exact hu
  obtain ⟨S', k1, k2, k3⟩ := glue hA hS (V.k i) hK hKt (fun u => S (e.symm (G u)))
    (fun u hu => by simp only [g1 u hu]; rfl) (fun u hu => by
      have h1 := (hS (e.symm (G u))).toV (L := L) (a := V.k i) (e.map_target (hGt u hu))
      rw [← he, e.right_inv (hGt u hu)] at h1
      exact RegE.comp (T := G) h1 g2.contDiffAt (g3 u))
  have hKc : e.symm '' K ⊆ V.c i := image_mono (hKb2.trans Metric.ball_subset_closedBall)
  have b1 : ∀ x, ¬ GoodX A S' x → x ∈ V.c i → x ∈ (V.I i ∩ V.I j) \ ⋃ k, V.s k := by
    rintro _ hx ⟨u, hu, rfl⟩
    refine hsO ?_
    by_contra hus
    have h1 := g5 u hus
    by_cases h2 : GoodX A S (e.symm (G u))
    · refine hx (k3 u (hbt hu) ?_)
      have h3 := h2.toV (L := L) (a := V.k i) (e.map_target (hGt u (hbt hu)))
      rw [← he, e.right_inv (hGt u (hbt hu))] at h3
      exact GoodE.comp (T := G) h3 g2.continuous.continuousAt
    · have h3 := hKb1 ⟨hGb u hu, h2⟩
      exact h1 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (le_max_left _ _) h3))
  have b2 : ∀ x, ¬ GoodX A S' x → x ∉ V.c i → ¬ GoodX A S x := by
    intro x hx hxc h
    exact hx ((good_keep (img_compact e hK hKt).isClosed k1 fun h' => hxc (hKc h')).2 h)
  refine ⟨S', fun x hx => k1 x fun h => hx (hKc h), k2, fun k x hx => ?_, fun x hx =>
    ⟨fun h => (b1 x hx h).1.2, b2 x hx⟩⟩
  by_contra hbad
  by_cases hxc : x ∈ V.c i
  · exact (b1 x hbad hxc).2 (mem_iUnion.2 ⟨k, hx⟩)
  · exact b2 x hbad hxc (hsp k x hx)

theorem phaseB [T2Space X] (hA : ComplexAtlas A) (hcomp : ∀ x : X, ¬ IsCompact (connectedComponent x))
    (V : Cov A L α) : ∃ S : X → X × ℝ, (∀ x, RegX A S x) ∧ ∀ x, GoodX A S x := by
  obtain ⟨S0, a1, a2⟩ := phaseA hA V
  obtain ⟨ρ, hρ, hnext⟩ := V.enum hcomp
  obtain ⟨S, Sl, h1, h2⟩ := scheme ρ hρ _ V.c_lf
    (fun t S => (∀ x, RegX A S x) ∧ (∀ i, ∀ x ∈ V.s i, GoodX A S x) ∧
      ∀ x, ¬ GoodX A S x → ∃ j, t ≤ ρ j ∧ x ∈ V.c j)
    S0 ⟨a1, a2, fun x _ => by
      obtain ⟨j, hj⟩ := V.cov x
      exact ⟨j, Nat.zero_le _, V.I_sub j hj⟩⟩
    (by
      rintro i S ⟨hS1, hS2, hS3⟩
      obtain ⟨j, hij, hlt⟩ := hnext i
      obtain ⟨S', k1, k2, k3, k4⟩ := push_step hA V hS1 hS2 hij
      refine ⟨S', k1, k2, k3, fun x hx => ?_⟩
      by_cases hxc : x ∈ V.c i
      · exact ⟨j, hlt, V.I_sub j ((k4 x hx).1 hxc)⟩
      · obtain ⟨j', h3, h4⟩ := hS3 x ((k4 x hx).2 hxc)
        refine ⟨j', ?_, h4⟩
        have h5 : ρ i ≠ ρ j' := fun h => hxc (by rw [hρ h]; exact h4)
        omega)
    (by
      rintro t S hne ⟨hS1, hS2, hS3⟩
      refine ⟨hS1, hS2, fun x hx => ?_⟩
      obtain ⟨j, h3, h4⟩ := hS3 x hx
      have := hne j
      exact ⟨j, by omega, h4⟩)
  refine ⟨Sl, fun x => ?_, fun x => ?_⟩
  · obtain ⟨U, hU, T, hT⟩ := h2 x
    refine ((h1 T).1 x).congr ?_
    filter_upwards [hU] with y hy using (hT T le_rfl y hy).symm
  · obtain ⟨U, hU, T, hT⟩ := h2 x
    obtain ⟨B, hB⟩ := ((V.c_lf.point_finite x).image ρ).bddAbove
    by_contra hbad
    obtain ⟨j, h3, h4⟩ := (h1 (max T (B + 1))).2.2 x fun h => hbad (h.congr (by
      filter_upwards [hU] with y hy using (hT _ (le_max_left _ _) y hy).symm))
    have h5 : ρ j ≤ B := hB ⟨j, h4, rfl⟩
    have h6 := (le_max_right T (B + 1)).trans h3
    omega

end PhaseB

end OMA

namespace OMA

open scoped ContDiff Topology
open Set Filter
open OMA.S_mo_375855

section Form

variable {n : ℕ}

noncomputable def Jc (n : ℕ) : Coordinate n →L[ℝ] Coordinate n :=
  (Complex.I • ContinuousLinearMap.id ℂ (Coordinate n)).restrictScalars ℝ

/-- packaging a linear functional as a one-form -/
noncomputable def pk (n : ℕ) :
    (Coordinate n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] ContinuousAlternatingMap ℝ (Coordinate n) ℝ (Fin 1) :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)

theorem two_le : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.2 le_top

theorem Jc_apply (v : Coordinate n) : Jc n v = Complex.I • v := rfl

noncomputable def bet (Ψ : Coordinate n → ℝ) (u : Coordinate n) :
    ContinuousAlternatingMap ℝ (Coordinate n) ℝ (Fin 1) :=
  pk n (-((fderiv ℝ Ψ u).comp (Jc n)))

theorem bet_apply (Ψ : Coordinate n → ℝ) (u : Coordinate n) (v : Fin 1 → Coordinate n) :
    bet Ψ u v = -(fderiv ℝ Ψ u (Complex.I • v 0)) := rfl

noncomputable def kf (Ψ : Coordinate n → ℝ) (u : Coordinate n) : RealTwoForm n := extDeriv (bet Ψ) u

theorem bet_smooth {Ψ : Coordinate n → ℝ} {u : Coordinate n} (h : ContDiffAt ℝ ∞ Ψ u) :
    ContDiffAt ℝ ∞ (bet Ψ) u := by
  have h1 : ContDiffAt ℝ ∞ (fun u => -((fderiv ℝ Ψ u).comp (Jc n))) u :=
    ((h.fderiv_right (by simp)).clm_comp contDiffAt_const).neg
  exact (pk n).contDiff.contDiffAt.comp u h1

theorem kf_smooth {Ψ : Coordinate n → ℝ} {u : Coordinate n} (h : ContDiffAt ℝ ∞ Ψ u) :
    ContDiffAt ℝ ∞ (kf Ψ) u := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (bet Ψ)) u := (bet_smooth h).fderiv_right (by simp)
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Coordinate n) ℝ
    (n := 1)).contDiff.contDiffAt.comp u h1

theorem kf_closed {Ψ : Coordinate n → ℝ} {u : Coordinate n} (h : ContDiffAt ℝ ∞ Ψ u) :
    extDeriv (kf Ψ) u = 0 :=
  extDeriv_extDeriv_apply (r := ∞) (bet_smooth h) two_le

theorem kf_apply {Ψ : Coordinate n → ℝ} {u : Coordinate n} (h : ContDiffAt ℝ ∞ Ψ u)
    (v w : Coordinate n) :
    kf Ψ u ![v, w] = -D2 Ψ u v (Complex.I • w) + D2 Ψ u w (Complex.I • v) := by
  have h1 : DifferentiableAt ℝ (bet Ψ) u := (bet_smooth h).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fderiv ℝ Ψ) u :=
    (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h3 : ∀ a b : Coordinate n, fderiv ℝ (fun x => -(fderiv ℝ Ψ x a)) u b = -D2 Ψ u b a := by
    intro a b
    have : HasFDerivAt (fun x => -(fderiv ℝ Ψ x a))
        (-((ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ Ψ) u))) u :=
      ((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp u h2.hasFDerivAt).neg
    rw [this.fderiv]
    rfl
  show extDeriv (bet Ψ) u ![v, w] = _
  rw [extDeriv_apply h1, Fin.sum_univ_two]
  have e0 : (fun x => bet Ψ x ((0 : Fin 2).removeNth ![v, w])) =
      fun x => -(fderiv ℝ Ψ x (Complex.I • w)) := by
    ext x; rw [bet_apply]; rfl
  have e1 : (fun x => bet Ψ x ((1 : Fin 2).removeNth ![v, w])) =
      fun x => -(fderiv ℝ Ψ x (Complex.I • v)) := by
    ext x; rw [bet_apply]; rfl
  rw [e0, e1, h3, h3]
  simp

theorem D2_symm {Ψ : Coordinate n → ℝ} {u : Coordinate n} (h : ContDiffAt ℝ ∞ Ψ u)
    (v w : Coordinate n) : D2 Ψ u v w = D2 Ψ u w v :=
  (h.isSymmSndFDerivAt two_le).eq v w

theorem I_I (v : Coordinate n) : Complex.I • Complex.I • v = -v := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

theorem kf_J {Ψ : Coordinate n → ℝ} {u : Coordinate n} (h : ContDiffAt ℝ ∞ Ψ u)
    (v w : Coordinate n) : kf Ψ u ![Complex.I • v, Complex.I • w] = kf Ψ u ![v, w] := by
  rw [kf_apply h, kf_apply h, I_I, I_I, D2_symm h (Complex.I • v), D2_symm h (Complex.I • w)]
  unfold D2
  simp only [map_neg, neg_apply]
  ring

theorem kf_pos {Ψ : Coordinate n → ℝ} {u : Coordinate n} (h : ContDiffAt ℝ ∞ Ψ u)
    (v : Coordinate n) : kf Ψ u ![v, Complex.I • v] = Lv Ψ u v := by
  rw [kf_apply h, I_I, Lv]
  unfold D2
  simp only [map_neg, neg_neg]

theorem fderiv_J {T : Coordinate n → Coordinate n} {u : Coordinate n} (h : DifferentiableAt ℂ T u)
    (w : Coordinate n) : fderiv ℝ T u (Complex.I • w) = Complex.I • fderiv ℝ T u w := by
  rw [h.fderiv_restrictScalars ℝ]
  simp

theorem kf_pull {Ψ Ψ' : Coordinate n → ℝ} {T : Coordinate n → Coordinate n} {u0 : Coordinate n}
    (hΨ : ContDiffAt ℝ ∞ Ψ (T u0)) (hT : ContDiffAt ℝ ∞ T u0)
    (hTc : ∀ᶠ u in 𝓝 u0, DifferentiableAt ℂ T u) (h : ∀ᶠ u in 𝓝 u0, Ψ' u = Ψ (T u)) :
    kf Ψ' u0 = (kf Ψ (T u0)).compContinuousLinearMap (fderiv ℝ T u0) := by
  have h1 : bet Ψ' =ᶠ[𝓝 u0] fun u => (bet Ψ (T u)).compContinuousLinearMap (fderiv ℝ T u) := by
    filter_upwards [eventually_eventually_nhds.2 h, hTc,
      hT.continuousAt.eventually (cda_ev hΨ)] with u k1 k2 k3
    have k4 : Ψ' =ᶠ[𝓝 u] fun u => Ψ (T u) := k1
    have k5 : fderiv ℝ Ψ' u = (fderiv ℝ Ψ (T u)).comp (fderiv ℝ T u) := by
      rw [k4.fderiv_eq]
      exact fderiv_comp u (k3.differentiableAt (by simp)) (k2.restrictScalars ℝ)
    ext v
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, bet_apply, bet_apply, k5,
      ContinuousLinearMap.comp_apply, fderiv_J k2]
    rfl
  show extDeriv (bet Ψ') u0 = _
  rw [h1.extDeriv_eq]
  exact extDeriv_pullback (r := ∞) ((bet_smooth hΨ).differentiableAt (by simp)) hT two_le

end Form

section Final

variable {n : ℕ} {X : Type} [TopologicalSpace X]

theorem reg_cont {A : Atlas n X} (hA : ComplexAtlas A) {S : X → X × ℝ} (hS : ∀ x, RegX A S x) :
    Continuous fun x => (S x).1 := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx := hA.1 x
  have h1 := (hS x x hx).cont
  have h2 : ContinuousAt (fun y => (S ((A x).symm (A x y))).1) x :=
    ContinuousAt.comp (f := A x) h1 ((A x).continuousAt hx)
  refine h2.congr ?_
  filter_upwards [(A x).open_source.mem_nhds hx] with y hy
  rw [(A x).left_inv hy]

theorem chart_ex {A : Atlas n X} (hA : ComplexAtlas A) {S : X → X × ℝ} (hS : ∀ x, RegX A S x)
    (a : X) : ∃ B : OpenPartialHomeomorph X (Coordinate n), a ∈ B.source ∧
      ∀ x ∈ B.source, (S x).1 ∈ (A (S a).1).source ∧ B x = A (S a).1 (S x).1 := by
  have ha := hA.1 a
  have hsa : (S ((A a).symm (A a a))).1 = (S a).1 := by rw [(A a).left_inv ha]
  obtain ⟨h1, h2⟩ := (hS a a ha).ch (S a).1 (by rw [hsa]; exact hA.1 _)
  obtain ⟨e, he⟩ := inj_equiv rfl _ h2
  have h3 : HasFDerivAt (fun z => A (S a).1 (S ((A a).symm z)).1)
      (e : Coordinate n →L[ℝ] Coordinate n) (A a a) := by
    rw [he]; exact (cda_diff h1).hasFDerivAt
  have hO : IsOpen ((fun x => (S x).1) ⁻¹' (A (S a).1).source) :=
    (A (S a).1).open_source.preimage (reg_cont hA hS)
  let h := h1.toOpenPartialHomeomorph _ h3 (by simp)
  have hc : ∀ u, h u = A (S a).1 (S ((A a).symm u)).1 := fun u => rfl
  have hm : A a a ∈ h.source := h1.mem_toOpenPartialHomeomorph_source h3 (by simp)
  refine ⟨((A a).trans h).restrOpen _ hO, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
    exact ⟨⟨ha, hm⟩, hA.1 _⟩
  · intro x hx
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source] at hx
    refine ⟨hx.2, ?_⟩
    show h (A a x) = _
    rw [hc, (A a).left_inv hx.1.1]

theorem final {A : Atlas n X} (hA : ComplexAtlas A) {S : X → X × ℝ} (hS : ∀ x, RegX A S x)
    (hG : ∀ x, GoodX A S x) :
    ∃ B : Atlas n X, ComplexAtlas B ∧ SameSmoothStructure A B ∧ HasKahlerForm B := by
  choose B hB1 hB2 using chart_ex hA hS
  set f : X → X := fun x => (S x).1 with hf
  have hB3 : ∀ a x, x ∈ (B a).source → f x ∈ (A (f a)).source := fun a x hx => (hB2 a x hx).1
  have hB4 : ∀ a x, x ∈ (B a).source → B a x = A (f a) (f x) := fun a x hx => (hB2 a x hx).2
  have hsy : ∀ a u, u ∈ (B a).target → (A (f a)).symm u = f ((B a).symm u) := by
    intro a u hu
    have h1 := (B a).map_target hu
    have h2 := hB4 a _ h1
    rw [(B a).right_inv hu] at h2
    calc (A (f a)).symm u = (A (f a)).symm (A (f a) (f ((B a).symm u))) := congrArg _ h2
      _ = _ := (A (f a)).left_inv (hB3 a _ h1)
  have tr : ∀ a b x, x ∈ (B a).source → x ∈ (B b).source → ∀ᶠ u in 𝓝 (B a x),
      u ∈ (B a).target ∧ (B a).symm u ∈ (B b).source ∧
      B b ((B a).symm u) = A (f b) ((A (f a)).symm u) := by
    intro a b x ha hb
    filter_upwards [(B a).open_target.mem_nhds ((B a).map_source ha),
      symm_ev (B a) ha ((B b).open_source.mem_nhds hb)] with u h1 h2
    exact ⟨h1, h2, by rw [hsy a u h1]; exact hB4 b _ h2⟩
  have trc : ∀ a b x, x ∈ (B a).source → x ∈ (B b).source →
      DifferentiableAt ℂ (fun u => B b ((B a).symm u)) (B a x) := by
    intro a b x ha hb
    have h1 := hA.2 (f a) (f b) (f x) (hB3 a x ha) (hB3 b x hb)
    rw [← hB4 a x ha] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [tr a b x ha hb] with u hu using hu.2.2
  have hBc : ComplexAtlas B := ⟨hB1, trc⟩
  refine ⟨B, hBc, ?_, ?_⟩
  · intro a b x ha hb
    have e1 : (fun u => B b ((A a).symm u)) =ᶠ[𝓝 (A a x)] fun u => A (f b) (f ((A a).symm u)) := by
      filter_upwards [symm_ev (A a) ha ((B b).open_source.mem_nhds hb)] with u hu
      exact hB4 b _ hu
    obtain ⟨h1, h2⟩ := (hS x a ha).ch (f b) (by
      show f ((A a).symm (A a x)) ∈ _
      rw [(A a).left_inv ha]; exact hB3 b x hb)
    have h3 : ContDiffAt ℝ ∞ (fun u => B b ((A a).symm u)) (A a x) := h1.congr_of_eventuallyEq e1
    refine ⟨h3, ?_⟩
    have h4 : Function.Injective (fderiv ℝ (fun u => B b ((A a).symm u)) (A a x)) := by
      rw [e1.fderiv_eq]; exact h2
    obtain ⟨e, he⟩ := inj_equiv rfl _ h4
    have h5 : HasFDerivAt (fun u => B b ((A a).symm u)) (e : Coordinate n →L[ℝ] Coordinate n) (A a x) := by
      rw [he]; exact (cda_diff h3).hasFDerivAt
    have hinv : ((A a).symm.trans (B b)).symm (B b x) = A a x := by
      show A a ((B b).symm (B b x)) = _
      rw [(B b).left_inv hb]
    refine ((A a).symm.trans (B b)).contDiffAt_symm (a := B b x) (f₀' := e) ?_ ?_ ?_
    · rw [OpenPartialHomeomorph.trans_target]
      refine ⟨(B b).map_source hb, ?_⟩
      show (B b).symm (B b x) ∈ (A a).source
      rw [(B b).left_inv hb]; exact ha
    · rw [hinv]; exact h5
    · rw [hinv]; exact h3
  · set Ψ : X → Coordinate n → ℝ := fun a u => (S ((B a).symm u)).2 with hΨ
    have loc : ∀ a x, x ∈ (B a).source → ∃ (b : X) (Φ : Coordinate n → ℝ), f x ∈ (A b).source ∧
        ContDiffAt ℝ ∞ Φ (A b (f x)) ∧ (∀ v, v ≠ 0 → 0 < Lv Φ (A b (f x)) v) ∧
        ∀ᶠ u in 𝓝 (B a x), Ψ a u = Φ (A b ((A (f a)).symm u)) := by
      intro a x ha
      have hx := hA.1 x
      obtain ⟨b, hb, Φ, k1, k2, k3⟩ := hG x x hx
      simp only [(A x).left_inv hx] at hb k1 k3
      refine ⟨b, Φ, hb, k1.self_of_nhds, k3, ?_⟩
      have h1 : ∀ᶠ y in 𝓝 x, (S y).2 = Φ (A b (f y)) := by
        filter_upwards [((A x).continuousAt hx).eventually k2, (A x).open_source.mem_nhds hx]
          with y h2 h3
        rw [(A x).left_inv h3] at h2
        exact h2
      filter_upwards [symm_ev (B a) ha h1, (B a).open_target.mem_nhds ((B a).map_source ha)]
        with u h2 h3
      rw [hsy a u h3]
      exact h2
    have loc2 : ∀ a x, x ∈ (B a).source → ContDiffAt ℝ ∞ (Ψ a) (B a x) ∧
        ∀ v, v ≠ 0 → 0 < kf (Ψ a) (B a x) ![v, Complex.I • v] := by
      intro a x ha
      obtain ⟨b, Φ, h1, h2, h3, h4⟩ := loc a x ha
      have hfa := hB3 a x ha
      have hfx : (A (f a)).symm (B a x) = f x := by rw [hB4 a x ha, (A (f a)).left_inv hfa]
      have t1 : ContDiffAt ℝ ∞ (fun u => A b ((A (f a)).symm u)) (B a x) := by
        rw [hB4 a x ha]; exact trans_smooth hA hfa h1
      have t2 : Function.Injective (fderiv ℝ (fun u => A b ((A (f a)).symm u)) (B a x)) := by
        rw [hB4 a x ha]; exact trans_inj hA hfa h1
      have t3 : ∀ᶠ u in 𝓝 (B a x), DifferentiableAt ℂ (fun u => A b ((A (f a)).symm u)) u := by
        rw [hB4 a x ha]
        exact (trans_ev hA hfa h1).mono fun u hu => hu.2.2
      have t4 : ContDiffAt ℝ ∞ Φ ((fun u => A b ((A (f a)).symm u)) (B a x)) := by
        show ContDiffAt ℝ ∞ Φ (A b ((A (f a)).symm (B a x)))
        rw [hfx]; exact h2
      refine ⟨(ContDiffAt.comp (B a x) t4 t1).congr_of_eventuallyEq h4, fun v hv => ?_⟩
      rw [kf_pull t4 t1 t3 h4, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have e1 : (⇑(fderiv ℝ (fun u => A b ((A (f a)).symm u)) (B a x)) ∘ ![v, Complex.I • v])
          = ![fderiv ℝ (fun u => A b ((A (f a)).symm u)) (B a x) v,
            Complex.I • fderiv ℝ (fun u => A b ((A (f a)).symm u)) (B a x) v] := by
        rw [← fderiv_J t3.self_of_nhds]
        ext i : 1
        fin_cases i <;> rfl
      rw [e1, kf_pos t4]
      have h5 := h3 (fderiv ℝ (fun u => A b ((A (f a)).symm u)) (B a x) v) (fun h => hv (t2 (by
        rw [h, map_zero])))
      show 0 < Lv Φ (A b ((A (f a)).symm (B a x))) _
      rw [hfx]
      exact h5
    have sm : ∀ a, ∀ u ∈ (B a).target, ContDiffAt ℝ ∞ (Ψ a) u := by
      intro a u hu
      have := (loc2 a _ ((B a).map_target hu)).1
      rwa [(B a).right_inv hu] at this
    refine ⟨fun a => kf (Ψ a), fun a u hu => (kf_smooth (sm a u hu)).contDiffWithinAt, ?_, ?_⟩
    · intro a b x ha hb
      have e0 : B b ((B a).symm (B a x)) = B b x := by rw [(B a).left_inv ha]
      have t1 : ContDiffAt ℝ ∞ (fun u => B b ((B a).symm u)) (B a x) := trans_smooth hBc ha hb
      have t3 : ∀ᶠ u in 𝓝 (B a x), DifferentiableAt ℂ (fun u => B b ((B a).symm u)) u :=
        (trans_ev hBc ha hb).mono fun u hu => hu.2.2
      have t4 : ContDiffAt ℝ ∞ (Ψ b) ((fun u => B b ((B a).symm u)) (B a x)) := by
        show ContDiffAt ℝ ∞ (Ψ b) (B b ((B a).symm (B a x)))
        rw [e0]; exact sm b _ ((B b).map_source hb)
      have h1 := kf_pull (Ψ' := Ψ a) t4 t1 t3 (by
        filter_upwards [trans_ev hBc ha hb] with u hu
        show (S ((B a).symm u)).2 = (S ((B b).symm (B b ((B a).symm u)))).2
        rw [(B b).left_inv hu.2.1])
      show kf (Ψ a) (B a x) = (kf (Ψ b) (B b x)).compContinuousLinearMap _
      rw [h1]
      show (kf (Ψ b) (B b ((B a).symm (B a x)))).compContinuousLinearMap _ = _
      rw [e0]
    · intro a u hu
      refine ⟨kf_closed (sm a u hu), kf_J (sm a u hu), fun v hv => ?_⟩
      have := (loc2 a _ ((B a).map_target hu)).2 v hv
      rwa [(B a).right_inv hu] at this

end Final

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_375855.main := by
  intro n X _ _ _ hcomp A hA
  let L : (Fin (Module.finrank ℝ (OMA.S_mo_375855.Coordinate n)) → ℝ) ≃L[ℝ]
      OMA.S_mo_375855.Coordinate n := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨α, ⟨V⟩⟩ := OMA.cover hA L
  obtain ⟨S, h1, h2⟩ := OMA.phaseB hA hcomp V
  exact OMA.final hA h1 h2
