import OMAStatements.S_oeis_a234800
import Mathlib

/-!
# RH-isolation reduction for OEIS A234800 (`oeis-a234800.R1`)

Reduces the finiteness of `{n : ℕ | 1 ≤ n ∧ NoZero n}` (intervals `[n, n + 1)` containing no
critical-line zero `1/2 + it` of `riemannZeta`) to two independent hypotheses:
1. `H1`: Mathlib's `RiemannHypothesis`.
2. `H2`: Unconditional polynomial growth of `ζ(s)` on `Re s ≥ 1/2, |Im s| ≥ 2` together with
   the unconditional two-sided functional-equation symmetry bound
   `c * |Im s| ^ (Re s - 1/2) * ‖ζ(s)‖ ≤ ‖ζ(1 - s)‖ ≤ C * |Im s| ^ (Re s - 1/2) * ‖ζ(s)‖`
   on `1/2 ≤ Re s ≤ 1, 2 ≤ |Im s|`.

In `main`, we prove unconditionally from `H1` and `H2` that `NoZero n` fails for all
sufficiently large `n`, by a two-stage Borel-Caratheodory + Hadamard three-circles argument:
- Stage 1 on `ball (4 + y*I) (69/20)` (zero-free by `H1`) yields `‖L z‖ ≤ C₁ (log y)^θ₁` with
  `θ₁ < 1` on `closedBall (4 + y*I) (67/20)`, covering `closedBall (7/10 + y*I) (1/25)` and
  `3/4 + y*I`.
- Stage 2: if `NoZero n` holds for `y = n + 1/2`, then `ball (7/10 + y*I) (49/100)` is zero-free
  by `H1` and `NoZero n`, so `L` extends analytically to `g` on `ball (7/10 + y*I) (49/100)`.
  Borel-Caratheodory + Hadamard three-circles on radii `1/25 < 9/20 < 47/100` give
  `‖g (1/4 + y*I)‖ ≤ C₂ (log y)^β` with `β < 1`, contradicting the lower functional-equation
  bound `log ‖ζ(1/4 + y*I)‖ ≥ (1/4) log y + log c - C₁ (log y)^θ₁` for large `n`.

Author: gemini (2026-12-01).
-/

namespace OMA.R_oeis_a234800_R1

open Complex Filter Metric Set Topology
open scoped BigOperators

private lemma riemannZeta_ne_zero_of_RH_ne_half (hRH : RiemannHypothesis) {s : ℂ}
    (hre_pos : 0 < s.re) (hre_ne : s.re ≠ 1 / 2) (hne1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hre_ne (hRH s hz hnt hne1)

private lemma norm_riemannZeta_sub_one_le {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 3 / 4 := by
  have hs1 : 1 < s.re := by linarith
  have hs_ne : s ≠ 0 := by intro h; subst h; simp at hs; linarith
  have hsum : Summable (fun m : ℕ => 1 / (m : ℂ) ^ s) := by
    have h1 := LSeriesSummable_one_iff.mpr hs1
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term, hs_ne]
    · simp [LSeries.term_of_ne_zero hn]
  have hhas : HasSum (fun m : ℕ => 1 / (m : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs1]; exact hsum.hasSum
  have hshift := (hasSum_nat_add_iff' 2).mpr hhas
  have h01 : ∑ i ∈ Finset.range 2, (1 : ℂ) / (i : ℂ) ^ s = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs_ne]
  rw [h01] at hshift
  have hmaj_sum : HasSum (fun n : ℕ =>
      if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) (3 / 4 : ℝ) := by
    have htele : HasSum (fun k : ℕ => 1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) (1 / 2 : ℝ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
            (1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) = 1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
          intro N
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            ring
        simp_rw [hpart]
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
      · intro k
        have hle : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by
          gcongr; norm_num
        linarith
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, show (3 / 4 : ℝ) - 1 / 4 = 1 / 2 by norm_num]
    refine htele.congr_fun fun k => ?_
    simp [Nat.add_assoc]
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ ≤
      if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
    intro n
    rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) hs
    have hinv : 1 / ((n + 2 : ℕ) : ℝ) ^ s.re ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [show ((n + 2 : ℕ) : ℝ) ^ (2 : ℕ) = ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) by norm_cast]
      exact one_div_le_one_div_of_le (by positivity) hpow
    cases n with
    | zero =>
      simp only [↓reduceIte]
      have : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ (2 : ℕ) = 1 / 4 := by norm_num
      linarith
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hdiff : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) =
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
        have h1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]
        push_cast; ring
      rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 3 by omega, hdiff]
      have hsq : ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) := by
        rw [sq]
        gcongr; norm_num
      have h2 : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) ≤
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hsq
      have h1' : (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ^ s.re ≤ 1 / ((k + 3 : ℕ) : ℝ) ^ (2 : ℕ) := by
        simpa [Nat.add_assoc] using hinv
      linarith
  rw [← hshift.tsum_eq]
  have hnorm_sum : Summable (fun n : ℕ => ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖) :=
    hmaj_sum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖∑' n : ℕ, (1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n + 2 : ℕ) : ℂ) ^ s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (if n = 0 then (1 / 4 : ℝ) else 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
        Summable.tsum_le_tsum hle hnorm_sum hmaj_sum.summable
    _ = 3 / 4 := hmaj_sum.tsum_eq

private lemma riemannZeta_mem_slitPlane_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    riemannZeta s ∈ Complex.slitPlane := by
  have h := norm_riemannZeta_sub_one_le hs
  have hre : |(riemannZeta s).re - 1| ≤ 3 / 4 := by
    have := Complex.abs_re_le_norm (riemannZeta s - 1)
    simpa using this.trans h
  left
  linarith [(abs_le.mp hre).1]

private lemma norm_log_riemannZeta_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖Complex.log (riemannZeta s)‖ ≤ 7 := by
  have h := norm_riemannZeta_sub_one_le hs
  have hup : ‖riemannZeta s‖ ≤ 7 / 4 := by
    have := norm_sub_norm_le (riemannZeta s) 1
    simp only [norm_one] at this
    linarith
  have hlo : 1 / 4 ≤ ‖riemannZeta s‖ := by
    have := norm_sub_norm_le 1 (riemannZeta s)
    simp only [norm_one, norm_sub_rev] at this
    linarith
  have hlog : |Real.log ‖riemannZeta s‖| ≤ 3 := by
    rw [abs_le]
    constructor
    · have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖riemannZeta s‖ :=
        Real.log_le_log (by norm_num) hlo
      have h2 : Real.log (4 : ℝ) ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [one_div, Real.log_inv] at h1
      linarith
    · have h1 : Real.log ‖riemannZeta s‖ ≤ Real.log (7 / 4 : ℝ) :=
        Real.log_le_log (by linarith) hup
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 7 / 4)]
  have harg : |Complex.arg (riemannZeta s)| ≤ 4 := by
    have h1 := Complex.abs_arg_le_pi (riemannZeta s)
    linarith [Real.pi_lt_four]
  rw [Complex.log]
  calc ‖((Real.log ‖riemannZeta s‖ : ℝ) : ℂ) + ((Complex.arg (riemannZeta s) : ℝ) : ℂ) * I‖
      ≤ ‖((Real.log ‖riemannZeta s‖ : ℝ) : ℂ)‖ + ‖((Complex.arg (riemannZeta s) : ℝ) : ℂ) * I‖ :=
        norm_add_le _ _
    _ = |Real.log ‖riemannZeta s‖| + |Complex.arg (riemannZeta s)| := by
        simp [Complex.norm_real]
    _ ≤ 7 := by linarith

private lemma hadamard_three_circles {f : ℂ → ℂ} {c : ℂ} {r₁ r₂ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h3R : r₃ < R)
    (hM₁ : 0 < M₁) (hM₃ : 0 < M₃)
    (hf : DifferentiableOn ℂ f (ball c R))
    (hb₁ : ∀ z ∈ sphere c r₁, ‖f z‖ ≤ M₁)
    (hb₃ : ∀ z ∈ sphere c r₃, ‖f z‖ ≤ M₃)
    {z : ℂ} (hz : z ∈ sphere c r₂) :
    ‖f z‖ ≤ M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
      M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hr₃ : 0 < r₃ := hr₂.trans h23
  let a : ℝ := Real.log r₁
  let b : ℝ := Real.log r₃
  have hab : a < b := Real.log_lt_log hr₁ (h12.trans h23)
  let α : ℝ := Real.log (M₃ / M₁) / (b - a)
  let β : ℝ := Real.log M₁ - α * a
  let g : ℂ → ℂ := fun w => f (c + Complex.exp w) * Complex.exp (-((α : ℂ) * w + (β : ℂ)))
  have hmaps : MapsTo (fun w : ℂ => c + Complex.exp w) (closure (re ⁻¹' Ioo a b)) (closedBall c r₃) := by
    intro w hw
    have hw_le : w.re ≤ b := by
      have hcl : closure (re ⁻¹' Ioo a b) = re ⁻¹' Icc a b := by
        rw [← Complex.isOpenMap_re.preimage_closure_eq_closure_preimage Complex.continuous_re,
          closure_Ioo hab.ne]
      rw [hcl] at hw
      exact hw.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hw_le).trans_eq (Real.exp_log hr₃)
  have hsub : closedBall c r₃ ⊆ ball c R := closedBall_subset_ball h3R
  have hg_diff : DiffContOnCl ℂ g (re ⁻¹' Ioo a b) := by
    have hcomp_diff : DifferentiableOn ℂ (fun w : ℂ => f (c + Complex.exp w)) (re ⁻¹' Ioo a b) := by
      intro w hw
      have hw_mem : c + Complex.exp w ∈ ball c R := hsub (hmaps (subset_closure hw))
      have hf_at : DifferentiableAt ℂ f (c + Complex.exp w) :=
        hf.differentiableAt (isOpen_ball.mem_nhds hw_mem)
      exact (hf_at.comp w ((differentiableAt_const c).add Complex.differentiableAt_exp)).differentiableWithinAt
    have hcomp_cont : ContinuousOn (fun w : ℂ => f (c + Complex.exp w)) (closure (re ⁻¹' Ioo a b)) :=
      (hf.continuousOn.mono hsub).comp ((continuous_const.add Complex.continuous_exp).continuousOn) hmaps
    have hexp_diff : Differentiable ℂ (fun w : ℂ => Complex.exp (-((α : ℂ) * w + (β : ℂ)))) := by
      fun_prop
    exact ⟨hcomp_diff.mul hexp_diff.differentiableOn, hcomp_cont.mul hexp_diff.continuous.continuousOn⟩
  have hg_bdd : ∃ K : ℝ, ∀ w ∈ re ⁻¹' Ioo a b, ‖g w‖ ≤ K := by
    have hcomp : IsCompact (closedBall c r₃) := isCompact_closedBall c r₃
    obtain ⟨K₁, hK₁⟩ := hcomp.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
    let K₂ : ℝ := max (Real.exp (-(α * a + β))) (Real.exp (-(α * b + β)))
    refine ⟨max K₁ 0 * K₂, fun w hw => ?_⟩
    have hw_mem : c + Complex.exp w ∈ closedBall c r₃ := hmaps (subset_closure hw)
    have h1 : ‖f (c + Complex.exp w)‖ ≤ max K₁ 0 := (hK₁ _ hw_mem).trans (le_max_left _ _)
    have h2 : ‖Complex.exp (-((α : ℂ) * w + (β : ℂ)))‖ ≤ K₂ := by
      rw [Complex.norm_exp]
      have hre : (-((α : ℂ) * w + (β : ℂ))).re = -(α * w.re + β) := by simp
      rw [hre]
      by_cases hα : 0 ≤ α
      · exact (Real.exp_le_exp.mpr (by nlinarith [hw.1])).trans (le_max_left _ _)
      · push Not at hα
        exact (Real.exp_le_exp.mpr (by nlinarith [hw.2])).trans (le_max_right _ _)
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
  have hg_growth : ∃ c₀ < Real.pi / (b - a), ∃ B : ℝ,
      g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (re ⁻¹' Ioo a b)]
        fun w => Real.exp (B * Real.exp (c₀ * |w.im|)) := by
    obtain ⟨K, hK⟩ := hg_bdd
    refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr hab), 0, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨max K 0, ?_⟩
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact (hK w hw).trans (le_max_left _ _)
  have hle_a : ∀ w : ℂ, w.re = a → ‖g w‖ ≤ 1 := by
    intro w hw
    have hsph : c + Complex.exp w ∈ sphere c r₁ := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, hw, Real.exp_log hr₁]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * w + (β : ℂ))).re = -Real.log M₁ := by
      simp [hw, β]; ring
    rw [hre, Real.exp_neg, Real.exp_log hM₁]
    calc ‖f (c + Complex.exp w)‖ * M₁⁻¹ ≤ M₁ * M₁⁻¹ := by gcongr; exact hb₁ _ hsph
      _ = 1 := mul_inv_cancel₀ hM₁.ne'
  have hle_b : ∀ w : ℂ, w.re = b → ‖g w‖ ≤ 1 := by
    intro w hw
    have hsph : c + Complex.exp w ∈ sphere c r₃ := by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, hw, Real.exp_log hr₃]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((α : ℂ) * w + (β : ℂ))).re = -Real.log M₃ := by
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      simp only [neg_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hw, β, α]
      rw [Real.log_div hM₃.ne' hM₁.ne']
      field_simp [hba]
      ring
    rw [hre, Real.exp_neg, Real.exp_log hM₃]
    calc ‖f (c + Complex.exp w)‖ * M₃⁻¹ ≤ M₃ * M₃⁻¹ := by gcongr; exact hb₃ _ hsph
      _ = 1 := mul_inv_cancel₀ hM₃.ne'
  have hz_ne : z - c ≠ 0 := by
    intro h
    have := mem_sphere.mp hz
    rw [dist_eq_norm, h, norm_zero] at this
    linarith
  let w0 : ℂ := Complex.log (z - c)
  have hw0_re : w0.re = Real.log r₂ := by
    have hdist : ‖z - c‖ = r₂ := by simpa [mem_sphere, dist_eq_norm] using hz
    dsimp [w0]
    rw [Complex.log_re, hdist]
  have hw0_exp : c + Complex.exp w0 = z := by
    rw [Complex.exp_log hz_ne]; ring
  have hpl := PhragmenLindelof.vertical_strip hg_diff hg_growth hle_a hle_b
    (by rw [hw0_re]; exact (Real.log_lt_log hr₁ h12).le)
    (by rw [hw0_re]; exact (Real.log_lt_log hr₂ h23).le)
  have hg_w0 : ‖f z‖ * Real.exp (-(α * Real.log r₂ + β)) ≤ 1 := by
    have hre : (-((α : ℂ) * w0 + (β : ℂ))).re = -(α * Real.log r₂ + β) := by
      simp [hw0_re]
    have hnorm : ‖g w0‖ = ‖f z‖ * Real.exp (-(α * Real.log r₂ + β)) := by
      simp only [g, hw0_exp, norm_mul, Complex.norm_exp, hre]
    rwa [← hnorm]
  have hle_exp : ‖f z‖ ≤ Real.exp (α * Real.log r₂ + β) := by
    rw [Real.exp_neg] at hg_w0
    have hpos : 0 < Real.exp (α * Real.log r₂ + β) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_right hg_w0 hpos.le
    rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
  refine hle_exp.trans_eq ?_
  let θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  rw [Real.rpow_def_of_pos hM₁, Real.rpow_def_of_pos hM₃, ← Real.exp_add]
  congr 1
  have hba : b - a = Real.log (r₃ / r₁) := by dsimp [a, b]; rw [Real.log_div hr₃.ne' hr₁.ne']
  have hba_ne : Real.log (r₃ / r₁) ≠ 0 := by rw [← hba]; linarith
  have h21 : Real.log r₂ - a = Real.log (r₂ / r₁) := by dsimp [a]; rw [Real.log_div hr₂.ne' hr₁.ne']
  have hM : Real.log (M₃ / M₁) = Real.log M₃ - Real.log M₁ := Real.log_div hM₃.ne' hM₁.ne'
  dsimp only [α, β, θ]
  rw [hba, hM]
  have hr2_eq : Real.log r₂ = a + Real.log (r₂ / r₁) := by linarith [h21]
  rw [hr2_eq]
  field_simp [hba_ne]
  ring

private lemma norm_le_on_closedBall_of_sphere {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hsph : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) {z : ℂ} (hz : z ∈ closedBall c r) :
    ‖f z‖ ≤ M := by
  have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hdiff : DiffContOnCl ℂ f (ball c r) :=
    ⟨hf.mono (ball_subset_ball hrR.le),
      (hf.continuousOn.mono hsub).mono (by rw [closure_ball c hr.ne'])⟩
  have hfr : ∀ w ∈ frontier (ball c r), ‖f w‖ ≤ M := by
    intro w hw
    exact hsph w (frontier_ball_subset_sphere hw)
  have hcl : z ∈ closure (ball c r) := by rwa [closure_ball c hr.ne']
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfr hcl

private lemma log_zeta_on_ball_with_val {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hne1 : ∀ z ∈ ball c R, z ≠ 1) (hne0 : ∀ z ∈ ball c R, riemannZeta z ≠ 0)
    (v : ℂ) (hv : Complex.exp v = riemannZeta c) :
    ∃ L : ℂ → ℂ,
      DifferentiableOn ℂ L (ball c R) ∧
      L c = v ∧
      (∀ z ∈ ball c R, HasDerivAt L (deriv riemannZeta z / riemannZeta z) z) ∧
      (∀ z ∈ ball c R, Complex.exp (L z) = riemannZeta z) := by
  have hZ_diff : DifferentiableOn ℂ riemannZeta (ball c R) :=
    fun z hz => (differentiableAt_riemannZeta (hne1 z hz)).differentiableWithinAt
  have hlogD_diff : DifferentiableOn ℂ (fun z => deriv riemannZeta z / riemannZeta z) (ball c R) :=
    (hZ_diff.deriv isOpen_ball).div hZ_diff hne0
  obtain ⟨L, hLc, hL_deriv⟩ := hlogD_diff.isExactOn_ball.with_val_at c v
  have hL_diff : DifferentiableOn ℂ L (ball c R) :=
    fun z hz => (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hexp_eq : ∀ z ∈ ball c R, Complex.exp (L z) = riemannZeta z := by
    have hconst : ∀ z ∈ ball c R,
        HasDerivAt (fun w => riemannZeta w * Complex.exp (-L w)) 0 z := by
      intro z hz
      have h1 := (hZ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have h2 := (hL_deriv z hz).neg.cexp
      have H := h1.mul h2
      have h0 : deriv riemannZeta z * Complex.exp (-L z) +
          riemannZeta z * (Complex.exp (-L z) * -(deriv riemannZeta z / riemannZeta z)) = 0 := by
        field_simp [hne0 z hz]
        ring
      change HasDerivAt (fun w => riemannZeta w * Complex.exp (-L w))
        (deriv riemannZeta z * Complex.exp (-L z) +
          riemannZeta z * (Complex.exp (-L z) * -(deriv riemannZeta z / riemannZeta z))) z at H
      rwa [h0] at H
    have hval_c : riemannZeta c * Complex.exp (-L c) = 1 := by
      rw [hLc, Complex.exp_neg, hv, mul_inv_cancel₀ (hne0 c (mem_ball_self hR))]
    intro z hz
    have hEq := (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self hR)
    rw [hval_c] at hEq
    calc Complex.exp (L z) = (riemannZeta z * Complex.exp (-L z)) * Complex.exp (L z) := by
          rw [hEq, one_mul]
      _ = riemannZeta z := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  exact ⟨L, hL_diff, hLc, hL_deriv, hexp_eq⟩

private lemma log_zeta_stage1 (hRH : RiemannHypothesis)
    (hPoly : ∃ C > 0, ∃ A : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ A) :
    let θ₁ : ℝ := Real.log ((67 / 20 : ℝ) / 2) / Real.log ((17 / 5 : ℝ) / 2)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ y : ℝ, 10 ≤ y →
      let c₁ : ℂ := (4 : ℂ) + (y : ℂ) * I
      ∃ L : ℂ → ℂ,
        DifferentiableOn ℂ L (ball c₁ (69 / 20)) ∧
        (∀ z ∈ ball c₁ (69 / 20), HasDerivAt L (deriv riemannZeta z / riemannZeta z) z) ∧
        (∀ z ∈ ball c₁ (69 / 20), Complex.exp (L z) = riemannZeta z) ∧
        (∀ z ∈ closedBall c₁ (67 / 20), ‖L z‖ ≤ C₁ * (Real.log y) ^ θ₁) := by
  intro θ₁
  obtain ⟨C, hC, A, hPoly⟩ := hPoly
  let A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  let R₁ : ℝ := 69 / 20
  let r₁ : ℝ := 2
  let r₂ : ℝ := 67 / 20
  let r₃ : ℝ := 17 / 5
  have hr₁ : 0 < r₁ := by norm_num [r₁]
  have h12 : r₁ < r₂ := by norm_num [r₁, r₂]
  have h23 : r₂ < r₃ := by norm_num [r₂, r₃]
  have h3R : r₃ < R₁ := by norm_num [r₃, R₁]
  let K_M : ℝ := max (Real.log C) 0 + A' * 2 + 1
  have hKM_pos : 0 < K_M := by dsimp [K_M]; positivity
  let K_B : ℝ := 2 * K_M * r₃ / (R₁ - r₃) + 7 * (R₁ + r₃) / (R₁ - r₃)
  have hKB_pos : 0 < K_B := by
    have : 0 < R₁ - r₃ := by norm_num [R₁, r₃]
    have : 0 < r₃ := by norm_num [r₃]
    have : 0 < R₁ := by norm_num [R₁]
    dsimp [K_B]; positivity
  let C₁ : ℝ := 7 ^ (1 - θ₁) * K_B ^ θ₁
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hKB_pos _)
  refine ⟨C₁, hC₁_pos, fun y hy => ?_⟩
  intro c₁
  have hlog_ge2 : 2 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp1 : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog_pos : 0 < Real.log y := by linarith
  have hball_prop : ∀ z ∈ ball c₁ R₁, 1 / 2 < z.re ∧ 2 ≤ z.im ∧ z.im ≤ 2 * y ∧ z ≠ 1 := by
    intro z hz
    have hdist : ‖z - c₁‖ < R₁ := by simpa [mem_ball, dist_eq_norm] using hz
    have hre1 : |z.re - 4| ≤ ‖z - c₁‖ := by
      have := Complex.abs_re_le_norm (z - c₁)
      simpa [c₁] using this
    have him1 : |z.im - y| ≤ ‖z - c₁‖ := by
      have := Complex.abs_im_le_norm (z - c₁)
      simpa [c₁] using this
    have hzre : 1 / 2 < z.re := by dsimp [R₁] at hdist; linarith [(abs_le.mp hre1).1]
    have hzim_lo : 2 ≤ z.im := by dsimp [R₁] at hdist; linarith [(abs_le.mp him1).1]
    have hzim_hi : z.im ≤ 2 * y := by dsimp [R₁] at hdist; linarith [(abs_le.mp him1).2]
    have hzne1 : z ≠ 1 := by intro h; subst h; simp at hzim_lo; norm_num at hzim_lo
    exact ⟨hzre, hzim_lo, hzim_hi, hzne1⟩
  have hZ_ne : ∀ z ∈ ball c₁ R₁, riemannZeta z ≠ 0 := by
    intro z hz
    obtain ⟨hzre, _, _, hzne1⟩ := hball_prop z hz
    exact riemannZeta_ne_zero_of_RH_ne_half hRH (by linarith) (by linarith) hzne1
  have hR₁_pos : 0 < R₁ := by norm_num [R₁]
  have hvc : Complex.exp (Complex.log (riemannZeta c₁)) = riemannZeta c₁ :=
    Complex.exp_log (hZ_ne c₁ (mem_ball_self hR₁_pos))
  obtain ⟨L, hL_diff, hLc, hL_deriv, hL_exp⟩ :=
    log_zeta_on_ball_with_val hR₁_pos (fun z hz => (hball_prop z hz).2.2.2) hZ_ne
      (Complex.log (riemannZeta c₁)) hvc
  have hball2_re : ∀ z ∈ closedBall c₁ 2, 2 ≤ z.re := by
    intro z hz
    have hdist : ‖z - c₁‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hre1 : |z.re - 4| ≤ ‖z - c₁‖ := by
      have := Complex.abs_re_le_norm (z - c₁)
      simpa [c₁] using this
    linarith [(abs_le.mp hre1).1]
  have hL_eq_log2 : ∀ z ∈ ball c₁ 2, L z = Complex.log (riemannZeta z) := by
    have hZ_diff : DifferentiableOn ℂ riemannZeta (ball c₁ R₁) :=
      fun z hz => (differentiableAt_riemannZeta (hball_prop z hz).2.2.2).differentiableWithinAt
    have hconst : ∀ z ∈ ball c₁ 2,
        HasDerivAt (fun w => L w - Complex.log (riemannZeta w)) 0 z := by
      intro z hz
      have hzR : z ∈ ball c₁ R₁ := ball_subset_ball (by norm_num [R₁]) hz
      have h1 := hL_deriv z hzR
      have h2 := ((hZ_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt).clog
        (riemannZeta_mem_slitPlane_of_two_le_re (hball2_re z (ball_subset_closedBall hz)))
      have H := h1.sub h2
      change HasDerivAt (fun w => L w - Complex.log (riemannZeta w))
        (deriv riemannZeta z / riemannZeta z - deriv riemannZeta z / riemannZeta z) z at H
      rwa [sub_self] at H
    intro z hz
    have hEq := (convex_ball c₁ 2).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self (by norm_num : (0 : ℝ) < 2))
    simp only [hLc, sub_self] at hEq
    exact sub_eq_zero.mp hEq
  have hsph2 : ∀ z ∈ sphere c₁ 2, ‖L z‖ ≤ 7 := by
    intro z hz
    have hz_cl : z ∈ closedBall c₁ 2 := sphere_subset_closedBall hz
    have hzR : z ∈ ball c₁ R₁ := closedBall_subset_ball (by norm_num [R₁]) hz_cl
    have hseq_lim : Tendsto (fun m : ℕ => c₁ + ((1 - 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c₁))
        atTop (𝓝 z) := by
      have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      have h1r : Tendsto (fun m : ℕ => (1 : ℝ) - 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h1 : Tendsto (fun m : ℕ => ((1 - 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1r
      simpa using (tendsto_const_nhds (x := c₁)).add (h1.mul (tendsto_const_nhds (x := z - c₁)))
    have hL_cont : ContinuousAt L z :=
      (hL_diff.differentiableAt (isOpen_ball.mem_nhds hzR)).continuousAt
    have hlog_cont : ContinuousAt (fun w => Complex.log (riemannZeta w)) z :=
      (Complex.differentiableAt_log
        (riemannZeta_mem_slitPlane_of_two_le_re (hball2_re z hz_cl))).continuousAt.comp
        (differentiableAt_riemannZeta (hball_prop z hzR).2.2.2).continuousAt
    have hev_eq : ∀ m : ℕ, L (c₁ + ((1 - 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c₁)) =
        Complex.log (riemannZeta (c₁ + ((1 - 1 / ((m + 2 : ℕ) : ℝ) : ℝ) : ℂ) * (z - c₁))) := by
      intro m
      apply hL_eq_log2
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by
          have : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
          linarith)]
      have hzc : ‖z - c₁‖ = 2 := by simpa [mem_sphere, dist_eq_norm] using hz
      rw [hzc]
      have hpos : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hLz_eq : L z = Complex.log (riemannZeta z) :=
      tendsto_nhds_unique (hL_cont.tendsto.comp hseq_lim)
        ((hlog_cont.tendsto.comp hseq_lim).congr fun m => (hev_eq m).symm)
    rw [hLz_eq]
    exact norm_log_riemannZeta_le_of_two_le_re (hball2_re z hz_cl)
  have hLc_le : ‖L c₁‖ ≤ 7 := by
    rw [hLc]
    exact norm_log_riemannZeta_le_of_two_le_re (by simp [c₁]; norm_num)
  let M : ℝ := K_M * Real.log y
  have hM_pos : 0 < M := mul_pos hKM_pos hlog_pos
  have hre_le : ∀ w ∈ ball (0 : ℂ) R₁, (L (c₁ + w)).re ≤ M := by
    intro w hw
    have hcw : c₁ + w ∈ ball c₁ R₁ := by simpa [mem_ball, dist_eq_norm] using hw
    obtain ⟨hzre, hzim_lo, hzim_hi, _⟩ := hball_prop (c₁ + w) hcw
    have him_abs : |(c₁ + w).im| = (c₁ + w).im := abs_of_pos (by linarith)
    have hZ_le := hPoly (c₁ + w) hzre.le (by rw [him_abs]; exact hzim_lo)
    have hZ_le' : ‖riemannZeta (c₁ + w)‖ ≤ C * (2 * y) ^ A' := by
      calc ‖riemannZeta (c₁ + w)‖ ≤ C * |(c₁ + w).im| ^ A := hZ_le
        _ ≤ C * |(c₁ + w).im| ^ A' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by rw [him_abs]; linarith) (le_max_left _ _)) hC.le
        _ ≤ C * (2 * y) ^ A' :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by rw [him_abs]; exact hzim_hi) hA') hC.le
    have hZ_pos : 0 < ‖riemannZeta (c₁ + w)‖ := by
      rw [← hL_exp (c₁ + w) hcw, Complex.norm_exp]; exact Real.exp_pos _
    have hre_eq : (L (c₁ + w)).re = Real.log ‖riemannZeta (c₁ + w)‖ := by
      rw [← hL_exp (c₁ + w) hcw, Complex.norm_exp, Real.log_exp]
    rw [hre_eq]
    calc Real.log ‖riemannZeta (c₁ + w)‖
        ≤ Real.log (C * (2 * y) ^ A') := Real.log_le_log hZ_pos hZ_le'
      _ = Real.log C + A' * (Real.log 2 + Real.log y) := by
          rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
            Real.log_rpow (by linarith), Real.log_mul (by norm_num) (by linarith)]
      _ ≤ max (Real.log C) 0 + A' * (2 * Real.log y) := by
          have hlog2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
          nlinarith [le_max_left (Real.log C) 0]
      _ ≤ K_M * Real.log y := by
          dsimp [K_M]
          nlinarith [le_max_right (Real.log C) 0]
  have hbc : ∀ z ∈ sphere c₁ r₃, ‖L z‖ ≤ K_B * Real.log y := by
    intro z hz
    have hshift_diff : DifferentiableOn ℂ (fun w => L (c₁ + w)) (ball (0 : ℂ) R₁) := by
      intro w hw
      have hcw : c₁ + w ∈ ball c₁ R₁ := by simpa [mem_ball, dist_eq_norm] using hw
      exact ((hL_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        ((differentiableAt_const c₁).add differentiableAt_id)).differentiableWithinAt
    have hzc_norm : ‖z - c₁‖ = r₃ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hzc_mem : z - c₁ ∈ ball (0 : ℂ) R₁ := by rw [mem_ball_zero_iff, hzc_norm]; exact h3R
    have hB := Complex.borelCaratheodory hM_pos hshift_diff hre_le hR₁_pos hzc_mem
    have hcz : c₁ + (z - c₁) = z := by ring
    rw [hcz, add_zero, hzc_norm] at hB
    have hden_pos : 0 < R₁ - r₃ := by norm_num [R₁, r₃]
    have h2 : ‖L c₁‖ * (R₁ + r₃) / (R₁ - r₃) ≤ 7 * (R₁ + r₃) / (R₁ - r₃) * Real.log y := by
      have hstep : ‖L c₁‖ * (R₁ + r₃) / (R₁ - r₃) ≤ 7 * (R₁ + r₃) / (R₁ - r₃) := by gcongr
      have hpos7 : 0 < 7 * (R₁ + r₃) / (R₁ - r₃) := div_pos (by norm_num [R₁, r₃]) hden_pos
      nlinarith
    dsimp [K_B, M] at hB ⊢
    have halg : 2 * (K_M * Real.log y) * r₃ / (R₁ - r₃) =
        2 * K_M * r₃ / (R₁ - r₃) * Real.log y := by ring
    linarith
  have hsph_r₂ : ∀ z ∈ sphere c₁ r₂, ‖L z‖ ≤ C₁ * (Real.log y) ^ θ₁ := by
    intro z hz
    have h3c := hadamard_three_circles hr₁ h12 h23 h3R
      (by norm_num : (0 : ℝ) < 7) (mul_pos hKB_pos hlog_pos) hL_diff hsph2 hbc hz
    refine h3c.trans_eq ?_
    dsimp only [C₁, θ₁, r₁, r₂, r₃]
    rw [Real.mul_rpow hKB_pos.le hlog_pos.le, mul_assoc]
  refine ⟨L, hL_diff, hL_deriv, hL_exp, fun z hz => ?_⟩
  exact norm_le_on_closedBall_of_sphere (by norm_num [r₂]) (h23.trans h3R) hL_diff hsph_r₂ hz

/-- Hypothesis 1: the Riemann Hypothesis (exact Mathlib statement). -/
def H1 : Prop :=
  RiemannHypothesis

/-- Hypothesis 2: unconditional polynomial growth of `ζ(s)` on `Re s ≥ 1/2, |Im s| ≥ 2` and
two-sided functional-equation symmetry on `1/2 ≤ Re s ≤ 1, |Im s| ≥ 2`. -/
def H2 : Prop :=
  (∃ C > 0, ∃ A : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ A) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 2 ≤ |s.im| →
      c * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ ≤ ‖riemannZeta (1 - s)‖ ∧
      ‖riemannZeta (1 - s)‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234800.main := by
  intro h1 h2
  rcases h2 with ⟨hPoly, hFE⟩
  obtain ⟨C₁, hC₁_pos, hStage1⟩ := log_zeta_stage1 h1 hPoly
  rcases hPoly with ⟨C_p, hCp_pos, A, hPoly_bd⟩
  rcases hFE with ⟨c_fe, C_fe, hc_fe_pos, hC_fe_pos, hFE_bd⟩
  let A' : ℝ := max A 0
  have hA' : 0 ≤ A' := le_max_right _ _
  let θ₁ : ℝ := Real.log ((67 / 20 : ℝ) / 2) / Real.log ((17 / 5 : ℝ) / 2)
  have hθ₁_pos : 0 < θ₁ := by
    dsimp [θ₁]
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hθ₁_lt1 : θ₁ < 1 := by
    dsimp [θ₁]
    rw [div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  let s₁ : ℝ := 1 / 25
  let s₂ : ℝ := 9 / 20
  let s₃ : ℝ := 47 / 100
  let R₂ : ℝ := 48 / 100
  let θ₂ : ℝ := Real.log (s₂ / s₁) / Real.log (s₃ / s₁)
  have hθ₂_pos : 0 < θ₂ := by
    dsimp [θ₂, s₁, s₂, s₃]
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hθ₂_lt1 : θ₂ < 1 := by
    dsimp [θ₂, s₁, s₂, s₃]
    rw [div_lt_one (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  let β : ℝ := θ₁ * (1 - θ₂) + θ₂
  have hβ_lt1 : β < 1 := by
    dsimp [β]
    nlinarith
  let C_tot : ℝ := max C_fe 1 * C_p
  have hC_tot_pos : 0 < C_tot := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hCp_pos
  let K_M2 : ℝ := max (Real.log C_tot) 0 + (A' + 1 / 2) * 2 + 1
  have hKM2_pos : 0 < K_M2 := by dsimp [K_M2]; positivity
  let K_B2 : ℝ := 2 * K_M2 * s₃ / (R₂ - s₃) + C₁ * (R₂ + s₃) / (R₂ - s₃)
  have hKB2_pos : 0 < K_B2 := by
    have : 0 < R₂ - s₃ := by norm_num [R₂, s₃]
    have : 0 < s₃ := by norm_num [s₃]
    have : 0 < R₂ := by norm_num [R₂]
    dsimp [K_B2]; positivity
  let C₂ : ℝ := C₁ ^ (1 - θ₂) * K_B2 ^ θ₂
  have hC₂_pos : 0 < C₂ :=
    mul_pos (Real.rpow_pos_of_pos hC₁_pos _) (Real.rpow_pos_of_pos hKB2_pos _)
  have hlim : Tendsto (fun u : ℝ =>
      C₁ * (Real.log u) ^ (θ₁ - 1) + C₂ * (Real.log u) ^ (β - 1) - Real.log c_fe / Real.log u)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ => v ^ (θ₁ - 1)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < 1 - θ₁ by linarith)
      refine h.congr fun v => ?_; congr 1; ring
    have h2 : Tendsto (fun v : ℝ => v ^ (β - 1)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < 1 - β by linarith)
      refine h.congr fun v => ?_; congr 1; ring
    have h3 : Tendsto (fun u : ℝ => Real.log c_fe / Real.log u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h1' := (h1.comp Real.tendsto_log_atTop).const_mul C₁
    have h2' := (h2.comp Real.tendsto_log_atTop).const_mul C₂
    simpa using (h1'.add h2').sub h3
  obtain ⟨Y₁, hY₁⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 4) (by norm_num)
  let N₀ : ℕ := Nat.ceil (max Y₁ 10) + 1
  refine (Set.finite_Iio N₀).subset fun n hn => ?_
  by_contra hge
  simp only [Set.mem_Iio, not_lt] at hge
  have hno : OMA.S_oeis_a234800.NoZero n := hn.2
  let y : ℝ := (n : ℝ) + 1 / 2
  have hy_ge_max : max Y₁ 10 ≤ y := by
    have h1 : max Y₁ 10 ≤ (Nat.ceil (max Y₁ 10) : ℝ) := Nat.le_ceil _
    have h2 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
    have h3 : (Nat.ceil (max Y₁ 10) : ℝ) ≤ (N₀ : ℝ) := by
      dsimp [N₀]; push_cast; linarith
    dsimp [y]; linarith
  have hy10 : 10 ≤ y := (le_max_right Y₁ 10).trans hy_ge_max
  have hyY₁ : Y₁ ≤ y := (le_max_left Y₁ 10).trans hy_ge_max
  have hlog_ge2 : 2 ≤ Real.log y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have hexp1 : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog_pos : 0 < Real.log y := by linarith
  let c₁ : ℂ := (4 : ℂ) + (y : ℂ) * I
  let c₂ : ℂ := (7 / 10 : ℂ) + (y : ℂ) * I
  obtain ⟨L, hL_diff, hL_deriv, hL_exp, hL_cl⟩ := hStage1 y hy10
  have hc₂_cl1 : c₂ ∈ closedBall c₁ (67 / 20) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : c₂ - c₁ = ((-33 / 10 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [c₁, c₂]; norm_num
      · simp [c₁, c₂]
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
    norm_num
  have hc₂_ball1 : c₂ ∈ ball c₁ (69 / 20) := closedBall_subset_ball (by norm_num) hc₂_cl1
  have hB2_prop : ∀ z ∈ ball c₂ (49 / 100),
      0 < z.re ∧ z.re < 2 ∧ (n : ℝ) ≤ z.im ∧ z.im < (n : ℝ) + 1 ∧ 2 ≤ z.im ∧ z.im ≤ 2 * y ∧ z ≠ 1 := by
    intro z hz
    have hdist : ‖z - c₂‖ < 49 / 100 := by simpa [mem_ball, dist_eq_norm] using hz
    have hre1 : |z.re - 7 / 10| ≤ ‖z - c₂‖ := by
      have := Complex.abs_re_le_norm (z - c₂)
      simpa [c₂] using this
    have him1 : |z.im - y| ≤ ‖z - c₂‖ := by
      have := Complex.abs_im_le_norm (z - c₂)
      simpa [c₂] using this
    have hre_lo : 0 < z.re := by linarith [(abs_le.mp hre1).1]
    have hre_hi : z.re < 2 := by linarith [(abs_le.mp hre1).2]
    have him_nlo : (n : ℝ) ≤ z.im := by dsimp [y] at him1; linarith [(abs_le.mp him1).1]
    have him_nhi : z.im < (n : ℝ) + 1 := by dsimp [y] at him1; linarith [(abs_le.mp him1).2]
    have him_2 : 2 ≤ z.im := by linarith [(abs_le.mp him1).1]
    have him_2y : z.im ≤ 2 * y := by linarith [(abs_le.mp him1).2]
    have hne1 : z ≠ 1 := by intro h; subst h; simp at him_2; norm_num at him_2
    exact ⟨hre_lo, hre_hi, him_nlo, him_nhi, him_2, him_2y, hne1⟩
  have hB2_ne0 : ∀ z ∈ ball c₂ (49 / 100), riemannZeta z ≠ 0 := by
    intro z hz
    obtain ⟨hre_lo, _, him_nlo, him_nhi, _, _, hne1⟩ := hB2_prop z hz
    by_cases hhalf : z.re = 1 / 2
    · have hz_eq : z = 1 / 2 + (z.im : ℂ) * I := by
        apply Complex.ext
        · simp [hhalf]
        · simp
      rw [hz_eq]
      exact hno z.im him_nlo him_nhi
    · exact riemannZeta_ne_zero_of_RH_ne_half h1 hre_lo hhalf hne1
  obtain ⟨g, hg_diff, hgc₂, hg_deriv, hg_exp⟩ :=
    log_zeta_on_ball_with_val (by norm_num : (0 : ℝ) < 49 / 100)
      (fun z hz => (hB2_prop z hz).2.2.2.2.2.2) hB2_ne0 (L c₂) (hL_exp c₂ hc₂_ball1)
  have hsmall_sub1 : ball c₂ (1 / 20) ⊆ ball c₁ (69 / 20) := by
    intro z hz
    have hd2 : ‖z - c₂‖ < 1 / 20 := by simpa [mem_ball, dist_eq_norm] using hz
    have hd12 : ‖c₂ - c₁‖ = 33 / 10 := by
      have hsub : c₂ - c₁ = ((-33 / 10 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [c₁, c₂]; norm_num
        · simp [c₁, c₂]
      rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
      norm_num
    rw [mem_ball, dist_eq_norm]
    calc ‖z - c₁‖ = ‖(z - c₂) + (c₂ - c₁)‖ := by ring_nf
      _ ≤ ‖z - c₂‖ + ‖c₂ - c₁‖ := norm_add_le _ _
      _ < 69 / 20 := by linarith
  have hsmall_sub2 : ball c₂ (1 / 20) ⊆ ball c₂ (49 / 100) := ball_subset_ball (by norm_num)
  have hg_eq_L : ∀ z ∈ ball c₂ (1 / 20), g z = L z := by
    have hconst : ∀ z ∈ ball c₂ (1 / 20), HasDerivAt (fun w => g w - L w) 0 z := by
      intro z hz
      have h1 := hg_deriv z (hsmall_sub2 hz)
      have h2 := hL_deriv z (hsmall_sub1 hz)
      have H := h1.sub h2
      change HasDerivAt (fun w => g w - L w)
        (deriv riemannZeta z / riemannZeta z - deriv riemannZeta z / riemannZeta z) z at H
      rwa [sub_self] at H
    intro z hz
    have hEq := (convex_ball c₂ (1 / 20)).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hconst w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hconst w hw).hasFDerivAt.fderiv]
        ext; simp)
      hz (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 20))
    simp only [hgc₂, sub_self] at hEq
    exact sub_eq_zero.mp hEq
  have hsph_s₁ : ∀ z ∈ sphere c₂ s₁, ‖g z‖ ≤ C₁ * (Real.log y) ^ θ₁ := by
    intro z hz
    have hz_dist : ‖z - c₂‖ = 1 / 25 := by simpa [mem_sphere, dist_eq_norm, s₁] using hz
    have hz_b : z ∈ ball c₂ (1 / 20) := by
      rw [mem_ball, dist_eq_norm, hz_dist]; norm_num
    rw [hg_eq_L z hz_b]
    apply hL_cl
    rw [mem_closedBall, dist_eq_norm]
    have hd12 : ‖c₂ - c₁‖ = 33 / 10 := by
      have hsub : c₂ - c₁ = ((-33 / 10 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [c₁, c₂]; norm_num
        · simp [c₁, c₂]
      rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
      norm_num
    calc ‖z - c₁‖ = ‖(z - c₂) + (c₂ - c₁)‖ := by ring_nf
      _ ≤ ‖z - c₂‖ + ‖c₂ - c₁‖ := norm_add_le _ _
      _ ≤ 67 / 20 := by linarith
  let M₂ : ℝ := K_M2 * Real.log y
  have hM₂_pos : 0 < M₂ := mul_pos hKM2_pos hlog_pos
  have hre2_le : ∀ w ∈ ball (0 : ℂ) R₂, (g (c₂ + w)).re ≤ M₂ := by
    intro w hw
    have hcw_R2 : c₂ + w ∈ ball c₂ R₂ := by simpa [mem_ball, dist_eq_norm] using hw
    have hcw : c₂ + w ∈ ball c₂ (49 / 100) := ball_subset_ball (by norm_num [R₂]) hcw_R2
    obtain ⟨hre_lo, _, _, _, him_2, him_2y, _⟩ := hB2_prop (c₂ + w) hcw
    have him_abs : |(c₂ + w).im| = (c₂ + w).im := abs_of_pos (by linarith)
    have hZ_bound : ‖riemannZeta (c₂ + w)‖ ≤ C_tot * (2 * y) ^ (A' + 1 / 2) := by
      by_cases hhalf : 1 / 2 ≤ (c₂ + w).re
      · have h1 := hPoly_bd (c₂ + w) hhalf (by rw [him_abs]; exact him_2)
        have h2 : |(c₂ + w).im| ^ A ≤ (2 * y) ^ (A' + 1 / 2) := by
          calc |(c₂ + w).im| ^ A ≤ |(c₂ + w).im| ^ (A' + 1 / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by rw [him_abs]; linarith)
                  (by linarith [le_max_left A (0 : ℝ)])
            _ ≤ (2 * y) ^ (A' + 1 / 2) :=
                Real.rpow_le_rpow (by positivity) (by rw [him_abs]; exact him_2y) (by linarith)
        have h3 : C_p ≤ C_tot := by
          dsimp [C_tot]
          calc C_p = 1 * C_p := (one_mul _).symm
            _ ≤ max C_fe 1 * C_p := mul_le_mul_of_nonneg_right (le_max_right _ _) hCp_pos.le
        calc ‖riemannZeta (c₂ + w)‖ ≤ C_p * |(c₂ + w).im| ^ A := h1
          _ ≤ C_p * (2 * y) ^ (A' + 1 / 2) := mul_le_mul_of_nonneg_left h2 hCp_pos.le
          _ ≤ C_tot * (2 * y) ^ (A' + 1 / 2) :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith) _)
      · push Not at hhalf
        let s : ℂ := 1 - (c₂ + w)
        have hs_re_eq : s.re = 1 - (c₂ + w).re := by simp [s]
        have hs_re1 : 1 / 2 ≤ s.re := by linarith
        have hs_re2 : s.re ≤ 1 := by linarith
        have hs_im_abs : |s.im| = (c₂ + w).im := by
          have : s.im = -(c₂ + w).im := by simp [s]
          rw [this, abs_neg, him_abs]
        have hfe := (hFE_bd s hs_re1 hs_re2 (by rw [hs_im_abs]; exact him_2)).2
        have h1s : 1 - s = c₂ + w := by dsimp [s]; ring
        rw [h1s] at hfe
        have hps := hPoly_bd s hs_re1 (by rw [hs_im_abs]; exact him_2)
        have hpow1 : |s.im| ^ (s.re - 1 / 2) ≤ (2 * y) ^ (1 / 2 : ℝ) := by
          calc |s.im| ^ (s.re - 1 / 2) ≤ |s.im| ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by rw [hs_im_abs]; linarith) (by linarith)
            _ ≤ (2 * y) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by positivity) (by rw [hs_im_abs]; exact him_2y) (by norm_num)
        have hpow2 : |s.im| ^ A ≤ (2 * y) ^ A' := by
          calc |s.im| ^ A ≤ |s.im| ^ A' :=
                Real.rpow_le_rpow_of_exponent_le (by rw [hs_im_abs]; linarith) (le_max_left _ _)
            _ ≤ (2 * y) ^ A' :=
                Real.rpow_le_rpow (by positivity) (by rw [hs_im_abs]; exact him_2y) hA'
        have hprod_pow : (2 * y) ^ (1 / 2 : ℝ) * (2 * y) ^ A' = (2 * y) ^ (A' + 1 / 2) := by
          rw [← Real.rpow_add (by linarith), add_comm]
        calc ‖riemannZeta (c₂ + w)‖
            ≤ C_fe * |s.im| ^ (s.re - 1 / 2) * ‖riemannZeta s‖ := hfe
          _ ≤ C_fe * (2 * y) ^ (1 / 2 : ℝ) * (C_p * (2 * y) ^ A') := by
              have ha : C_fe * |s.im| ^ (s.re - 1 / 2) ≤ C_fe * (2 * y) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hpow1 hC_fe_pos.le
              have hb : ‖riemannZeta s‖ ≤ C_p * (2 * y) ^ A' :=
                hps.trans (mul_le_mul_of_nonneg_left hpow2 hCp_pos.le)
              exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
          _ = (C_fe * C_p) * ((2 * y) ^ (1 / 2 : ℝ) * (2 * y) ^ A') := by ring
          _ = (C_fe * C_p) * (2 * y) ^ (A' + 1 / 2) := by rw [hprod_pow]
          _ ≤ C_tot * (2 * y) ^ (A' + 1 / 2) := by
              dsimp [C_tot]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hCp_pos.le)
                (Real.rpow_nonneg (by linarith) _)
    have hZ_pos : 0 < ‖riemannZeta (c₂ + w)‖ := by
      rw [← hg_exp (c₂ + w) hcw, Complex.norm_exp]; exact Real.exp_pos _
    have hre_eq : (g (c₂ + w)).re = Real.log ‖riemannZeta (c₂ + w)‖ := by
      rw [← hg_exp (c₂ + w) hcw, Complex.norm_exp, Real.log_exp]
    rw [hre_eq]
    calc Real.log ‖riemannZeta (c₂ + w)‖
        ≤ Real.log (C_tot * (2 * y) ^ (A' + 1 / 2)) := Real.log_le_log hZ_pos hZ_bound
      _ = Real.log C_tot + (A' + 1 / 2) * (Real.log 2 + Real.log y) := by
          have hlog2y : Real.log (2 * y) = Real.log 2 + Real.log y :=
            Real.log_mul (by norm_num) (by linarith)
          rw [Real.log_mul hC_tot_pos.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
            Real.log_rpow (by linarith), hlog2y]
      _ ≤ max (Real.log C_tot) 0 + (A' + 1 / 2) * (2 * Real.log y) := by
          have hlog2 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) (by linarith)
          nlinarith [le_max_left (Real.log C_tot) 0]
      _ ≤ K_M2 * Real.log y := by
          dsimp [K_M2]
          nlinarith [le_max_right (Real.log C_tot) 0]
  have hgc₂_le : ‖g c₂‖ ≤ C₁ * Real.log y := by
    rw [hgc₂]
    have h1 := hL_cl c₂ hc₂_cl1
    have h2 : (Real.log y) ^ θ₁ ≤ Real.log y := by
      calc (Real.log y) ^ θ₁ ≤ (Real.log y) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hθ₁_lt1.le
        _ = Real.log y := Real.rpow_one _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₁_pos.le)
  have hsph_s₃ : ∀ z ∈ sphere c₂ s₃, ‖g z‖ ≤ K_B2 * Real.log y := by
    intro z hz
    have hshift_diff : DifferentiableOn ℂ (fun w => g (c₂ + w)) (ball (0 : ℂ) R₂) := by
      intro w hw
      have hcw : c₂ + w ∈ ball c₂ (49 / 100) :=
        ball_subset_ball (by norm_num [R₂]) (show c₂ + w ∈ ball c₂ R₂ by simpa [mem_ball, dist_eq_norm] using hw)
      exact ((hg_diff.differentiableAt (isOpen_ball.mem_nhds hcw)).comp w
        ((differentiableAt_const c₂).add differentiableAt_id)).differentiableWithinAt
    have hzc_norm : ‖z - c₂‖ = s₃ := by simpa [mem_sphere, dist_eq_norm] using hz
    have hzc_mem : z - c₂ ∈ ball (0 : ℂ) R₂ := by
      rw [mem_ball_zero_iff, hzc_norm]; norm_num [s₃, R₂]
    have hB := Complex.borelCaratheodory hM₂_pos hshift_diff hre2_le (by norm_num [R₂]) hzc_mem
    have hcz : c₂ + (z - c₂) = z := by ring
    rw [hcz, add_zero, hzc_norm] at hB
    have hden_pos : 0 < R₂ - s₃ := by norm_num [R₂, s₃]
    have h2 : ‖g c₂‖ * (R₂ + s₃) / (R₂ - s₃) ≤ (C₁ * (R₂ + s₃) / (R₂ - s₃)) * Real.log y := by
      have hstep : ‖g c₂‖ * (R₂ + s₃) / (R₂ - s₃) ≤
          (C₁ * Real.log y) * (R₂ + s₃) / (R₂ - s₃) := by gcongr
      linarith [show (C₁ * Real.log y) * (R₂ + s₃) / (R₂ - s₃) =
          (C₁ * (R₂ + s₃) / (R₂ - s₃)) * Real.log y by ring]
    dsimp [K_B2, M₂] at hB ⊢
    have halg : 2 * (K_M2 * Real.log y) * s₃ / (R₂ - s₃) =
        2 * K_M2 * s₃ / (R₂ - s₃) * Real.log y := by ring
    linarith
  let w_L : ℂ := (1 / 4 : ℂ) + (y : ℂ) * I
  let w_R : ℂ := (3 / 4 : ℂ) + (y : ℂ) * I
  have hwL_sph : w_L ∈ sphere c₂ s₂ := by
    rw [mem_sphere, dist_eq_norm]
    have hsub : w_L - c₂ = ((-9 / 20 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [w_L, c₂]; norm_num
      · simp [w_L, c₂]
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
    norm_num [s₂]
  have hwL_ball : w_L ∈ ball c₂ (49 / 100) := by
    have h1 : w_L ∈ closedBall c₂ s₂ := sphere_subset_closedBall hwL_sph
    exact closedBall_subset_ball (by norm_num [s₂]) h1
  have h3c := hadamard_three_circles (by norm_num [s₁]) (by norm_num [s₁, s₂])
    (by norm_num [s₂, s₃]) (by norm_num [s₃])
    (mul_pos hC₁_pos (Real.rpow_pos_of_pos hlog_pos _))
    (mul_pos hKB2_pos hlog_pos)
    hg_diff hsph_s₁ hsph_s₃ hwL_sph
  have hg_wL_le : ‖g w_L‖ ≤ C₂ * (Real.log y) ^ β := by
    refine h3c.trans_eq ?_
    dsimp only [C₂, β, θ₂]
    rw [Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hlog_pos.le _),
      Real.mul_rpow hKB2_pos.le hlog_pos.le,
      ← Real.rpow_mul hlog_pos.le]
    have hcombine : (Real.log y) ^ (θ₁ * (1 - Real.log (s₂ / s₁) / Real.log (s₃ / s₁))) *
        (Real.log y) ^ (Real.log (s₂ / s₁) / Real.log (s₃ / s₁)) =
        (Real.log y) ^ (θ₁ * (1 - Real.log (s₂ / s₁) / Real.log (s₃ / s₁)) +
          Real.log (s₂ / s₁) / Real.log (s₃ / s₁)) :=
      (Real.rpow_add hlog_pos _ _).symm
    linear_combination (C₁ ^ (1 - Real.log (s₂ / s₁) / Real.log (s₃ / s₁)) *
      K_B2 ^ (Real.log (s₂ / s₁) / Real.log (s₃ / s₁))) * hcombine
  have hwR_cl : w_R ∈ closedBall c₁ (67 / 20) := by
    rw [mem_closedBall, dist_eq_norm]
    have hsub : w_R - c₁ = ((-13 / 4 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [w_R, c₁]; norm_num
      · simp [w_R, c₁]
    rw [hsub, Complex.norm_real, Real.norm_of_nonpos (by norm_num)]
    norm_num
  have hwR_ball : w_R ∈ ball c₁ (69 / 20) := closedBall_subset_ball (by norm_num) hwR_cl
  have hLwR_le : ‖L w_R‖ ≤ C₁ * (Real.log y) ^ θ₁ := hL_cl w_R hwR_cl
  let s_star : ℂ := (3 / 4 : ℂ) - (y : ℂ) * I
  have hs_star_conj : s_star = starRingEnd ℂ w_R := by
    have h1 : s_star = ((3 / 4 : ℝ) : ℂ) - (y : ℂ) * I := by dsimp [s_star]; push_cast; rfl
    have h2 : w_R = ((3 / 4 : ℝ) : ℂ) + (y : ℂ) * I := by dsimp [w_R]; push_cast; rfl
    rw [h1, h2, map_add, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hs_star_one_sub : 1 - s_star = w_L := by
    apply Complex.ext
    · simp [s_star, w_L]; norm_num
    · simp [s_star, w_L]
  have hfe_lo := (hFE_bd s_star (by simp [s_star]; norm_num) (by simp [s_star]; norm_num)
    (by simp [s_star, abs_of_pos (by linarith : (0 : ℝ) < y)]; linarith)).1
  rw [hs_star_one_sub] at hfe_lo
  have hnorm_s_star : ‖riemannZeta s_star‖ = ‖riemannZeta w_R‖ := by
    rw [hs_star_conj, riemannZeta_conj, Complex.norm_conj]
  have hs_im_eq : |s_star.im| = y := by
    simp [s_star, abs_of_pos (by linarith : (0 : ℝ) < y)]
  have hs_re_eq : s_star.re - 1 / 2 = 1 / 4 := by simp [s_star]; norm_num
  rw [hnorm_s_star, hs_im_eq, hs_re_eq] at hfe_lo
  have hZwR_pos : 0 < ‖riemannZeta w_R‖ := by
    rw [← hL_exp w_R hwR_ball, Complex.norm_exp]; exact Real.exp_pos _
  have hZwL_pos : 0 < ‖riemannZeta w_L‖ := by
    rw [← hg_exp w_L hwL_ball, Complex.norm_exp]; exact Real.exp_pos _
  have hlog_ineq : Real.log c_fe + (1 / 4 : ℝ) * Real.log y + Real.log ‖riemannZeta w_R‖ ≤
      Real.log ‖riemannZeta w_L‖ := by
    have h1 := Real.log_le_log (by positivity) hfe_lo
    rw [Real.log_mul (by positivity) hZwR_pos.ne',
      Real.log_mul hc_fe_pos.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)] at h1
    exact h1
  have hlog_wR_eq : Real.log ‖riemannZeta w_R‖ = (L w_R).re := by
    rw [← hL_exp w_R hwR_ball, Complex.norm_exp, Real.log_exp]
  have hlog_wL_eq : Real.log ‖riemannZeta w_L‖ = (g w_L).re := by
    rw [← hg_exp w_L hwL_ball, Complex.norm_exp, Real.log_exp]
  rw [hlog_wR_eq, hlog_wL_eq] at hlog_ineq
  have hre_wR_lo : -(C₁ * (Real.log y) ^ θ₁) ≤ (L w_R).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (L w_R))).1
    linarith
  have hre_wL_hi : (g w_L).re ≤ C₂ * (Real.log y) ^ β :=
    (Complex.re_le_norm (g w_L)).trans hg_wL_le
  have hmain_ineq : (1 / 4 : ℝ) * Real.log y ≤
      C₁ * (Real.log y) ^ θ₁ + C₂ * (Real.log y) ^ β - Real.log c_fe := by
    linarith
  have hdiv_ineq : (1 / 4 : ℝ) ≤
      C₁ * (Real.log y) ^ (θ₁ - 1) + C₂ * (Real.log y) ^ (β - 1) - Real.log c_fe / Real.log y := by
    have h := div_le_div_of_nonneg_right hmain_ineq hlog_pos.le
    rw [mul_div_cancel_right₀ _ hlog_pos.ne'] at h
    refine h.trans_eq ?_
    have hr1 : (Real.log y) ^ θ₁ / Real.log y = (Real.log y) ^ (θ₁ - 1) := by
      rw [Real.rpow_sub hlog_pos, Real.rpow_one]
    have hr2 : (Real.log y) ^ β / Real.log y = (Real.log y) ^ (β - 1) := by
      rw [Real.rpow_sub hlog_pos, Real.rpow_one]
    rw [sub_div, add_div, mul_div_assoc, mul_div_assoc, hr1, hr2]
  have hsmall := hY₁ y hyY₁
  rw [Real.dist_eq, sub_zero] at hsmall
  linarith [(abs_lt.mp hsmall).2]

end OMA.R_oeis_a234800_R1
