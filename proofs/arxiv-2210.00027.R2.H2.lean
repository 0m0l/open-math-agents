import OMAReductions.R_arxiv_2210_00027_R2
import Mathlib

namespace Arxiv2210Team
open Real Set Filter MeasureTheory
open scoped Topology

/-!
Module 1: Explicit C^1, piecewise-C^2, p-homogeneous superharmonic majorant U_p
for F_p(x, y) = |y|^p - cot(pi / (2p))^p * |x|^p (for all real p > 2),
its piecewise Laplacian bound Delta U_p <= 0, C^2 quintic radial cutoff,
and the 1D ray-FTC and rotated-line IBP identities needed by Transfer.lean.
-/

noncomputable def Cp (p : ℝ) : ℝ := (Real.tan (Real.pi / (2 * p)))⁻¹

noncomputable def betaP (p : ℝ) : ℝ :=
  (Real.cos (Real.pi / (2 * p))) ^ (p - 1) / Real.sin (Real.pi / (2 * p))

noncomputable def uAng (p θ : ℝ) : ℝ :=
  if θ ≤ Real.pi / 2 - Real.pi / (2 * p) then
    (Real.sin θ) ^ p - (Cp p) ^ p * (Real.cos θ) ^ p
  else
    betaP p * Real.cos (p * (Real.pi / 2 - θ))

lemma gam_bounds {p : ℝ} (hp : 2 < p) :
    0 < Real.pi / (2 * p) ∧ Real.pi / (2 * p) < Real.pi / 4 := by
  have hpi := Real.pi_pos
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma Cp_gt_one {p : ℝ} (hp : 2 < p) : 1 < Cp p := by
  obtain ⟨h0, h4⟩ := gam_bounds hp
  unfold Cp
  have htan_pos : 0 < Real.tan (Real.pi / (2 * p)) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith [Real.pi_pos])
  have htan_lt : Real.tan (Real.pi / (2 * p)) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h4
  exact (one_lt_inv₀ htan_pos).mpr htan_lt

lemma betaP_pos {p : ℝ} (hp : 2 < p) : 0 < betaP p := by
  obtain ⟨h0, h4⟩ := gam_bounds hp
  unfold betaP
  have hsin : 0 < Real.sin (Real.pi / (2 * p)) :=
    Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (Real.pi / (2 * p)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  positivity

private lemma sin_two_lt_sin_two_mul {p φ : ℝ} (hp : 2 < p)
    (hφ0 : 0 < φ) (hφg : φ < Real.pi / (2 * p)) :
    Real.sin (2 * φ) < Real.sin (2 * (p - 1) * φ) := by
  have h1 : 2 * φ < 2 * (p - 1) * φ := by nlinarith
  have hsum : 2 * φ + 2 * (p - 1) * φ < Real.pi := by
    have : 2 * φ + 2 * (p - 1) * φ = 2 * p * φ := by ring
    rw [this]
    have hmul := mul_lt_mul_of_pos_left hφg (by positivity : (0 : ℝ) < 2 * p)
    rw [mul_div_cancel₀ _ (by positivity : (2 * p) ≠ 0)] at hmul
    exact hmul
  have hlt1 : 2 * φ < Real.pi / 2 := by linarith
  by_cases hle : 2 * (p - 1) * φ ≤ Real.pi / 2
  · exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], hle⟩ h1
  · push Not at hle
    have hsym : Real.sin (2 * (p - 1) * φ) = Real.sin (Real.pi - 2 * (p - 1) * φ) :=
      (Real.sin_pi_sub _).symm
    rw [hsym]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩
      (by linarith)

/-- Core Pichorides trigonometric inequality on [0, pi / (2p)] for all p > 2. -/
theorem pichorides_trig {p φ : ℝ} (hp : 2 < p)
    (hφ0 : 0 ≤ φ) (hφg : φ ≤ Real.pi / (2 * p)) :
    (Real.cos φ) ^ p - (Cp p) ^ p * (Real.sin φ) ^ p ≤
      betaP p * Real.cos (p * φ) := by
  set γ := Real.pi / (2 * p)
  have hγ : 0 < γ ∧ γ < Real.pi / 4 := gam_bounds hp
  have hp0 : 0 < p := by linarith
  have hpi := Real.pi_pos
  have hcos_γ : 0 < Real.cos γ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_γ : 0 < Real.sin γ :=
    Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith)
  have hCp_def : Cp p = (Real.tan γ)⁻¹ := rfl
  have hbeta_def : betaP p = (Real.cos γ) ^ (p - 1) / Real.sin γ := rfl
  have hCp_eq : Cp p = Real.cos γ / Real.sin γ := by
    rw [hCp_def, Real.tan_eq_sin_div_cos, inv_div]
  by_cases hφ_eq : φ = γ
  · subst hφ_eq
    have hpγ : p * γ = Real.pi / 2 := by dsimp only [γ]; field_simp
    rw [hpγ, Real.cos_pi_div_two, mul_zero, hCp_eq,
      Real.div_rpow hcos_γ.le hsin_γ.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hsin_γ p).ne',
      sub_self]
  have hφlt : φ < γ := lt_of_le_of_ne hφg hφ_eq
  let G : ℝ → ℝ := fun t =>
    ((Real.cos t) ^ p - (Cp p) ^ p * (Real.sin t) ^ p) / Real.cos (p * t)
  have hcos_pt_pos : ∀ t ∈ Ico (0 : ℝ) γ, 0 < Real.cos (p * t) := by
    intro t ht
    have hpt1 : 0 ≤ p * t := by nlinarith [ht.1]
    have hpt2 : p * t < Real.pi / 2 := by
      have hmul := mul_lt_mul_of_pos_left ht.2 hp0
      have : p * γ = Real.pi / 2 := by dsimp only [γ]; field_simp
      linarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hpt2⟩
  have htan_ineq : ∀ t ∈ Ioo (0 : ℝ) γ,
      (Cp p) ^ p * (Real.sin t) ^ (p - 1) * Real.cos ((p - 1) * t) ≤
        (Real.cos t) ^ (p - 1) * Real.sin ((p - 1) * t) := by
    intro t ht
    let ψ : ℝ → ℝ := fun s =>
      Real.log (Real.tan ((p - 1) * s)) - (p - 1) * Real.log (Real.tan s)
    have hangle : ∀ s ∈ Ioc (0 : ℝ) γ,
        0 < s ∧ s < Real.pi / 2 ∧
        0 < (p - 1) * s ∧ (p - 1) * s < Real.pi / 2 := by
      intro s hs
      have hpg : p * γ = Real.pi / 2 := by dsimp only [γ]; field_simp
      refine ⟨hs.1, by linarith [hs.2], by nlinarith [hs.1], ?_⟩
      have : (p - 1) * s ≤ (p - 1) * γ := by nlinarith [hs.2]
      linarith
    have hψ_deriv : ∀ s ∈ Ioo (0 : ℝ) γ,
        HasDerivAt ψ (2 * (p - 1) / Real.sin (2 * (p - 1) * s) -
          2 * (p - 1) / Real.sin (2 * s)) s := by
      intro s hs
      obtain ⟨hs0, hs2, hps0, hps2⟩ := hangle s ⟨hs.1, hs.2.le⟩
      have hcs : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hs2⟩).ne'
      have hss : Real.sin s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith)).ne'
      have hts : Real.tan s ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hs0 hs2).ne'
      have hcps : Real.cos ((p - 1) * s) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, hps2⟩).ne'
      have hsps : Real.sin ((p - 1) * s) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hps0 (by linarith)).ne'
      have htps : Real.tan ((p - 1) * s) ≠ 0 :=
        (Real.tan_pos_of_pos_of_lt_pi_div_two hps0 hps2).ne'
      have hd1 : HasDerivAt (fun x => Real.tan ((p - 1) * x))
          ((p - 1) / (Real.cos ((p - 1) * s)) ^ 2) s := by
        have hlin : HasDerivAt (fun x => (p - 1) * x) (p - 1) s := by
          simpa using (hasDerivAt_id s).const_mul (p - 1)
        exact ((Real.hasDerivAt_tan hcps).comp s hlin).congr_deriv (by ring)
      have hlog1 : HasDerivAt (fun x => Real.log (Real.tan ((p - 1) * x)))
          (2 * (p - 1) / Real.sin (2 * (p - 1) * s)) s := by
        refine (hd1.log htps).congr_deriv ?_
        rw [Real.tan_eq_sin_div_cos, show 2 * (p - 1) * s = 2 * ((p - 1) * s) by ring,
          Real.sin_two_mul]
        field_simp [hcps, hsps]
      have hlog2 : HasDerivAt (fun x => (p - 1) * Real.log (Real.tan x))
          (2 * (p - 1) / Real.sin (2 * s)) s := by
        refine (((Real.hasDerivAt_tan hcs).log hts).const_mul (p - 1)).congr_deriv ?_
        rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
        field_simp [hcs, hss]
      exact hlog1.sub hlog2
    have hψ_cont : ContinuousOn ψ (Icc t γ) := by
      intro s hs
      obtain ⟨hs0, hs2, hps0, hps2⟩ := hangle s ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
      have hcs : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hs2⟩).ne'
      have hts : Real.tan s ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two hs0 hs2).ne'
      have hcps : Real.cos ((p - 1) * s) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, hps2⟩).ne'
      have htps : Real.tan ((p - 1) * s) ≠ 0 :=
        (Real.tan_pos_of_pos_of_lt_pi_div_two hps0 hps2).ne'
      have hc1 : ContinuousAt (fun x => Real.log (Real.tan ((p - 1) * x))) s :=
        ((Real.continuousAt_tan.mpr hcps).comp (continuousAt_const.mul continuousAt_id)).log htps
      have hc2 : ContinuousAt (fun x => (p - 1) * Real.log (Real.tan x)) s :=
        continuousAt_const.mul ((Real.continuousAt_tan.mpr hcs).log hts)
      exact (hc1.sub hc2).continuousWithinAt
    have hψ_anti : AntitoneOn ψ (Icc t γ) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t γ) hψ_cont
      · intro s hs
        rw [interior_Icc] at hs
        exact (hψ_deriv s ⟨lt_trans ht.1 hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Ioo (0 : ℝ) γ := ⟨lt_trans ht.1 hs.1, hs.2⟩
        rw [(hψ_deriv s hs').deriv]
        have hsin_lt := sin_two_lt_sin_two_mul hp hs'.1 hs'.2
        have hs2pos : 0 < Real.sin (2 * s) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hs'.1]) (by linarith [hs'.2, hγ.2])
        rw [sub_nonpos]
        exact div_le_div_of_nonneg_left (by linarith) hs2pos hsin_lt.le
    have hψ_ge : ψ γ ≤ ψ t := hψ_anti ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2.le
    have hψ_exp : Real.exp (ψ γ) ≤ Real.exp (ψ t) := Real.exp_le_exp.mpr hψ_ge
    obtain ⟨ht0, ht2, hpt0, hpt2⟩ := hangle t ⟨ht.1, ht.2.le⟩
    have htan_t : 0 < Real.tan t := Real.tan_pos_of_pos_of_lt_pi_div_two ht0 ht2
    have htan_pt : 0 < Real.tan ((p - 1) * t) := Real.tan_pos_of_pos_of_lt_pi_div_two hpt0 hpt2
    have htan_γ : 0 < Real.tan γ := Real.tan_pos_of_pos_of_lt_pi_div_two hγ.1 (by linarith)
    have hpg : (p - 1) * γ = Real.pi / 2 - γ := by dsimp only [γ]; field_simp
    have htan_pγ : Real.tan ((p - 1) * γ) = (Real.tan γ)⁻¹ := by
      rw [hpg, Real.tan_pi_div_two_sub]
    have hexp_eval : ∀ a b : ℝ, 0 < a → 0 < b →
        Real.exp (Real.log a - (p - 1) * Real.log b) = a / b ^ (p - 1) := by
      intro a b ha hb
      rw [Real.exp_sub, Real.exp_log ha, mul_comm, ← Real.rpow_def_of_pos hb]
    have hγ_val : Real.exp (ψ γ) = (Cp p) ^ p := by
      dsimp only [ψ]
      rw [hexp_eval _ _ (by rw [htan_pγ]; positivity) htan_γ, htan_pγ, hCp_def]
      rw [div_eq_mul_inv, ← Real.inv_rpow htan_γ.le,
        ← Real.rpow_one_add' (by positivity) (by linarith)]
      congr 1
      ring
    have ht_val : Real.exp (ψ t) = Real.tan ((p - 1) * t) / (Real.tan t) ^ (p - 1) :=
      hexp_eval _ _ htan_pt htan_t
    rw [hγ_val, ht_val] at hψ_exp
    have hcost : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht2⟩
    have hsint : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
    have hcospt : 0 < Real.cos ((p - 1) * t) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpt2⟩
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      Real.div_rpow hsint.le hcost.le] at hψ_exp
    have hmul := (le_div_iff₀ (div_pos (Real.rpow_pos_of_pos hsint _)
      (Real.rpow_pos_of_pos hcost _))).mp hψ_exp
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (mul_pos (Real.rpow_pos_of_pos hcost (p - 1)) hcospt).le
    have hLHS : (Cp p) ^ p * (Real.sin t ^ (p - 1) / Real.cos t ^ (p - 1)) *
        (Real.cos t ^ (p - 1) * Real.cos ((p - 1) * t)) =
        (Cp p) ^ p * Real.sin t ^ (p - 1) * Real.cos ((p - 1) * t) := by
      field_simp [(Real.rpow_pos_of_pos hcost (p - 1)).ne']
    have hRHS : Real.sin ((p - 1) * t) / Real.cos ((p - 1) * t) *
        (Real.cos t ^ (p - 1) * Real.cos ((p - 1) * t)) =
        Real.cos t ^ (p - 1) * Real.sin ((p - 1) * t) := by
      field_simp [hcospt.ne']
    linarith
  have hG_deriv : ∀ t ∈ Ioo (0 : ℝ) γ,
      HasDerivAt G
        (p * ((Real.cos t) ^ (p - 1) * Real.sin ((p - 1) * t) -
          (Cp p) ^ p * (Real.sin t) ^ (p - 1) * Real.cos ((p - 1) * t)) /
          (Real.cos (p * t)) ^ 2) t := by
    intro t ht
    have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2, hγ.2]⟩
    have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, hγ.2])
    have hcpt : 0 < Real.cos (p * t) := hcos_pt_pos t ⟨ht.1.le, ht.2⟩
    have hd_cos : HasDerivAt (fun s => (Real.cos s) ^ p)
        (p * (Real.cos t) ^ (p - 1) * (-Real.sin t)) t := by
      exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hct.ne')).comp t
        (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    have hd_sin : HasDerivAt (fun s => (Cp p) ^ p * (Real.sin s) ^ p)
        ((Cp p) ^ p * (p * (Real.sin t) ^ (p - 1) * Real.cos t)) t := by
      have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hst.ne')).comp t (Real.hasDerivAt_sin t)
      exact (h1.const_mul ((Cp p) ^ p)).congr_deriv (by ring)
    have hd_num := hd_cos.sub hd_sin
    have hd_den : HasDerivAt (fun s => Real.cos (p * s)) (-p * Real.sin (p * t)) t := by
      have hlin : HasDerivAt (fun s => p * s) p t := by simpa using (hasDerivAt_id t).const_mul p
      exact ((Real.hasDerivAt_cos (p * t)).comp t hlin).congr_deriv (by ring)
    refine (hd_num.div hd_den hcpt.ne').congr_deriv ?_
    dsimp only [Pi.sub_apply]
    have hsin_sub : Real.sin ((p - 1) * t) =
        Real.sin (p * t) * Real.cos t - Real.cos (p * t) * Real.sin t := by
      rw [show (p - 1) * t = p * t - t by ring, Real.sin_sub]
    have hcos_sub : Real.cos ((p - 1) * t) =
        Real.cos (p * t) * Real.cos t + Real.sin (p * t) * Real.sin t := by
      rw [show (p - 1) * t = p * t - t by ring, Real.cos_sub]
    have hc_pow : (Real.cos t) ^ p = (Real.cos t) ^ (p - 1) * Real.cos t := by
      rw [← Real.rpow_add_one hct.ne', sub_add_cancel]
    have hs_pow : (Real.sin t) ^ p = (Real.sin t) ^ (p - 1) * Real.sin t := by
      rw [← Real.rpow_add_one hst.ne', sub_add_cancel]
    rw [hsin_sub, hcos_sub, hc_pow, hs_pow]
    ring
  have hG_mono : MonotoneOn G (Ico (0 : ℝ) γ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 γ)
    · intro t ht
      have hcpt : Real.cos (p * t) ≠ 0 := (hcos_pt_pos t ht).ne'
      have hnum : ContinuousAt (fun s => (Real.cos s) ^ p - (Cp p) ^ p * (Real.sin s) ^ p) t := by
        have h1 : ContinuousAt (fun s => (Real.cos s) ^ p) t :=
          (Real.continuousAt_rpow_const _ _ (Or.inr hp0.le)).comp Real.continuous_cos.continuousAt
        have h2 : ContinuousAt (fun s => (Cp p) ^ p * (Real.sin s) ^ p) t :=
          continuousAt_const.mul
            ((Real.continuousAt_rpow_const _ _ (Or.inr hp0.le)).comp Real.continuous_sin.continuousAt)
        exact h1.sub h2
      have hden : ContinuousAt (fun s => Real.cos (p * s)) t :=
        Real.continuous_cos.continuousAt.comp (continuousAt_const.mul continuousAt_id)
      exact (hnum.div hden hcpt).continuousWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      exact (hG_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hG_deriv t ht).deriv]
      have hle := htan_ineq t ht
      have hsq : 0 ≤ (Real.cos (p * t)) ^ 2 := sq_nonneg _
      exact div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hle)) hsq
  have hG_lim : Tendsto G (𝓝[<] γ) (𝓝 (betaP p)) := by
    have hnum0 : (Real.cos γ) ^ p - (Cp p) ^ p * (Real.sin γ) ^ p = 0 := by
      rw [hCp_eq, Real.div_rpow hcos_γ.le hsin_γ.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hsin_γ p).ne', sub_self]
    have hden0 : Real.cos (p * γ) = 0 := by
      rw [show p * γ = Real.pi / 2 by dsimp only [γ]; field_simp, Real.cos_pi_div_two]
    have hd_num : HasDerivAt (fun s => (Real.cos s) ^ p - (Cp p) ^ p * (Real.sin s) ^ p)
        (-p * betaP p) γ := by
      have hd_cos : HasDerivAt (fun s => (Real.cos s) ^ p)
          (p * (Real.cos γ) ^ (p - 1) * (-Real.sin γ)) γ := by
        exact ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hcos_γ.ne')).comp γ
          (Real.hasDerivAt_cos γ)).congr_deriv (by ring)
      have hd_sin : HasDerivAt (fun s => (Cp p) ^ p * (Real.sin s) ^ p)
          ((Cp p) ^ p * (p * (Real.sin γ) ^ (p - 1) * Real.cos γ)) γ := by
        have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hsin_γ.ne')).comp γ (Real.hasDerivAt_sin γ)
        exact (h1.const_mul ((Cp p) ^ p)).congr_deriv (by ring)
      refine (hd_cos.sub hd_sin).congr_deriv ?_
      rw [hCp_eq, Real.div_rpow hcos_γ.le hsin_γ.le, hbeta_def]
      have hc_p : (Real.cos γ) ^ p = (Real.cos γ) ^ (p - 1) * Real.cos γ := by
        rw [← Real.rpow_add_one hcos_γ.ne', sub_add_cancel]
      have hs_p : (Real.sin γ) ^ p = (Real.sin γ) ^ (p - 1) * Real.sin γ := by
        rw [← Real.rpow_add_one hsin_γ.ne', sub_add_cancel]
      rw [hc_p, hs_p]
      have hsc : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
      field_simp [hsin_γ.ne', (Real.rpow_pos_of_pos hsin_γ (p - 1)).ne']
      linear_combination -hsc
    have hd_den : HasDerivAt (fun s => Real.cos (p * s)) (-p) γ := by
      have hlin : HasDerivAt (fun s => p * s) p γ := by simpa using (hasDerivAt_id γ).const_mul p
      refine ((Real.hasDerivAt_cos (p * γ)).comp γ hlin).congr_deriv ?_
      rw [show p * γ = Real.pi / 2 by dsimp only [γ]; field_simp, Real.sin_pi_div_two]
      ring
    have hq1 : Tendsto (fun t => ((Real.cos t) ^ p - (Cp p) ^ p * (Real.sin t) ^ p) / (t - γ))
        (𝓝[<] γ) (𝓝 (-p * betaP p)) := by
      have h1 : Tendsto (slope (fun s => (Real.cos s) ^ p - (Cp p) ^ p * (Real.sin s) ^ p) γ)
          (𝓝[<] γ) (𝓝 (-p * betaP p)) :=
        (hasDerivAt_iff_tendsto_slope.mp hd_num).mono_left
          (nhdsWithin_mono γ (fun x (hx : x < γ) => hx.ne))
      refine h1.congr fun t => ?_
      simp only [slope_def_field, hnum0, sub_zero]
    have hq2 : Tendsto (fun t => Real.cos (p * t) / (t - γ)) (𝓝[<] γ) (𝓝 (-p)) := by
      have h2 : Tendsto (slope (fun s => Real.cos (p * s)) γ) (𝓝[<] γ) (𝓝 (-p)) :=
        (hasDerivAt_iff_tendsto_slope.mp hd_den).mono_left
          (nhdsWithin_mono γ (fun x (hx : x < γ) => hx.ne))
      refine h2.congr fun t => ?_
      simp only [slope_def_field, hden0, sub_zero]
    have hdiv := hq1.div hq2 (by linarith : (-p) ≠ 0)
    have hval : (-p * betaP p) / (-p) = betaP p := by field_simp [hp0.ne']
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t - γ ≠ 0 := sub_ne_zero.mpr ht.ne
    dsimp only [G, Pi.div_apply]
    rw [div_div_div_cancel_right₀ hne]
  have hG_le : G φ ≤ betaP p := by
    refine ge_of_tendsto hG_lim ?_
    filter_upwards [Ioo_mem_nhdsLT hφlt] with t ht
    exact hG_mono ⟨hφ0, hφlt⟩ ⟨le_trans hφ0 ht.1.le, ht.2⟩ ht.1.le
  have hcpφ : 0 < Real.cos (p * φ) := hcos_pt_pos φ ⟨hφ0, hφlt⟩
  exact (div_le_iff₀ hcpφ).mp hG_le

lemma cos_mul_arctan_abs_div (p x y : ℝ) :
    Real.cos (p * Real.arctan (|x| / |y|)) = Real.cos (p * Real.arctan (x / y)) := by
  rw [← abs_div]
  rcases le_or_gt 0 (x / y) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Real.arctan_neg, mul_neg, Real.cos_neg]

/-- Planar p-homogeneous superharmonic majorant U_p(x, y) on R^2. -/
noncomputable def Up (p x y : ℝ) : ℝ :=
  if |y| ≤ Cp p * |x| then
    |y| ^ p - (Cp p) ^ p * |x| ^ p
  else
    betaP p * ((x ^ 2 + y ^ 2) ^ (p / 2) * Real.cos (p * Real.arctan (x / y)))

/-- Piecewise Laplacian of U_p (equals 0 on the harmonic wedge |y| > Cp * |x|). -/
noncomputable def lapUp (p x y : ℝ) : ℝ :=
  if |y| ≤ Cp p * |x| then
    p * (p - 1) * (|y| ^ (p - 2) - (Cp p) ^ p * |x| ^ (p - 2))
  else
    0

/-- Pointwise bound on all of R^2: |y|^p - Cp(p)^p * |x|^p <= Up p x y. -/
theorem Up_ge (p : ℝ) (hp : 2 < p) (x y : ℝ) :
    |y| ^ p - (Cp p) ^ p * |x| ^ p ≤ Up p x y := by
  unfold Up
  split_ifs with h
  · exact le_rfl
  · push Not at h
    rw [← cos_mul_arctan_abs_div]
    have hypos : 0 < |y| := by
      have : 0 ≤ Cp p * |x| := mul_nonneg (by linarith [Cp_gt_one hp]) (abs_nonneg x)
      linarith
    have hyne : y ≠ 0 := abs_pos.mp hypos
    have hrpos : 0 < √(x ^ 2 + y ^ 2) := by
      apply Real.sqrt_pos.mpr
      have : 0 < y ^ 2 := sq_pos_of_ne_zero hyne
      nlinarith [sq_nonneg x]
    set φ := Real.arctan (|x| / |y|)
    have hφ0 : 0 ≤ φ := Real.arctan_nonneg.mpr (div_nonneg (abs_nonneg x) hypos.le)
    have hφg : φ ≤ Real.pi / (2 * p) := by
      obtain ⟨hγ0, hγ4⟩ := gam_bounds hp
      have htan : |x| / |y| < Real.tan (Real.pi / (2 * p)) := by
        rw [div_lt_iff₀ hypos]
        have hCp_pos : 0 < Cp p := by linarith [Cp_gt_one hp]
        have hinv : Real.tan (Real.pi / (2 * p)) = (Cp p)⁻¹ := by unfold Cp; rw [inv_inv]
        rw [hinv, mul_comm, ← div_eq_mul_inv]
        exact (lt_div_iff₀ hCp_pos).mpr (by linarith)
      have htan_inv : Real.arctan (Real.tan (Real.pi / (2 * p))) = Real.pi / (2 * p) :=
        Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hlt : φ < Real.pi / (2 * p) := by
        rw [← htan_inv]
        exact Real.arctan_strictMono htan
      exact hlt.le
    have htrig := pichorides_trig hp hφ0 hφg
    have hsq : 1 + (|x| / |y|) ^ 2 = (x ^ 2 + y ^ 2) / y ^ 2 := by
      rw [div_pow, sq_abs, sq_abs]
      field_simp [hyne]
      ring
    have hcos_eq : Real.cos φ = |y| / √(x ^ 2 + y ^ 2) := by
      rw [Real.cos_arctan, hsq, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, one_div, inv_div]
    have hsin_eq : Real.sin φ = |x| / √(x ^ 2 + y ^ 2) := by
      rw [Real.sin_arctan, hsq, Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
      field_simp [hypos.ne', hrpos.ne']
    have hrp : (√(x ^ 2 + y ^ 2)) ^ p = (x ^ 2 + y ^ 2) ^ (p / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      ring_nf
    have hmul := mul_le_mul_of_nonneg_left htrig (Real.rpow_pos_of_pos hrpos p).le
    rw [hcos_eq, hsin_eq, Real.div_rpow (abs_nonneg y) hrpos.le,
      Real.div_rpow (abs_nonneg x) hrpos.le] at hmul
    have hrp_ne : (√(x ^ 2 + y ^ 2)) ^ p ≠ 0 := (Real.rpow_pos_of_pos hrpos p).ne'
    have hLHS : (√(x ^ 2 + y ^ 2)) ^ p *
        (|y| ^ p / (√(x ^ 2 + y ^ 2)) ^ p - (Cp p) ^ p * (|x| ^ p / (√(x ^ 2 + y ^ 2)) ^ p)) =
        |y| ^ p - (Cp p) ^ p * |x| ^ p := by
      field_simp [hrp_ne]
    rw [hLHS, hrp] at hmul
    linarith

theorem lapUp_nonpos {p : ℝ} (hp : 2 < p) (x y : ℝ) : lapUp p x y ≤ 0 := by
  unfold lapUp
  split_ifs with h
  · have hCp1 : 1 < Cp p := Cp_gt_one hp
    have hpow : |y| ^ (p - 2) ≤ (Cp p * |x|) ^ (p - 2) :=
      Real.rpow_le_rpow (abs_nonneg y) h (by linarith)
    rw [Real.mul_rpow (by linarith) (abs_nonneg x)] at hpow
    have hCp_pow : (Cp p) ^ (p - 2) ≤ (Cp p) ^ p :=
      Real.rpow_le_rpow_of_exponent_le hCp1.le (by linarith)
    have hmul : (Cp p) ^ (p - 2) * |x| ^ (p - 2) ≤ (Cp p) ^ p * |x| ^ (p - 2) :=
      mul_le_mul_of_nonneg_right hCp_pow (Real.rpow_nonneg (abs_nonneg x) _)
    have hsub : |y| ^ (p - 2) - (Cp p) ^ p * |x| ^ (p - 2) ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hsub
  · exact le_rfl

theorem Up_homog {p : ℝ} (_hp : 2 < p) {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    Up p (r * x) (r * y) = r ^ p * Up p x y := by
  unfold Up
  have hcond : (|r * y| ≤ Cp p * |r * x|) ↔ (|y| ≤ Cp p * |x|) := by
    rw [abs_mul, abs_mul, abs_of_pos hr, mul_left_comm]
    exact mul_le_mul_iff_right₀ hr
  by_cases h : |y| ≤ Cp p * |x|
  · rw [if_pos (hcond.mpr h), if_pos h, abs_mul, abs_mul, abs_of_pos hr,
      Real.mul_rpow hr.le (abs_nonneg y), Real.mul_rpow hr.le (abs_nonneg x)]
    ring
  · rw [if_neg (mt hcond.mp h), if_neg h, mul_div_mul_left x y hr.ne']
    have hsq : (r * x) ^ 2 + (r * y) ^ 2 = r ^ 2 * (x ^ 2 + y ^ 2) := by ring
    rw [hsq, Real.mul_rpow (sq_nonneg r) (by positivity),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    have h2 : (2 : ℝ) * (p / 2) = p := by ring
    rw [show ((2 : ℕ) : ℝ) * (p / 2) = p by norm_num; ring]
    ring

theorem Up_abs_le {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    |Up p x y| ≤ (1 + (Cp p) ^ p + betaP p) * (x ^ 2 + y ^ 2) ^ (p / 2) := by
  have hp0 : 0 ≤ p := by linarith
  have hCp0 : 0 ≤ (Cp p) ^ p := Real.rpow_nonneg (by linarith [Cp_gt_one hp]) p
  have hbeta0 : 0 ≤ betaP p := (betaP_pos hp).le
  have hrp_eq : (√(x ^ 2 + y ^ 2)) ^ p = (x ^ 2 + y ^ 2) ^ (p / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
  have hx_le : |x| ^ p ≤ (x ^ 2 + y ^ 2) ^ (p / 2) := by
    rw [← hrp_eq]
    apply Real.rpow_le_rpow (abs_nonneg x) _ hp0
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hy_le : |y| ^ p ≤ (x ^ 2 + y ^ 2) ^ (p / 2) := by
    rw [← hrp_eq]
    apply Real.rpow_le_rpow (abs_nonneg y) _ hp0
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hrp0 : 0 ≤ (x ^ 2 + y ^ 2) ^ (p / 2) := Real.rpow_nonneg (by positivity) _
  unfold Up
  split_ifs
  · calc |(|y| ^ p - (Cp p) ^ p * |x| ^ p)|
        ≤ |(|y| ^ p)| + |((Cp p) ^ p * |x| ^ p)| := abs_sub _ _
      _ = |y| ^ p + (Cp p) ^ p * |x| ^ p := by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _),
            abs_of_nonneg (mul_nonneg hCp0 (Real.rpow_nonneg (abs_nonneg x) _))]
      _ ≤ (x ^ 2 + y ^ 2) ^ (p / 2) + (Cp p) ^ p * (x ^ 2 + y ^ 2) ^ (p / 2) := by
          nlinarith
      _ ≤ (1 + (Cp p) ^ p + betaP p) * (x ^ 2 + y ^ 2) ^ (p / 2) := by
          nlinarith
  · rw [abs_mul, abs_of_nonneg hbeta0, abs_mul, abs_of_nonneg hrp0]
    have hcos : |Real.cos (p * Real.arctan (x / y))| ≤ 1 := Real.abs_cos_le_one _
    have h1 : betaP p * ((x ^ 2 + y ^ 2) ^ (p / 2) * |Real.cos (p * Real.arctan (x / y))|) ≤
        betaP p * ((x ^ 2 + y ^ 2) ^ (p / 2) * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos hrp0) hbeta0
    nlinarith

theorem lapUp_abs_le {p : ℝ} (hp : 2 < p) (x y : ℝ) :
    |lapUp p x y| ≤ p * (p - 1) * (1 + (Cp p) ^ p) * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by
  have hp2 : 0 ≤ p - 2 := by linarith
  have hCp0 : 0 ≤ (Cp p) ^ p := Real.rpow_nonneg (by linarith [Cp_gt_one hp]) p
  have hrp_eq : (√(x ^ 2 + y ^ 2)) ^ (p - 2) = (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
  have hx_le : |x| ^ (p - 2) ≤ (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by
    rw [← hrp_eq]
    apply Real.rpow_le_rpow (abs_nonneg x) _ hp2
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hy_le : |y| ^ (p - 2) ≤ (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by
    rw [← hrp_eq]
    apply Real.rpow_le_rpow (abs_nonneg y) _ hp2
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hrp0 : 0 ≤ (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := Real.rpow_nonneg (by positivity) _
  unfold lapUp
  split_ifs
  · rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ p * (p - 1))]
    have hsub : |(|y| ^ (p - 2) - (Cp p) ^ p * |x| ^ (p - 2))| ≤
        (1 + (Cp p) ^ p) * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by
      calc |(|y| ^ (p - 2) - (Cp p) ^ p * |x| ^ (p - 2))|
          ≤ |(|y| ^ (p - 2))| + |((Cp p) ^ p * |x| ^ (p - 2))| := abs_sub _ _
        _ = |y| ^ (p - 2) + (Cp p) ^ p * |x| ^ (p - 2) := by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _),
              abs_of_nonneg (mul_nonneg hCp0 (Real.rpow_nonneg (abs_nonneg x) _))]
        _ ≤ (1 + (Cp p) ^ p) * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by nlinarith
    exact (mul_le_mul_of_nonneg_left hsub (by nlinarith)).trans_eq (by ring)
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by nlinarith) (by linarith)) hrp0

/-! ### Part 2: C^2 quintic step function and radial cutoff -/

/-- General pasting lemma: if f agrees at every point with either g1 or g2,
and both g1, g2 have the same value and derivative at a, then f has that derivative at a. -/
lemma hasDerivAt_of_eq_or {f g₁ g₂ : ℝ → ℝ} {a d : ℝ}
    (h1 : HasDerivAt g₁ d a) (h2 : HasDerivAt g₂ d a)
    (heq1 : f a = g₁ a) (heq2 : f a = g₂ a)
    (hor : ∀ x, f x = g₁ x ∨ f x = g₂ x) :
    HasDerivAt f d a := by
  rw [hasDerivAt_iff_isLittleO] at h1 h2 ⊢
  rw [Asymptotics.isLittleO_iff] at h1 h2 ⊢
  intro c hc
  filter_upwards [h1 hc, h2 hc] with x hx1 hx2
  rcases hor x with hfx | hfx
  · simpa only [hfx, heq1] using hx1
  · simpa only [hfx, heq2] using hx2

noncomputable def smoothStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5

noncomputable def smoothStep' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 30 * t ^ 2 * (1 - t) ^ 2

noncomputable def smoothStep'' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 60 * t * (1 - t) * (1 - 2 * t)

lemma smoothStep_bounds (t : ℝ) : 0 ≤ smoothStep t ∧ smoothStep t ≤ 1 := by
  unfold smoothStep
  split_ifs with h0 h1
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩
  · push Not at h0 h1
    constructor
    · have : 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 = t ^ 3 * (6 * (t - 1) ^ 2 + 4 - 3 * t) := by ring
      rw [this]
      exact mul_nonneg (by positivity) (by nlinarith [sq_nonneg (t - 1)])
    · have : 1 - (10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5) =
          (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by ring
      have h1' : 0 ≤ (1 - t) ^ 3 := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      linarith [mul_nonneg h1' (by nlinarith : 0 ≤ 6 * t ^ 2 + 3 * t + 1)]

lemma smoothStep'_abs_le (t : ℝ) : |smoothStep' t| ≤ 2 := by
  unfold smoothStep'
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hnn : 0 ≤ 30 * t ^ 2 * (1 - t) ^ 2 := by positivity
    rw [abs_of_nonneg hnn]
    have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hsq : (t * (1 - t)) ^ 2 ≤ (1 / 4) ^ 2 := by
      have : 0 ≤ t * (1 - t) := by nlinarith
      nlinarith
    nlinarith

lemma smoothStep''_abs_le_fifteen (t : ℝ) : |smoothStep'' t| ≤ 15 := by
  unfold smoothStep''
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have hprod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have h12 : |1 - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hnn : 0 ≤ t * (1 - t) := by nlinarith
    calc |60 * t * (1 - t) * (1 - 2 * t)|
        = 60 * (t * (1 - t)) * |1 - 2 * t| := by
          rw [show 60 * t * (1 - t) * (1 - 2 * t) = (60 * (t * (1 - t))) * (1 - 2 * t) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 60 * (1 / 4) * 1 := by nlinarith
      _ = 15 := by norm_num
lemma hasDerivAt_smoothStep (t : ℝ) : HasDerivAt smoothStep (smoothStep' t) t := by
  have hpoly : ∀ x, HasDerivAt (fun s : ℝ => 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5)
      (30 * x ^ 2 * (1 - x) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => 10 * s ^ 3) (30 * x ^ 2) x := by
      simpa [mul_assoc] using ((hasDerivAt_pow 3 x).const_mul 10).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 15 * s ^ 4) (60 * x ^ 3) x := by
      simpa [mul_assoc] using ((hasDerivAt_pow 4 x).const_mul 15).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ => 6 * s ^ 5) (30 * x ^ 4) x := by
      simpa [mul_assoc] using ((hasDerivAt_pow 5 x).const_mul 6).congr_deriv (by ring)
    exact ((h1.sub h2).add h3).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : smoothStep =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      rw [Set.mem_Iio] at hs
      simp [smoothStep, hs.le]
    have hval : smoothStep' t = 0 := by simp [smoothStep', ht0.le]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : smoothStep' 0 = 0 := by simp [smoothStep']
    rw [hval]
    have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
    have h2 : HasDerivAt (fun s : ℝ => 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) 0 0 := by
      simpa using hpoly 0
    have hev : smoothStep =ᶠ[𝓝 (0 : ℝ)]
        (fun s => if s ≤ 0 then (0 : ℝ) else 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
      rw [Set.mem_Iio] at hs
      unfold smoothStep
      split_ifs with h0 h1'
      · rfl
      · linarith
      · rfl
    refine (hasDerivAt_of_eq_or h1 h2 (by simp) (by simp) (fun s => by
      by_cases h : s ≤ 0 <;> simp [h])).congr_of_eventuallyEq hev
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : smoothStep =ᶠ[𝓝 t] fun s => 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        simp [smoothStep, not_le.mpr hs.1, not_le.mpr hs.2]
      have hval : smoothStep' t = 30 * t ^ 2 * (1 - t) ^ 2 := by
        simp [smoothStep', not_le.mpr ht0, not_le.mpr ht1]
      rw [hval]
      exact (hpoly t).congr_of_eventuallyEq hev
    · have hval : smoothStep' 1 = 0 := by simp [smoothStep']
      rw [hval]
      have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 1 := hasDerivAt_const 1 1
      have h2 : HasDerivAt (fun s : ℝ => 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) 0 1 := by
        simpa using hpoly 1
      have hev : smoothStep =ᶠ[𝓝 (1 : ℝ)]
          (fun s => if 1 ≤ s then (1 : ℝ) else 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
        rw [Set.mem_Ioi] at hs
        unfold smoothStep
        simp [not_le.mpr hs]
      refine (hasDerivAt_of_eq_or h1 h2 (by simp) (by norm_num) (fun s => by
        by_cases h : 1 ≤ s <;> simp [h])).congr_of_eventuallyEq hev
    · have hev : smoothStep =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        rw [Set.mem_Ioi] at hs
        simp [smoothStep, show ¬ s ≤ 0 by linarith, hs.le]
      have hval : smoothStep' t = 0 := by simp [smoothStep', show ¬ t ≤ 0 by linarith, ht1.le]
      rw [hval]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

lemma hasDerivAt_smoothStep' (t : ℝ) : HasDerivAt smoothStep' (smoothStep'' t) t := by
  have hpoly : ∀ x, HasDerivAt (fun s : ℝ => 30 * s ^ 2 * (1 - s) ^ 2)
      (60 * x * (1 - x) * (1 - 2 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℝ => 30 * s ^ 2) (60 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul 30).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - x)) x := by
      have hl : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := (hasDerivAt_id x).const_sub 1
      exact ((hasDerivAt_pow 2 (1 - x)).comp x hl).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : smoothStep' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      rw [Set.mem_Iio] at hs
      simp [smoothStep', hs.le]
    have hval : smoothStep'' t = 0 := by simp [smoothStep'', ht0.le]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : smoothStep'' 0 = 0 := by simp [smoothStep'']
    rw [hval]
    have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
    have h2 : HasDerivAt (fun s : ℝ => 30 * s ^ 2 * (1 - s) ^ 2) 0 0 := by
      simpa using hpoly 0
    have hev : smoothStep' =ᶠ[𝓝 (0 : ℝ)]
        (fun s => if s ≤ 0 then (0 : ℝ) else 30 * s ^ 2 * (1 - s) ^ 2) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
      rw [Set.mem_Iio] at hs
      unfold smoothStep'
      split_ifs with h0 h1'
      · rfl
      · linarith
      · rfl
    refine (hasDerivAt_of_eq_or h1 h2 (by simp) (by simp) (fun s => by
      by_cases h : s ≤ 0 <;> simp [h])).congr_of_eventuallyEq hev
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : smoothStep' =ᶠ[𝓝 t] fun s => 30 * s ^ 2 * (1 - s) ^ 2 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        simp [smoothStep', not_le.mpr hs.1, not_le.mpr hs.2]
      have hval : smoothStep'' t = 60 * t * (1 - t) * (1 - 2 * t) := by
        simp [smoothStep'', not_le.mpr ht0, not_le.mpr ht1]
      rw [hval]
      exact (hpoly t).congr_of_eventuallyEq hev
    · have hval : smoothStep'' 1 = 0 := by simp [smoothStep'']
      rw [hval]
      have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 1 := hasDerivAt_const 1 0
      have h2 : HasDerivAt (fun s : ℝ => 30 * s ^ 2 * (1 - s) ^ 2) 0 1 := by
        simpa using hpoly 1
      have hev : smoothStep' =ᶠ[𝓝 (1 : ℝ)]
          (fun s => if 1 ≤ s then (0 : ℝ) else 30 * s ^ 2 * (1 - s) ^ 2) := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
        rw [Set.mem_Ioi] at hs
        unfold smoothStep'
        simp [not_le.mpr hs]
      refine (hasDerivAt_of_eq_or h1 h2 (by simp) (by norm_num) (fun s => by
        by_cases h : 1 ≤ s <;> simp [h])).congr_of_eventuallyEq hev
    · have hev : smoothStep' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        rw [Set.mem_Ioi] at hs
        simp [smoothStep', show ¬ s ≤ 0 by linarith, hs.le]
      have hval : smoothStep'' t = 0 := by simp [smoothStep'', show ¬ t ≤ 0 by linarith, ht1.le]
      rw [hval]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

lemma continuous_smoothStep'' : Continuous smoothStep'' := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · exact (continuousAt_const (y := (0 : ℝ))).congr (by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      rw [Set.mem_Iio] at hs; simp [smoothStep'', hs.le])
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hc : ContinuousAt (fun s : ℝ => 60 * s * (1 - s) * (1 - 2 * s)) 0 := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs => ?_⟩
    have hval0 : smoothStep'' 0 = 0 := by simp [smoothStep'']
    rw [hval0]
    unfold smoothStep''
    split_ifs with h0 h1'
    · simpa using hε
    · simpa using hε
    · have hs' := hball (lt_of_lt_of_le hs (min_le_left _ _))
      simpa using hs'
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · exact ((by fun_prop : Continuous fun s : ℝ => 60 * s * (1 - s) * (1 - 2 * s)).continuousAt).congr (by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
        simp [smoothStep'', not_le.mpr hs.1, not_le.mpr hs.2])
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hc : ContinuousAt (fun s : ℝ => 60 * s * (1 - s) * (1 - 2 * s)) 1 := by fun_prop
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc ε hε
      refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs => ?_⟩
      have hval1 : smoothStep'' 1 = 0 := by simp [smoothStep'']
      rw [hval1]
      unfold smoothStep''
      split_ifs with h0 h1'
      · simpa using hε
      · simpa using hε
      · have hs' := hball (lt_of_lt_of_le hs (min_le_left _ _))
        simpa using hs'
    · exact (continuousAt_const (y := (0 : ℝ))).congr (by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        rw [Set.mem_Ioi] at hs
        simp [smoothStep'', show ¬ s ≤ 0 by linarith, hs.le])

noncomputable def radCutoff (δ R r : ℝ) : ℝ :=
  smoothStep ((r - δ) / δ) * (1 - smoothStep ((r - R) / R))

noncomputable def radCutoff' (δ R r : ℝ) : ℝ :=
  (smoothStep' ((r - δ) / δ) / δ) * (1 - smoothStep ((r - R) / R)) -
    smoothStep ((r - δ) / δ) * (smoothStep' ((r - R) / R) / R)

noncomputable def radCutoff'' (δ R r : ℝ) : ℝ :=
  (smoothStep'' ((r - δ) / δ) / δ ^ 2) * (1 - smoothStep ((r - R) / R)) -
    2 * (smoothStep' ((r - δ) / δ) / δ) * (smoothStep' ((r - R) / R) / R) -
    smoothStep ((r - δ) / δ) * (smoothStep'' ((r - R) / R) / R ^ 2)

lemma radCutoff_bounds (δ R r : ℝ) : 0 ≤ radCutoff δ R r ∧ radCutoff δ R r ≤ 1 := by
  have h1 := smoothStep_bounds ((r - δ) / δ)
  have h2 := smoothStep_bounds ((r - R) / R)
  unfold radCutoff
  exact ⟨mul_nonneg h1.1 (by linarith), by nlinarith⟩

lemma radCutoff_eq_zero_of_le {δ R r : ℝ} (hδ : 0 < δ) (hr : r ≤ δ) :
    radCutoff δ R r = 0 := by
  unfold radCutoff smoothStep
  have h : (r - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp [h]

lemma radCutoff_eq_zero_of_ge {δ R r : ℝ} (hR : 0 < R) (hr : 2 * R ≤ r) :
    radCutoff δ R r = 0 := by
  unfold radCutoff smoothStep
  have h1 : 1 ≤ (r - R) / R := (one_le_div hR).mpr (by linarith)
  have h0 : ¬ (r - R) / R ≤ 0 := by linarith
  simp [h0, h1]

lemma radCutoff_eq_one {δ R r : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hr1 : 2 * δ ≤ r) (hr2 : r ≤ R) :
    radCutoff δ R r = 1 := by
  unfold radCutoff smoothStep
  have h1 : 1 ≤ (r - δ) / δ := (one_le_div hδ).mpr (by linarith)
  have h10 : ¬ (r - δ) / δ ≤ 0 := by linarith
  have h2 : (r - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
  simp [h10, h1, h2]

lemma hasDerivAt_radCutoff {δ R : ℝ} (_hδ : 0 < δ) (_hR : 0 < R) (r : ℝ) :
    HasDerivAt (radCutoff δ R) (radCutoff' δ R r) r := by
  have hl1 : HasDerivAt (fun s => (s - δ) / δ) (1 / δ) r := by
    simpa using ((hasDerivAt_id r).sub_const δ).div_const δ
  have hl2 : HasDerivAt (fun s => (s - R) / R) (1 / R) r := by
    simpa using ((hasDerivAt_id r).sub_const R).div_const R
  have h1 : HasDerivAt (fun s => smoothStep ((s - δ) / δ))
      (smoothStep' ((r - δ) / δ) / δ) r :=
    ((hasDerivAt_smoothStep _).comp r hl1).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => 1 - smoothStep ((s - R) / R))
      (-(smoothStep' ((r - R) / R) / R)) r := by
    have h2a : HasDerivAt (fun s => smoothStep ((s - R) / R))
        (smoothStep' ((r - R) / R) / R) r :=
      ((hasDerivAt_smoothStep _).comp r hl2).congr_deriv (by ring)
    exact h2a.const_sub 1
  exact (h1.mul h2).congr_deriv (by unfold radCutoff'; ring)

lemma hasDerivAt_radCutoff' {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (r : ℝ) :
    HasDerivAt (radCutoff' δ R) (radCutoff'' δ R r) r := by
  have hl1 : HasDerivAt (fun s => (s - δ) / δ) (1 / δ) r := by
    simpa using ((hasDerivAt_id r).sub_const δ).div_const δ
  have hl2 : HasDerivAt (fun s => (s - R) / R) (1 / R) r := by
    simpa using ((hasDerivAt_id r).sub_const R).div_const R
  have hs1 : HasDerivAt (fun s => smoothStep ((s - δ) / δ))
      (smoothStep' ((r - δ) / δ) / δ) r :=
    ((hasDerivAt_smoothStep _).comp r hl1).congr_deriv (by ring)
  have hs2 : HasDerivAt (fun s => 1 - smoothStep ((s - R) / R))
      (-(smoothStep' ((r - R) / R) / R)) r := by
    have h2a : HasDerivAt (fun s => smoothStep ((s - R) / R))
        (smoothStep' ((r - R) / R) / R) r :=
      ((hasDerivAt_smoothStep _).comp r hl2).congr_deriv (by ring)
    exact h2a.const_sub 1
  have hd1 : HasDerivAt (fun s => smoothStep' ((s - δ) / δ) / δ)
      (smoothStep'' ((r - δ) / δ) / δ ^ 2) r := by
    refine (((hasDerivAt_smoothStep' _).comp r hl1).div_const δ).congr_deriv ?_
    field_simp [hδ.ne']
  have hd2 : HasDerivAt (fun s => smoothStep' ((s - R) / R) / R)
      (smoothStep'' ((r - R) / R) / R ^ 2) r := by
    refine (((hasDerivAt_smoothStep' _).comp r hl2).div_const R).congr_deriv ?_
    field_simp [hR.ne']
  exact ((hd1.mul hs2).sub (hs1.mul hd2)).congr_deriv (by unfold radCutoff''; ring)

lemma continuous_radCutoff'' {δ R : ℝ} : Continuous (radCutoff'' δ R) := by
  have hc0 : Continuous smoothStep :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_smoothStep t).continuousAt
  have hc1 : Continuous smoothStep' :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_smoothStep' t).continuousAt
  have hc2 : Continuous smoothStep'' := continuous_smoothStep''
  unfold radCutoff''
  fun_prop

lemma radCutoff'_eq_zero_of_mem {δ R r : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (h : r ≤ δ ∨ (2 * δ ≤ r ∧ r ≤ R) ∨ 2 * R ≤ r) :
    radCutoff' δ R r = 0 := by
  unfold radCutoff' smoothStep'
  rcases h with h1 | ⟨h2a, h2b⟩ | h3
  · have ha : (r - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have hb : smoothStep ((r - δ) / δ) = 0 := by unfold smoothStep; simp [ha]
    simp [ha, hb]
  · have ha1 : 1 ≤ (r - δ) / δ := (one_le_div hδ).mpr (by linarith)
    have ha0 : ¬ (r - δ) / δ ≤ 0 := by linarith
    have hb : (r - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
    simp [ha0, ha1, hb]
  · have hb1 : 1 ≤ (r - R) / R := (one_le_div hR).mpr (by linarith)
    have hb0 : ¬ (r - R) / R ≤ 0 := by linarith
    have hs : smoothStep ((r - R) / R) = 1 := by unfold smoothStep; simp [hb0, hb1]
    simp [hb0, hb1, hs]

lemma radCutoff''_eq_zero_of_mem {δ R r : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (h : r ≤ δ ∨ (2 * δ ≤ r ∧ r ≤ R) ∨ 2 * R ≤ r) :
    radCutoff'' δ R r = 0 := by
  unfold radCutoff'' smoothStep' smoothStep''
  rcases h with h1 | ⟨h2a, h2b⟩ | h3
  · have ha : (r - δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have hb : smoothStep ((r - δ) / δ) = 0 := by unfold smoothStep; simp [ha]
    simp [ha, hb]
  · have ha1 : 1 ≤ (r - δ) / δ := (one_le_div hδ).mpr (by linarith)
    have ha0 : ¬ (r - δ) / δ ≤ 0 := by linarith
    have hb : (r - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
    simp [ha0, ha1, hb]
  · have hb1 : 1 ≤ (r - R) / R := (one_le_div hR).mpr (by linarith)
    have hb0 : ¬ (r - R) / R ≤ 0 := by linarith
    have hs : smoothStep ((r - R) / R) = 1 := by unfold smoothStep; simp [hb0, hb1]
    simp [hb0, hb1, hs]

lemma radCutoff'_scale_bound {δ R r : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ R) (hr : 0 ≤ r) :
    |r * radCutoff' δ R r| ≤ 4 := by
  have hR : 0 < R := by linarith
  by_cases h1 : r ≤ δ
  · rw [radCutoff'_eq_zero_of_mem hδ hR (Or.inl h1), mul_zero, abs_zero]; norm_num
  by_cases h2' : r ≤ 2 * δ
  · have hR_le : (r - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
    have hspR : smoothStep' ((r - R) / R) = 0 := by unfold smoothStep'; simp [hR_le]
    have hsR : smoothStep ((r - R) / R) = 0 := by unfold smoothStep; simp [hR_le]
    unfold radCutoff'
    rw [hspR, hsR]
    simp only [sub_zero, mul_one, zero_div, mul_zero]
    rw [abs_mul, abs_of_nonneg hr, abs_div, abs_of_pos hδ]
    have hbd := smoothStep'_abs_le ((r - δ) / δ)
    have hdiv : r / δ ≤ 2 := (div_le_iff₀ hδ).mpr (by linarith)
    calc r * (|smoothStep' ((r - δ) / δ)| / δ)
        = (r / δ) * |smoothStep' ((r - δ) / δ)| := by ring
      _ ≤ 2 * 2 := by nlinarith [abs_nonneg (smoothStep' ((r - δ) / δ))]
      _ = 4 := by norm_num
  by_cases h3 : r ≤ R
  · rw [radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inl ⟨by linarith, h3⟩)), mul_zero, abs_zero]
    norm_num
  by_cases h4 : r ≤ 2 * R
  · have hδ_ge : 1 ≤ (r - δ) / δ := (one_le_div hδ).mpr (by linarith)
    have hδ_n0 : ¬ (r - δ) / δ ≤ 0 := by linarith
    have hspδ : smoothStep' ((r - δ) / δ) = 0 := by unfold smoothStep'; simp [hδ_n0, hδ_ge]
    have hsδ : smoothStep ((r - δ) / δ) = 1 := by unfold smoothStep; simp [hδ_n0, hδ_ge]
    unfold radCutoff'
    rw [hspδ, hsδ]
    simp only [zero_div, zero_mul, one_mul, zero_sub, mul_neg, abs_neg]
    rw [abs_mul, abs_of_nonneg hr, abs_div, abs_of_pos hR]
    have hbd := smoothStep'_abs_le ((r - R) / R)
    have hdiv : r / R ≤ 2 := (div_le_iff₀ hR).mpr (by linarith)
    calc r * (|smoothStep' ((r - R) / R)| / R)
        = (r / R) * |smoothStep' ((r - R) / R)| := by ring
      _ ≤ 2 * 2 := by nlinarith [abs_nonneg (smoothStep' ((r - R) / R))]
      _ = 4 := by norm_num
  · rw [radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inr (by linarith))), mul_zero, abs_zero]
    norm_num

lemma radCutoff''_scale_bound {δ R r : ℝ} (hδ : 0 < δ) (h2 : 2 * δ ≤ R) (hr : 0 ≤ r) :
    |r ^ 2 * radCutoff'' δ R r| ≤ 60 := by
  have hR : 0 < R := by linarith
  by_cases h1 : r ≤ δ
  · rw [radCutoff''_eq_zero_of_mem hδ hR (Or.inl h1), mul_zero, abs_zero]; norm_num
  by_cases h2' : r ≤ 2 * δ
  · have hR_le : (r - R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
    have hsR : smoothStep ((r - R) / R) = 0 := by unfold smoothStep; simp [hR_le]
    have hspR : smoothStep' ((r - R) / R) = 0 := by unfold smoothStep'; simp [hR_le]
    have hsppR : smoothStep'' ((r - R) / R) = 0 := by unfold smoothStep''; simp [hR_le]
    unfold radCutoff''
    rw [hsR, hspR, hsppR]
    simp only [sub_zero, mul_one, zero_div, mul_zero]
    rw [abs_mul, abs_of_nonneg (sq_nonneg r), abs_div, abs_of_pos (sq_pos_of_pos hδ)]
    have hbd := smoothStep''_abs_le_fifteen ((r - δ) / δ)
    have hdiv : r ^ 2 / δ ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hδ)]; nlinarith
    calc r ^ 2 * (|smoothStep'' ((r - δ) / δ)| / δ ^ 2)
        = (r ^ 2 / δ ^ 2) * |smoothStep'' ((r - δ) / δ)| := by ring
      _ ≤ 4 * 15 := by nlinarith [abs_nonneg (smoothStep'' ((r - δ) / δ))]
      _ = 60 := by norm_num
  by_cases h3 : r ≤ R
  · rw [radCutoff''_eq_zero_of_mem hδ hR (Or.inr (Or.inl ⟨by linarith, h3⟩)), mul_zero, abs_zero]
    norm_num
  by_cases h4 : r ≤ 2 * R
  · have hδ_ge : 1 ≤ (r - δ) / δ := (one_le_div hδ).mpr (by linarith)
    have hδ_n0 : ¬ (r - δ) / δ ≤ 0 := by linarith
    have hsδ : smoothStep ((r - δ) / δ) = 1 := by unfold smoothStep; simp [hδ_n0, hδ_ge]
    have hspδ : smoothStep' ((r - δ) / δ) = 0 := by unfold smoothStep'; simp [hδ_n0, hδ_ge]
    have hsppδ : smoothStep'' ((r - δ) / δ) = 0 := by unfold smoothStep''; simp [hδ_n0, hδ_ge]
    unfold radCutoff''
    rw [hsδ, hspδ, hsppδ]
    simp only [zero_div, mul_zero, zero_mul, one_mul, zero_sub, sub_zero]
    rw [abs_mul, abs_of_nonneg (sq_nonneg r), abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hR)]
    have hbd := smoothStep''_abs_le_fifteen ((r - R) / R)
    have hdiv : r ^ 2 / R ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hR)]; nlinarith
    calc r ^ 2 * (|smoothStep'' ((r - R) / R)| / R ^ 2)
        = (r ^ 2 / R ^ 2) * |smoothStep'' ((r - R) / R)| := by ring
      _ ≤ 4 * 15 := by nlinarith [abs_nonneg (smoothStep'' ((r - R) / R))]
      _ = 60 := by norm_num
  · rw [radCutoff''_eq_zero_of_mem hδ hR (Or.inr (Or.inr (by linarith))), mul_zero, abs_zero]
    norm_num

/-! ### Part 3: Piecewise 1D FTC and ray / rotated-line identities -/

/-- Piecewise 1D FTC: continuous K on [a, b], differentiable with derivative K' outside a Finset S. -/
lemma integral_eq_sub_of_hasDerivAt_except_finset {K K' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (S : Finset ℝ) (hcont : ContinuousOn K (Icc a b))
    (hderiv : ∀ y ∈ Ioo a b, y ∉ S → HasDerivAt K (K' y) y)
    (hint : IntervalIntegrable K' volume a b) :
    ∫ y in a..b, K' y = K b - K a := by
  induction hn : (S.filter (fun y => a < y ∧ y < b)).card using Nat.strong_induction_on
    generalizing a b with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      have hemp : S.filter (fun y => a < y ∧ y < b) = ∅ := Finset.card_eq_zero.mp hn
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
      intro y hy
      have hyS : y ∉ S := by
        intro hmem
        have : y ∈ S.filter (fun y => a < y ∧ y < b) := Finset.mem_filter.mpr ⟨hmem, hy.1, hy.2⟩
        rw [hemp] at this
        exact Finset.notMem_empty y this
      exact hderiv y hy hyS
    · have hne : (S.filter (fun y => a < y ∧ y < b)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨c, hc⟩ := hne
      rw [Finset.mem_filter] at hc
      obtain ⟨hcS, hac, hcb⟩ := hc
      have hcard1 : (S.filter (fun y => a < y ∧ y < c)).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c, Finset.mem_filter.mpr ⟨hcS, hac, hcb⟩, by simp⟩
        · intro y hy
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, hy.2.1, lt_trans hy.2.2 hcb⟩
      have hcard2 : (S.filter (fun y => c < y ∧ y < b)).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨c, Finset.mem_filter.mpr ⟨hcS, hac, hcb⟩, by simp⟩
        · intro y hy
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, lt_trans hac hy.2.1, hy.2.2⟩
      have hi1 : IntervalIntegrable K' volume a c :=
        hint.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨hac.le, hcb.le⟩)))
      have hi2 : IntervalIntegrable K' volume c b :=
        hint.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hac.le, hcb.le⟩)))
      have hI1 := ih _ hcard1 hac.le
        (hcont.mono (Icc_subset_Icc_right hcb.le))
        (fun y hy => hderiv y ⟨hy.1, lt_trans hy.2 hcb⟩) hi1 rfl
      have hI2 := ih _ hcard2 hcb.le
        (hcont.mono (Icc_subset_Icc_left hac.le))
        (fun y hy => hderiv y ⟨lt_trans hac hy.1, hy.2⟩) hi2 rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hI1, hI2]
      ring

/-- Q operator applied to V(x,y) * radCutoff δ R r for a p-homogeneous function V. -/
noncomputable def Qfun (p δ R : ℝ) (V : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  let r := √(x ^ 2 + y ^ 2)
  (p * (p + 1) * radCutoff δ R r + (2 * p + 2) * r * radCutoff' δ R r +
    r ^ 2 * radCutoff'' δ R r) * V x y

/-- Laplacian applied to V(x,y) * radCutoff δ R r for a p-homogeneous function V. -/
noncomputable def lapFun (p δ R : ℝ) (V lapV : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  let r := √(x ^ 2 + y ^ 2)
  if r = 0 then 0
  else radCutoff δ R r * lapV x y +
    (radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r) * V x y

/-- Ray FTC: for any p-homogeneous V, int_0^infty Qfun(r cos phi, r sin phi) dr = 0. -/
theorem integral_Qfun_ray {p δ R : ℝ} (_hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    {V : ℝ → ℝ → ℝ} (hV : ∀ r > 0, ∀ x y, V (r * x) (r * y) = r ^ p * V x y) (φ : ℝ) :
    ∫ r in Ioi (0 : ℝ), Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ) = 0 := by
  have hR : 0 < R := by linarith
  let g : ℝ → ℝ := fun r =>
    p * r ^ (p + 1) * radCutoff δ R r + r ^ (p + 2) * radCutoff' δ R r
  let f : ℝ → ℝ := fun r =>
    (p * (p + 1) * radCutoff δ R r + (2 * p + 2) * r * radCutoff' δ R r +
      r ^ 2 * radCutoff'' δ R r) * r ^ p
  have hf_eq : ∀ r > 0,
      Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ) = V (Real.cos φ) (Real.sin φ) * f r := by
    intro r hr
    unfold Qfun
    have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      have := Real.cos_sq_add_sin_sq φ
      linear_combination r ^ 2 * this
    have hsqrt : √((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) = r := by
      rw [hsq, Real.sqrt_sq hr.le]
    rw [hsqrt, hV r hr (Real.cos φ) (Real.sin φ)]
    dsimp only [f]
    ring
  have hf_zero : ∀ r, (r ≤ δ ∨ 2 * R ≤ r) → f r = 0 := by
    intro r hr
    dsimp only [f]
    rcases hr with h1 | h2'
    · rw [radCutoff_eq_zero_of_le hδ h1, radCutoff'_eq_zero_of_mem hδ hR (Or.inl h1),
        radCutoff''_eq_zero_of_mem hδ hR (Or.inl h1)]
      ring
    · rw [radCutoff_eq_zero_of_ge hR h2', radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inr h2')),
        radCutoff''_eq_zero_of_mem hδ hR (Or.inr (Or.inr h2'))]
      ring
  have hderiv : ∀ r > 0, HasDerivAt g (f r) r := by
    intro r hr
    have h1 : HasDerivAt (fun s => p * s ^ (p + 1)) (p * (p + 1) * r ^ p) r := by
      have ha := (Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hr.ne')).const_mul p
      refine ha.congr_deriv ?_
      rw [add_sub_cancel_right]
      ring
    have h2 : HasDerivAt (fun s => s ^ (p + 2)) ((p + 2) * r ^ (p + 1)) r := by
      have ha := Real.hasDerivAt_rpow_const (p := p + 2) (Or.inl hr.ne')
      refine ha.congr_deriv ?_
      rw [show p + 2 - 1 = p + 1 by ring]
    have hmul1 := h1.mul (hasDerivAt_radCutoff hδ hR r)
    have hmul2 := h2.mul (hasDerivAt_radCutoff' hδ hR r)
    refine (hmul1.add hmul2).congr_deriv ?_
    dsimp only [f]
    have hp1 : r ^ (p + 1) = r * r ^ p := by rw [Real.rpow_add hr, Real.rpow_one]; ring
    have hp2 : r ^ (p + 2) = r ^ 2 * r ^ p := by
      rw [Real.rpow_add hr, Real.rpow_two]; ring
    rw [hp1, hp2]
    ring
  have hIoi : ∫ r in Ioi (0 : ℝ), Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ) =
      ∫ r in Ioc (0 : ℝ) (2 * R), Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext r
    by_cases h1 : 0 < r
    · by_cases h2' : r ≤ 2 * R
      · simp [Set.indicator, h1, h2']
      · push Not at h2'
        simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioc, h1, h2'.not_ge, and_false, if_true, if_false]
        rw [hf_eq r h1, hf_zero r (Or.inr h2'.le), mul_zero]
    · simp [Set.indicator, h1]
  rw [hIoi, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * R)]
  have hcongr : ∫ r in (0 : ℝ)..(2 * R), Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ) =
      ∫ r in δ..(2 * R), V (Real.cos φ) (Real.sin φ) * f r := by
    have hsplit : ∫ r in (0 : ℝ)..(2 * R), Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ) =
        (∫ r in (0 : ℝ)..δ, Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ)) +
        ∫ r in δ..(2 * R), Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ) := by
      have hint1 : IntervalIntegrable (fun r => Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ))
          volume 0 δ := by
        exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => by
            rw [Set.uIoc_of_le hδ.le] at hr
            dsimp only
            rw [hf_eq r hr.1, hf_zero r (Or.inl hr.2), mul_zero])
      have hcont2 : ContinuousOn (fun r => V (Real.cos φ) (Real.sin φ) * f r) (Icc δ (2 * R)) := by
        have hc0 : Continuous (radCutoff δ R) :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff hδ hR t).continuousAt
        have hc1 : Continuous (radCutoff' δ R) :=
          continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff' hδ hR t).continuousAt
        have hc2 : Continuous (radCutoff'' δ R) := continuous_radCutoff''
        have hcp : ContinuousOn (fun r : ℝ => r ^ p) (Icc δ (2 * R)) := fun r hr =>
          (Real.continuousAt_rpow_const r p (Or.inl (lt_of_lt_of_le hδ hr.1).ne')).continuousWithinAt
        have hpoly : ContinuousOn (fun r => p * (p + 1) * radCutoff δ R r +
            (2 * p + 2) * r * radCutoff' δ R r + r ^ 2 * radCutoff'' δ R r) (Icc δ (2 * R)) :=
          ((continuousOn_const.mul hc0.continuousOn).add
            ((continuousOn_const.mul continuousOn_id).mul hc1.continuousOn)).add
            ((continuousOn_id.pow 2).mul hc2.continuousOn)
        exact continuousOn_const.mul (hpoly.mul hcp)
      have hint2 : IntervalIntegrable (fun r => Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ))
          volume δ (2 * R) := by
        refine (hcont2.intervalIntegrable_of_Icc (by linarith)).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        rw [Set.uIoc_of_le (by linarith)] at hr
        exact (hf_eq r (lt_trans hδ hr.1)).symm
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    rw [hsplit]
    have h0 : ∫ r in (0 : ℝ)..δ, Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ) = 0 := by
      have : ∫ r in (0 : ℝ)..δ, Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ) =
          ∫ _ in (0 : ℝ)..δ, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun r hr => by
          rw [Set.uIoc_of_le hδ.le] at hr
          rw [hf_eq r hr.1, hf_zero r (Or.inl hr.2), mul_zero])
      simpa using this
    rw [h0, zero_add]
    exact intervalIntegral.integral_congr fun r hr => by
      rw [Set.uIcc_of_le (by linarith)] at hr
      exact hf_eq r (lt_of_lt_of_le hδ hr.1)
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hcont_f : ContinuousOn f (Icc δ (2 * R)) := by
    have hc0 : Continuous (radCutoff δ R) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff hδ hR t).continuousAt
    have hc1 : Continuous (radCutoff' δ R) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff' hδ hR t).continuousAt
    have hc2 : Continuous (radCutoff'' δ R) := continuous_radCutoff''
    have hcp : ContinuousOn (fun r : ℝ => r ^ p) (Icc δ (2 * R)) := fun r hr =>
      (Real.continuousAt_rpow_const r p (Or.inl (lt_of_lt_of_le hδ hr.1).ne')).continuousWithinAt
    have hpoly : ContinuousOn (fun r => p * (p + 1) * radCutoff δ R r +
        (2 * p + 2) * r * radCutoff' δ R r + r ^ 2 * radCutoff'' δ R r) (Icc δ (2 * R)) :=
      ((continuousOn_const.mul hc0.continuousOn).add
        ((continuousOn_const.mul continuousOn_id).mul hc1.continuousOn)).add
        ((continuousOn_id.pow 2).mul hc2.continuousOn)
    exact hpoly.mul hcp
  have hFTC : ∫ r in δ..(2 * R), f r = g (2 * R) - g δ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => by
        rw [Set.uIcc_of_le (by linarith)] at hr
        exact hderiv r (lt_of_lt_of_le hδ hr.1))
      (hcont_f.intervalIntegrable_of_Icc (by linarith))
  rw [hFTC]
  have hg1 : g δ = 0 := by
    dsimp only [g]
    rw [radCutoff_eq_zero_of_le hδ le_rfl, radCutoff'_eq_zero_of_mem hδ hR (Or.inl le_rfl)]
    ring
  have hg2 : g (2 * R) = 0 := by
    dsimp only [g]
    rw [radCutoff_eq_zero_of_ge hR le_rfl, radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inr le_rfl))]
    ring
  rw [hg1, hg2, sub_self, mul_zero]

/-! ### Part 4: C^2 derivatives of |t|^p and C^1 / piecewise-C^2 derivatives of U_p -/

lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ => |s| ^ p) (p * |t| ^ (p - 2) * t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ => |s| ^ p) =ᶠ[𝓝 t] (fun s => (-s) ^ p) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
    have hpos : 0 < -t := by linarith
    have hd : HasDerivAt (fun s : ℝ => (-s) ^ p) (p * (-t) ^ (p - 1) * (-1)) t :=
      ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).comp t (hasDerivAt_neg t)).congr_deriv
        (by ring)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]
    have h1 : (-t) ^ (p - 1) = (-t) ^ (p - 2) * (-t) := by
      rw [← Real.rpow_add_one hpos.ne', show p - 2 + 1 = p - 1 by ring]
    rw [h1]; ring
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun s : ℝ => |s| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => |s| ^ (p - 1)) :=
        continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
      have h0 : |(0 : ℝ)| ^ (p - 1) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith)]
      have ht0 : Tendsto (fun s : ℝ => |s| ^ (p - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Real.norm_eq_abs, zero_add, abs_zero, Real.zero_rpow (by linarith : p ≠ 0), sub_zero,
      smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) p)]
    have hspos : 0 < |s| := abs_pos.mpr hs
    rw [← div_eq_inv_mul, show |s| ^ p = |s| ^ (p - 1) * |s| by
      rw [← Real.rpow_add_one hspos.ne', sub_add_cancel], mul_div_cancel_right₀ _ hspos.ne']
  · have hev : (fun s : ℝ => |s| ^ p) =ᶠ[𝓝 t] (fun s => s ^ p) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    have hd : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]
    have h1 : t ^ (p - 1) = t ^ (p - 2) * t := by
      rw [← Real.rpow_add_one ht.ne', show p - 2 + 1 = p - 1 by ring]
    rw [h1]; ring

lemma hasDerivAt_abs_rpow_deriv {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p * |s| ^ (p - 2) * s) (p * (p - 1) * |t| ^ (p - 2)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ => p * |s| ^ (p - 2) * s) =ᶠ[𝓝 t]
        (fun s => -p * (-s) ^ (p - 1)) := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [Set.mem_Iio] at hs
      have hsp : 0 < -s := by linarith
      rw [abs_of_neg hs, show (-s) ^ (p - 1) = (-s) ^ (p - 2) * (-s) by
        rw [← Real.rpow_add_one hsp.ne', show p - 2 + 1 = p - 1 by ring]]
      ring
    have hpos : 0 < -t := by linarith
    have hd : HasDerivAt (fun s : ℝ => -p * (-s) ^ (p - 1))
        ((-p) * ((p - 1) * (-t) ^ (p - 2) * (-1))) t := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hpos.ne')).comp t
        (hasDerivAt_neg t)).const_mul (-p)
      refine h1.congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht]; ring
  · rw [abs_zero, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun s : ℝ => p * |s| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => p * |s| ^ (p - 2)) :=
        continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by linarith)))
      have h0 : p * |(0 : ℝ)| ^ (p - 2) = 0 := by rw [abs_zero, Real.zero_rpow (by linarith), mul_zero]
      have ht0 : Tendsto (fun s : ℝ => p * |s| ^ (p - 2)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [h0] using (hc.continuousAt (x := (0 : ℝ))).tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    field_simp [hs]
  · have hev : (fun s : ℝ => p * |s| ^ (p - 2) * s) =ᶠ[𝓝 t]
        (fun s => p * s ^ (p - 1)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs, show s ^ (p - 1) = s ^ (p - 2) * s by
        rw [← Real.rpow_add_one hs.ne', show p - 2 + 1 = p - 1 by ring]]
      ring
    have hd : HasDerivAt (fun s : ℝ => p * s ^ (p - 1)) (p * (p - 1) * t ^ (p - 2)) t := by
      have h1 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul p
      refine h1.congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]; ring
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht]

/-- Explicit continuous partial derivatives of U_p on R^2 \ {0}. -/
noncomputable def gradUpX (p x y : ℝ) : ℝ :=
  if |y| ≤ Cp p * |x| then
    -(p * (Cp p) ^ p * |x| ^ (p - 2) * x)
  else
    betaP p * p * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) *
      (x * Real.cos (p * Real.arctan (x / y)) - y * Real.sin (p * Real.arctan (x / y)))

noncomputable def gradUpY (p x y : ℝ) : ℝ :=
  if |y| ≤ Cp p * |x| then
    p * |y| ^ (p - 2) * y
  else
    betaP p * p * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) *
      (y * Real.cos (p * Real.arctan (x / y)) + x * Real.sin (p * Real.arctan (x / y)))

/-- Exact value and gradient match along the seam |y| = Cp * |x| (for (x,y) != (0,0)). -/
private lemma Up_seam_match {p x y : ℝ} (hp : 2 < p) (hne : x ≠ 0 ∨ y ≠ 0)
    (hseam : |y| = Cp p * |x|) :
    (|y| ^ p - (Cp p) ^ p * |x| ^ p = 0 ∧
      betaP p * ((x ^ 2 + y ^ 2) ^ (p / 2) * Real.cos (p * Real.arctan (x / y))) = 0) ∧
    (-(p * (Cp p) ^ p * |x| ^ (p - 2) * x) =
      betaP p * p * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) *
        (x * Real.cos (p * Real.arctan (x / y)) - y * Real.sin (p * Real.arctan (x / y)))) ∧
    (p * |y| ^ (p - 2) * y =
      betaP p * p * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) *
        (y * Real.cos (p * Real.arctan (x / y)) + x * Real.sin (p * Real.arctan (x / y)))) := by
  have hCp1 : 1 < Cp p := Cp_gt_one hp
  have hxne : x ≠ 0 := by
    intro hx0; rw [hx0, abs_zero, mul_zero] at hseam
    have hy0 : y = 0 := abs_eq_zero.mp hseam
    exact hne.elim (fun h => h hx0) (fun h => h hy0)
  have hyne : y ≠ 0 := by
    intro hy0; rw [hy0, abs_zero] at hseam
    have hx0 : |x| = 0 := by nlinarith [abs_nonneg x]
    exact hxne (abs_eq_zero.mp hx0)
  set γ := Real.pi / (2 * p)
  have hγ := gam_bounds hp
  have hcosγ : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [Real.pi_pos])
  have hCp_eq : Cp p = Real.cos γ / Real.sin γ := by
    unfold Cp; rw [Real.tan_eq_sin_div_cos, inv_div]
  have htanγ : Real.tan γ = (Cp p)⁻¹ := by unfold Cp; rw [inv_inv]
  have hbeta_eq : betaP p = (Real.cos γ) ^ (p - 1) / Real.sin γ := rfl
  have hpg : p * γ = Real.pi / 2 := by dsimp only [γ]; field_simp
  have habs_div : |x / y| = Real.tan γ := by
    rw [abs_div, hseam, htanγ]
    field_simp [(abs_pos.mpr hxne).ne', (by linarith : Cp p ≠ 0)]
  have hrcos : √(x ^ 2 + y ^ 2) * Real.sin γ = |x| := by
    have hsq : x ^ 2 + y ^ 2 = x ^ 2 / (Real.sin γ) ^ 2 := by
      have hy2 : y ^ 2 = (Real.cos γ / Real.sin γ) ^ 2 * x ^ 2 := by
        have := congrArg (· ^ 2) hseam
        rw [sq_abs, mul_pow, sq_abs, hCp_eq] at this
        exact this
      rw [hy2]
      have hsc := Real.sin_sq_add_cos_sq γ
      have h1 : x ^ 2 + (Real.cos γ / Real.sin γ) ^ 2 * x ^ 2 =
          x ^ 2 * (Real.sin γ ^ 2 + Real.cos γ ^ 2) / Real.sin γ ^ 2 := by
        field_simp [hsinγ.ne']
      rw [h1, hsc, mul_one]
    rw [hsq, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs, Real.sqrt_sq hsinγ.le,
      div_mul_cancel₀ _ hsinγ.ne']
  have hrsin : √(x ^ 2 + y ^ 2) * Real.cos γ = |y| := by
    rw [hseam, hCp_eq, ← hrcos]
    field_simp [hsinγ.ne']
  have hrpos : 0 < √(x ^ 2 + y ^ 2) := by
    apply Real.sqrt_pos.mpr; nlinarith [sq_pos_of_ne_zero hxne, sq_nonneg y]
  have hrp2 : (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) = (√(x ^ 2 + y ^ 2)) ^ (p - 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
  have hcos_val : Real.cos (p * Real.arctan (x / y)) = 0 := by
    rw [← cos_mul_arctan_abs_div, ← abs_div, habs_div,
      Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), hpg,
      Real.cos_pi_div_two]
  have hsin_val : Real.sin (p * Real.arctan (x / y)) = if 0 < x / y then 1 else -1 := by
    rcases lt_or_gt_of_ne (div_ne_zero hxne hyne) with hneg | hpos
    · rw [if_neg (not_lt.mpr hneg.le)]
      have hxy : x / y = -Real.tan γ := by
        have := habs_div; rw [abs_of_neg hneg] at this; linarith
      rw [hxy, Real.arctan_neg, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        mul_neg, Real.sin_neg, hpg, Real.sin_pi_div_two]
    · rw [if_pos hpos]
      have hxy : x / y = Real.tan γ := by
        have := habs_div; rw [abs_of_pos hpos] at this; exact this
      rw [hxy, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        hpg, Real.sin_pi_div_two]
  have hsign_y : y * (if 0 < x / y then (1 : ℝ) else -1) =
      if 0 < x then |y| else -|y| := by
    rcases lt_or_gt_of_ne hxne with hx | hx <;> rcases lt_or_gt_of_ne hyne with hy | hy
    · rw [if_pos (div_pos_of_neg_of_neg hx hy), if_neg (not_lt.mpr hx.le), abs_of_neg hy]; ring
    · rw [if_neg (not_lt.mpr (div_neg_of_neg_of_pos hx hy).le), if_neg (not_lt.mpr hx.le),
        abs_of_pos hy]; ring
    · rw [if_neg (not_lt.mpr (div_neg_of_pos_of_neg hx hy).le), if_pos hx, abs_of_neg hy]; ring
    · rw [if_pos (div_pos hx hy), if_pos hx, abs_of_pos hy]; ring
  have hsign_x : x * (if 0 < x / y then (1 : ℝ) else -1) =
      if 0 < y then |x| else -|x| := by
    rcases lt_or_gt_of_ne hxne with hx | hx <;> rcases lt_or_gt_of_ne hyne with hy | hy
    · rw [if_pos (div_pos_of_neg_of_neg hx hy), if_neg (not_lt.mpr hy.le), abs_of_neg hx]; ring
    · rw [if_neg (not_lt.mpr (div_neg_of_neg_of_pos hx hy).le), if_pos hy, abs_of_neg hx]; ring
    · rw [if_neg (not_lt.mpr (div_neg_of_pos_of_neg hx hy).le), if_neg (not_lt.mpr hy.le),
        abs_of_pos hx]; ring
    · rw [if_pos (div_pos hx hy), if_pos hy, abs_of_pos hx]; ring
  have hmag_x : betaP p * (√(x ^ 2 + y ^ 2)) ^ (p - 2) * |y| = (Cp p) ^ p * |x| ^ (p - 1) := by
    rw [hbeta_eq, ← hrsin, ← hrcos, Real.mul_rpow hrpos.le hsinγ.le,
      hCp_eq, Real.div_rpow hcosγ.le hsinγ.le]
    have hc_p : (Real.cos γ) ^ (p - 1) * Real.cos γ = (Real.cos γ) ^ p := by
      rw [← Real.rpow_add_one hcosγ.ne', sub_add_cancel]
    have hs_p : (Real.sin γ) ^ (p - 1) * Real.sin γ = (Real.sin γ) ^ p := by
      rw [← Real.rpow_add_one hsinγ.ne', sub_add_cancel]
    have hr_p : (√(x ^ 2 + y ^ 2)) ^ (p - 2) * √(x ^ 2 + y ^ 2) = (√(x ^ 2 + y ^ 2)) ^ (p - 1) := by
      rw [← Real.rpow_add_one hrpos.ne', show p - 2 + 1 = p - 1 by ring]
    field_simp [hsinγ.ne', (Real.rpow_pos_of_pos hsinγ p).ne']
    calc (Real.cos γ) ^ (p - 1) * (√(x ^ 2 + y ^ 2)) ^ (p - 2) * √(x ^ 2 + y ^ 2) * Real.cos γ *
          (Real.sin γ) ^ p
        = ((Real.cos γ) ^ (p - 1) * Real.cos γ) *
          ((√(x ^ 2 + y ^ 2)) ^ (p - 2) * √(x ^ 2 + y ^ 2)) * (Real.sin γ) ^ p := by ring
      _ = (Real.cos γ) ^ p * (√(x ^ 2 + y ^ 2)) ^ (p - 1) * ((Real.sin γ) ^ (p - 1) * Real.sin γ) := by
          rw [hc_p, hr_p, hs_p]
      _ = Real.sin γ * (Real.cos γ) ^ p * (√(x ^ 2 + y ^ 2)) ^ (p - 1) * (Real.sin γ) ^ (p - 1) := by
          ring
  have hmag_y : betaP p * (√(x ^ 2 + y ^ 2)) ^ (p - 2) * |x| = |y| ^ (p - 1) := by
    rw [hbeta_eq, ← hrcos, ← hrsin, Real.mul_rpow hrpos.le hcosγ.le]
    have hr_p : (√(x ^ 2 + y ^ 2)) ^ (p - 2) * √(x ^ 2 + y ^ 2) = (√(x ^ 2 + y ^ 2)) ^ (p - 1) := by
      rw [← Real.rpow_add_one hrpos.ne', show p - 2 + 1 = p - 1 by ring]
    field_simp [hsinγ.ne']
    exact hr_p
  have hx_pow : (|x| ^ (p - 2)) * x = (if 0 < x then |x| ^ (p - 1) else -(|x| ^ (p - 1))) := by
    have hp1 : |x| ^ (p - 2) * |x| = |x| ^ (p - 1) := by
      rw [← Real.rpow_add_one (abs_pos.mpr hxne).ne', show p - 2 + 1 = p - 1 by ring]
    rcases lt_or_gt_of_ne hxne with hx | hx
    · rw [if_neg (not_lt.mpr hx.le), ← hp1, abs_of_neg hx]; ring
    · rw [if_pos hx, ← hp1, abs_of_pos hx]
  have hy_pow : (|y| ^ (p - 2)) * y = (if 0 < y then |y| ^ (p - 1) else -(|y| ^ (p - 1))) := by
    have hp1 : |y| ^ (p - 2) * |y| = |y| ^ (p - 1) := by
      rw [← Real.rpow_add_one (abs_pos.mpr hyne).ne', show p - 2 + 1 = p - 1 by ring]
    rcases lt_or_gt_of_ne hyne with hy | hy
    · rw [if_neg (not_lt.mpr hy.le), ← hp1, abs_of_neg hy]; ring
    · rw [if_pos hy, ← hp1, abs_of_pos hy]
  constructor
  · constructor
    · rw [hseam, Real.mul_rpow (by linarith) (abs_nonneg x), sub_self]
    · rw [hcos_val, mul_zero, mul_zero]
  · constructor
    · rw [hcos_val, mul_zero, zero_sub, hsin_val, hsign_y, hrp2,
        show p * (Cp p) ^ p * |x| ^ (p - 2) * x = p * (Cp p) ^ p * ((|x| ^ (p - 2)) * x) by ring,
        hx_pow]
      split_ifs
      · linear_combination p * hmag_x
      · linear_combination -p * hmag_x
    · rw [hcos_val, mul_zero, zero_add, hsin_val, hsign_x, hrp2,
        show p * |y| ^ (p - 2) * y = p * ((|y| ^ (p - 2)) * y) by ring, hy_pow]
      split_ifs
      · linear_combination -p * hmag_y
      · linear_combination p * hmag_y

/-- Rotated line coordinates w(x, y) = (x cos θ - y sin θ, x sin θ + y cos θ). -/
noncomputable def rot1 (θ x y : ℝ) : ℝ := x * Real.cos θ - y * Real.sin θ
noncomputable def rot2 (θ x y : ℝ) : ℝ := x * Real.sin θ + y * Real.cos θ

lemma rot_sq_add (θ x y : ℝ) : (rot1 θ x y) ^ 2 + (rot2 θ x y) ^ 2 = x ^ 2 + y ^ 2 := by
  unfold rot1 rot2
  have hsc := Real.sin_sq_add_cos_sq θ
  linear_combination (x ^ 2 + y ^ 2) * hsc

/-- Along any rotated line y ↦ rot θ x y with x != 0, the at-most-2 points where |w2| = Cp |w1|. -/
noncomputable def seamFinset (p θ x : ℝ) : Finset ℝ :=
  {x * (Cp p * Real.cos θ - Real.sin θ) / (Real.cos θ + Cp p * Real.sin θ),
   x * (-Cp p * Real.cos θ - Real.sin θ) / (Real.cos θ - Cp p * Real.sin θ)}

lemma not_seam_of_notMem {p θ x y : ℝ} (hx : x ≠ 0) (hy : y ∉ seamFinset p θ x) :
    |rot2 θ x y| ≠ Cp p * |rot1 θ x y| := by
  intro heq
  have hlin : ∀ c : ℝ, rot2 θ x y = c * rot1 θ x y →
      y = x * (c * Real.cos θ - Real.sin θ) / (Real.cos θ + c * Real.sin θ) := by
    intro c hc
    unfold rot1 rot2 at hc
    have hcoeff : (Real.cos θ + c * Real.sin θ) * y = x * (c * Real.cos θ - Real.sin θ) := by
      linarith
    have hne : Real.cos θ + c * Real.sin θ ≠ 0 := by
      intro hz
      have hsq : (Real.cos θ + c * Real.sin θ) ^ 2 + (c * Real.cos θ - Real.sin θ) ^ 2 =
          1 + c ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        linear_combination (1 + c ^ 2) * hsc
      rw [hz, zero_mul] at hcoeff
      have h2 : c * Real.cos θ - Real.sin θ = 0 := (mul_eq_zero.mp hcoeff.symm).resolve_left hx
      rw [hz, h2] at hsq
      nlinarith [sq_nonneg c]
    exact eq_div_of_mul_eq hne (by linarith)
  have hpm : rot2 θ x y = Cp p * rot1 θ x y ∨ rot2 θ x y = (-Cp p) * rot1 θ x y := by
    rcases abs_cases (rot2 θ x y) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (rot1 θ x y) with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; rw [h1, h2] at heq; linarith
    · right; rw [h1, h2] at heq; linarith
    · right; rw [h1, h2] at heq; linarith
    · left; rw [h1, h2] at heq; linarith
  rcases hpm with h1 | h2
  · exact hy (by unfold seamFinset; simp [hlin (Cp p) h1])
  · exact hy (by
      unfold seamFinset
      rw [Finset.mem_insert, Finset.mem_singleton]
      right
      rw [hlin (-Cp p) h2]
      ring)

/-- Core rotated-line IBP theorem for ANY smooth/piecewise-C^2 p-homogeneous triple (V, Vx, Vy, lapV).
Used uniformly for |x|^p, |y|^p, and Up p! -/
theorem integral_Qfun_line_of_piecewise {p δ R : ℝ} (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    {V Vx Vy lapV : ℝ → ℝ → ℝ}
    (hV_hom : ∀ r > 0, ∀ x y, V (r * x) (r * y) = r ^ p * V x y)
    (hEuler : ∀ x y, x ≠ 0 ∨ y ≠ 0 → x * Vx x y + y * Vy x y = p * V x y)
    (hV_cont : ContinuousOn (fun z : ℝ × ℝ => V z.1 z.2) {z | z ≠ 0})
    (hVx_cont : ContinuousOn (fun z : ℝ × ℝ => Vx z.1 z.2) {z | z ≠ 0})
    (hVy_cont : ContinuousOn (fun z : ℝ × ℝ => Vy z.1 z.2) {z | z ≠ 0})
    (hlap_meas : ∀ θ x, x ≠ 0 →
      IntervalIntegrable (fun y => lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y))
        volume (-(2 * R)) (2 * R))
    (hpiece : ∀ θ x, x ≠ 0 → ∃ S : Finset ℝ, ∀ y, y ∉ S →
      ∃ Vxx Vxy Vyy : ℝ,
        HasDerivAt (fun t => Vx (rot1 θ x t) (rot2 θ x t))
          (-Real.sin θ * Vxx + Real.cos θ * Vxy) y ∧
        HasDerivAt (fun t => Vy (rot1 θ x t) (rot2 θ x t))
          (-Real.sin θ * Vxy + Real.cos θ * Vyy) y ∧
        rot1 θ x y * Vxx + rot2 θ x y * Vxy = (p - 1) * Vx (rot1 θ x y) (rot2 θ x y) ∧
        rot1 θ x y * Vxy + rot2 θ x y * Vyy = (p - 1) * Vy (rot1 θ x y) (rot2 θ x y) ∧
        Vxx + Vyy = lapV (rot1 θ x y) (rot2 θ x y))
    (θ x : ℝ) (hx : x ≠ 0) :
    ∫ y : ℝ, Qfun p δ R V (rot1 θ x y) (rot2 θ x y) =
      x ^ 2 * ∫ y : ℝ, lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y) := by
  have hR : 0 < R := by linarith
  have hw_ne : ∀ y : ℝ, (rot1 θ x y, rot2 θ x y) ≠ (0 : ℝ × ℝ) := by
    intro y heq
    have h1 : rot1 θ x y = 0 := congrArg Prod.fst heq
    have h2' : rot2 θ x y = 0 := congrArg Prod.snd heq
    have hsq := rot_sq_add θ x y
    rw [h1, h2'] at hsq
    nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
  have hr_pos : ∀ y : ℝ, 0 < √((rot1 θ x y) ^ 2 + (rot2 θ x y) ^ 2) := by
    intro y; rw [rot_sq_add]
    exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y])
  -- Both Qfun and lapFun vanish for |y| >= 2R because r >= |y| >= 2R!
  have hQ_supp : ∀ y : ℝ, 2 * R ≤ |y| → Qfun p δ R V (rot1 θ x y) (rot2 θ x y) = 0 := by
    intro y hy
    have hrge : 2 * R ≤ √((rot1 θ x y) ^ 2 + (rot2 θ x y) ^ 2) := by
      rw [rot_sq_add]
      calc 2 * R ≤ |y| := hy
        _ = √(y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
        _ ≤ √(x ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    unfold Qfun
    dsimp only
    rw [radCutoff_eq_zero_of_ge hR hrge,
      radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inr hrge)),
      radCutoff''_eq_zero_of_mem hδ hR (Or.inr (Or.inr hrge))]
    ring
  have hL_supp : ∀ y : ℝ, 2 * R ≤ |y| → lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y) = 0 := by
    intro y hy
    have hrge : 2 * R ≤ √((rot1 θ x y) ^ 2 + (rot2 θ x y) ^ 2) := by
      rw [rot_sq_add]
      calc 2 * R ≤ |y| := hy
        _ = √(y ^ 2) := (Real.sqrt_sq_eq_abs y).symm
        _ ≤ √(x ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    unfold lapFun
    dsimp only
    rw [if_neg (hr_pos y).ne', radCutoff_eq_zero_of_ge hR hrge,
      radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inr hrge)),
      radCutoff''_eq_zero_of_mem hδ hR (Or.inr (Or.inr hrge))]
    ring
  -- Reduce integrals over R to [-(2R), 2R]
  have hred : ∀ F : ℝ → ℝ, (∀ y, 2 * R ≤ |y| → F y = 0) →
      ∫ y : ℝ, F y = ∫ y in (-(2 * R))..(2 * R), F y := by
    intro F hF
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    congr 1; ext y
    by_cases h1 : -(2 * R) < y ∧ y ≤ 2 * R
    · simp [Set.indicator, h1.1, h1.2]
    · simp only [Set.indicator, Set.mem_Ioc, h1, if_false]
      apply hF
      rw [le_abs]
      by_cases hlt : -(2 * R) < y
      · left; push Not at h1; linarith [h1 hlt]
      · right; linarith
  rw [hred _ hQ_supp, hred _ hL_supp]
  -- Define K(y) = (2xy cos θ - (y^2 - x^2) sin θ) * fx(w) + (2xy sin θ + (y^2 - x^2) cos θ) * fy(w)
  let rfun : ℝ → ℝ := fun y => √(x ^ 2 + y ^ 2)
  let fx : ℝ → ℝ := fun y =>
    radCutoff δ R (rfun y) * Vx (rot1 θ x y) (rot2 θ x y) +
      (radCutoff' δ R (rfun y) / rfun y) * rot1 θ x y * V (rot1 θ x y) (rot2 θ x y)
  let fy : ℝ → ℝ := fun y =>
    radCutoff δ R (rfun y) * Vy (rot1 θ x y) (rot2 θ x y) +
      (radCutoff' δ R (rfun y) / rfun y) * rot2 θ x y * V (rot1 θ x y) (rot2 θ x y)
  let K : ℝ → ℝ := fun y =>
    (2 * x * y * Real.cos θ - (y ^ 2 - x ^ 2) * Real.sin θ) * fx y +
    (2 * x * y * Real.sin θ + (y ^ 2 - x ^ 2) * Real.cos θ) * fy y
  -- Continuity of K and Qfun on R
  have hrot_cont : Continuous (fun y : ℝ => (rot1 θ x y, rot2 θ x y)) := by
    unfold rot1 rot2; fun_prop
  have hrfun_cont : Continuous rfun := by dsimp only [rfun]; fun_prop
  have hrfun_pos : ∀ y, 0 < rfun y := fun y => by
    dsimp only [rfun]; exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y])
  have hc0 : Continuous (radCutoff δ R) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff hδ hR t).continuousAt
  have hc1 : Continuous (radCutoff' δ R) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff' hδ hR t).continuousAt
  have hc2 : Continuous (radCutoff'' δ R) := continuous_radCutoff''
  have hV_c : Continuous (fun y => V (rot1 θ x y) (rot2 θ x y)) :=
    hV_cont.comp_continuous hrot_cont hw_ne
  have hVx_c : Continuous (fun y => Vx (rot1 θ x y) (rot2 θ x y)) :=
    hVx_cont.comp_continuous hrot_cont hw_ne
  have hVy_c : Continuous (fun y => Vy (rot1 θ x y) (rot2 θ x y)) :=
    hVy_cont.comp_continuous hrot_cont hw_ne
  have hfx_c : Continuous fx := by
    dsimp only [fx]
    refine ((hc0.comp hrfun_cont).mul hVx_c).add ?_
    refine (((hc1.comp hrfun_cont).div hrfun_cont (fun y => (hrfun_pos y).ne')).mul ?_).mul hV_c
    unfold rot1; fun_prop
  have hfy_c : Continuous fy := by
    dsimp only [fy]
    refine ((hc0.comp hrfun_cont).mul hVy_c).add ?_
    refine (((hc1.comp hrfun_cont).div hrfun_cont (fun y => (hrfun_pos y).ne')).mul ?_).mul hV_c
    unfold rot2; fun_prop
  have hK_cont : Continuous K := by
    dsimp only [K]; fun_prop
  have hQ_cont : Continuous (fun y => Qfun p δ R V (rot1 θ x y) (rot2 θ x y)) := by
    have heq : (fun y => Qfun p δ R V (rot1 θ x y) (rot2 θ x y)) =
        fun y => (p * (p + 1) * radCutoff δ R (rfun y) +
          (2 * p + 2) * rfun y * radCutoff' δ R (rfun y) +
          (rfun y) ^ 2 * radCutoff'' δ R (rfun y)) * V (rot1 θ x y) (rot2 θ x y) := by
      ext y; unfold Qfun; rw [rot_sq_add]
    rw [heq]
    exact (((continuous_const.mul (hc0.comp hrfun_cont)).add
      ((continuous_const.mul hrfun_cont).mul (hc1.comp hrfun_cont))).add
      ((hrfun_cont.pow 2).mul (hc2.comp hrfun_cont))).mul hV_c
  -- Derivative of K outside S
  obtain ⟨S, hS⟩ := hpiece θ x hx
  have hK_deriv : ∀ y, y ∉ S →
      HasDerivAt K (Qfun p δ R V (rot1 θ x y) (rot2 θ x y) -
        x ^ 2 * lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y)) y := by
    intro y hyS
    obtain ⟨Vxx, Vxy, Vyy, hdVx, hdVy, hE1, hE2, hLap⟩ := hS y hyS
    set r := rfun y
    have hr : 0 < r := hrfun_pos y
    set w1 := rot1 θ x y
    set w2 := rot2 θ x y
    have hw_sq : w1 ^ 2 + w2 ^ 2 = r ^ 2 := by
      dsimp only [w1, w2, r, rfun]; rw [rot_sq_add, Real.sq_sqrt (by positivity)]
    have hw_ne' : w1 ≠ 0 ∨ w2 ≠ 0 := by
      by_contra h; push Not at h
      have := hw_sq; rw [h.1, h.2] at this; nlinarith [sq_pos_of_pos hr]
    have hE0 := hEuler w1 w2 hw_ne'
    -- Derivative of V along the rotated line via Euler + Vxx, Vxy, Vyy?
    -- Wait: along the line, d/dy (V (w1 y) (w2 y)) = -sin θ * Vx + cos θ * Vy!
    -- Wait: we deduce d/dy(p * V) = d/dy(w1 * Vx + w2 * Vy) directly from hEuler, hdVx, hdVy!
    have hd_w1 : HasDerivAt (fun t => rot1 θ x t) (-Real.sin θ) y := by
      unfold rot1
      exact (((hasDerivAt_id y).mul_const (Real.sin θ)).const_sub (x * Real.cos θ)).congr_deriv (by ring)
    have hd_w2 : HasDerivAt (fun t => rot2 θ x t) (Real.cos θ) y := by
      unfold rot2
      exact (((hasDerivAt_id y).mul_const (Real.cos θ)).const_add (x * Real.sin θ)).congr_deriv (by ring)
    have hdV : HasDerivAt (fun t => V (rot1 θ x t) (rot2 θ x t))
        (-Real.sin θ * Vx w1 w2 + Real.cos θ * Vy w1 w2) y := by
      have hprod1 := hd_w1.mul hdVx
      have hprod2 := hd_w2.mul hdVy
      have hsum := hprod1.add hprod2
      have hEq : (fun t => V (rot1 θ x t) (rot2 θ x t)) =
          fun t => (rot1 θ x t * Vx (rot1 θ x t) (rot2 θ x t) +
            rot2 θ x t * Vy (rot1 θ x t) (rot2 θ x t)) / p := by
        ext t
        have hne_t : rot1 θ x t ≠ 0 ∨ rot2 θ x t ≠ 0 := by
          have := hw_ne t
          by_contra h; push Not at h; exact this (Prod.ext h.1 h.2)
        rw [hEuler _ _ hne_t, mul_div_cancel_left₀ _ (by linarith : p ≠ 0)]
      rw [hEq]
      refine (hsum.div_const p).congr_deriv ?_
      have : (-Real.sin θ * Vx w1 w2 + w1 * (-Real.sin θ * Vxx + Real.cos θ * Vxy) +
          (Real.cos θ * Vy w1 w2 + w2 * (-Real.sin θ * Vxy + Real.cos θ * Vyy))) =
          p * (-Real.sin θ * Vx w1 w2 + Real.cos θ * Vy w1 w2) := by
        linear_combination -Real.sin θ * hE1 + Real.cos θ * hE2
      rw [this, mul_div_cancel_left₀ _ (by linarith : p ≠ 0)]
    have hdr : HasDerivAt rfun (y / r) y := by
      have h1 : HasDerivAt (fun t => x ^ 2 + t ^ 2) (2 * y) y :=
        ((hasDerivAt_pow 2 y).const_add (x ^ 2)).congr_deriv (by ring)
      refine (h1.sqrt (by nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y])).congr_deriv ?_
      dsimp only [r, rfun]; field_simp [hr.ne']
    have hd_eta : HasDerivAt (fun t => radCutoff δ R (rfun t)) (radCutoff' δ R r * (y / r)) y := by
      change HasDerivAt (radCutoff δ R ∘ rfun) _ y
      exact (hasDerivAt_radCutoff hδ hR r).comp y hdr
    have hd_eta' : HasDerivAt (fun t => radCutoff' δ R (rfun t)) (radCutoff'' δ R r * (y / r)) y := by
      change HasDerivAt (radCutoff' δ R ∘ rfun) _ y
      exact (hasDerivAt_radCutoff' hδ hR r).comp y hdr
    have hd_eta'_div_r : HasDerivAt (fun t => radCutoff' δ R (rfun t) / rfun t)
        ((radCutoff'' δ R r * r - radCutoff' δ R r) * y / r ^ 3) y := by
      refine (hd_eta'.div hdr hr.ne').congr_deriv ?_
      change (radCutoff'' δ R r * (y / r) * r - radCutoff' δ R r * (y / r)) / r ^ 2 = _
      field_simp [hr.ne']
    have hfx_d : HasDerivAt fx
        ((radCutoff' δ R r * (y / r)) * Vx w1 w2 +
          radCutoff δ R r * (-Real.sin θ * Vxx + Real.cos θ * Vxy) +
          (((radCutoff'' δ R r * r - radCutoff' δ R r) * y / r ^ 3) * w1 +
            (radCutoff' δ R r / r) * (-Real.sin θ)) * V w1 w2 +
          ((radCutoff' δ R r / r) * w1) * (-Real.sin θ * Vx w1 w2 + Real.cos θ * Vy w1 w2)) y := by
      refine ((hd_eta.mul hdVx).add ((hd_eta'_div_r.mul hd_w1).mul hdV)).congr_deriv ?_
      dsimp only [Pi.mul_apply]; change _ = _; dsimp only [r, w1, w2]; ring
    have hfy_d : HasDerivAt fy
        ((radCutoff' δ R r * (y / r)) * Vy w1 w2 +
          radCutoff δ R r * (-Real.sin θ * Vxy + Real.cos θ * Vyy) +
          (((radCutoff'' δ R r * r - radCutoff' δ R r) * y / r ^ 3) * w2 +
            (radCutoff' δ R r / r) * (Real.cos θ)) * V w1 w2 +
          ((radCutoff' δ R r / r) * w2) * (-Real.sin θ * Vx w1 w2 + Real.cos θ * Vy w1 w2)) y := by
      refine ((hd_eta.mul hdVy).add ((hd_eta'_div_r.mul hd_w2).mul hdV)).congr_deriv ?_
      dsimp only [Pi.mul_apply]; change _ = _; dsimp only [r, w1, w2]; ring
    have hcA : HasDerivAt (fun t => 2 * x * t * Real.cos θ - (t ^ 2 - x ^ 2) * Real.sin θ)
        (2 * w1) y := by
      have h1 : HasDerivAt (fun t => 2 * x * t * Real.cos θ) (2 * x * Real.cos θ) y :=
        (((hasDerivAt_id y).const_mul (2 * x)).mul_const (Real.cos θ)).congr_deriv (by ring)
      have h2' : HasDerivAt (fun t => (t ^ 2 - x ^ 2) * Real.sin θ) (2 * y * Real.sin θ) y :=
        (((hasDerivAt_pow 2 y).sub_const (x ^ 2)).mul_const (Real.sin θ)).congr_deriv (by ring)
      exact (h1.sub h2').congr_deriv (by dsimp only [w1, rot1]; ring)
    have hcB : HasDerivAt (fun t => 2 * x * t * Real.sin θ + (t ^ 2 - x ^ 2) * Real.cos θ)
        (2 * w2) y := by
      have h1 : HasDerivAt (fun t => 2 * x * t * Real.sin θ) (2 * x * Real.sin θ) y :=
        (((hasDerivAt_id y).const_mul (2 * x)).mul_const (Real.sin θ)).congr_deriv (by ring)
      have h2' : HasDerivAt (fun t => (t ^ 2 - x ^ 2) * Real.cos θ) (2 * y * Real.cos θ) y :=
        (((hasDerivAt_pow 2 y).sub_const (x ^ 2)).mul_const (Real.cos θ)).congr_deriv (by ring)
      exact (h1.add h2').congr_deriv (by dsimp only [w2, rot2]; ring)
    refine ((hcA.mul hfx_d).add (hcB.mul hfy_d)).congr_deriv ?_
    unfold Qfun lapFun
    have hr_eq : √(w1 ^ 2 + w2 ^ 2) = r := by dsimp only [w1, w2, r, rfun]; rw [rot_sq_add]
    rw [hr_eq, if_neg hr.ne']
    set e0 := radCutoff δ R r
    set e1 := radCutoff' δ R r
    set e2 := radCutoff'' δ R r
    set vx := Vx w1 w2
    set vy := Vy w1 w2
    set v := V w1 w2
    have hsc := Real.sin_sq_add_cos_sq θ
    have hry : x ^ 2 + y ^ 2 = r ^ 2 := by
      dsimp only [r, rfun]; exact (Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2)).symm
    have hA_w : 2 * x * y * Real.cos θ - (y ^ 2 - x ^ 2) * Real.sin θ = w1 * y + w2 * x := by
      dsimp only [w1, w2, rot1, rot2]; ring
    have hB_w : 2 * x * y * Real.sin θ + (y ^ 2 - x ^ 2) * Real.cos θ = w2 * y - w1 * x := by
      dsimp only [w1, w2, rot1, rot2]; ring
    have hs_w : r ^ 2 * (-Real.sin θ) = y * w1 - x * w2 := by
      dsimp only [w1, w2, rot1, rot2]; linear_combination Real.sin θ * hry
    have hc_w : r ^ 2 * Real.cos θ = y * w2 + x * w1 := by
      dsimp only [w1, w2, rot1, rot2]; linear_combination -Real.cos θ * hry
    have hcoeff1 : (w1 * y + w2 * x) * (-Real.sin θ) = w1 ^ 2 - x ^ 2 := by
      rw [← hA_w]; dsimp only [w1, rot1]; linear_combination -x ^ 2 * hsc
    have hcoeff2 : (w2 * y - w1 * x) * Real.cos θ = w2 ^ 2 - x ^ 2 := by
      rw [← hB_w]; dsimp only [w2, rot2]; linear_combination -x ^ 2 * hsc
    have hcoeff12 : (w1 * y + w2 * x) * Real.cos θ + (w2 * y - w1 * x) * (-Real.sin θ) =
        2 * w1 * w2 := by
      rw [← hA_w, ← hB_w]; dsimp only [w1, w2, rot1, rot2]; ring
    have hcoeff_sc : (w1 * y + w2 * x) * (-Real.sin θ) + (w2 * y - w1 * x) * Real.cos θ =
        y ^ 2 - x ^ 2 := by
      linear_combination hcoeff1 + hcoeff2 + hw_sq - hry
    have h1 : (w1 * y + w2 * x) * w1 + (w2 * y - w1 * x) * w2 = r ^ 2 * y := by
      linear_combination y * hw_sq
    have he0 : 2 * w1 * vx + 2 * w2 * vy +
        (w1 * y + w2 * x) * (-Real.sin θ * Vxx + Real.cos θ * Vxy) +
        (w2 * y - w1 * x) * (-Real.sin θ * Vxy + Real.cos θ * Vyy) =
        p * (p + 1) * v - x ^ 2 * lapV w1 w2 := by
      linear_combination Vxx * hcoeff1 + Vyy * hcoeff2 + Vxy * hcoeff12 +
        w1 * hE1 + w2 * hE2 + (p + 1) * hE0 - x ^ 2 * hLap
    have he1_v : (w1 * y + w2 * x) * (y / r * vx + w1 / r * (-Real.sin θ * vx + Real.cos θ * vy)) +
        (w2 * y - w1 * x) * (y / r * vy + w2 / r * (-Real.sin θ * vx + Real.cos θ * vy)) =
        2 * p * y ^ 2 / r * v := by
      have hmid : (w1 * y + w2 * x) * (w1 / r) + (w2 * y - w1 * x) * (w2 / r) = r * y := by
        field_simp [hr.ne']; linear_combination y * hw_sq
      have hstep : (w1 * y + w2 * x) * (y / r * vx + w1 / r * (-Real.sin θ * vx + Real.cos θ * vy)) +
          (w2 * y - w1 * x) * (y / r * vy + w2 / r * (-Real.sin θ * vx + Real.cos θ * vy)) =
          (y / r) * ((w1 * y + w2 * x) * vx + (w2 * y - w1 * x) * vy +
            r ^ 2 * (-Real.sin θ) * vx + r ^ 2 * Real.cos θ * vy) := by
        have : ((w1 * y + w2 * x) * (w1 / r) + (w2 * y - w1 * x) * (w2 / r)) *
            (-Real.sin θ * vx + Real.cos θ * vy) =
            (y / r) * (r ^ 2 * (-Real.sin θ) * vx + r ^ 2 * Real.cos θ * vy) := by
          rw [hmid]; field_simp [hr.ne']
        linear_combination this
      rw [hstep, hs_w, hc_w]
      field_simp [hr.ne']
      linear_combination 2 * y ^ 2 * hE0
    have he1_c : 2 * w1 * (w1 / r) + 2 * w2 * (w2 / r) +
        (w1 * y + w2 * x) * (-y / r ^ 3 * w1 + (-Real.sin θ) / r) +
        (w2 * y - w1 * x) * (-y / r ^ 3 * w2 + Real.cos θ / r) =
        2 * r - x ^ 2 / r := by
      have : (w1 * y + w2 * x) * (-y / r ^ 3 * w1) + (w2 * y - w1 * x) * (-y / r ^ 3 * w2) =
          -(y ^ 2 / r) := by
        field_simp [hr.ne']; linear_combination -y * h1
      have hsc2 : (w1 * y + w2 * x) * ((-Real.sin θ) / r) + (w2 * y - w1 * x) * (Real.cos θ / r) =
          (y ^ 2 - x ^ 2) / r := by
        field_simp [hr.ne']; linear_combination hcoeff_sc
      have h2w : 2 * w1 * (w1 / r) + 2 * w2 * (w2 / r) = 2 * r := by
        field_simp [hr.ne']; linear_combination hw_sq
      linear_combination this + hsc2 + h2w
    have he2 : ((w1 * y + w2 * x) * (r * y / r ^ 3 * w1) +
        (w2 * y - w1 * x) * (r * y / r ^ 3 * w2)) * v = (r ^ 2 - x ^ 2) * v := by
      field_simp [hr.ne']
      linear_combination v * y * h1 + v * r ^ 2 * hry
    have he1_tot : e1 * (2 * p * y ^ 2 / r * v + (2 * r - x ^ 2 / r) * v) =
        ((2 * p + 2) * r * e1 - x ^ 2 * ((2 * p + 1) / r * e1)) * v := by
      field_simp [hr.ne']
      linear_combination 2 * p * e1 * v * hry
    have hsplit_lhs :
        2 * w1 * (e0 * vx + e1 / r * w1 * v) +
        (w1 * y + w2 * x) *
          (e1 * (y / r) * vx + e0 * (-Real.sin θ * Vxx + Real.cos θ * Vxy) +
            ((e2 * r - e1) * y / r ^ 3 * w1 + e1 / r * -Real.sin θ) * v +
            e1 / r * w1 * (-Real.sin θ * vx + Real.cos θ * vy)) +
        (2 * w2 * (e0 * vy + e1 / r * w2 * v) +
          (w2 * y - w1 * x) *
            (e1 * (y / r) * vy + e0 * (-Real.sin θ * Vxy + Real.cos θ * Vyy) +
              ((e2 * r - e1) * y / r ^ 3 * w2 + e1 / r * Real.cos θ) * v +
              e1 / r * w2 * (-Real.sin θ * vx + Real.cos θ * vy))) =
        e0 * (2 * w1 * vx + 2 * w2 * vy +
          (w1 * y + w2 * x) * (-Real.sin θ * Vxx + Real.cos θ * Vxy) +
          (w2 * y - w1 * x) * (-Real.sin θ * Vxy + Real.cos θ * Vyy)) +
        e1 * (((w1 * y + w2 * x) * (y / r * vx + w1 / r * (-Real.sin θ * vx + Real.cos θ * vy)) +
          (w2 * y - w1 * x) * (y / r * vy + w2 / r * (-Real.sin θ * vx + Real.cos θ * vy))) +
          (2 * w1 * (w1 / r) + 2 * w2 * (w2 / r) +
            (w1 * y + w2 * x) * (-y / r ^ 3 * w1 + (-Real.sin θ) / r) +
            (w2 * y - w1 * x) * (-y / r ^ 3 * w2 + Real.cos θ / r)) * v) +
        e2 * (((w1 * y + w2 * x) * (r * y / r ^ 3 * w1) +
          (w2 * y - w1 * x) * (r * y / r ^ 3 * w2)) * v) := by
      ring
    rw [hA_w, hB_w]
    change 2 * w1 * (e0 * vx + e1 / r * w1 * v) +
        (w1 * y + w2 * x) *
          (e1 * (y / r) * vx + e0 * (-Real.sin θ * Vxx + Real.cos θ * Vxy) +
            ((e2 * r - e1) * y / r ^ 3 * w1 + e1 / r * -Real.sin θ) * v +
            e1 / r * w1 * (-Real.sin θ * vx + Real.cos θ * vy)) +
        (2 * w2 * (e0 * vy + e1 / r * w2 * v) +
          (w2 * y - w1 * x) *
            (e1 * (y / r) * vy + e0 * (-Real.sin θ * Vxy + Real.cos θ * Vyy) +
              ((e2 * r - e1) * y / r ^ 3 * w2 + e1 / r * Real.cos θ) * v +
              e1 / r * w2 * (-Real.sin θ * vx + Real.cos θ * vy))) =
      (p * (p + 1) * e0 + (2 * p + 2) * r * e1 + r ^ 2 * e2) * v -
        x ^ 2 * (e0 * lapV w1 w2 + (e2 + (2 * p + 1) / r * e1) * v)
    rw [hsplit_lhs, he0, he1_v, he1_c, he2, he1_tot]
    ring
  have hK_zero_left : K (-(2 * R)) = 0 := by
    have hrge : 2 * R ≤ rfun (-(2 * R)) := by
      dsimp only [rfun]
      calc 2 * R = √((-(2 * R)) ^ 2) := by rw [neg_sq, Real.sqrt_sq (by linarith)]
        _ ≤ √(x ^ 2 + (-(2 * R)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    dsimp only [K, fx, fy]
    rw [radCutoff_eq_zero_of_ge hR hrge, radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inr hrge))]
    ring
  have hK_zero_right : K (2 * R) = 0 := by
    have hrge : 2 * R ≤ rfun (2 * R) := by
      dsimp only [rfun]
      calc 2 * R = √((2 * R) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ √(x ^ 2 + (2 * R) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
    dsimp only [K, fx, fy]
    rw [radCutoff_eq_zero_of_ge hR hrge, radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inr hrge))]
    ring
  have hint_Q : IntervalIntegrable (fun y => Qfun p δ R V (rot1 θ x y) (rot2 θ x y))
      volume (-(2 * R)) (2 * R) := hQ_cont.intervalIntegrable _ _
  have hint_L : IntervalIntegrable (fun y => lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y))
      volume (-(2 * R)) (2 * R) := hlap_meas θ x hx
  have hFTC := integral_eq_sub_of_hasDerivAt_except_finset (by linarith : -(2 * R) ≤ 2 * R)
    S hK_cont.continuousOn (fun y _ hyS => hK_deriv y hyS)
    (hint_Q.sub (hint_L.const_mul (x ^ 2)))
  rw [hK_zero_right, hK_zero_left, sub_self,
    intervalIntegral.integral_sub hint_Q (hint_L.const_mul (x ^ 2)),
    intervalIntegral.integral_const_mul] at hFTC
  linarith

/-! ### Part 5: Instantiations for |x|^p, |y|^p, and Up p -/

theorem integral_Qfun_line_absX {p δ R : ℝ} (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    (θ x : ℝ) (hx : x ≠ 0) :
    ∫ y : ℝ, Qfun p δ R (fun u _ => |u| ^ p) (rot1 θ x y) (rot2 θ x y) =
      x ^ 2 * ∫ y : ℝ, lapFun p δ R (fun u _ => |u| ^ p)
        (fun u _ => p * (p - 1) * |u| ^ (p - 2)) (rot1 θ x y) (rot2 θ x y) := by
  have hR : 0 < R := by linarith
  have hc0 : Continuous (radCutoff δ R) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff hδ hR t).continuousAt
  have hc1 : Continuous (radCutoff' δ R) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff' hδ hR t).continuousAt
  have hc2 : Continuous (radCutoff'' δ R) := continuous_radCutoff''
  refine integral_Qfun_line_of_piecewise hp hδ h2
    (Vx := fun u _ => p * |u| ^ (p - 2) * u) (Vy := fun _ _ => 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ θ x hx
  · intro r hr u _
    rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg u)]
  · intro u _ _
    simp only [mul_zero, add_zero]
    by_cases hu : u = 0
    · subst hu; simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have h1 : |u| ^ (p - 2) * u ^ 2 = |u| ^ p := by
        rw [← sq_abs, ← Real.rpow_natCast |u| 2, ← Real.rpow_add (abs_pos.mpr hu)]
        congr 1; norm_num
      linear_combination p * h1
  · exact ((continuous_abs.comp continuous_fst).rpow_const (fun _ => Or.inr (by linarith))).continuousOn
  · exact ((continuous_const.mul ((continuous_abs.comp continuous_fst).rpow_const
      (fun _ => Or.inr (by linarith)))).mul continuous_fst).continuousOn
  · exact continuousOn_const
  · intro θ' x' hx'
    have hrpos : ∀ y, 0 < √((rot1 θ' x' y) ^ 2 + (rot2 θ' x' y) ^ 2) := fun y => by
      rw [rot_sq_add]; exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx', sq_nonneg y])
    have heq : (fun y => lapFun p δ R (fun u _ => |u| ^ p)
          (fun u _ => p * (p - 1) * |u| ^ (p - 2)) (rot1 θ' x' y) (rot2 θ' x' y)) =
        fun y => radCutoff δ R (√(x' ^ 2 + y ^ 2)) * (p * (p - 1) * |rot1 θ' x' y| ^ (p - 2)) +
          (radCutoff'' δ R (√(x' ^ 2 + y ^ 2)) +
            (2 * p + 1) / √(x' ^ 2 + y ^ 2) * radCutoff' δ R (√(x' ^ 2 + y ^ 2))) *
            |rot1 θ' x' y| ^ p := by
      ext y; unfold lapFun; rw [if_neg (hrpos y).ne', rot_sq_add]
    rw [heq]
    have hcont : Continuous (fun y =>
        radCutoff δ R (√(x' ^ 2 + y ^ 2)) * (p * (p - 1) * |rot1 θ' x' y| ^ (p - 2)) +
          (radCutoff'' δ R (√(x' ^ 2 + y ^ 2)) +
            (2 * p + 1) / √(x' ^ 2 + y ^ 2) * radCutoff' δ R (√(x' ^ 2 + y ^ 2))) *
            |rot1 θ' x' y| ^ p) := by
      have hsq_pos : ∀ y, √(x' ^ 2 + y ^ 2) ≠ 0 := fun y =>
        (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx', sq_nonneg y])).ne'
      have hr1 : Continuous (fun y => rot1 θ' x' y) := by unfold rot1; fun_prop
      have hpow1 : Continuous (fun y => |rot1 θ' x' y| ^ (p - 2)) :=
        (continuous_abs.comp hr1).rpow_const (fun _ => Or.inr (by linarith))
      have hpow2 : Continuous (fun y => |rot1 θ' x' y| ^ p) :=
        (continuous_abs.comp hr1).rpow_const (fun _ => Or.inr (by linarith))
      have hsqrt : Continuous (fun y => √(x' ^ 2 + y ^ 2)) := by fun_prop
      refine ((hc0.comp hsqrt).mul (continuous_const.mul hpow1)).add ?_
      refine ((hc2.comp hsqrt).add ((continuous_const.div hsqrt hsq_pos).mul (hc1.comp hsqrt))).mul hpow2
    exact hcont.intervalIntegrable _ _
  · intro θ' x' _
    refine ⟨∅, fun y _ => ⟨p * (p - 1) * |rot1 θ' x' y| ^ (p - 2), 0, 0, ?_, ?_, ?_, ?_, ?_⟩⟩
    · have hd1 : HasDerivAt (fun t => rot1 θ' x' t) (-Real.sin θ') y := by
        unfold rot1
        exact (((hasDerivAt_id y).mul_const (Real.sin θ')).const_sub (x' * Real.cos θ')).congr_deriv (by ring)
      exact ((hasDerivAt_abs_rpow_deriv hp (rot1 θ' x' y)).comp y hd1).congr_deriv (by ring)
    · simpa using hasDerivAt_const y (0 : ℝ)
    · ring
    · ring
    · ring

theorem integral_Qfun_line_absY {p δ R : ℝ} (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    (θ x : ℝ) (hx : x ≠ 0) :
    ∫ y : ℝ, Qfun p δ R (fun _ v => |v| ^ p) (rot1 θ x y) (rot2 θ x y) =
      x ^ 2 * ∫ y : ℝ, lapFun p δ R (fun _ v => |v| ^ p)
        (fun _ v => p * (p - 1) * |v| ^ (p - 2)) (rot1 θ x y) (rot2 θ x y) := by
  have hR : 0 < R := by linarith
  have hc0 : Continuous (radCutoff δ R) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff hδ hR t).continuousAt
  have hc1 : Continuous (radCutoff' δ R) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff' hδ hR t).continuousAt
  have hc2 : Continuous (radCutoff'' δ R) := continuous_radCutoff''
  refine integral_Qfun_line_of_piecewise hp hδ h2
    (Vx := fun _ _ => 0) (Vy := fun _ v => p * |v| ^ (p - 2) * v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ θ x hx
  · intro r hr _ v
    rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg v)]
  · intro _ v _
    simp only [mul_zero, zero_add]
    by_cases hv : v = 0
    · subst hv; simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have h1 : |v| ^ (p - 2) * v ^ 2 = |v| ^ p := by
        rw [← sq_abs, ← Real.rpow_natCast |v| 2, ← Real.rpow_add (abs_pos.mpr hv)]
        congr 1; norm_num
      linear_combination p * h1
  · exact ((continuous_abs.comp continuous_snd).rpow_const (fun _ => Or.inr (by linarith))).continuousOn
  · exact continuousOn_const
  · exact ((continuous_const.mul ((continuous_abs.comp continuous_snd).rpow_const
      (fun _ => Or.inr (by linarith)))).mul continuous_snd).continuousOn
  · intro θ' x' hx'
    have hrpos : ∀ y, 0 < √((rot1 θ' x' y) ^ 2 + (rot2 θ' x' y) ^ 2) := fun y => by
      rw [rot_sq_add]; exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx', sq_nonneg y])
    have heq : (fun y => lapFun p δ R (fun _ v => |v| ^ p)
          (fun _ v => p * (p - 1) * |v| ^ (p - 2)) (rot1 θ' x' y) (rot2 θ' x' y)) =
        fun y => radCutoff δ R (√(x' ^ 2 + y ^ 2)) * (p * (p - 1) * |rot2 θ' x' y| ^ (p - 2)) +
          (radCutoff'' δ R (√(x' ^ 2 + y ^ 2)) +
            (2 * p + 1) / √(x' ^ 2 + y ^ 2) * radCutoff' δ R (√(x' ^ 2 + y ^ 2))) *
            |rot2 θ' x' y| ^ p := by
      ext y; unfold lapFun; rw [if_neg (hrpos y).ne', rot_sq_add]
    rw [heq]
    have hcont : Continuous (fun y =>
        radCutoff δ R (√(x' ^ 2 + y ^ 2)) * (p * (p - 1) * |rot2 θ' x' y| ^ (p - 2)) +
          (radCutoff'' δ R (√(x' ^ 2 + y ^ 2)) +
            (2 * p + 1) / √(x' ^ 2 + y ^ 2) * radCutoff' δ R (√(x' ^ 2 + y ^ 2))) *
            |rot2 θ' x' y| ^ p) := by
      have hsq_pos : ∀ y, √(x' ^ 2 + y ^ 2) ≠ 0 := fun y =>
        (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx', sq_nonneg y])).ne'
      have hr2 : Continuous (fun y => rot2 θ' x' y) := by unfold rot2; fun_prop
      have hpow1 : Continuous (fun y => |rot2 θ' x' y| ^ (p - 2)) :=
        (continuous_abs.comp hr2).rpow_const (fun _ => Or.inr (by linarith))
      have hpow2 : Continuous (fun y => |rot2 θ' x' y| ^ p) :=
        (continuous_abs.comp hr2).rpow_const (fun _ => Or.inr (by linarith))
      have hsqrt : Continuous (fun y => √(x' ^ 2 + y ^ 2)) := by fun_prop
      refine ((hc0.comp hsqrt).mul (continuous_const.mul hpow1)).add ?_
      refine ((hc2.comp hsqrt).add ((continuous_const.div hsqrt hsq_pos).mul (hc1.comp hsqrt))).mul hpow2
    exact hcont.intervalIntegrable _ _
  · intro θ' x' _
    refine ⟨∅, fun y _ => ⟨0, 0, p * (p - 1) * |rot2 θ' x' y| ^ (p - 2), ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa using hasDerivAt_const y (0 : ℝ)
    · have hd2 : HasDerivAt (fun t => rot2 θ' x' t) (Real.cos θ') y := by
        unfold rot2
        exact (((hasDerivAt_id y).mul_const (Real.cos θ')).const_add (x' * Real.sin θ')).congr_deriv (by ring)
      exact ((hasDerivAt_abs_rpow_deriv hp (rot2 θ' x' y)).comp y hd2).congr_deriv (by ring)
    · ring
    · ring
    · ring

/-- Helper: continuity on a metric space from two branches agreeing on the closed boundary. -/
private lemma continuousAt_if_le {α : Type*} [TopologicalSpace α] {P g₁ g₂ : α → ℝ} {a : α}
    (hP : ContinuousAt P a) (h1 : ContinuousAt g₁ a) (h2 : ContinuousAt g₂ a)
    (heq : P a = 0 → g₁ a = g₂ a) :
    ContinuousAt (fun z => if P z ≤ 0 then g₁ z else g₂ z) a := by
  rcases lt_trichotomy (P a) 0 with hlt | h0 | hgt
  · refine h1.congr ?_
    filter_upwards [hP.eventually (Iio_mem_nhds hlt)] with z hz
    simp [hz.le]
  · rw [ContinuousAt, if_pos h0.le, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp h1.tendsto ε hε,
      Metric.tendsto_nhds.mp h2.tendsto ε hε] with z hz1 hz2
    split_ifs
    · exact hz1
    · rwa [heq h0]
  · refine h2.congr ?_
    filter_upwards [hP.eventually (Ioi_mem_nhds hgt)] with z hz
    simp [not_le.mpr hz]

theorem integral_Qfun_line_Up {p δ R : ℝ} (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    (θ x : ℝ) (hx : x ≠ 0) :
    ∫ y : ℝ, Qfun p δ R (Up p) (rot1 θ x y) (rot2 θ x y) =
      x ^ 2 * ∫ y : ℝ, lapFun p δ R (Up p) (lapUp p) (rot1 θ x y) (rot2 θ x y) := by
  have hR : 0 < R := by linarith
  have hCp1 : 1 < Cp p := Cp_gt_one hp
  have hcont_if : ∀ {f₁ f₂ : ℝ × ℝ → ℝ},
      (∀ z : ℝ × ℝ, z ≠ 0 → ContinuousAt f₁ z) →
      (∀ z : ℝ × ℝ, z.2 ≠ 0 → ContinuousAt f₂ z) →
      (∀ z : ℝ × ℝ, z ≠ 0 → |z.2| = Cp p * |z.1| → f₁ z = f₂ z) →
      ContinuousOn (fun z : ℝ × ℝ => if |z.2| ≤ Cp p * |z.1| then f₁ z else f₂ z) {z | z ≠ 0} := by
    intro f₁ f₂ hc1 hc2 hmatch z hz
    have hP : ContinuousAt (fun w : ℝ × ℝ => |w.2| - Cp p * |w.1|) z := by fun_prop
    rcases lt_trichotomy |z.2| (Cp p * |z.1|) with hlt | heq | hgt
    · refine ((hc1 z hz).congr ?_).continuousWithinAt
      have hmem : ∀ᶠ w in 𝓝 z, |w.2| - Cp p * |w.1| < 0 :=
        hP.eventually (Iio_mem_nhds (show |z.2| - Cp p * |z.1| < 0 by linarith))
      filter_upwards [hmem] with w hw
      rw [if_pos (by linarith)]
    · have hz2 : z.2 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at heq
        have hz1 : z.1 = 0 := abs_eq_zero.mp (by nlinarith [abs_nonneg z.1])
        exact hz (Prod.ext hz1 h0)
      have hc := continuousAt_if_le hP (hc1 z hz) (hc2 z hz2) (fun _ => hmatch z hz heq)
      have hrew : (fun w : ℝ × ℝ => if |w.2| - Cp p * |w.1| ≤ 0 then f₁ w else f₂ w) =
          (fun w : ℝ × ℝ => if |w.2| ≤ Cp p * |w.1| then f₁ w else f₂ w) := by
        ext w; simp only [sub_nonpos]
      rw [hrew] at hc
      exact hc.continuousWithinAt
    · have hz2 : z.2 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hgt; nlinarith [abs_nonneg z.1]
      refine ((hc2 z hz2).congr ?_).continuousWithinAt
      have hmem : ∀ᶠ w in 𝓝 z, (0 : ℝ) < |w.2| - Cp p * |w.1| :=
        hP.eventually (Ioi_mem_nhds (a := (0 : ℝ)) (by linarith))
      filter_upwards [hmem] with w hw
      rw [if_neg (by linarith)]
  refine integral_Qfun_line_of_piecewise hp hδ h2
    (Vx := gradUpX p) (Vy := gradUpY p) (fun r hr => Up_homog hp hr) ?_ ?_ ?_ ?_ ?_ ?_ θ x hx
  · -- Euler identity for Up
    intro u v huv
    unfold Up gradUpX gradUpY
    split_ifs with h
    · have hx : |u| ^ (p - 2) * u ^ 2 = |u| ^ p := by
        by_cases hu : u = 0
        · subst hu; simp [Real.zero_rpow (by linarith : p ≠ 0)]
        · rw [← sq_abs, ← Real.rpow_natCast |u| 2, ← Real.rpow_add (abs_pos.mpr hu)]; congr 1; norm_num
      have hy : |v| ^ (p - 2) * v ^ 2 = |v| ^ p := by
        by_cases hv : v = 0
        · subst hv; simp [Real.zero_rpow (by linarith : p ≠ 0)]
        · rw [← sq_abs, ← Real.rpow_natCast |v| 2, ← Real.rpow_add (abs_pos.mpr hv)]; congr 1; norm_num
      linear_combination p * hy - p * (Cp p) ^ p * hx
    · have hsq_pos : 0 < u ^ 2 + v ^ 2 := by
        rcases huv with hu | hv
        · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
        · nlinarith [sq_pos_of_ne_zero hv, sq_nonneg u]
      have hpow : (u ^ 2 + v ^ 2) ^ ((p - 2) / 2) * (u ^ 2 + v ^ 2) = (u ^ 2 + v ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_add_one hsq_pos.ne']; congr 1; ring
      linear_combination betaP p * p * Real.cos (p * Real.arctan (u / v)) * hpow
  · -- Continuity of Up on {z ≠ 0}
    refine hcont_if ?_ ?_ ?_
    · intro z _
      have h1 : ContinuousAt (fun w : ℝ × ℝ => |w.2| ^ p) z :=
        (Real.continuousAt_rpow_const _ p (Or.inr (by linarith))).comp
          (continuous_abs.comp continuous_snd).continuousAt
      have h2 : ContinuousAt (fun w : ℝ × ℝ => (Cp p) ^ p * |w.1| ^ p) z :=
        continuousAt_const.mul ((Real.continuousAt_rpow_const _ p (Or.inr (by linarith))).comp
          (continuous_abs.comp continuous_fst).continuousAt)
      exact h1.sub h2
    · intro z hz2
      have hsq : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hz2, sq_nonneg z.1]
      have h1 : ContinuousAt (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2)) z :=
        ContinuousAt.comp (g := fun t : ℝ => t ^ (p / 2))
          (Real.continuousAt_rpow_const (z.1 ^ 2 + z.2 ^ 2) (p / 2) (Or.inl hsq.ne'))
          ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt
      have h2 : ContinuousAt (fun w : ℝ × ℝ => Real.cos (p * Real.arctan (w.1 / w.2))) z :=
        Real.continuous_cos.continuousAt.comp
          (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
            (continuousAt_fst.div continuousAt_snd hz2)))
      exact continuousAt_const.mul (h1.mul h2)
    · intro z hz hseam
      have hne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
        by_contra h; push Not at h; exact hz (Prod.ext h.1 h.2)
      obtain ⟨⟨h1, h2⟩, _, _⟩ := Up_seam_match hp hne hseam
      linarith
  · -- Continuity of gradUpX on {z ≠ 0}
    refine hcont_if ?_ ?_ ?_
    · intro z _
      have h1 : ContinuousAt (fun w : ℝ × ℝ => |w.1| ^ (p - 2)) z :=
        (Real.continuousAt_rpow_const _ (p - 2) (Or.inr (by linarith))).comp
          (continuous_abs.comp continuous_fst).continuousAt
      exact ((continuousAt_const.mul h1).mul continuousAt_fst).neg
    · intro z hz2
      have hsq : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hz2, sq_nonneg z.1]
      have h1 : ContinuousAt (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2) ^ ((p - 2) / 2)) z :=
        ContinuousAt.comp (g := fun t : ℝ => t ^ ((p - 2) / 2))
          (Real.continuousAt_rpow_const (z.1 ^ 2 + z.2 ^ 2) ((p - 2) / 2) (Or.inl hsq.ne'))
          ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt
      have harc : ContinuousAt (fun w : ℝ × ℝ => p * Real.arctan (w.1 / w.2)) z :=
        continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
          (continuousAt_fst.div continuousAt_snd hz2))
      exact (continuousAt_const.mul h1).mul
        ((continuousAt_fst.mul (Real.continuous_cos.continuousAt.comp harc)).sub
          (continuousAt_snd.mul (Real.continuous_sin.continuousAt.comp harc)))
    · intro z hz hseam
      have hne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
        by_contra h; push Not at h; exact hz (Prod.ext h.1 h.2)
      exact (Up_seam_match hp hne hseam).2.1
  · -- Continuity of gradUpY on {z ≠ 0}
    refine hcont_if ?_ ?_ ?_
    · intro z _
      have h1 : ContinuousAt (fun w : ℝ × ℝ => |w.2| ^ (p - 2)) z :=
        (Real.continuousAt_rpow_const _ (p - 2) (Or.inr (by linarith))).comp
          (continuous_abs.comp continuous_snd).continuousAt
      exact (continuousAt_const.mul h1).mul continuousAt_snd
    · intro z hz2
      have hsq : 0 < z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hz2, sq_nonneg z.1]
      have h1 : ContinuousAt (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2) ^ ((p - 2) / 2)) z :=
        ContinuousAt.comp (g := fun t : ℝ => t ^ ((p - 2) / 2))
          (Real.continuousAt_rpow_const (z.1 ^ 2 + z.2 ^ 2) ((p - 2) / 2) (Or.inl hsq.ne'))
          ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt
      have harc : ContinuousAt (fun w : ℝ × ℝ => p * Real.arctan (w.1 / w.2)) z :=
        continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
          (continuousAt_fst.div continuousAt_snd hz2))
      exact (continuousAt_const.mul h1).mul
        ((continuousAt_snd.mul (Real.continuous_cos.continuousAt.comp harc)).add
          (continuousAt_fst.mul (Real.continuous_sin.continuousAt.comp harc)))
    · intro z hz hseam
      have hne : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
        by_contra h; push Not at h; exact hz (Prod.ext h.1 h.2)
      exact (Up_seam_match hp hne hseam).2.2
  · -- IntervalIntegrable of lapFun along rotated line
    intro θ' x' hx'
    have hc0 : Continuous (radCutoff δ R) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff hδ hR t).continuousAt
    have hc1 : Continuous (radCutoff' δ R) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff' hδ hR t).continuousAt
    have hc2 : Continuous (radCutoff'' δ R) := continuous_radCutoff''
    have hmeas : Measurable (fun y => lapFun p δ R (Up p) (lapUp p) (rot1 θ' x' y) (rot2 θ' x' y)) := by
      have hm_r1 : Measurable (fun y => rot1 θ' x' y) := by unfold rot1; fun_prop
      have hm_r2 : Measurable (fun y => rot2 θ' x' y) := by unfold rot2; fun_prop
      have hm_r : Measurable (fun y => √((rot1 θ' x' y) ^ 2 + (rot2 θ' x' y) ^ 2)) := by
        unfold rot1 rot2; fun_prop
      have hm_set : MeasurableSet {y : ℝ | |rot2 θ' x' y| ≤ Cp p * |rot1 θ' x' y|} :=
        measurableSet_le (measurable_abs.comp hm_r2) (measurable_const.mul (measurable_abs.comp hm_r1))
      have hm_Up : Measurable (fun y => Up p (rot1 θ' x' y) (rot2 θ' x' y)) := by
        unfold Up
        refine Measurable.ite hm_set ?_ ?_
        · exact ((measurable_abs.comp hm_r2).pow_const p).sub
            (measurable_const.mul ((measurable_abs.comp hm_r1).pow_const p))
        · exact measurable_const.mul
            ((((hm_r1.pow_const 2).add (hm_r2.pow_const 2)).pow_const (p / 2)).mul
              (Real.continuous_cos.measurable.comp
                (measurable_const.mul (Real.continuous_arctan.measurable.comp (hm_r1.div hm_r2)))))
      have hm_lap : Measurable (fun y => lapUp p (rot1 θ' x' y) (rot2 θ' x' y)) := by
        unfold lapUp
        refine Measurable.ite hm_set ?_ measurable_const
        exact measurable_const.mul (((measurable_abs.comp hm_r2).pow_const (p - 2)).sub
          (measurable_const.mul ((measurable_abs.comp hm_r1).pow_const (p - 2))))
      unfold lapFun
      refine Measurable.ite (measurableSet_eq_fun hm_r measurable_const) measurable_const ?_
      exact ((hc0.measurable.comp hm_r).mul hm_lap).add
        (((hc2.measurable.comp hm_r).add
          ((measurable_const.div hm_r).mul (hc1.measurable.comp hm_r))).mul hm_Up)
    have hbd : ∃ C : ℝ, ∀ y ∈ uIcc (-(2 * R)) (2 * R),
        ‖lapFun p δ R (Up p) (lapUp p) (rot1 θ' x' y) (rot2 θ' x' y)‖ ≤ C := by
      set rmax := √(x' ^ 2 + (2 * R) ^ 2)
      refine ⟨p * (p - 1) * (1 + (Cp p) ^ p) * (x' ^ 2 + (2 * R) ^ 2) ^ ((p - 2) / 2) +
        (60 + (2 * p + 1) * 4) / (x' ^ 2) * (1 + (Cp p) ^ p + betaP p) *
          (x' ^ 2 + (2 * R) ^ 2) ^ (p / 2), fun y hy => ?_⟩
      rw [Real.norm_eq_abs]
      rw [Set.uIcc_of_le (by linarith)] at hy
      have hrpos : 0 < √((rot1 θ' x' y) ^ 2 + (rot2 θ' x' y) ^ 2) := by
        rw [rot_sq_add]; exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hx', sq_nonneg y])
      unfold lapFun
      rw [if_neg hrpos.ne']
      set r := √((rot1 θ' x' y) ^ 2 + (rot2 θ' x' y) ^ 2)
      have hr_sq : r ^ 2 = x' ^ 2 + y ^ 2 := by
        dsimp only [r]; rw [rot_sq_add, Real.sq_sqrt (by positivity)]
      have hsq_le : (rot1 θ' x' y) ^ 2 + (rot2 θ' x' y) ^ 2 ≤ x' ^ 2 + (2 * R) ^ 2 := by
        rw [rot_sq_add]; nlinarith [hy.1, hy.2]
      have hsq_ge : x' ^ 2 ≤ r ^ 2 := by rw [hr_sq]; nlinarith [sq_nonneg y]
      have hlap_bd := lapUp_abs_le hp (rot1 θ' x' y) (rot2 θ' x' y)
      have hUp_bd := Up_abs_le hp (rot1 θ' x' y) (rot2 θ' x' y)
      have hcut0 := radCutoff_bounds δ R r
      have hcut1 := radCutoff'_scale_bound hδ h2 hrpos.le
      have hcut2 := radCutoff''_scale_bound hδ h2 hrpos.le
      have hterm1 : |radCutoff δ R r * lapUp p (rot1 θ' x' y) (rot2 θ' x' y)| ≤
          p * (p - 1) * (1 + (Cp p) ^ p) * (x' ^ 2 + (2 * R) ^ 2) ^ ((p - 2) / 2) := by
        rw [abs_mul, abs_of_nonneg hcut0.1]
        have hpow_le : ((rot1 θ' x' y) ^ 2 + (rot2 θ' x' y) ^ 2) ^ ((p - 2) / 2) ≤
            (x' ^ 2 + (2 * R) ^ 2) ^ ((p - 2) / 2) :=
          Real.rpow_le_rpow (by positivity) hsq_le (by linarith)
        have hC : 0 ≤ p * (p - 1) * (1 + (Cp p) ^ p) := by
          have : 0 ≤ (Cp p) ^ p := Real.rpow_nonneg (by linarith) p
          exact mul_nonneg (by nlinarith) (by linarith)
        calc radCutoff δ R r * |lapUp p (rot1 θ' x' y) (rot2 θ' x' y)|
            ≤ 1 * |lapUp p (rot1 θ' x' y) (rot2 θ' x' y)| :=
              mul_le_mul_of_nonneg_right hcut0.2 (abs_nonneg _)
          _ ≤ p * (p - 1) * (1 + (Cp p) ^ p) * (x' ^ 2 + (2 * R) ^ 2) ^ ((p - 2) / 2) := by
              nlinarith
      have hterm2 : |(radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r) *
            Up p (rot1 θ' x' y) (rot2 θ' x' y)| ≤
          (60 + (2 * p + 1) * 4) / (x' ^ 2) * (1 + (Cp p) ^ p + betaP p) *
            (x' ^ 2 + (2 * R) ^ 2) ^ (p / 2) := by
        rw [abs_mul]
        have hfac : |radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r| ≤
            (60 + (2 * p + 1) * 4) / (x' ^ 2) := by
          have hrew : radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r =
              (r ^ 2 * radCutoff'' δ R r + (2 * p + 1) * (r * radCutoff' δ R r)) / r ^ 2 := by
            field_simp [hrpos.ne']
          rw [hrew, abs_div, abs_of_pos (sq_pos_of_pos hrpos)]
          have hnum : |r ^ 2 * radCutoff'' δ R r + (2 * p + 1) * (r * radCutoff' δ R r)| ≤
              60 + (2 * p + 1) * 4 := by
            have h2p : |(2 * p + 1) * (r * radCutoff' δ R r)| =
                (2 * p + 1) * |r * radCutoff' δ R r| := by
              rw [abs_mul, abs_of_pos (by linarith)]
            calc |r ^ 2 * radCutoff'' δ R r + (2 * p + 1) * (r * radCutoff' δ R r)|
                ≤ |r ^ 2 * radCutoff'' δ R r| + |(2 * p + 1) * (r * radCutoff' δ R r)| := abs_add_le _ _
              _ = |r ^ 2 * radCutoff'' δ R r| + (2 * p + 1) * |r * radCutoff' δ R r| := by rw [h2p]
              _ ≤ 60 + (2 * p + 1) * 4 := by nlinarith
          calc |r ^ 2 * radCutoff'' δ R r + (2 * p + 1) * (r * radCutoff' δ R r)| / r ^ 2
              ≤ (60 + (2 * p + 1) * 4) / r ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg r)
            _ ≤ (60 + (2 * p + 1) * 4) / x' ^ 2 :=
                div_le_div_of_nonneg_left (by linarith) (sq_pos_of_ne_zero hx') hsq_ge
        have hpow_le : ((rot1 θ' x' y) ^ 2 + (rot2 θ' x' y) ^ 2) ^ (p / 2) ≤
            (x' ^ 2 + (2 * R) ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow (by positivity) hsq_le (by linarith)
        have hU : |Up p (rot1 θ' x' y) (rot2 θ' x' y)| ≤
            (1 + (Cp p) ^ p + betaP p) * (x' ^ 2 + (2 * R) ^ 2) ^ (p / 2) := by
          have hC : 0 ≤ 1 + (Cp p) ^ p + betaP p := by
            have : 0 ≤ (Cp p) ^ p := Real.rpow_nonneg (by linarith) p
            linarith [betaP_pos hp]
          nlinarith
        calc |radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r| *
              |Up p (rot1 θ' x' y) (rot2 θ' x' y)|
            ≤ (60 + (2 * p + 1) * 4) / x' ^ 2 *
              ((1 + (Cp p) ^ p + betaP p) * (x' ^ 2 + (2 * R) ^ 2) ^ (p / 2)) :=
              mul_le_mul hfac hU (abs_nonneg _) (by positivity)
          _ = (60 + (2 * p + 1) * 4) / x' ^ 2 * (1 + (Cp p) ^ p + betaP p) *
              (x' ^ 2 + (2 * R) ^ 2) ^ (p / 2) := by ring
      calc |radCutoff δ R r * lapUp p (rot1 θ' x' y) (rot2 θ' x' y) +
            (radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r) *
              Up p (rot1 θ' x' y) (rot2 θ' x' y)|
          ≤ |radCutoff δ R r * lapUp p (rot1 θ' x' y) (rot2 θ' x' y)| +
            |(radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r) *
              Up p (rot1 θ' x' y) (rot2 θ' x' y)| := abs_add_le _ _
        _ ≤ _ := add_le_add hterm1 hterm2
    obtain ⟨C, hC⟩ := hbd
    exact (intervalIntegrable_const (c := C)).mono_fun' hmeas.aestronglyMeasurable
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun y hy =>
        hC y (Set.uIoc_subset_uIcc hy))
  · -- Piecewise C^2 derivatives of gradUpX and gradUpY outside seamFinset
    intro θ' x' hx'
    refine ⟨seamFinset p θ' x', fun y hyS => ?_⟩
    have hne_seam := not_seam_of_notMem hx' hyS
    set w1 := rot1 θ' x' y
    set w2 := rot2 θ' x' y
    have hd1 : HasDerivAt (fun t => rot1 θ' x' t) (-Real.sin θ') y := by
      unfold rot1
      exact (((hasDerivAt_id y).mul_const (Real.sin θ')).const_sub (x' * Real.cos θ')).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t => rot2 θ' x' t) (Real.cos θ') y := by
      unfold rot2
      exact (((hasDerivAt_id y).mul_const (Real.cos θ')).const_add (x' * Real.sin θ')).congr_deriv (by ring)
    rcases lt_or_gt_of_ne hne_seam with hlt | hgt
    · -- Cone branch: |w2| < Cp * |w1|
      have hopen : ∀ᶠ t in 𝓝 y, |rot2 θ' x' t| < Cp p * |rot1 θ' x' t| := by
        have hc : ContinuousAt (fun t => |rot2 θ' x' t| - Cp p * |rot1 θ' x' t|) y := by
          unfold rot1 rot2; fun_prop
        have hmem : ∀ᶠ t in 𝓝 y, |rot2 θ' x' t| - Cp p * |rot1 θ' x' t| < 0 :=
          hc.eventually (Iio_mem_nhds (show |w2| - Cp p * |w1| < 0 by linarith))
        filter_upwards [hmem] with t ht; linarith
      refine ⟨-(p * (p - 1) * (Cp p) ^ p * |w1| ^ (p - 2)), 0,
        p * (p - 1) * |w2| ^ (p - 2), ?_, ?_, ?_, ?_, ?_⟩
      · have hev : (fun t => gradUpX p (rot1 θ' x' t) (rot2 θ' x' t)) =ᶠ[𝓝 y]
            fun t => -((Cp p) ^ p * (p * |rot1 θ' x' t| ^ (p - 2) * rot1 θ' x' t)) := by
          filter_upwards [hopen] with t ht
          unfold gradUpX; rw [if_pos ht.le]; ring
        have hd := (((hasDerivAt_abs_rpow_deriv hp w1).comp y hd1).const_mul ((Cp p) ^ p)).neg
        exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)
      · have hev : (fun t => gradUpY p (rot1 θ' x' t) (rot2 θ' x' t)) =ᶠ[𝓝 y]
            fun t => p * |rot2 θ' x' t| ^ (p - 2) * rot2 θ' x' t := by
          filter_upwards [hopen] with t ht
          unfold gradUpY; rw [if_pos ht.le]
        exact (((hasDerivAt_abs_rpow_deriv hp w2).comp y hd2).congr_of_eventuallyEq hev).congr_deriv
          (by ring)
      · unfold gradUpX; rw [if_pos hlt.le]; ring
      · unfold gradUpY; rw [if_pos hlt.le]; ring
      · unfold lapUp; rw [if_pos hlt.le]; ring
    · -- Harmonic wedge branch: Cp * |w1| < |w2|
      have hw2_pos : 0 < |w2| := by
        have : 0 ≤ Cp p * |w1| := mul_nonneg (by linarith) (abs_nonneg w1)
        linarith
      have hw2_ne : w2 ≠ 0 := abs_pos.mp hw2_pos
      have hsq_pos : 0 < w1 ^ 2 + w2 ^ 2 := by nlinarith [sq_pos_of_ne_zero hw2_ne, sq_nonneg w1]
      have hopen : ∀ᶠ t in 𝓝 y, Cp p * |rot1 θ' x' t| < |rot2 θ' x' t| := by
        have hc : ContinuousAt (fun t => |rot2 θ' x' t| - Cp p * |rot1 θ' x' t|) y := by
          unfold rot1 rot2; fun_prop
        have hmem : ∀ᶠ t in 𝓝 y, (0 : ℝ) < |rot2 θ' x' t| - Cp p * |rot1 θ' x' t| :=
          hc.eventually (Ioi_mem_nhds (show (0 : ℝ) < |w2| - Cp p * |w1| by linarith))
        filter_upwards [hmem] with t ht; linarith
      set α := Real.arctan (w1 / w2)
      set r2 := w1 ^ 2 + w2 ^ 2
      set K := betaP p * p * (p - 1) * r2 ^ ((p - 4) / 2)
      set Vxx := K * ((w1 ^ 2 - w2 ^ 2) * Real.cos (p * α) - 2 * w1 * w2 * Real.sin (p * α))
      set Vxy := K * (2 * w1 * w2 * Real.cos (p * α) + (w1 ^ 2 - w2 ^ 2) * Real.sin (p * α))
      have hd_r2 : HasDerivAt (fun t => (rot1 θ' x' t) ^ 2 + (rot2 θ' x' t) ^ 2)
          (2 * w1 * (-Real.sin θ') + 2 * w2 * Real.cos θ') y := by
        have h1 : HasDerivAt (fun t => (rot1 θ' x' t) ^ 2) (2 * w1 * (-Real.sin θ')) y :=
          (hd1.pow 2).congr_deriv (by ring)
        have h2' : HasDerivAt (fun t => (rot2 θ' x' t) ^ 2) (2 * w2 * Real.cos θ') y :=
          (hd2.pow 2).congr_deriv (by ring)
        exact h1.add h2'
      have hd_pow : HasDerivAt (fun t => ((rot1 θ' x' t) ^ 2 + (rot2 θ' x' t) ^ 2) ^ ((p - 2) / 2))
          (((p - 2) / 2) * r2 ^ ((p - 4) / 2) *
            (2 * w1 * (-Real.sin θ') + 2 * w2 * Real.cos θ')) y := by
        have h1 := (Real.hasDerivAt_rpow_const (p := (p - 2) / 2) (Or.inl hsq_pos.ne')).comp y hd_r2
        refine h1.congr_deriv ?_
        rw [show (p - 2) / 2 - 1 = (p - 4) / 2 by ring]
      have hd_div : HasDerivAt (fun t => rot1 θ' x' t / rot2 θ' x' t)
          ((-Real.sin θ' * w2 - w1 * Real.cos θ') / w2 ^ 2) y :=
        hd1.div hd2 hw2_ne
      have hd_arc : HasDerivAt (fun t => p * Real.arctan (rot1 θ' x' t / rot2 θ' x' t))
          (p * (-Real.sin θ' * w2 - w1 * Real.cos θ') / r2) y := by
        have h1 := ((Real.hasDerivAt_arctan (w1 / w2)).comp y hd_div).const_mul p
        refine h1.congr_deriv ?_
        dsimp only [r2]
        field_simp [hw2_ne, hsq_pos.ne']
        ring
      have hd_cos : HasDerivAt (fun t => Real.cos (p * Real.arctan (rot1 θ' x' t / rot2 θ' x' t)))
          (-Real.sin (p * α) * (p * (-Real.sin θ' * w2 - w1 * Real.cos θ') / r2)) y := by
        change HasDerivAt (Real.cos ∘ fun t => p * Real.arctan (rot1 θ' x' t / rot2 θ' x' t)) _ y
        exact ((Real.hasDerivAt_cos (p * α)).comp y hd_arc).congr_deriv (by ring)
      have hd_sin : HasDerivAt (fun t => Real.sin (p * Real.arctan (rot1 θ' x' t / rot2 θ' x' t)))
          (Real.cos (p * α) * (p * (-Real.sin θ' * w2 - w1 * Real.cos θ') / r2)) y := by
        change HasDerivAt (Real.sin ∘ fun t => p * Real.arctan (rot1 θ' x' t / rot2 θ' x' t)) _ y
        exact ((Real.hasDerivAt_sin (p * α)).comp y hd_arc).congr_deriv (by ring)
      have hr2_pow : r2 ^ ((p - 2) / 2) = r2 ^ ((p - 4) / 2) * r2 := by
        rw [← Real.rpow_add_one hsq_pos.ne']; congr 1; ring
      refine ⟨Vxx, Vxy, -Vxx, ?_, ?_, ?_, ?_, ?_⟩
      · have hev : (fun t => gradUpX p (rot1 θ' x' t) (rot2 θ' x' t)) =ᶠ[𝓝 y]
            fun t => betaP p * p * ((rot1 θ' x' t) ^ 2 + (rot2 θ' x' t) ^ 2) ^ ((p - 2) / 2) *
              (rot1 θ' x' t * Real.cos (p * Real.arctan (rot1 θ' x' t / rot2 θ' x' t)) -
                rot2 θ' x' t * Real.sin (p * Real.arctan (rot1 θ' x' t / rot2 θ' x' t))) := by
          filter_upwards [hopen] with t ht
          unfold gradUpX; rw [if_neg (not_le.mpr ht)]
        have hd := (hd_pow.const_mul (betaP p * p)).mul ((hd1.mul hd_cos).sub (hd2.mul hd_sin))
        refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
        dsimp only [Pi.sub_apply, Pi.mul_apply, Vxx, Vxy, K]
        change betaP p * p * ((p - 2) / 2 * r2 ^ ((p - 4) / 2) * (2 * w1 * -Real.sin θ' + 2 * w2 * Real.cos θ')) *
            (w1 * Real.cos (p * α) - w2 * Real.sin (p * α)) +
          betaP p * p * r2 ^ ((p - 2) / 2) *
            ((-Real.sin θ' * Real.cos (p * α) + w1 * (-Real.sin (p * α) * (p * (-Real.sin θ' * w2 - w1 * Real.cos θ') / r2))) -
              (Real.cos θ' * Real.sin (p * α) + w2 * (Real.cos (p * α) * (p * (-Real.sin θ' * w2 - w1 * Real.cos θ') / r2)))) = _
        rw [hr2_pow]
        field_simp [hsq_pos.ne']
        dsimp only [r2]; ring
      · have hev : (fun t => gradUpY p (rot1 θ' x' t) (rot2 θ' x' t)) =ᶠ[𝓝 y]
            fun t => betaP p * p * ((rot1 θ' x' t) ^ 2 + (rot2 θ' x' t) ^ 2) ^ ((p - 2) / 2) *
              (rot2 θ' x' t * Real.cos (p * Real.arctan (rot1 θ' x' t / rot2 θ' x' t)) +
                rot1 θ' x' t * Real.sin (p * Real.arctan (rot1 θ' x' t / rot2 θ' x' t))) := by
          filter_upwards [hopen] with t ht
          unfold gradUpY; rw [if_neg (not_le.mpr ht)]
        have hd := (hd_pow.const_mul (betaP p * p)).mul ((hd2.mul hd_cos).add (hd1.mul hd_sin))
        refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
        dsimp only [Pi.add_apply, Pi.mul_apply, Vxx, Vxy, K]
        change betaP p * p * ((p - 2) / 2 * r2 ^ ((p - 4) / 2) * (2 * w1 * -Real.sin θ' + 2 * w2 * Real.cos θ')) *
            (w2 * Real.cos (p * α) + w1 * Real.sin (p * α)) +
          betaP p * p * r2 ^ ((p - 2) / 2) *
            ((Real.cos θ' * Real.cos (p * α) + w2 * (-Real.sin (p * α) * (p * (-Real.sin θ' * w2 - w1 * Real.cos θ') / r2))) +
              (-Real.sin θ' * Real.sin (p * α) + w1 * (Real.cos (p * α) * (p * (-Real.sin θ' * w2 - w1 * Real.cos θ') / r2)))) = _
        rw [hr2_pow]
        field_simp [hsq_pos.ne']
        dsimp only [r2]; ring
      · unfold gradUpX; rw [if_neg (not_le.mpr hgt)]
        dsimp only [Vxx, Vxy, K]
        rw [hr2_pow]; dsimp only [r2]; ring
      · unfold gradUpY; rw [if_neg (not_le.mpr hgt)]
        dsimp only [Vxx, Vxy, K]
        rw [hr2_pow]; dsimp only [r2]; ring
      · unfold lapUp; rw [if_neg (not_le.mpr hgt)]; ring

end Arxiv2210Team



namespace Arxiv2210Team
open Real Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate Matrix

private lemma exp_I_mul_re (φ : ℝ) : (Complex.exp (Complex.I * φ)).re = Real.cos φ := by
  rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_I_mul_im (φ : ℝ) : (Complex.exp (Complex.I * φ)).im = Real.sin φ := by
  rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_I_mul_two_pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

/-!
Module 2: Nonnegative logarithmic determinant defect Psi(A, B, x, y) for
Hermitian A, B with nilpotent T = A + i B, elementary 1D Jensen formula,
Weyl's Hermitian eigenvalue perturbation bound, and exact 1D coordinate
projections yielding Tr |A|^p and Tr |B|^p as 2D integrals against Psi.
-/

/-! ### Section 1: Elementary 1D Jensen formula -/

/-- For 0 <= r < 1, int_0^{2pi} log ‖1 - r exp(i phi)‖ dphi = 0. -/
private lemma integral_log_norm_one_sub_exp_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ = 0 := by
  by_cases hrz : r = 0
  · subst hrz; simp
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  -- Express log ‖1 - r e^{i φ}‖ = -(∑' k : ℕ, r^(k+1) / (k+1) * cos ((k+1) * φ))
  -- by integrating F'(t) = (-2 cos φ + 2 t) / (1 - 2 t cos φ + t^2) = -2 ∑' k, t^k cos((k+1) φ) from 0 to r.
  have hseries : ∀ φ : ℝ,
      Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ =
        -∑' k : ℕ, (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
    intro φ
    have hnorm_sq : ∀ t : ℝ,
        ‖(1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * φ)‖ ^ 2 =
          1 - 2 * t * Real.cos φ + t ^ 2 := by
      intro t
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * φ)).re = 1 - t * Real.cos φ := by
        simp [exp_I_mul_re]
      have him : ((1 : ℂ) - (t : ℂ) * Complex.exp (Complex.I * φ)).im = -(t * Real.sin φ) := by
        simp [exp_I_mul_im]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq φ
      linear_combination t ^ 2 * hsc
    have hpos : ∀ t ∈ Icc (0 : ℝ) r, 0 < 1 - 2 * t * Real.cos φ + t ^ 2 := by
      intro t ht
      have h1 : (1 - t) ^ 2 ≤ 1 - 2 * t * Real.cos φ + t ^ 2 := by
        have hcos : Real.cos φ ≤ 1 := Real.cos_le_one φ
        nlinarith [ht.1]
      have h2 : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith [ht.2])
      linarith
    have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun s => Real.log (1 - 2 * s * Real.cos φ + s ^ 2))
          ((-2 * Real.cos φ + 2 * t) / (1 - 2 * t * Real.cos φ + t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hr0] at ht
      have hd1 : HasDerivAt (fun s => 1 - 2 * s * Real.cos φ + s ^ 2)
          (-2 * Real.cos φ + 2 * t) t := by
        have ha : HasDerivAt (fun s => 1 - 2 * s * Real.cos φ) (-2 * Real.cos φ) t :=
          ((((hasDerivAt_id t).const_mul 2).mul_const (Real.cos φ)).const_sub 1).congr_deriv (by ring)
        have hb : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact (ha.add hb).congr_deriv (by ring)
      exact hd1.log (hpos t ht).ne'
    have hF_int : IntervalIntegrable
        (fun t => (-2 * Real.cos φ + 2 * t) / (1 - 2 * t * Real.cos φ + t ^ 2)) volume 0 r := by
      refine ContinuousOn.intervalIntegrable_of_Icc hr0 fun t ht => ?_
      have h1 : ContinuousAt (fun s => -2 * Real.cos φ + 2 * s) t := by fun_prop
      have h2 : ContinuousAt (fun s => 1 - 2 * s * Real.cos φ + s ^ 2) t := by fun_prop
      exact (h1.div h2 (hpos t ht).ne').continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF_int
    have hF0 : Real.log (1 - 2 * 0 * Real.cos φ + 0 ^ 2) = 0 := by norm_num
    rw [hF0, sub_zero] at hFTC
    -- Expand integrand as -2 * ∑' k, t^k * cos ((k+1) * φ) via geometric series on ℂ
    have hgeom : ∀ t ∈ Icc (0 : ℝ) r,
        (-2 * Real.cos φ + 2 * t) / (1 - 2 * t * Real.cos φ + t ^ 2) =
          -2 * ∑' k : ℕ, t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
      intro t ht
      set z : ℂ := (t : ℂ) * Complex.exp (Complex.I * φ)
      have hz_norm : ‖z‖ < 1 := by
        dsimp only [z]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
          Complex.norm_exp_I_mul_ofReal, mul_one]
        linarith [ht.2]
      have hgs := (hasSum_geometric_of_norm_lt_one hz_norm).mul_left (Complex.exp (Complex.I * φ))
      have hre_sum : HasSum (fun k : ℕ => (Complex.exp (Complex.I * φ) * z ^ k).re)
          ((Complex.exp (Complex.I * φ) * (1 - z)⁻¹).re) :=
        Complex.reCLM.hasSum hgs
      have hterm : ∀ k : ℕ, (Complex.exp (Complex.I * φ) * z ^ k).re =
          t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
        intro k
        dsimp only [z]
        rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc,
          ← Complex.exp_add]
        have hexp : Complex.I * ↑φ + ↑k * (Complex.I * ↑φ) = Complex.I * ↑(((k + 1 : ℕ) : ℝ) * φ) := by
          push_cast; ring
        rw [hexp, ← Complex.ofReal_pow, Complex.re_ofReal_mul, exp_I_mul_re]
      have hval : (Complex.exp (Complex.I * φ) * (1 - z)⁻¹).re =
          (Real.cos φ - t) / (1 - 2 * t * Real.cos φ + t ^ 2) := by
        rw [Complex.inv_def, ← mul_assoc, mul_comm (Complex.exp (Complex.I * φ) * conj (1 - z)),
          Complex.re_ofReal_mul, ← div_eq_inv_mul]
        have hnsq : Complex.normSq (1 - z) = 1 - 2 * t * Real.cos φ + t ^ 2 := by
          rw [← Complex.sq_norm]; exact hnorm_sq t
        rw [hnsq]
        congr 1
        dsimp only [z]
        rw [map_sub, map_one, map_mul, Complex.conj_ofReal]
        simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, exp_I_mul_re, exp_I_mul_im]
        have hsc := Real.sin_sq_add_cos_sq φ
        linear_combination -t * hsc
      simp_rw [hterm] at hre_sum
      rw [hre_sum.tsum_eq, hval]
      ring
    -- Swap integral over [0, r] with tsum over k : ℕ
    have hswap : ∫ t in (0 : ℝ)..r, (-2 * ∑' k : ℕ, t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ)) =
        -2 * ∑' k : ℕ, (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_of_le hr0]
      have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm
        (μ := volume.restrict (Ioc 0 r))
        (F := fun k t => t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ))
        (fun k => (by fun_prop : Continuous fun t : ℝ => t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ)).integrableOn_Ioc) ?_
      · rw [← htsum_eq]
        congr 1; ext k
        rw [← intervalIntegral.integral_of_le hr0, intervalIntegral.integral_mul_const,
          integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
        push_cast; rfl
      · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
          (fun k => ?_) ((summable_geometric_of_lt_one hr0 hr1).mul_left r)
        calc ∫ t in Ioc 0 r, ‖t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ)‖
            ≤ ∫ _ in Ioc 0 r, r ^ k := by
              refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_
              · exact (by fun_prop : Continuous fun t : ℝ => ‖t ^ k * Real.cos (((k + 1 : ℕ) : ℝ) * φ)‖).integrableOn_Ioc
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le k)]
                exact mul_le_of_le_one_right (pow_nonneg ht.1.le k) (Real.abs_cos_le_one _)
                  |>.trans (pow_le_pow_left₀ ht.1.le ht.2 k)
          _ = r * r ^ k := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hr0, sub_zero]
    have hlog_eq : Real.log (1 - 2 * r * Real.cos φ + r ^ 2) =
        -2 * ∑' k : ℕ, (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) := by
      rw [← hFTC, ← hswap]
      exact intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le hr0] at ht; exact hgeom t ht
    have hnorm_pos : 0 < ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ := by
      have hsq := hnorm_sq r
      have hp := hpos r ⟨hr0, le_rfl⟩
      rw [← hsq] at hp
      exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at hp; norm_num at hp
    have h2log : 2 * Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ =
        Real.log (1 - 2 * r * Real.cos φ + r ^ 2) := by
      rw [← hnorm_sq r, Real.log_pow]; ring
    linarith
  -- Now integrate the uniformly convergent cosine series over [0, 2pi]
  simp_rw [hseries]
  rw [intervalIntegral.integral_neg, neg_eq_zero, intervalIntegral.integral_of_le (by positivity)]
  have htsum_phi := MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioc 0 (2 * Real.pi)))
    (F := fun k φ => (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ))
    (fun k => (by fun_prop : Continuous fun φ : ℝ =>
      (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ)).integrableOn_Ioc) ?_
  · rw [← htsum_phi]
    have hzero : ∀ k : ℕ,
        ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
          (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ) = 0 := by
      intro k
      rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul]
      have hcos : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (((k + 1 : ℕ) : ℝ) * φ) = 0 := by
        set m : ℝ := ((k + 1 : ℕ) : ℝ)
        have hm : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hd : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (fun t => Real.sin (m * t) / m) (Real.cos (m * φ)) φ := fun φ _ => by
          have hl : HasDerivAt (fun t => m * t) m φ := by
            simpa using (hasDerivAt_id φ).const_mul m
          refine (((Real.hasDerivAt_sin (m * φ)).comp φ hl).div_const m).congr_deriv ?_
          field_simp [hm]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hsin0 : Real.sin (m * 0) = 0 := by simp
        have hsin2 : Real.sin (m * (2 * Real.pi)) = 0 := by
          dsimp only [m]
          rw [show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
            push_cast; ring, Real.sin_nat_mul_pi]
        rw [hsin0, hsin2]; ring
      rw [hcos, mul_zero]
    simp_rw [hzero]
    simp
  · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left (2 * Real.pi))
    calc ∫ φ in Ioc (0 : ℝ) (2 * Real.pi),
          ‖(r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ)‖
        ≤ ∫ _ in Ioc (0 : ℝ) (2 * Real.pi), r * r ^ k := by
          refine setIntegral_mono_on ?_ (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun φ _ => ?_
          · exact (by fun_prop : Continuous fun φ : ℝ =>
              ‖(r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * Real.cos (((k + 1 : ℕ) : ℝ) * φ)‖).integrableOn_Ioc
          · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hr0 _),
              abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))]
            have hdiv : r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ r ^ (k + 1) :=
              div_le_self (pow_nonneg hr0 _) (by exact_mod_cast Nat.succ_pos k)
            calc r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) * |Real.cos (((k + 1 : ℕ) : ℝ) * φ)|
                ≤ r ^ (k + 1) * 1 := mul_le_mul hdiv (Real.abs_cos_le_one _) (abs_nonneg _)
                  (pow_nonneg hr0 _)
              _ = r * r ^ k := by rw [mul_one, pow_succ']
      _ = 2 * Real.pi * (r * r ^ k) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity), sub_zero]

/-- Elementary integrability of Real.log on [0, c] for any c >= 0 via |log x| <= c + 2 * x^(-1/2). -/
lemma intervalIntegrable_log_zero_to {c : ℝ} (hc : 0 ≤ c) :
    IntervalIntegrable Real.log volume 0 c := by
  have hrpow : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume 0 c :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  have hdom : IntervalIntegrable (fun x : ℝ => c + 2 * x ^ (-(1 / 2 : ℝ))) volume 0 c :=
    intervalIntegrable_const.add (hrpow.const_mul 2)
  refine hdom.mono_fun' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le hc] at hx
  rw [Real.norm_eq_abs, abs_le]
  have hxpos : 0 < x := hx.1
  have hup : Real.log x ≤ c :=
    le_trans (Real.log_le_sub_one_of_pos hxpos) (by linarith [hx.2])
  have hlow : -(2 * x ^ (-(1 / 2 : ℝ))) ≤ Real.log x := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (-(1 / 2 : ℝ)))
    rw [Real.log_rpow hxpos] at h1
    linarith
  have hrnn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hxpos.le _
  exact ⟨by linarith, by linarith⟩

/-- Integrability of log ‖1 - exp(i phi)‖ on [0, 2pi]. -/
private lemma intervalIntegrable_log_norm_one_sub_exp :
    IntervalIntegrable (fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖)
      volume 0 (2 * Real.pi) := by
  have hnorm_eq : ∀ φ : ℝ, ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ = 2 * |Real.sin (φ / 2)| := by
    intro φ
    have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ ^ 2 = (2 * |Real.sin (φ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
      have hre : ((1 : ℂ) - Complex.exp (Complex.I * φ)).re = 1 - Real.cos φ := by
        simp [exp_I_mul_re]
      have him : ((1 : ℂ) - Complex.exp (Complex.I * φ)).im = -Real.sin φ := by
        simp [exp_I_mul_im]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq φ
      have hhalf : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have := Real.cos_two_mul' (φ / 2)
        have h2 : 2 * (φ / 2) = φ := by ring
        rw [h2] at this
        have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
        linarith
      linear_combination hsc - 2 * hhalf
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * φ)), abs_nonneg (Real.sin (φ / 2))]
  have hmeas : AEStronglyMeasurable
      (fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖)
      (volume.restrict (uIoc 0 (2 * Real.pi))) := by
    have hm : Measurable (fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖) := by
      fun_prop
    exact hm.aestronglyMeasurable
  have hdom : IntervalIntegrable
      (fun φ : ℝ => Real.log 2 + |Real.log (φ / Real.pi)| + |Real.log ((2 * Real.pi - φ) / Real.pi)|)
      volume 0 (2 * Real.pi) := by
    have hlog0 : IntervalIntegrable Real.log volume 0 (2 * Real.pi) :=
      intervalIntegrable_log_zero_to (by positivity)
    have hlog1 : IntervalIntegrable (fun φ : ℝ => Real.log (φ / Real.pi)) volume 0 (2 * Real.pi) := by
      have h1 : IntervalIntegrable (fun φ : ℝ => Real.log φ - Real.log Real.pi) volume 0 (2 * Real.pi) :=
        hlog0.sub intervalIntegrable_const
      refine h1.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with φ hφ
      rw [Set.uIoc_of_le (by positivity)] at hφ
      exact (Real.log_div hφ.1.ne' Real.pi_pos.ne').symm
    have hlog2 : IntervalIntegrable (fun φ : ℝ => Real.log ((2 * Real.pi - φ) / Real.pi))
        volume 0 (2 * Real.pi) := by
      have h1 : IntervalIntegrable (fun φ : ℝ => Real.log (2 * Real.pi - φ) - Real.log Real.pi)
          volume 0 (2 * Real.pi) := by
        have hsub : IntervalIntegrable (fun φ : ℝ => Real.log (2 * Real.pi - φ)) volume 0 (2 * Real.pi) := by
          simpa using (hlog0.comp_sub_left (2 * Real.pi)).symm
        exact hsub.sub intervalIntegrable_const
      refine h1.congr_ae ?_
      have hne0 : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne0] with φ hφ hφne
      rw [Set.uIoc_of_le (by positivity)] at hφ
      have hpos : 2 * Real.pi - φ ≠ 0 := sub_ne_zero.mpr (Ne.symm hφne)
      exact (Real.log_div hpos Real.pi_pos.ne').symm
    exact (intervalIntegrable_const.add hlog1.abs).add hlog2.abs
  refine hdom.mono_fun' hmeas ?_
  have hne0 : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne0] with φ hφ hφne
  rw [Set.uIoc_of_le (by positivity)] at hφ
  rw [Real.norm_eq_abs, hnorm_eq φ]
  have hφlt : φ < 2 * Real.pi := lt_of_le_of_ne hφ.2 hφne
  have hsin_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith)
  have hsin_le : 2 * |Real.sin (φ / 2)| ≤ 2 := by
    rw [abs_of_pos hsin_pos]; linarith [Real.sin_le_one (φ / 2)]
  have hlow : min (φ / Real.pi) ((2 * Real.pi - φ) / Real.pi) ≤ 2 * |Real.sin (φ / 2)| := by
    rw [abs_of_pos hsin_pos]
    by_cases hmid : φ ≤ Real.pi
    · have h1 := Real.mul_le_sin (by linarith [hφ.1] : 0 ≤ φ / 2) (by linarith : φ / 2 ≤ Real.pi / 2)
      have h2 : φ / Real.pi ≤ 2 * Real.sin (φ / 2) := by
        have : 2 / Real.pi * (φ / 2) = φ / Real.pi := by ring
        linarith
      exact le_trans (min_le_left _ _) h2
    · push Not at hmid
      have h1 := Real.mul_le_sin (by linarith : 0 ≤ Real.pi - φ / 2)
        (by linarith : Real.pi - φ / 2 ≤ Real.pi / 2)
      rw [Real.sin_pi_sub] at h1
      have h2 : (2 * Real.pi - φ) / Real.pi ≤ 2 * Real.sin (φ / 2) := by
        have : 2 / Real.pi * (Real.pi - φ / 2) = (2 * Real.pi - φ) / Real.pi := by
          field_simp [Real.pi_pos.ne']
        linarith
      exact le_trans (min_le_right _ _) h2
  have hmin_pos : 0 < min (φ / Real.pi) ((2 * Real.pi - φ) / Real.pi) :=
    lt_min (div_pos hφ.1 Real.pi_pos) (div_pos (by linarith) Real.pi_pos)
  have hlog_upper : Real.log (2 * |Real.sin (φ / 2)|) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) hsin_le
  have hlog_lower : -( |Real.log (φ / Real.pi)| + |Real.log ((2 * Real.pi - φ) / Real.pi)| ) ≤
      Real.log (2 * |Real.sin (φ / 2)|) := by
    have hle := Real.log_le_log hmin_pos hlow
    rcases min_cases (φ / Real.pi) ((2 * Real.pi - φ) / Real.pi) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm] at hle
      linarith [neg_abs_le (Real.log (φ / Real.pi)), abs_nonneg (Real.log ((2 * Real.pi - φ) / Real.pi))]
    · rw [hm] at hle
      linarith [neg_abs_le (Real.log ((2 * Real.pi - φ) / Real.pi)), abs_nonneg (Real.log (φ / Real.pi))]
  rw [abs_le]
  constructor
  · linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · linarith [abs_nonneg (Real.log (φ / Real.pi)), abs_nonneg (Real.log ((2 * Real.pi - φ) / Real.pi))]

/-- Unit-circle case of 1D Jensen via the 3-line doubling trick:
I = int log |1 - e^{2i phi}| = int log |1 - e^{i phi}| + int log |1 + e^{i phi}| = I + I => I = 0. -/
private lemma integral_log_norm_one_sub_exp_eq_one :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ = 0 := by
  let f : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖
  have hper : Function.Periodic f (2 * Real.pi) := by
    intro φ
    dsimp only [f]
    congr 2
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
  have hf_int : IntervalIntegrable f volume 0 (2 * Real.pi) :=
    intervalIntegrable_log_norm_one_sub_exp
  have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
    have heq : (fun φ : ℝ => Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖) =
        fun φ => f (φ + Real.pi) := by
      ext φ; dsimp only [f]
      congr 2
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
        Complex.exp_pi_mul_I]
      ring
    rw [heq, intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) Real.pi]
    simpa using hper.intervalIntegral_add_eq Real.pi 0
  have hdouble : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (2 * φ))‖ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
    have hcomp : ∫ φ in (0 : ℝ)..(2 * Real.pi), f (2 * φ) =
        (2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..(4 * Real.pi), f u := by
      have h := intervalIntegral.integral_comp_mul_left f (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ))
        (by norm_num : (2 : ℝ) ≠ 0)
      simp only [mul_zero, smul_eq_mul, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring] at h
      exact h
    have heq : (fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (2 * φ))‖) =
        fun φ => f (2 * φ) := by
      ext φ; dsimp only [f]; push_cast; rfl
    rw [heq, hcomp]
    have hf_int2 : IntervalIntegrable f volume (2 * Real.pi) (4 * Real.pi) := by
      have := hf_int.comp_sub_right (2 * Real.pi)
      have hper_eq : (fun x => f (x - 2 * Real.pi)) = f := funext fun x => hper.sub_eq x
      rw [hper_eq] at this
      simpa [show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring,
        show (2 * Real.pi : ℝ) + 2 * Real.pi = 4 * Real.pi by ring] using this
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_int hf_int2]
    have hper2 : ∫ u in (2 * Real.pi)..(4 * Real.pi), f u = ∫ u in (0 : ℝ)..(2 * Real.pi), f u := by
      have := hper.intervalIntegral_add_eq (2 * Real.pi) 0
      simpa [show (2 * Real.pi : ℝ) + 2 * Real.pi = 4 * Real.pi by ring] using this
    rw [hper2]; ring
  have hfactor : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * (2 * φ))‖ =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) +
      ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖ := by
    have hint_plus : IntervalIntegrable
        (fun φ : ℝ => Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖) volume 0 (2 * Real.pi) := by
      have heq : (fun φ : ℝ => Real.log ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖) =
          fun φ => f (φ + Real.pi) := by
        ext φ; dsimp only [f]
        congr 2
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
          Complex.exp_pi_mul_I]
        ring
      rw [heq]
      have hper_int : IntervalIntegrable f volume Real.pi (3 * Real.pi) := by
        have h1 : IntervalIntegrable f volume Real.pi (2 * Real.pi) :=
          hf_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)))
        have h2 : IntervalIntegrable f volume (2 * Real.pi) (3 * Real.pi) := by
          have := (hf_int.mono_set (uIcc_subset_uIcc_left
            (mem_uIcc.mpr (Or.inl ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)))).comp_sub_right (2 * Real.pi)
          have hper_eq : (fun x => f (x - 2 * Real.pi)) = f := funext fun x => hper.sub_eq x
          rw [hper_eq] at this
          simpa [show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring,
            show (Real.pi : ℝ) + 2 * Real.pi = 3 * Real.pi by ring] using this
        exact h1.trans h2
      have hsh := hper_int.comp_add_right Real.pi
      simpa [show (Real.pi : ℝ) - Real.pi = 0 by ring,
        show (3 * Real.pi : ℝ) - Real.pi = 2 * Real.pi by ring] using hsh
    rw [← intervalIntegral.integral_add hf_int hint_plus]
    refine intervalIntegral.integral_congr_ae ?_
    have hbad : ∀ᵐ φ ∂volume, φ ≠ 0 ∧ φ ≠ Real.pi ∧ φ ≠ 2 * Real.pi := by
      have h0 : ∀ᵐ φ : ℝ ∂volume, φ ≠ 0 := by rw [ae_iff]; simp
      have h1 : ∀ᵐ φ : ℝ ∂volume, φ ≠ Real.pi := by rw [ae_iff]; simp
      have h2 : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
      filter_upwards [h0, h1, h2] with φ a b c using ⟨a, b, c⟩
    filter_upwards [hbad] with φ ⟨h0, h1, h2⟩ hmem
    rw [Set.uIoc_of_le (by positivity)] at hmem
    have hprod : (1 : ℂ) - Complex.exp (Complex.I * (2 * φ)) =
        ((1 : ℂ) - Complex.exp (Complex.I * φ)) * ((1 : ℂ) + Complex.exp (Complex.I * φ)) := by
      have hsq : Complex.exp (Complex.I * (2 * φ)) = Complex.exp (Complex.I * φ) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      rw [hsq]; ring
    have hne1 : ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro heq
      have hsin : Real.sin φ = 0 := by
        have := congrArg Complex.im heq.symm
        simpa [exp_I_mul_im] using this
      rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
      have hk_gt : (0 : ℤ) < k := by
        by_contra hle; push Not at hle
        have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
        linarith [hmem.1]
      have hk_lt : k < 2 := by
        by_contra hge; push Not at hge
        have : 2 * Real.pi ≤ (k : ℝ) * Real.pi := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith [Real.pi_pos]
        exact h2 (by linarith [hmem.2])
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [Int.cast_one, one_mul] at hk
      exact h1 hk.symm
    have hne2 : ‖(1 : ℂ) + Complex.exp (Complex.I * φ)‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro heq
      have hsin : Real.sin φ = 0 := by
        have := congrArg Complex.im heq
        simpa [exp_I_mul_im] using this
      rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
      have hk_gt : (0 : ℤ) < k := by
        by_contra hle; push Not at hle
        have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
        linarith [hmem.1]
      have hk_lt : k < 2 := by
        by_contra hge; push Not at hge
        have : 2 * Real.pi ≤ (k : ℝ) * Real.pi := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
          nlinarith [Real.pi_pos]
        exact h2 (by linarith [hmem.2])
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [Int.cast_one, one_mul] at hk
      exact h1 hk.symm
    rw [hprod, norm_mul, Real.log_mul hne1 hne2]
  linarith

/-- Full 1D Jensen formula for all w : ℂ:
int_0^{2pi} log ‖1 - w * exp(I * phi)‖ dphi = 2 * pi * max 0 (log ‖w‖). -/
private lemma jensen_linear_one (w : ℂ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) - w * Complex.exp (Complex.I * φ)‖ =
      2 * Real.pi * max 0 (Real.log ‖w‖) := by
  by_cases hz0 : w = 0
  · subst hz0; simp
  set r : ℝ := ‖w‖
  have hrpos : 0 < r := norm_pos_iff.mpr hz0
  set α : ℝ := Complex.arg w
  have hz_polar : w = (r : ℂ) * Complex.exp (Complex.I * α) := by
    have := Complex.norm_mul_exp_arg_mul_I w
    simpa [r, α, mul_comm Complex.I] using this.symm
  have hshift : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(1 : ℂ) - w * Complex.exp (Complex.I * φ)‖ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ := by
    let g : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro φ; dsimp only [g]; congr 3
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
    have heq : (fun φ : ℝ => Real.log ‖(1 : ℂ) - w * Complex.exp (Complex.I * φ)‖) =
        fun φ => g (φ + α) := by
      ext φ; dsimp only [g]; rw [hz_polar, mul_assoc, ← Complex.exp_add]
      congr 3; push_cast; ring
    rw [heq, intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) α]
    simpa using hper.intervalIntegral_add_eq α 0
  rw [hshift]
  rcases lt_trichotomy r 1 with hr1 | hr1 | hr1
  · rw [integral_log_norm_one_sub_exp_lt_one hrpos.le hr1,
      max_eq_left (Real.log_nonpos hrpos.le hr1.le), mul_zero]
  · rw [hr1]
    simp only [Complex.ofReal_one, one_mul, Real.log_one, max_self, mul_zero]
    exact integral_log_norm_one_sub_exp_eq_one
  · have hinv0 : 0 < r⁻¹ := inv_pos.mpr hrpos
    have hinv1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
    have hne_inv : ∀ φ : ℝ, ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))‖ ≠ 0 := by
      intro φ
      rw [norm_ne_zero_iff]
      intro h0
      have hnorm := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hinv0,
        Complex.norm_exp_I_mul_ofReal, mul_one] at hnorm
      linarith
    have hfac : ∀ φ : ℝ,
        Real.log ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)‖ =
          Real.log r + Real.log ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))‖ := by
      intro φ
      have hrew : (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ) =
          -(r : ℂ) * Complex.exp (Complex.I * φ) *
            ((1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))) := by
        have hexp : Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * (-φ : ℝ)) = 1 := by
          rw [← Complex.exp_add, show Complex.I * ↑φ + Complex.I * ↑(-φ) = 0 by push_cast; ring,
            Complex.exp_zero]
        calc (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * φ)
            = (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * (-φ : ℝ))) -
                (r : ℂ) * Complex.exp (Complex.I * φ) := by
              rw [hexp, ← Complex.ofReal_mul, mul_inv_cancel₀ hrpos.ne',
                Complex.ofReal_one, mul_one]
          _ = -(r : ℂ) * Complex.exp (Complex.I * φ) *
                ((1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))) := by ring
      rw [hrew, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hrpos, Complex.norm_exp_I_mul_ofReal, mul_one]
      exact Real.log_mul hrpos.ne' (hne_inv φ)
    simp_rw [hfac]
    have hcont : Continuous (fun φ : ℝ =>
        Real.log ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))‖) :=
      Continuous.log (by fun_prop) hne_inv
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable _ _)]
    have hneg_int : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * (-φ : ℝ))‖ = 0 := by
      let h0 : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - ((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * φ)‖
      have hper : Function.Periodic h0 (2 * Real.pi) := by
        intro φ; dsimp only [h0]; congr 3
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
      change ∫ φ in (0 : ℝ)..(2 * Real.pi), h0 (-φ) = 0
      rw [intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 2 * Real.pi), neg_zero]
      have hsh := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
      simp only [neg_add_cancel, zero_add] at hsh
      rw [hsh]
      exact integral_log_norm_one_sub_exp_lt_one hinv0.le hinv1
    rw [hneg_int, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      max_eq_right (Real.log_nonneg hr1.le)]

/-- Integrability of log ‖1 + z * exp(2 * I * theta)‖ on [0, 2pi] for every z : ℂ. -/
lemma intervalIntegrable_log_norm_one_add_exp_two (z : ℂ) :
    IntervalIntegrable (fun θ : ℝ => Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖)
      volume 0 (2 * Real.pi) := by
  let g : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - (-z) * Complex.exp (Complex.I * φ)‖
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro φ; dsimp only [g]; congr 3
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
  have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) := by
    by_cases hz0 : ‖z‖ = 1
    · set α := Complex.arg (-z)
      have hnz : -z = Complex.exp (Complex.I * α) := by
        have := Complex.norm_mul_exp_arg_mul_I (-z)
        rw [norm_neg, hz0, Complex.ofReal_one, one_mul] at this
        simpa [α, mul_comm Complex.I] using this.symm
      have heq2 : g = fun φ : ℝ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * ((φ + α : ℝ) : ℂ))‖ := by
        ext φ; dsimp only [g]; rw [hnz, ← Complex.exp_add]; congr 3; push_cast; ring
      rw [heq2]
      let f0 : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖
      have hper0 : Function.Periodic f0 (2 * Real.pi) := by
        intro φ; dsimp only [f0]; congr 2
        rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
      have hf0 : IntervalIntegrable f0 volume 0 (2 * Real.pi) := intervalIntegrable_log_norm_one_sub_exp
      have hper_all : ∀ a b : ℝ, IntervalIntegrable f0 volume a b := by
        intro a b
        have hshift_int : ∀ k : ℤ, IntervalIntegrable f0 volume (k * (2 * Real.pi)) ((k + 1) * (2 * Real.pi)) := by
          intro k
          have hk : (fun x => f0 (x - k * (2 * Real.pi))) = f0 := funext fun x => by
            have := hper0.int_mul (-k) x
            simpa [sub_eq_add_neg, neg_mul] using this
          have h := hf0.comp_sub_right (k * (2 * Real.pi))
          rw [hk] at h
          simpa [show (0 : ℝ) + k * (2 * Real.pi) = k * (2 * Real.pi) by ring,
            show 2 * Real.pi + k * (2 * Real.pi) = (k + 1) * (2 * Real.pi) by ring] using h
        have hcov : ∀ m : ℕ, ∀ k : ℤ,
            IntervalIntegrable f0 volume (k * (2 * Real.pi)) ((k + m) * (2 * Real.pi)) := by
          intro m; induction m with
          | zero => intro k; simp
          | succ m ih =>
            intro k
            have hstep := hshift_int (k + (m : ℤ))
            refine (ih k).trans ?_
            convert hstep using 1 <;> (push_cast; ring)
        set k0 : ℤ := ⌊min a b / (2 * Real.pi)⌋
        set k1 : ℤ := ⌈max a b / (2 * Real.pi)⌉
        have hk0 : (k0 : ℝ) * (2 * Real.pi) ≤ min a b :=
          (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
        have hk1 : max a b ≤ (k1 : ℝ) * (2 * Real.pi) :=
          (div_le_iff₀ (by positivity)).mp (Int.le_ceil _)
        have hle : k0 ≤ k1 := by
          have : (k0 : ℝ) * (2 * Real.pi) ≤ (k1 : ℝ) * (2 * Real.pi) :=
            le_trans hk0 (le_trans min_le_max hk1)
          have : (k0 : ℝ) ≤ (k1 : ℝ) := le_of_mul_le_mul_right this (by positivity)
          exact_mod_cast this
        have hbig := hcov (k1 - k0).toNat k0
        have heq_end : (k0 : ℝ) + ((k1 - k0).toNat : ℝ) = (k1 : ℝ) := by
          have h1 : k0 + ((k1 - k0).toNat : ℤ) = k1 := by omega
          exact_mod_cast h1
        rw [heq_end] at hbig
        refine hbig.mono_set ?_
        rw [Set.uIcc_of_le (le_trans hk0 (le_trans min_le_max hk1))]
        intro x hx
        rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨le_trans hk0 (le_trans (min_le_left a b) h1), le_trans h2 (le_trans (le_max_right a b) hk1)⟩
        · exact ⟨le_trans hk0 (le_trans (min_le_right a b) h1), le_trans h2 (le_trans (le_max_left a b) hk1)⟩
      have hsh := (hper_all α (2 * Real.pi + α)).comp_add_right α
      dsimp only [f0] at hsh
      simp only [Complex.ofReal_add] at hsh
      simpa [show (α : ℝ) - α = 0 by ring, show (2 * Real.pi + α) - α = 2 * Real.pi by ring] using hsh
    · refine Continuous.intervalIntegrable ?_ _ _
      refine Continuous.log (by fun_prop) fun φ => ?_
      rw [norm_ne_zero_iff]
      intro h0
      have hnorm := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_one, norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal, mul_one] at hnorm
      exact hz0 hnorm.symm
  have hg_int2 : IntervalIntegrable g volume (2 * Real.pi) (4 * Real.pi) := by
    have h := hg_int.comp_sub_right (2 * Real.pi)
    have hper_eq : (fun x => g (x - 2 * Real.pi)) = g := funext fun x => hper.sub_eq x
    rw [hper_eq] at h
    simpa [show (0 : ℝ) + 2 * Real.pi = 2 * Real.pi by ring,
      show (2 * Real.pi : ℝ) + 2 * Real.pi = 4 * Real.pi by ring] using h
  have hg_04 : IntervalIntegrable g volume 0 (4 * Real.pi) := hg_int.trans hg_int2
  have hcomp : IntervalIntegrable (fun θ : ℝ => g (2 * θ)) volume 0 (2 * Real.pi) := by
    have h := IntervalIntegrable.comp_mul_left (c := (2 : ℝ)) hg_04
    simpa [show (0 : ℝ) / 2 = 0 by norm_num, show (4 * Real.pi : ℝ) / 2 = 2 * Real.pi by ring] using h
  have heq : (fun θ : ℝ => Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖) =
      fun θ => g (2 * θ) := by
    ext θ; dsimp only [g]; congr 2; push_cast; ring_nf
  rw [heq]
  exact hcomp

/-- Full 1D Jensen formula for all z : ℂ:
(1 / (2pi)) * int_0^{2pi} log ‖1 + z * exp(2 * I * theta)‖ dtheta = max 0 (log ‖z‖). -/
theorem jensen_linear_two (z : ℂ) :
    (1 / (2 * Real.pi)) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖ =
      max 0 (Real.log ‖z‖) := by
  let g : ℝ → ℝ := fun φ => Real.log ‖(1 : ℂ) - (-z) * Complex.exp (Complex.I * φ)‖
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro φ; dsimp only [g]; congr 3
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_mul_two_pi, mul_one]
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ := by
    have heq : (fun θ : ℝ => Real.log ‖(1 : ℂ) + z * Complex.exp (2 * Complex.I * θ)‖) =
        fun θ => g (2 * θ) := by
      ext θ; dsimp only [g]; congr 2; push_cast; ring_nf
    rw [heq]
    have hcomp := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ))
      (by norm_num : (2 : ℝ) ≠ 0)
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [hcomp, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring]
    have hg_04 : IntervalIntegrable g volume 0 (4 * Real.pi) := by
      have h02 := intervalIntegrable_log_norm_one_add_exp_two z
      rw [heq] at h02
      have h := IntervalIntegrable.comp_mul_left (c := (1 / 2 : ℝ)) h02
      convert h using 1
      · ext x; congr 1; ring
      · norm_num
      · ring
    have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) :=
      hg_04.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)))
    have hg_int2 : IntervalIntegrable g volume (2 * Real.pi) (4 * Real.pi) :=
      hg_04.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)))
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_int hg_int2]
    have hper2 : ∫ u in (2 * Real.pi)..(4 * Real.pi), g u = ∫ u in (0 : ℝ)..(2 * Real.pi), g u := by
      have := hper.intervalIntegral_add_eq (2 * Real.pi) 0
      simpa [show (2 * Real.pi : ℝ) + 2 * Real.pi = 4 * Real.pi by ring] using this
    rw [hper2]; ring
  rw [h2, jensen_linear_one (-z), norm_neg]
  field_simp [Real.pi_pos.ne']

/-! ### Section 2: Frobenius norm, Weyl's eigenvalue inequality, and charpoly factorization -/

noncomputable def frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  √(∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2)

lemma frobNorm_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frobNorm M :=
  Real.sqrt_nonneg _

lemma frobNorm_neg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : frobNorm (-M) = frobNorm M := by
  unfold frobNorm
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

lemma frobNorm_add_le {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (P + Q) ≤ frobNorm P + frobNorm Q := by
  unfold frobNorm
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun p => ‖P p.1 p.2‖) (fun p => ‖Q p.1 p.2‖)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hCS
  have h1 : ∑ i : Fin d, ∑ j : Fin d, ‖(P + Q) i j‖ ^ 2 ≤
      (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2) +
        2 * (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ * ‖Q i j‖) +
        (∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have htri : ‖P i j + Q i j‖ ≤ ‖P i j‖ + ‖Q i j‖ := norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    simp only [Matrix.add_apply]; linarith
  have hP_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hQ_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (√(∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2) +
      √(∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2)) ^ 2 =
      (∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2) +
        2 * (√(∑ i : Fin d, ∑ j : Fin d, ‖P i j‖ ^ 2) * √(∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2)) +
        (∑ i : Fin d, ∑ j : Fin d, ‖Q i j‖ ^ 2) := by
    nlinarith [Real.sq_sqrt hP_nn, Real.sq_sqrt hQ_nn]
  linarith

lemma quadForm_le_frobNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    ‖∑ i : Fin d, ∑ j : Fin d, conj (v i) * M i j * v j‖ ≤ frobNorm M * ‖v‖ ^ 2 := by
  have h1 : ‖∑ i : Fin d, ∑ j : Fin d, conj (v i) * M i j * v j‖ ≤
      ∑ p : Fin d × Fin d, ‖M p.1 p.2‖ * (‖v p.1‖ * ‖v p.2‖) := by
    rw [Fintype.sum_prod_type]
    calc ‖∑ i : Fin d, ∑ j : Fin d, conj (v i) * M i j * v j‖
        ≤ ∑ i : Fin d, ‖∑ j : Fin d, conj (v i) * M i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖conj (v i) * M i j * v j‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ * (‖v i‖ * ‖v j‖) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]; ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun p => ‖M p.1 p.2‖) (fun p => ‖v p.1‖ * ‖v p.2‖)
  have hv_sq : √(∑ p : Fin d × Fin d, (‖v p.1‖ * ‖v p.2‖) ^ 2) = ‖v‖ ^ 2 := by
    have hsum : ∑ p : Fin d × Fin d, (‖v p.1‖ * ‖v p.2‖) ^ 2 = (‖v‖ ^ 2) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hnorm : ∑ i : Fin d, ‖v i‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ∑ j : Fin d, (‖v i‖ * ‖v j‖) ^ 2
          = (∑ i : Fin d, ‖v i‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (‖v‖ ^ 2) ^ 2 := by rw [hnorm]; ring
    rw [hsum, Real.sqrt_sq (sq_nonneg _)]
  have hM_sq : √(∑ p : Fin d × Fin d, ‖M p.1 p.2‖ ^ 2) = frobNorm M := by
    unfold frobNorm; rw [Fintype.sum_prod_type]
  rw [hM_sq, hv_sq] at hCS
  exact le_trans h1 hCS

/-- Sorted real eigenvalues of a Hermitian matrix. -/
noncomputable def sortedEig {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    Fin d → ℝ :=
  hH.eigenvalues ∘ Tuple.sort hH.eigenvalues

lemma sortedEig_monotone {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    Monotone (sortedEig hH) :=
  Tuple.monotone_sort hH.eigenvalues

lemma sortedEig_congr {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : X = Y) (k : Fin d) :
    sortedEig hX k = sortedEig hY k := by
  subst h; rfl

lemma sum_sortedEig {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    ∑ i : Fin d, f (sortedEig hH i) = ∑ i : Fin d, f (hH.eigenvalues i) := by
  unfold sortedEig
  exact Equiv.sum_comp (Tuple.sort hH.eigenvalues) (fun j => f (hH.eigenvalues j))

lemma abs_sortedEig_le_frobNorm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (k : Fin d) :
    |sortedEig hH k| ≤ frobNorm H := by
  set j := Tuple.sort hH.eigenvalues k
  set v : EuclideanSpace ℂ (Fin d) := hH.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have hquad : ∑ a : Fin d, ∑ b : Fin d, conj (v a) * H a b * v b = (hH.eigenvalues j : ℂ) := by
    have hmul := hH.mulVec_eigenvectorBasis j
    have h1 : ∀ a : Fin d, ∑ b : Fin d, conj (v a) * H a b * v b =
        (hH.eigenvalues j : ℂ) * (conj (v a) * v a) := by
      intro a
      have ha := congrFun hmul a
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul] at ha
      have hfac : ∑ b : Fin d, conj (v a) * H a b * v b =
          conj (v a) * ∑ b : Fin d, H a b * v b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hfac, ha]; ring
    simp_rw [h1, ← Finset.mul_sum]
    have hsum1 : ∑ a : Fin d, conj (v a) * v a = 1 := by
      have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j j
      rw [if_pos rfl, PiLp.inner_apply] at h
      convert h using 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [RCLike.inner_apply, mul_comm]
    rw [hsum1, mul_one]
  have hbd := quadForm_le_frobNorm H v
  rw [hquad, hv_norm, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs] at hbd
  exact hbd

lemma det_one_add_smul_eq_prod_roots {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    ((1 : Matrix (Fin d) (Fin d) ℂ) + z • K).det =
      (K.charpoly.roots.map (fun μ => (1 : ℂ) + z * μ)).prod := by
  by_cases hz : z = 0
  · subst hz
    simp only [zero_smul, add_zero, Matrix.det_one, zero_mul, add_zero]
    rw [Multiset.map_const', Multiset.prod_replicate, one_pow]
  have hspl : K.charpoly.Splits := IsAlgClosed.splits K.charpoly
  have hcard_deg : K.charpoly.roots.card = K.charpoly.natDegree :=
    hspl.natDegree_eq_card_roots.symm
  have hcard : K.charpoly.roots.card = d := by
    rw [hcard_deg, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfac : K.charpoly = (K.charpoly.roots.map fun μ => Polynomial.X - Polynomial.C μ).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq K.charpoly_monic hcard_deg).symm
  have heval : K.charpoly.eval (-z⁻¹) = (K.charpoly.roots.map fun μ => -z⁻¹ - μ).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1; ext μ; simp
  have hdet_eq : ((1 : Matrix (Fin d) (Fin d) ℂ) + z • K).det = (-z) ^ d * K.charpoly.eval (-z⁻¹) := by
    rw [Matrix.eval_charpoly]
    have hsc : Matrix.scalar (Fin d) (-z⁻¹) = (-z⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
      Algebra.algebraMap_eq_smul_one (-z⁻¹)
    rw [hsc]
    have hmat : (1 : Matrix (Fin d) (Fin d) ℂ) + z • K =
        (-z) • ((-z⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) - K) := by
      rw [smul_sub, smul_smul, neg_mul_neg, mul_inv_cancel₀ hz, one_smul, sub_eq_add_neg,
        neg_smul, neg_neg]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  rw [hdet_eq, heval]
  have hmul_prod : ∀ (s : Multiset ℂ),
      (-z) ^ s.card * (s.map fun μ => -z⁻¹ - μ).prod = (s.map fun μ => (1 : ℂ) + z * μ).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons, ← ih]
      have h1 : (-z) * (-z⁻¹ - a) = 1 + z * a := by
        rw [mul_sub, neg_mul_neg, mul_inv_cancel₀ hz]; ring
      linear_combination (s.map fun μ => -z⁻¹ - μ).prod * (-z) ^ s.card * h1
  have hfinal := hmul_prod K.charpoly.roots
  rw [hcard] at hfinal
  exact hfinal

/-! ### Section 3: Nonnegative logarithmic determinant defect Psi(A, B, x, y) -/

noncomputable def hermitianSlice {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (Real.cos θ : ℂ) • A + (Real.sin θ : ℂ) • B

lemma hermitianSlice_isHermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (θ : ℝ) :
    (hermitianSlice A B θ).IsHermitian := by
  unfold hermitianSlice
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, hA.eq, hB.eq]
  simp only [RCLike.star_def, Complex.conj_ofReal]

noncomputable def Psi {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (x y : ℝ) : ℝ :=
  if x = 0 ∧ y = 0 then 0
  else
    (d : ℝ) * Real.log 2 +
      (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(hermitianSlice A B θ -
          ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) -
      ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)

/-- Exact representation of Psi(A, B, x, y) as sum of log^+ |mu| over roots mu of (E⁻¹ E^*).charpoly. -/
theorem Psi_eq_sum_roots_and_integrable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {x y : ℝ} (hxy : ¬ (x = 0 ∧ y = 0)) :
    let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
    let E : Matrix (Fin d) (Fin d) ℂ := A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)
    let K : Matrix (Fin d) (Fin d) ℂ := E⁻¹ * Eᴴ
    IntervalIntegrable (fun θ : ℝ => Real.log ‖(hermitianSlice A B θ -
      ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖)
      volume 0 (2 * Real.pi) ∧
    Psi A B x y = (K.charpoly.roots.map (fun μ => max 0 (Real.log ‖μ‖))).sum := by
  intro w E K
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hxy
    have hre := congrArg Complex.re hw0
    have him := congrArg Complex.im hw0
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
    exact ⟨hre, him⟩
  have hE_det : E.det = (-w) ^ d := hdet w
  have hE_det_ne : E.det ≠ 0 := by rw [hE_det]; exact pow_ne_zero d (neg_ne_zero.mpr hw_ne)
  have hE_unit : IsUnit E.det := isUnit_iff_ne_zero.mpr hE_det_ne
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hE_unit
  -- Factor M_θ = (1/2) * e^{-iθ} * E * (1 + e^{2iθ} * K)
  have hM_fac : ∀ θ : ℝ,
      hermitianSlice A B θ - ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        ((1 / 2 : ℂ) * Complex.exp (-Complex.I * θ)) • (E * (1 + Complex.exp (2 * Complex.I * θ) • K)) := by
    intro θ
    have hE_conj : Eᴴ = A - Complex.I • B - (conj w) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      dsimp only [E]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hA.eq, hB.eq]
      simp [Complex.star_def, sub_eq_add_neg]
    have hEK : E * (1 + Complex.exp (2 * Complex.I * θ) • K) =
        E + Complex.exp (2 * Complex.I * θ) • Eᴴ := by
      dsimp only [K]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hEEinv, Matrix.one_mul]
    rw [hEK, smul_add, smul_smul]
    have hexp_mul : ((1 / 2 : ℂ) * Complex.exp (-Complex.I * θ)) * Complex.exp (2 * Complex.I * θ) =
        (1 / 2 : ℂ) * Complex.exp (Complex.I * θ) := by
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; ring
    rw [hexp_mul]
    ext i j
    simp only [hermitianSlice, E, hE_conj, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    have hexp_p : Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hexp_m : Complex.exp (-Complex.I * θ) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
    have hw_c : conj w = (x : ℂ) - Complex.I * (y : ℂ) := by
      dsimp only [w]; simp [map_add, map_mul]; ring
    rw [hexp_p, hexp_m, hw_c]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    dsimp only [w]
    split_ifs
    · linear_combination
        (1 / 2 : ℂ) * (Real.sin θ : ℂ) * (B i j - (y : ℂ)) * hI2 -
        (1 / 2 : ℂ) * (Real.sin θ : ℂ) * (B i j - (y : ℂ)) * (-hI2)
    · linear_combination (Real.sin θ : ℂ) * B i j * hI2
  -- For any μ : ℂ, 1 + e^{2iθ} * μ ≠ 0 for a.e. θ : ℝ
  have hae_factor : ∀ μ : ℂ, ∀ᵐ θ : ℝ ∂volume, (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ ≠ 0 := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ; exact Filter.Eventually.of_forall fun _ => by simp
    -- Set of zeros is countable since exp(2 i θ) = -μ⁻¹ determines θ up to k * π (k : ℤ)
    have hcount : {θ : ℝ | (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ = 0}.Countable := by
      let S := {θ : ℝ | (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ = 0}
      by_cases hne : S.Nonempty
      · obtain ⟨θ₀, hθ₀⟩ := hne
        have hsub : S ⊆ Set.range (fun k : ℤ => θ₀ + (k : ℝ) * Real.pi) := by
          intro θ hθ
          have h1 : Complex.exp (2 * Complex.I * θ) = Complex.exp (2 * Complex.I * θ₀) := by
            have e1 : Complex.exp (2 * Complex.I * θ) * μ = -1 := eq_neg_of_add_eq_zero_right hθ
            have e0 : Complex.exp (2 * Complex.I * θ₀) * μ = -1 := eq_neg_of_add_eq_zero_right hθ₀
            exact mul_right_cancel₀ hμ (e1.trans e0.symm)
          rw [Complex.exp_eq_exp_iff_exists_int] at h1
          obtain ⟨k, hk⟩ := h1
          refine ⟨k, ?_⟩
          have h2 : (2 : ℂ) * Complex.I * ((θ : ℂ) - (θ₀ + (k : ℝ) * Real.pi : ℝ)) = 0 := by
            push_cast; linear_combination hk
          have h3 : (θ : ℂ) = ((θ₀ + (k : ℝ) * Real.pi : ℝ) : ℂ) := by
            have hne2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
            exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hne2)
          exact (Complex.ofReal_injective h3).symm
        exact (Set.countable_range _).mono hsub
      · rw [Set.not_nonempty_iff_eq_empty] at hne; change S.Countable; rw [hne]; exact Set.countable_empty
    rw [ae_iff]
    simpa [not_not] using hcount.measure_zero volume
  have hae_all : ∀ᵐ θ : ℝ ∂volume, ∀ μ ∈ K.charpoly.roots,
      (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ ≠ 0 := by
    induction K.charpoly.roots using Multiset.induction_on with
    | empty => exact Filter.Eventually.of_forall fun _ _ h => absurd h (Multiset.notMem_zero _)
    | cons a s ih =>
      filter_upwards [hae_factor a, ih] with θ ha hs μ hμ
      rw [Multiset.mem_cons] at hμ
      rcases hμ with rfl | hmem
      · exact ha
      · exact hs μ hmem
  -- Express log ‖det M_θ‖ as sum of logs a.e.
  have hae_log : ∀ᵐ θ : ℝ ∂volume,
      Real.log ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ =
        (-(d : ℝ) * Real.log 2 + ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)) +
          (K.charpoly.roots.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum := by
    filter_upwards [hae_all] with θ hθ
    rw [hM_fac θ, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, hE_det,
      det_one_add_smul_eq_prod_roots]
    have hnorm_fac : ‖((1 / 2 : ℂ) * Complex.exp (-Complex.I * θ)) ^ d * (-w) ^ d‖ =
        (2 : ℝ)⁻¹ ^ d * ‖w‖ ^ d := by
      rw [norm_mul, norm_pow, norm_pow, norm_neg, norm_mul,
        show (-Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_I_mul_ofReal, mul_one, norm_div, norm_one,
        Complex.norm_ofNat, one_div]
    rw [← mul_assoc, norm_mul, hnorm_fac]
    have hpos1 : (2 : ℝ)⁻¹ ^ d * ‖w‖ ^ d ≠ 0 :=
      mul_ne_zero (pow_ne_zero d (by norm_num)) (pow_ne_zero d (norm_pos_iff.mpr hw_ne).ne')
    have hprod_ne : ∀ (s : Multiset ℂ), (∀ μ ∈ s, (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ ≠ 0) →
        ‖(s.map fun μ => (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ).prod‖ ≠ 0 ∧
        Real.log ‖(s.map fun μ => (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * μ).prod‖ =
          (s.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        have ha : (1 : ℂ) + Complex.exp (2 * Complex.I * θ) * a ≠ 0 := hs a (Multiset.mem_cons_self _ _)
        obtain ⟨hsne, hslog⟩ := ih fun μ hμ => hs μ (Multiset.mem_cons_of_mem hμ)
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.map_cons, Multiset.sum_cons]
        refine ⟨mul_ne_zero (norm_ne_zero_iff.mpr ha) hsne, ?_⟩
        rw [Real.log_mul (norm_ne_zero_iff.mpr ha) hsne, hslog, mul_comm (Complex.exp _) a]
    obtain ⟨hpne, hplog⟩ := hprod_ne K.charpoly.roots hθ
    rw [Real.log_mul hpos1 hpne, hplog,
      Real.log_mul (pow_ne_zero d (by norm_num)) (pow_ne_zero d (norm_pos_iff.mpr hw_ne).ne'),
      Real.log_pow, Real.log_pow, Real.log_inv]
    have hwnorm : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [w]; ring
    have hlogw : Real.log ‖w‖ = (1 / 2) * Real.log (x ^ 2 + y ^ 2) := by
      rw [← hwnorm, Real.log_pow]; ring
    rw [hlogw]; ring
  -- Integrate the multiset sum term-by-term and apply jensen_linear_two
  have hint_mset : ∀ (s : Multiset ℂ),
      IntervalIntegrable
        (fun θ : ℝ => (s.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum)
        volume 0 (2 * Real.pi) ∧
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (s.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum =
        (s.map fun μ => max 0 (Real.log ‖μ‖)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih
      have ha_int := intervalIntegrable_log_norm_one_add_exp_two a
      have hfun : (fun θ : ℝ => ((a ::ₘ s).map fun μ =>
          Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum) =
          fun θ : ℝ => Real.log ‖(1 : ℂ) + a * Complex.exp (2 * Complex.I * θ)‖ +
            (s.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum := by
        ext θ; simp
      rw [hfun]
      refine ⟨ha_int.add hs_int, ?_⟩
      rw [intervalIntegral.integral_add ha_int hs_int, mul_add, jensen_linear_two a, hs_eq,
        Multiset.map_cons, Multiset.sum_cons]
  obtain ⟨hK_int, hK_eq⟩ := hint_mset K.charpoly.roots
  refine ⟨?_, ?_⟩
  · exact (intervalIntegrable_const.add hK_int).congr_ae
      (MeasureTheory.ae_restrict_of_ae (hae_log.mono fun _ h => h.symm))
  · unfold Psi
    rw [if_neg hxy]
    have hint_congr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(hermitianSlice A B θ -
          ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((-(d : ℝ) * Real.log 2 + ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2)) +
            (K.charpoly.roots.map fun μ => Real.log ‖(1 : ℂ) + μ * Complex.exp (2 * Complex.I * θ)‖).sum) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_log] with θ hθ _
      exact hθ
    rw [hint_congr, intervalIntegral.integral_add intervalIntegrable_const hK_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_add, hK_eq]
    field_simp [Real.pi_pos.ne']
    ring

theorem Psi_eq_sum_roots {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {x y : ℝ} (hxy : ¬ (x = 0 ∧ y = 0)) :
    let w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
    let E : Matrix (Fin d) (Fin d) ℂ := A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)
    let K : Matrix (Fin d) (Fin d) ℂ := E⁻¹ * Eᴴ
    Psi A B x y = (K.charpoly.roots.map (fun μ => max 0 (Real.log ‖μ‖))).sum :=
  (Psi_eq_sum_roots_and_integrable hA hB hdet hxy).2

theorem Psi_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    (x y : ℝ) : 0 ≤ Psi A B x y := by
  by_cases hxy : x = 0 ∧ y = 0
  · unfold Psi; rw [if_pos hxy]
  · rw [Psi_eq_sum_roots hA hB hdet hxy]
    exact Multiset.sum_nonneg fun r hr => by
      obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hr
      exact le_max_left 0 _

/-- Compact support of Psi: Psi(A, B, x, y) = 0 whenever sqrt(x^2 + y^2) > frobNorm A + frobNorm B. -/
theorem Psi_eq_zero_of_large {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {x y : ℝ} (hbig : frobNorm A + frobNorm B < √(x ^ 2 + y ^ 2)) :
    Psi A B x y = 0 := by
  have hrpos : 0 < √(x ^ 2 + y ^ 2) := lt_of_le_of_lt (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)) hbig
  have hxy : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩; simp at hrpos
  rw [Psi_eq_sum_roots hA hB hdet hxy]
  set w : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  set E : Matrix (Fin d) (Fin d) ℂ := A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)
  set K : Matrix (Fin d) (Fin d) ℂ := E⁻¹ * Eᴴ
  have hw_norm : ‖w‖ = √(x ^ 2 + y ^ 2) := by
    have hsq : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w]; ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg w)]
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (by rw [hw_norm]; exact hrpos)
  have hE_unit : IsUnit E.det := isUnit_iff_ne_zero.mpr (by rw [hdet w]; exact pow_ne_zero d (neg_ne_zero.mpr hw_ne))
  -- Every root μ of K.charpoly satisfies ‖μ‖ = 1
  have hroot_norm : ∀ μ ∈ K.charpoly.roots, max 0 (Real.log ‖μ‖) = 0 := by
    intro μ hμ
    have hdet0 : (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - K).det = 0 := by
      have hsc : μ • (1 : Matrix (Fin d) (Fin d) ℂ) = Matrix.scalar (Fin d) μ :=
        (Algebra.algebraMap_eq_smul_one μ).symm
      rw [hsc, ← Matrix.eval_charpoly, ← Polynomial.IsRoot.def]
      exact Polynomial.isRoot_of_mem_roots hμ
    have hdet2 : (μ • E - Eᴴ).det = 0 := by
      have hfac : μ • E - Eᴴ = E * (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - K) := by
        dsimp only [K]
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv E hE_unit, Matrix.one_mul]
      rw [hfac, Matrix.det_mul, hdet0, mul_zero]
    obtain ⟨v0, hv0_ne, hv0_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet2
    let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 v0
    have hv_ne : v ≠ 0 := fun h => hv0_ne (by ext i; exact congrFun (congrArg WithLp.ofLp h) i)
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    -- (μ E - Eᴴ) v = 0 => μ (v^* E v) = v^* Eᴴ v = conj(v^* E v)
    set q : ℂ := ∑ i : Fin d, ∑ j : Fin d, conj (v i) * E i j * v j
    have hq_conj : conj q = ∑ i : Fin d, ∑ j : Fin d, conj (v i) * Eᴴ i j * v j := by
      dsimp only [q]
      rw [map_sum]
      simp_rw [map_sum, map_mul, Complex.conj_conj, Matrix.conjTranspose_apply, Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hq_eq : μ * q = conj q := by
      rw [hq_conj]
      have h0 : ∑ i : Fin d, conj (v i) * ((μ • E - Eᴴ).mulVec v0) i = 0 := by
        rw [hv0_ker]; simp
      have hexp : ∑ i : Fin d, conj (v i) * ((μ • E - Eᴴ).mulVec v0) i =
          μ * q - ∑ i : Fin d, ∑ j : Fin d, conj (v i) * Eᴴ i j * v j := by
        dsimp only [q]
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change conj (v0 i) * ((μ * E i j - Eᴴ i j) * v0 j) =
          μ * (conj (v0 i) * E i j * v0 j) - conj (v0 i) * Eᴴ i j * v0 j
        ring
      rw [hexp] at h0
      exact sub_eq_zero.mp h0
    have hq_ne : q ≠ 0 := by
      have hq_split : q = (∑ i, ∑ j, conj (v i) * A i j * v j) +
          Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j) - w * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        have hvn : ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin d, conj (v i) * v i := by
          rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.ofReal_pow]
          exact (Complex.conj_mul' (v i)).symm
        rw [hvn]
        dsimp only [q, E]
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_sub, mul_add, sub_mul, add_mul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          ring
      have hAB_le : ‖(∑ i, ∑ j, conj (v i) * A i j * v j) +
          Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j)‖ ≤
          (frobNorm A + frobNorm B) * ‖v‖ ^ 2 := by
        calc ‖(∑ i, ∑ j, conj (v i) * A i j * v j) +
              Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j)‖
            ≤ ‖∑ i, ∑ j, conj (v i) * A i j * v j‖ +
              ‖Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j)‖ := norm_add_le _ _
          _ = ‖∑ i, ∑ j, conj (v i) * A i j * v j‖ +
              ‖∑ i, ∑ j, conj (v i) * B i j * v j‖ := by rw [norm_mul, Complex.norm_I, one_mul]
          _ ≤ frobNorm A * ‖v‖ ^ 2 + frobNorm B * ‖v‖ ^ 2 :=
              add_le_add (quadForm_le_frobNorm A v) (quadForm_le_frobNorm B v)
          _ = (frobNorm A + frobNorm B) * ‖v‖ ^ 2 := by ring
      have hlt : ‖(∑ i, ∑ j, conj (v i) * A i j * v j) +
          Complex.I * (∑ i, ∑ j, conj (v i) * B i j * v j)‖ <
          ‖w * ((‖v‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_norm_pos, hw_norm]
        exact lt_of_le_of_lt hAB_le (mul_lt_mul_of_pos_right hbig hv_norm_pos)
      intro hq0
      rw [hq_split, sub_eq_zero] at hq0
      rw [hq0] at hlt
      exact lt_irrefl _ hlt
    have hμ_norm : ‖μ‖ = 1 := by
      have h1 := congrArg norm hq_eq
      rw [norm_mul, RCLike.norm_conj] at h1
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hq_ne) (by linarith [h1])
    rw [hμ_norm, Real.log_one, max_self]
  exact Multiset.sum_eq_zero fun r hr => by
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr
    exact hroot_norm μ hμ

/-- Upper bound on Psi near 0: Psi(A, B, x, y) <= C0 + d * max 0 (-log sqrt(x^2 + y^2)). -/
theorem Psi_le_log_bound {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ x y : ℝ, ¬ (x = 0 ∧ y = 0) →
      Psi A B x y ≤ C0 + (d : ℝ) * max 0 (-Real.log √(x ^ 2 + y ^ 2)) := by
  set R0 : ℝ := frobNorm A + frobNorm B
  set M1 : ℝ := 1 + R0 + frobNorm A + frobNorm B
  have hM1 : 1 ≤ M1 := by
    dsimp only [M1, R0]; linarith [frobNorm_nonneg A, frobNorm_nonneg B]
  set C0 : ℝ := (d : ℝ) * Real.log 2 + Real.log ((Nat.factorial d : ℝ) * M1 ^ d)
  have hfac_ge : (1 : ℝ) ≤ (Nat.factorial d : ℝ) * M1 ^ d := by
    have h1 : (1 : ℝ) ≤ (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
    have h2 : (1 : ℝ) ≤ M1 ^ d := one_le_pow₀ hM1
    nlinarith
  have hC0_nn : 0 ≤ C0 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg hfac_ge)
  refine ⟨C0, hC0_nn, fun x y hxy => ?_⟩
  by_cases hbig : R0 < √(x ^ 2 + y ^ 2)
  · rw [Psi_eq_zero_of_large hA hB hdet hbig]
    exact add_nonneg hC0_nn (mul_nonneg (Nat.cast_nonneg d) (le_max_left 0 _))
  push Not at hbig
  -- On r <= R0, every entry of M_θ(x, y) has norm <= M1, so ‖det M_θ‖ <= d! * M1^d
  have hentry : ∀ θ : ℝ, ∀ i j : Fin d,
      ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j‖ ≤ M1 := by
    intro θ i j
    have hAij : ‖A i j‖ ≤ frobNorm A := by
      unfold frobNorm
      rw [← Real.sqrt_sq (norm_nonneg (A i j))]
      apply Real.sqrt_le_sqrt
      have hinner : ‖A i j‖ ^ 2 ≤ ∑ k : Fin d, ‖A i k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin d => ‖A i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      exact le_trans hinner (Finset.single_le_sum (f := fun k : Fin d => ∑ l : Fin d, ‖A k l‖ ^ 2)
        (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i))
    have hBij : ‖B i j‖ ≤ frobNorm B := by
      unfold frobNorm
      rw [← Real.sqrt_sq (norm_nonneg (B i j))]
      apply Real.sqrt_le_sqrt
      have hinner : ‖B i j‖ ^ 2 ≤ ∑ k : Fin d, ‖B i k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin d => ‖B i k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      exact le_trans hinner (Finset.single_le_sum (f := fun k : Fin d => ∑ l : Fin d, ‖B k l‖ ^ 2)
        (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i))
    have hdot : |x * Real.cos θ + y * Real.sin θ| ≤ √(x ^ 2 + y ^ 2) := by
      have hsq : (x * Real.cos θ + y * Real.sin θ) ^ 2 ≤ x ^ 2 + y ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq θ
        have hnn : 0 ≤ (x * Real.sin θ - y * Real.cos θ) ^ 2 := sq_nonneg _
        have heq : (x * Real.cos θ + y * Real.sin θ) ^ 2 + (x * Real.sin θ - y * Real.cos θ) ^ 2 =
            x ^ 2 + y ^ 2 := by linear_combination (x ^ 2 + y ^ 2) * hsc
        linarith
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    simp only [hermitianSlice, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    calc ‖(Real.cos θ : ℂ) * A i j + (Real.sin θ : ℂ) * B i j -
          ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) * (if i = j then 1 else 0)‖
        ≤ ‖(Real.cos θ : ℂ) * A i j‖ + ‖(Real.sin θ : ℂ) * B i j‖ +
          ‖((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) * (if i = j then 1 else 0)‖ := by
            calc _ ≤ ‖(Real.cos θ : ℂ) * A i j + (Real.sin θ : ℂ) * B i j‖ +
                  ‖((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) * (if i = j then 1 else 0)‖ :=
                  norm_sub_le _ _
              _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ frobNorm A + frobNorm B + R0 := by
          have hc1 : ‖(Real.cos θ : ℂ) * A i j‖ ≤ frobNorm A := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)) hAij
          have hs1 : ‖(Real.sin θ : ℂ) * B i j‖ ≤ frobNorm B := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)) hBij
          have hd1 : ‖((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) * (if i = j then 1 else 0)‖ ≤ R0 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            split_ifs
            · rw [norm_one, mul_one]; exact le_trans hdot hbig
            · rw [norm_zero, mul_zero]; exact add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
          linarith
      _ ≤ M1 := by dsimp only [M1]; linarith
  have hdet_le : ∀ θ : ℝ,
      Real.log ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ ≤
        Real.log ((Nat.factorial d : ℝ) * M1 ^ d) := by
    intro θ
    set M := hermitianSlice A B θ -
      ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
    by_cases hM0 : M.det = 0
    · rw [hM0, norm_zero, Real.log_zero]; exact Real.log_nonneg hfac_ge
    have hnorm_le : ‖M.det‖ ≤ (Nat.factorial d : ℝ) * M1 ^ d := by
      rw [Matrix.det_apply]
      calc ‖∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i‖
          ≤ ∑ σ : Equiv.Perm (Fin d), ‖Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i‖ := norm_sum_le _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin d), M1 ^ d := by
            refine Finset.sum_le_sum fun σ _ => ?_
            have hsign : ‖Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i‖ = ‖∏ i : Fin d, M (σ i) i‖ := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, norm_prod]
            calc ∏ i : Fin d, ‖M (σ i) i‖ ≤ ∏ _i : Fin d, M1 :=
                  Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hentry θ (σ i) i)
              _ = M1 ^ d := by simp
        _ = (Nat.factorial d : ℝ) * M1 ^ d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact Real.log_le_log (norm_pos_iff.mpr hM0) hnorm_le
  -- Bound the integral in Psi
  unfold Psi
  rw [if_neg hxy]
  have hint_M : IntervalIntegrable (fun θ : ℝ => Real.log ‖(hermitianSlice A B θ -
      ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖)
      volume 0 (2 * Real.pi) :=
    (Psi_eq_sum_roots_and_integrable hA hB hdet hxy).1
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ ≤
      2 * Real.pi * Real.log ((Nat.factorial d : ℝ) * M1 ^ d) := by
    have h := intervalIntegral.integral_mono_on (by positivity) hint_M intervalIntegrable_const
      (fun θ _ => hdet_le θ)
    simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
  have hlogr : ((d : ℝ) / 2) * Real.log (x ^ 2 + y ^ 2) = (d : ℝ) * Real.log √(x ^ 2 + y ^ 2) := by
    have hrpos : 0 < x ^ 2 + y ^ 2 := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun hy => hxy ⟨hx, hy⟩
        nlinarith [sq_pos_of_ne_zero hy]
      · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]
    rw [Real.log_sqrt hrpos.le]; ring
  have h1 : (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.log ‖(hermitianSlice A B θ -
        ((x * Real.cos θ + y * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ ≤
      Real.log ((Nat.factorial d : ℝ) * M1 ^ d) := by
    have hmul := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hcan : (1 / (2 * Real.pi)) * (2 * Real.pi * Real.log ((Nat.factorial d : ℝ) * M1 ^ d)) =
        Real.log ((Nat.factorial d : ℝ) * M1 ^ d) := by field_simp [Real.pi_pos.ne']
    linarith
  rw [hlogr, sub_eq_add_neg, ← mul_neg]
  have hneg_le : -Real.log √(x ^ 2 + y ^ 2) ≤ max 0 (-Real.log √(x ^ 2 + y ^ 2)) := le_max_right _ _
  have hd_mul : (d : ℝ) * (-Real.log √(x ^ 2 + y ^ 2)) ≤ (d : ℝ) * max 0 (-Real.log √(x ^ 2 + y ^ 2)) :=
    mul_le_mul_of_nonneg_left hneg_le (Nat.cast_nonneg d)
  dsimp only [C0]
  linarith

/-! ### Section 4: The auxiliary function gLog and its exact 1/s^2 integral -/

noncomputable def gLog (v : ℝ) : ℝ :=
  (1 - v) * Real.log |1 - v| + (1 + v) * Real.log |1 + v|

lemma gLog_zero : gLog 0 = 0 := by unfold gLog; simp

lemma gLog_neg (v : ℝ) : gLog (-v) = gLog v := by
  unfold gLog; ring_nf

private lemma continuous_mul_log_abs : Continuous (fun x : ℝ => x * Real.log |x|) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => t * Real.log |t|) =ᶠ[𝓝 x] fun t => t * Real.log (-t) := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      rw [abs_of_neg ht]
    have hc : ContinuousAt (fun t : ℝ => t * Real.log (-t)) x :=
      continuousAt_id.mul (continuousAt_id.neg.log (by dsimp; linarith))
    exact hc.congr hev.symm
  · rw [ContinuousAt, abs_zero, Real.log_zero, mul_zero]
    have hc0 : Tendsto (fun t : ℝ => |(|t| * Real.log |t|)|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h := ((Real.continuous_mul_log.comp continuous_abs).abs).continuousAt (x := (0 : ℝ))
      simpa only [Function.comp_def, abs_zero, Real.log_zero, mul_zero] using h.tendsto
    refine squeeze_zero_norm (fun t => ?_) hc0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
  · have hev : (fun t : ℝ => t * Real.log |t|) =ᶠ[𝓝 x] fun t => t * Real.log t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      rw [abs_of_pos ht]
    exact (Real.continuous_mul_log.continuousAt).congr hev.symm

lemma continuous_gLog : Continuous gLog := by
  unfold gLog
  have h1 : Continuous (fun v : ℝ => (1 - v) * Real.log |1 - v|) :=
    continuous_mul_log_abs.comp (continuous_const.sub continuous_id)
  have h2 : Continuous (fun v : ℝ => (1 + v) * Real.log |1 + v|) :=
    continuous_mul_log_abs.comp (continuous_const.add continuous_id)
  exact h1.add h2

private lemma hasDerivAt_mul_log_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t * Real.log |t|) (Real.log |x| + 1) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : (fun t : ℝ => t * Real.log |t|) =ᶠ[𝓝 x] fun t => t * Real.log (-t) := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      rw [abs_of_neg ht]
    have hd_log : HasDerivAt (fun t : ℝ => Real.log (-t)) (x⁻¹) x := by
      have h1 := (hasDerivAt_neg x).log (by linarith : -x ≠ 0)
      refine h1.congr_deriv ?_
      field_simp [hx]
    have hd := (hasDerivAt_id x).mul hd_log
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [id]
    rw [abs_of_neg hneg]
    field_simp [hx]
  · have hev : (fun t : ℝ => t * Real.log |t|) =ᶠ[𝓝 x] fun t => t * Real.log t := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      rw [abs_of_pos ht]
    have hd := (hasDerivAt_id x).mul (Real.hasDerivAt_log hpos.ne')
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [id]
    rw [abs_of_pos hpos]
    field_simp [hx]

lemma hasDerivAt_gLog {v : ℝ} (h1 : v ≠ 1) (h2 : v ≠ -1) :
    HasDerivAt gLog (Real.log |(1 + v) / (1 - v)|) v := by
  have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
  have hd_add : HasDerivAt (fun t : ℝ => 1 + t) 1 v := by
    simpa using (hasDerivAt_id v).const_add (1 : ℝ)
  have h1ne : 1 - v ≠ 0 := sub_ne_zero.mpr h1.symm
  have h2ne : 1 + v ≠ 0 := by intro h; apply h2; linarith
  have ha := (hasDerivAt_mul_log_abs h1ne).comp v hd_sub
  have hb := (hasDerivAt_mul_log_abs h2ne).comp v hd_add
  refine (ha.add hb).congr_deriv ?_
  rw [abs_div, Real.log_div (abs_pos.mpr h2ne).ne' (abs_pos.mpr h1ne).ne']
  ring

lemma gLog_mono : MonotoneOn gLog (Ici 0) := by
  have h01 : MonotoneOn gLog (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_gLog.continuousOn
    · intro v hv
      rw [interior_Icc] at hv
      exact (hasDerivAt_gLog hv.2.ne (by linarith [hv.1])).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      rw [(hasDerivAt_gLog hv.2.ne (by linarith [hv.1])).deriv]
      apply Real.log_nonneg
      rw [abs_of_pos (div_pos (by linarith [hv.1]) (by linarith [hv.2])), one_le_div (by linarith [hv.2])]
      linarith [hv.1]
  have h1inf : MonotoneOn gLog (Ici (1 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) continuous_gLog.continuousOn
    · intro v hv
      rw [interior_Ici, Set.mem_Ioi] at hv
      exact (hasDerivAt_gLog hv.ne' (by linarith)).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ici, Set.mem_Ioi] at hv
      rw [(hasDerivAt_gLog hv.ne' (by linarith)).deriv]
      apply Real.log_nonneg
      have hneg : 1 - v < 0 := by linarith
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + v), abs_of_neg hneg,
        one_le_div (by linarith : 0 < -(1 - v))]
      linarith
  intro x hx y hy hxy
  by_cases hy1 : y ≤ 1
  · exact h01 ⟨hx, le_trans hxy hy1⟩ ⟨hy, hy1⟩ hxy
  · push Not at hy1
    by_cases hx1 : x ≤ 1
    · exact le_trans (h01 ⟨hx, hx1⟩ ⟨zero_le_one, le_rfl⟩ hx1)
        (h1inf (Set.mem_Ici.mpr le_rfl) hy1.le hy1.le)
    · push Not at hx1
      exact h1inf hx1.le hy1.le hxy

lemma gLog_nonneg (v : ℝ) : 0 ≤ gLog v := by
  have h1 : gLog v = gLog |v| := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv, gLog_neg]
  rw [h1, ← gLog_zero]
  exact gLog_mono (Set.mem_Ici.mpr le_rfl) (abs_nonneg v) (abs_nonneg v)

lemma gLog_le_sqrt (v : ℝ) : gLog v ≤ 6 * √|v| + 6 := by
  have h1 : gLog v = gLog |v| := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv, gLog_neg]
  rw [h1]
  set u := |v|
  have hu : 0 ≤ u := abs_nonneg v
  by_cases hu2 : u ≤ 2
  · have hmono : gLog u ≤ gLog 2 := gLog_mono hu (by norm_num) hu2
    have hg2 : gLog 2 ≤ 6 := by
      unfold gLog
      have h1 : |(1 : ℝ) - 2| = 1 := by norm_num
      have h3 : |(1 : ℝ) + 2| = 3 := by norm_num
      rw [h1, h3, Real.log_one, mul_zero, zero_add]
      have hlog3 : Real.log 3 ≤ 2 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
      linarith
    have hsq : 0 ≤ 6 * √u := by positivity
    linarith
  · push Not at hu2
    have hup : 0 < u := by linarith
    have hum : 0 < u - 1 := by linarith
    have hup1 : 0 < u + 1 := by linarith
    have hg_eq : gLog u = 2 * Real.log (u + 1) + (u - 1) * Real.log ((u + 1) / (u - 1)) := by
      unfold gLog
      rw [abs_of_neg (by linarith : 1 - u < 0), abs_of_pos (by linarith : 0 < 1 + u),
        Real.log_div hup1.ne' hum.ne']
      have h1u : -(1 - u) = u - 1 := by ring
      have hu1 : 1 + u = u + 1 := by ring
      rw [h1u, hu1]
      ring
    have hterm2 : (u - 1) * Real.log ((u + 1) / (u - 1)) ≤ 2 := by
      have hlog : Real.log ((u + 1) / (u - 1)) ≤ (u + 1) / (u - 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hup1 hum)
      have hmul := mul_le_mul_of_nonneg_left hlog hum.le
      have hrhs : (u - 1) * ((u + 1) / (u - 1) - 1) = 2 := by field_simp [hum.ne']; ring
      linarith
    have hterm1 : 2 * Real.log (u + 1) ≤ 6 * √u := by
      have hlog : Real.log (u + 1) = 2 * Real.log (√(u + 1)) := by
        rw [Real.log_sqrt hup1.le]; ring
      have hle1 : Real.log (√(u + 1)) ≤ √(u + 1) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hup1)) (by linarith)
      have hle2 : √(u + 1) ≤ (3 / 2) * √u := by
        have hsq : u + 1 ≤ ((3 / 2) * √u) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hu]; nlinarith
        exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
      linarith
    linarith

lemma gLog_le_sq (v : ℝ) : gLog v ≤ 24 * v ^ 2 := by
  have h1 : gLog v = gLog |v| := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv, gLog_neg]
  rw [h1, ← sq_abs]
  set u := |v|
  have hu : 0 ≤ u := abs_nonneg v
  by_cases hhalf : u ≤ 1 / 2
  · have hmono : MonotoneOn (fun t : ℝ => 2 * t ^ 2 - gLog t) (Icc (0 : ℝ) (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        ((continuous_const.mul (continuous_pow 2)).sub continuous_gLog).continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have hd1 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
          simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv (by ring)
        exact (hd1.sub (hasDerivAt_gLog (by linarith [ht.2]) (by linarith [ht.1]))).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hd1 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
          simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv (by ring)
        have hd : HasDerivAt (fun s : ℝ => 2 * s ^ 2 - gLog s)
            (4 * t - Real.log |(1 + t) / (1 - t)|) t :=
          hd1.sub (hasDerivAt_gLog (by linarith [ht.2]) (by linarith [ht.1]))
        change 0 ≤ deriv (fun s : ℝ => 2 * s ^ 2 - gLog s) t
        rw [hd.deriv]
        have hpos : 0 < (1 + t) / (1 - t) := div_pos (by linarith [ht.1]) (by linarith [ht.2])
        rw [abs_of_pos hpos]
        have hlog := Real.log_le_sub_one_of_pos hpos
        have hrat : (1 + t) / (1 - t) - 1 ≤ 4 * t := by
          have h1t : 0 < 1 - t := by linarith [ht.2]
          rw [show (1 + t) / (1 - t) - 1 = 2 * t / (1 - t) by field_simp [h1t.ne']; ring]
          rw [div_le_iff₀ h1t]
          nlinarith [ht.1, ht.2]
        linarith
    have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hu, hhalf⟩ hu
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, gLog_zero, sub_self] at hge
    nlinarith [sq_nonneg u]
  · push Not at hhalf
    by_cases hu2 : u ≤ 2
    · have hm : gLog u ≤ gLog 2 := gLog_mono hu (by norm_num) hu2
      have hg2 : gLog 2 ≤ 6 := by
        unfold gLog
        have h1' : |(1 : ℝ) - 2| = 1 := by norm_num
        have h3' : |(1 : ℝ) + 2| = 3 := by norm_num
        rw [h1', h3', Real.log_one, mul_zero, zero_add]
        have hlog3 : Real.log 3 ≤ 2 := le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
        linarith
      nlinarith
    · push Not at hu2
      have hsq := gLog_le_sqrt u
      rw [abs_of_nonneg hu] at hsq
      have hrt : √u ≤ u := by
        rw [Real.sqrt_le_left hu]; nlinarith
      nlinarith

lemma intervalIntegrable_log_abs_sub (a b c : ℝ) :
    IntervalIntegrable (fun y : ℝ => Real.log |y - c|) volume a b := by
  have hlog_abs : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable (fun t : ℝ => Real.log |t|) volume (-R) R := by
    intro R hR
    have hpos : IntervalIntegrable (fun t : ℝ => Real.log |t|) volume 0 R := by
      refine (intervalIntegrable_log_zero_to hR).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hR] at ht
      rw [abs_of_pos ht.1]
    have hneg : IntervalIntegrable (fun t : ℝ => Real.log |t|) volume (-R) 0 := by
      have h := (hpos.comp_sub_left 0).symm
      simpa only [zero_sub, abs_neg, neg_zero] using h
    exact hneg.trans hpos
  set R : ℝ := max |a - c| |b - c| + 1
  have hR : 0 ≤ R := by positivity
  have ha_mem : a - c ∈ uIcc (-R) R := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by have := neg_abs_le (a - c); have := le_max_left |a - c| |b - c|; linarith,
      by have := le_abs_self (a - c); have := le_max_left |a - c| |b - c|; linarith⟩
  have hb_mem : b - c ∈ uIcc (-R) R := by
    rw [Set.uIcc_of_le (by linarith)]
    exact ⟨by have := neg_abs_le (b - c); have := le_max_right |a - c| |b - c|; linarith,
      by have := le_abs_self (b - c); have := le_max_right |a - c| |b - c|; linarith⟩
  have hsub := (hlog_abs R hR).mono_set (uIcc_subset_uIcc ha_mem hb_mem)
  have hsh := hsub.comp_sub_right c
  simpa [sub_add_cancel] using hsh

lemma integral_log_abs_sub {M : ℝ} (hM : 0 < M) (c : ℝ) :
    ∫ y in (-M)..M, Real.log |c - y| = 2 * M * Real.log M - 2 * M + M * gLog (c / M) := by
  have hswap : (fun y : ℝ => Real.log |c - y|) = fun y => Real.log |y - c| := by
    ext y; rw [abs_sub_comm]
  rw [hswap]
  let F : ℝ → ℝ := fun y => (y - c) * Real.log |y - c| - y
  have hF_cont : Continuous F :=
    (continuous_mul_log_abs.comp (continuous_id.sub continuous_const)).sub continuous_id
  have hF_deriv : ∀ y : ℝ, y ≠ c → HasDerivAt F (Real.log |y - c|) y := by
    intro y hy
    have hsub : HasDerivAt (fun t : ℝ => t - c) 1 y := by
      simpa using (hasDerivAt_id y).sub_const c
    have h1 := (hasDerivAt_mul_log_abs (sub_ne_zero.mpr hy)).comp y hsub
    exact (h1.sub (hasDerivAt_id y)).congr_deriv (by ring)
  have hint := intervalIntegrable_log_abs_sub (-M) M c
  have hFTC : ∫ y in (-M)..M, Real.log |y - c| = F M - F (-M) := by
    by_cases hc : c ∈ Ioo (-M) M
    · have hint1 : IntervalIntegrable (fun y => Real.log |y - c|) volume (-M) c :=
        intervalIntegrable_log_abs_sub (-M) c c
      have hint2 : IntervalIntegrable (fun y => Real.log |y - c|) volume c M :=
        intervalIntegrable_log_abs_sub c M c
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have h1 : ∫ y in (-M)..c, Real.log |y - c| = F c - F (-M) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hc.1
          (fun y hy => hF_deriv y hy.2.ne) hint1
          (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      have h2 : ∫ y in c..M, Real.log |y - c| = F M - F c :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hc.2
          (fun y hy => hF_deriv y hy.1.ne') hint2
          (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [h1, h2]; ring
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith)
        (fun y hy => hF_deriv y fun hyc => hc (hyc ▸ hy)) hint
        (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hFTC]
  dsimp only [F, gLog]
  have hterm1 : (M - c) * Real.log |M - c| =
      (M - c) * Real.log M + M * ((1 - c / M) * Real.log |1 - c / M|) := by
    by_cases hMc : M - c = 0
    · have hcM : c = M := by linarith
      subst hcM
      simp [div_self hM.ne']
    · have h1c : 1 - c / M ≠ 0 := by
        intro h; apply hMc
        have := congrArg (· * M) h; field_simp [hM.ne'] at this; linarith
      have hfac : |M - c| = M * |1 - c / M| := by
        rw [show M - c = M * (1 - c / M) by field_simp [hM.ne'], abs_mul, abs_of_pos hM]
      rw [hfac, Real.log_mul hM.ne' (abs_pos.mpr h1c).ne']
      field_simp [hM.ne']
  have hterm2 : (-M - c) * Real.log |-M - c| =
      -(M + c) * Real.log M - M * ((1 + c / M) * Real.log |1 + c / M|) := by
    by_cases hMc : M + c = 0
    · have hcM : c = -M := by linarith
      subst hcM
      have hdiv : -M / M = -1 := by field_simp [hM.ne']
      rw [hdiv]
      simp
    · have h1c : 1 + c / M ≠ 0 := by
        intro h; apply hMc
        have := congrArg (· * M) h; field_simp [hM.ne'] at this; linarith
      have hfac : |-M - c| = M * |1 + c / M| := by
        rw [show -M - c = -(M * (1 + c / M)) by field_simp [hM.ne']; ring,
          abs_neg, abs_mul, abs_of_pos hM]
      rw [hfac, Real.log_mul hM.ne' (abs_pos.mpr h1c).ne']
      field_simp [hM.ne']
      ring
  linarith

private lemma integral_log_sin_zero_pi :
    IntervalIntegrable (fun θ : ℝ => Real.log (Real.sin θ)) volume 0 Real.pi ∧
    ∫ θ in (0 : ℝ)..Real.pi, Real.log (Real.sin θ) = -Real.pi * Real.log 2 := by
  have hnorm_eq : ∀ φ : ℝ, ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ = 2 * |Real.sin (φ / 2)| := by
    intro φ
    have hsq : ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ ^ 2 = (2 * |Real.sin (φ / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
      have hre : ((1 : ℂ) - Complex.exp (Complex.I * φ)).re = 1 - Real.cos φ := by
        simp [exp_I_mul_re]
      have him : ((1 : ℂ) - Complex.exp (Complex.I * φ)).im = -Real.sin φ := by
        simp [exp_I_mul_im]
      rw [hre, him]
      have hsc := Real.sin_sq_add_cos_sq φ
      have hhalf : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have := Real.cos_two_mul' (φ / 2)
        have h2 : 2 * (φ / 2) = φ := by ring
        rw [h2] at this
        have hsc2 := Real.sin_sq_add_cos_sq (φ / 2)
        linarith
      linear_combination hsc - 2 * hhalf
    nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp (Complex.I * φ)), abs_nonneg (Real.sin (φ / 2))]
  have hae : ∀ᵐ φ : ℝ ∂volume.restrict (uIoc 0 (2 * Real.pi)),
      Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ - Real.log 2 = Real.log (Real.sin (φ / 2)) := by
    have hne : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with φ hφ hφne
    rw [Set.uIoc_of_le (by positivity)] at hφ
    have hsin : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [lt_of_le_of_ne hφ.2 hφne])
    rw [hnorm_eq φ, abs_of_pos hsin, Real.log_mul two_ne_zero hsin.ne']
    ring
  have hint_half : IntervalIntegrable (fun φ : ℝ => Real.log (Real.sin (φ / 2))) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_log_norm_one_sub_exp.sub intervalIntegrable_const).congr_ae hae
  have hint_sin : IntervalIntegrable (fun θ : ℝ => Real.log (Real.sin θ)) volume 0 Real.pi := by
    have h := IntervalIntegrable.comp_mul_left (c := (2 : ℝ)) hint_half
    convert h using 1
    · ext θ; congr 2; ring
    · norm_num
    · ring
  refine ⟨hint_sin, ?_⟩
  have hval_half : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log (Real.sin (φ / 2)) =
      -(2 * Real.pi) * Real.log 2 := by
    have hcongr : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.log (Real.sin (φ / 2)) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (Real.log ‖(1 : ℂ) - Complex.exp (Complex.I * φ)‖ - Real.log 2) :=
      intervalIntegral.integral_congr_ae (by
        have hne : ∀ᵐ φ : ℝ ∂volume, φ ≠ 2 * Real.pi := by rw [ae_iff]; simp
        filter_upwards [hne] with φ hφne hφ
        rw [Set.uIoc_of_le (by positivity)] at hφ
        have hsin : 0 < Real.sin (φ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [lt_of_le_of_ne hφ.2 hφne])
        rw [hnorm_eq φ, abs_of_pos hsin, Real.log_mul two_ne_zero hsin.ne']; ring)
    rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_log_norm_one_sub_exp
      intervalIntegrable_const, integral_log_norm_one_sub_exp_eq_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hcomp := intervalIntegral.integral_comp_mul_left (fun φ => Real.log (Real.sin (φ / 2)))
    (a := (0 : ℝ)) (b := Real.pi) (c := (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 0)
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hrew : (fun θ : ℝ => Real.log (Real.sin (2 * θ / 2))) = fun θ => Real.log (Real.sin θ) := by
    ext θ; congr 2; ring
  rw [hrew, hval_half] at hcomp
  linarith

private lemma norm_det_hermitian_sub_real {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    ‖(H - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ =
      ∏ k : Fin d, |sortedEig hH k - t| := by
  let Q : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => hH.eigenvectorBasis j i
  have hQ_unit : Qᴴ * Q = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Q, Matrix.of_apply, RCLike.star_def]
    have hinner : ∑ i : Fin d, conj (hH.eigenvectorBasis j i) * hH.eigenvectorBasis k i =
        @inner ℂ _ _ (hH.eigenvectorBasis j) (hH.eigenvectorBasis k) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => by simp [RCLike.inner_apply, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k]
  have hQ_isUnit : IsUnit Q.det := by
    have h1 := congrArg Matrix.det hQ_unit
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero))
  have hHQ : H * Q = Q * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Q, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have heig := congrFun (hH.mulVec_eigenvectorBasis j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at heig
    rw [heig, Complex.real_smul]; ring
  have hsim : Q⁻¹ * (H - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * Q =
      Matrix.diagonal (fun i => ((hH.eigenvalues i - t : ℝ) : ℂ)) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Q⁻¹ H Q, hHQ, ← Matrix.mul_assoc Q⁻¹ Q,
      Matrix.nonsing_inv_mul Q hQ_isUnit, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.nonsing_inv_mul Q hQ_isUnit]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.one_apply, hij]
  have hdet_eq : (H - (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det =
      ∏ i : Fin d, ((hH.eigenvalues i - t : ℝ) : ℂ) := by
    have h1 := congrArg Matrix.det hsim
    rw [Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      mul_comm (Ring.inverse Q.det) _, mul_assoc, mul_comm (Ring.inverse Q.det) Q.det,
      Ring.mul_inverse_cancel Q.det hQ_isUnit, mul_one] at h1
    exact h1
  rw [hdet_eq, norm_prod]
  have hre : ∏ i : Fin d, ‖((hH.eigenvalues i - t : ℝ) : ℂ)‖ =
      ∏ i : Fin d, |hH.eigenvalues i - t| :=
    Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hre]
  unfold sortedEig
  exact (Equiv.prod_comp (Tuple.sort hH.eigenvalues) (fun i => |hH.eigenvalues i - t|)).symm

private lemma integral_inv_sqrt_abs_sub_le {M : ℝ} (hM : 0 < M) (c : ℝ) :
    ∫ y in Ioc (-M) M, |y - c| ^ (-(1 / 2 : ℝ)) ≤ 4 * √(2 * M) := by
  have hint_pos : ∀ a b : ℝ, a ≤ b → c ≤ a →
      ∫ y in a..b, |y - c| ^ (-(1 / 2 : ℝ)) = 2 * √(b - c) - 2 * √(a - c) := by
    intro a b hab hca
    have hcont : Continuous (fun y : ℝ => 2 * √(y - c)) := by fun_prop
    have hderiv : ∀ y ∈ Ioo a b,
        HasDerivAt (fun t : ℝ => 2 * √(t - c)) (|y - c| ^ (-(1 / 2 : ℝ))) y := by
      intro y hy
      have hyc : 0 < y - c := by linarith [hy.1]
      have hd1 : HasDerivAt (fun t : ℝ => t - c) 1 y := by
        simpa using (hasDerivAt_id y).sub_const c
      refine ((hd1.sqrt hyc.ne').const_mul 2).congr_deriv ?_
      rw [abs_of_pos hyc, Real.rpow_neg hyc.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hyc).ne']
    have hint : IntervalIntegrable (fun y : ℝ => |y - c| ^ (-(1 / 2 : ℝ))) volume a b := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume (a - c) (b - c) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
      have hsh : IntervalIntegrable (fun y : ℝ => (y - c) ^ (-(1 / 2 : ℝ))) volume a b := by
        simpa only [sub_add_cancel] using h0.comp_sub_right c
      refine hsh.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hab] at hy
      rw [abs_of_pos (by linarith [hy.1])]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hderiv hint
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hint_neg : ∀ a b : ℝ, a ≤ b → b ≤ c →
      ∫ y in a..b, |y - c| ^ (-(1 / 2 : ℝ)) = 2 * √(c - a) - 2 * √(c - b) := by
    intro a b hab hbc
    have hcont : Continuous (fun y : ℝ => -2 * √(c - y)) := by fun_prop
    have hderiv : ∀ y ∈ Ioo a b,
        HasDerivAt (fun t : ℝ => -2 * √(c - t)) (|y - c| ^ (-(1 / 2 : ℝ))) y := by
      intro y hy
      have hcy : 0 < c - y := by linarith [hy.2]
      have hd1 : HasDerivAt (fun t : ℝ => c - t) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub c
      refine ((hd1.sqrt hcy.ne').const_mul (-2)).congr_deriv ?_
      rw [abs_of_neg (by linarith : y - c < 0), show -(y - c) = c - y by ring,
        Real.rpow_neg hcy.le, ← Real.sqrt_eq_rpow]
      field_simp [(Real.sqrt_pos.mpr hcy).ne']
    have hint : IntervalIntegrable (fun y : ℝ => |y - c| ^ (-(1 / 2 : ℝ))) volume a b := by
      have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume (c - b) (c - a) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
      have hsh : IntervalIntegrable (fun y : ℝ => (c - y) ^ (-(1 / 2 : ℝ))) volume a b := by
        simpa only [sub_sub_cancel] using (h0.comp_sub_left c).symm
      refine hsh.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hab] at hy
      rw [abs_of_nonpos (by linarith [hy.2]), show -(y - c) = c - y by ring]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hderiv hint
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      linarith
  have hsqrt_sub : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → √(u + v) - √u ≤ √v := by
    intro u v hu hv
    have hle : √(u + v) ≤ √u + √v := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]
    linarith
  rw [← intervalIntegral.integral_of_le (by linarith : -M ≤ M)]
  by_cases h1 : c ≤ -M
  · rw [hint_pos (-M) M (by linarith) h1]
    have h := hsqrt_sub (-M - c) (2 * M) (by linarith) (by positivity)
    rw [show -M - c + 2 * M = M - c by ring] at h
    have hnn : 0 ≤ √(2 * M) := Real.sqrt_nonneg _
    linarith
  · push Not at h1
    by_cases h2 : M ≤ c
    · rw [hint_neg (-M) M (by linarith) h2]
      have h := hsqrt_sub (c - M) (2 * M) (by linarith) (by positivity)
      rw [show c - M + 2 * M = c - -M by ring] at h
      have hnn : 0 ≤ √(2 * M) := Real.sqrt_nonneg _
      linarith
    · push Not at h2
      have hi1 : IntervalIntegrable (fun y : ℝ => |y - c| ^ (-(1 / 2 : ℝ))) volume (-M) c := by
        have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (c - (-M)) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
        have hsh : IntervalIntegrable (fun y : ℝ => (c - y) ^ (-(1 / 2 : ℝ))) volume (-M) c := by
          simpa only [sub_sub_cancel, sub_zero] using (h0.comp_sub_left c).symm
        refine hsh.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
        rw [Set.uIoc_of_le h1.le] at hy
        rw [abs_of_nonpos (by linarith [hy.2]), show -(y - c) = c - y by ring]
      have hi2 : IntervalIntegrable (fun y : ℝ => |y - c| ^ (-(1 / 2 : ℝ))) volume c M := by
        have h0 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (M - c) :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
        have hsh : IntervalIntegrable (fun y : ℝ => (y - c) ^ (-(1 / 2 : ℝ))) volume c M := by
          simpa only [zero_add, sub_add_cancel] using h0.comp_sub_right c
        refine hsh.congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
        rw [Set.uIoc_of_le h2.le] at hy
        rw [abs_of_pos (by linarith [hy.1])]
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        hint_neg (-M) c h1.le le_rfl, hint_pos c M h2.le le_rfl]
      simp only [sub_self, Real.sqrt_zero, mul_zero, sub_zero]
      have ha : √(c - -M) ≤ √(2 * M) := Real.sqrt_le_sqrt (by linarith)
      have hb : √(M - c) ≤ √(2 * M) := Real.sqrt_le_sqrt (by linarith)
      linarith

theorem integrable_Psi_mul_of_bounded {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {f : ℝ × ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.prod volume))
    {M : ℝ} (hf_bd : ∀ z : ℝ × ℝ, √(z.1 ^ 2 + z.2 ^ 2) ≤ frobNorm A + frobNorm B → |f z| ≤ M) :
    Integrable (fun z : ℝ × ℝ => Psi A B z.1 z.2 * f z) (volume.prod volume) := by
  set R0 : ℝ := frobNorm A + frobNorm B
  have hR0_nn : 0 ≤ R0 := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  obtain ⟨C0, hC0_nn, hPsi_bd⟩ := Psi_le_log_bound hA hB hdet
  have hPsi_meas : AEStronglyMeasurable (fun z : ℝ × ℝ => Psi A B z.1 z.2) (volume.prod volume) := by
    have hcont_det : Continuous (fun q : (ℝ × ℝ) × ℝ => (hermitianSlice A B q.2 -
        ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det) := by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      simp only [hermitianSlice, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      fun_prop
    have hm_int : StronglyMeasurable (fun z : ℝ × ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖(hermitianSlice A B θ -
          ((z.1 * Real.cos θ + z.2 * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) := by
      have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          Real.log ‖(hermitianSlice A B q.2 -
            ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖) :=
        Real.measurable_log.comp (continuous_norm.comp hcont_det).measurable
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact h1.stronglyMeasurable.integral_prod_right
    have hm_Psi : Measurable (fun z : ℝ × ℝ => Psi A B z.1 z.2) := by
      unfold Psi
      refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const |>.inter
        (measurableSet_eq_fun measurable_snd measurable_const)) measurable_const ?_
      exact (measurable_const.add (measurable_const.mul hm_int.measurable)).sub
        (measurable_const.mul (Real.measurable_log.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))
    exact hm_Psi.aestronglyMeasurable
  set R1 : ℝ := R0 + 1
  have hR1 : 0 < R1 := by positivity
  set M0 : ℝ := max 0 M
  let gx : ℝ → ℝ := (Icc (-R1) R1).indicator (fun x => M0 * (C0 + (d : ℝ) * |Real.log (|x|)|))
  let gy : ℝ → ℝ := (Icc (-R1) R1).indicator (fun _ => (1 : ℝ))
  have hgx : Integrable gx volume := by
    have hlog := (intervalIntegrable_log_abs_sub (-R1) R1 0).abs
    have h1 : IntegrableOn (fun x : ℝ => M0 * (C0 + (d : ℝ) * |Real.log (|x|)|)) (Ioc (-R1) R1) volume := by
      have h2 := ((intervalIntegrable_const (c := C0)).add (hlog.const_mul (d : ℝ))).const_mul M0
      simpa using h2.1
    have h3 : IntegrableOn (fun x : ℝ => M0 * (C0 + (d : ℝ) * |Real.log (|x|)|)) (Icc (-R1) R1) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr h1
    exact h3.integrable_indicator measurableSet_Icc
  have hgy : Integrable gy volume :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hdom : Integrable (fun z : ℝ × ℝ => gx z.1 * gy z.2) (volume.prod volume) := hgx.mul_prod hgy
  refine hdom.mono' (hPsi_meas.mul hf_meas) ?_
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), z.1 ≠ 0 := by
    have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    exact Measure.quasiMeasurePreserving_fst.ae h1
  filter_upwards [hne0] with z hz1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Psi_nonneg hA hB hdet z.1 z.2)]
  by_cases hball : √(z.1 ^ 2 + z.2 ^ 2) ≤ R0
  · have hx_mem : z.1 ∈ Icc (-R1) R1 := by
      have h1 : |z.1| ≤ R0 := by
        calc |z.1| = √(z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
          _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.2])
          _ ≤ R0 := hball
      have := abs_le.mp h1; exact ⟨by linarith, by linarith⟩
    have hy_mem : z.2 ∈ Icc (-R1) R1 := by
      have h1 : |z.2| ≤ R0 := by
        calc |z.2| = √(z.2 ^ 2) := (Real.sqrt_sq_eq_abs z.2).symm
          _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.1])
          _ ≤ R0 := hball
      have := abs_le.mp h1; exact ⟨by linarith, by linarith⟩
    dsimp only [gx, gy]
    rw [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hy_mem, mul_one]
    have hPsi_le : Psi A B z.1 z.2 ≤ C0 + (d : ℝ) * |Real.log (|z.1|)| := by
      have h1 := hPsi_bd z.1 z.2 (fun h => hz1 h.1)
      have h2 : max 0 (-Real.log √(z.1 ^ 2 + z.2 ^ 2)) ≤ |Real.log (|z.1|)| := by
        have hxpos : 0 < |z.1| := abs_pos.mpr hz1
        have hle_r : |z.1| ≤ √(z.1 ^ 2 + z.2 ^ 2) := by
          calc |z.1| = √(z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
            _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.2])
        have hlog_le : Real.log |z.1| ≤ Real.log √(z.1 ^ 2 + z.2 ^ 2) := Real.log_le_log hxpos hle_r
        exact max_le (abs_nonneg _) (by linarith [neg_le_abs (Real.log (|z.1|))])
      have hd_mul := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
      linarith
    have hf_le : |f z| ≤ M0 := le_trans (hf_bd z hball) (le_max_right 0 M)
    calc Psi A B z.1 z.2 * |f z| ≤ (C0 + (d : ℝ) * |Real.log (|z.1|)|) * M0 :=
          mul_le_mul hPsi_le hf_le (abs_nonneg _) (by positivity)
      _ = M0 * (C0 + (d : ℝ) * |Real.log (|z.1|)|) := by ring
  · push Not at hball
    rw [Psi_eq_zero_of_large hA hB hdet hball, zero_mul]
    have hgx_nn : 0 ≤ gx z.1 := by
      dsimp only [gx]; by_cases h : z.1 ∈ Icc (-R1) R1
      · rw [Set.indicator_of_mem h]; positivity
      · rw [Set.indicator_of_notMem h]
    have hgy_nn : 0 ≤ gy z.2 := by
      dsimp only [gy]; by_cases h : z.2 ∈ Icc (-R1) R1
      · rw [Set.indicator_of_mem h]; exact zero_le_one
      · rw [Set.indicator_of_notMem h]
    exact mul_nonneg hgx_nn hgy_nn

end Arxiv2210Team

namespace Arxiv2210Team

open scoped ComplexOrder BigOperators Matrix ComplexConjugate
open MeasureTheory Set Filter Topology Real

/-! ### Section 1: Exact 1D Complex Log-Integral I1(M, z) -/

/-- The 1D complex log-integral int_{-M}^M log ‖1 - z / t‖ dt. -/
noncomputable def I1 (M : ℝ) (z : ℂ) : ℝ :=
  ∫ t in (-M)..M, Real.log ‖(1 : ℂ) - z / (t : ℂ)‖

private lemma norm_one_sub_div_eq (z : ℂ) {t : ℝ} (ht : t ≠ 0) :
    ‖(1 : ℂ) - z / (t : ℂ)‖ = √((t - z.re) ^ 2 + z.im ^ 2) / |t| := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hrew : (1 : ℂ) - z / (t : ℂ) = ((t : ℂ) - z) / (t : ℂ) := by
    field_simp [htC]
  rw [hrew, norm_div, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  have hsq : ‖(t : ℂ) - z‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma log_one_sub_div_ae_eq_real {a : ℝ} :
    ∀ᵐ t : ℝ ∂volume, Real.log ‖(1 : ℂ) - (a : ℂ) / (t : ℂ)‖ =
      Real.log |t - a| - Real.log |t| := by
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  have hnea : ∀ᵐ t : ℝ ∂volume, t ≠ a := by rw [ae_iff]; simp
  filter_upwards [hne0, hnea] with t ht0 hta
  rw [norm_one_sub_div_eq (a : ℂ) ht0]
  simp only [Complex.ofReal_re, Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_sq_eq_abs]
  rw [Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hta)) (abs_ne_zero.mpr ht0)]

private lemma log_one_sub_div_ae_eq_complex {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, Real.log ‖(1 : ℂ) - z / (t : ℂ)‖ =
      (1 / 2 : ℝ) * Real.log ((t - z.re) ^ 2 + z.im ^ 2) - Real.log |t| := by
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0] with t ht0
  have hpos : 0 < (t - z.re) ^ 2 + z.im ^ 2 := by nlinarith [sq_nonneg (t - z.re), sq_pos_of_ne_zero hz]
  rw [norm_one_sub_div_eq z ht0,
    Real.log_div (Real.sqrt_pos.mpr hpos).ne' (abs_ne_zero.mpr ht0), Real.log_sqrt hpos.le]
  ring

lemma intervalIntegrable_log_one_sub_div {M : ℝ} (_hM : 0 < M) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ => Real.log ‖(1 : ℂ) - z / (t : ℂ)‖) volume (-M) M := by
  by_cases him : z.im = 0
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz]
    have hsub : IntervalIntegrable (fun t : ℝ => Real.log |t - z.re| - Real.log |t|) volume (-M) M :=
      (intervalIntegrable_log_abs_sub (-M) M z.re).sub
        (by simpa [sub_zero] using intervalIntegrable_log_abs_sub (-M) M 0)
    exact hsub.congr_ae (ae_restrict_of_ae (log_one_sub_div_ae_eq_real.mono fun _ h => h.symm))
  · have hcont : Continuous (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((t - z.re) ^ 2 + z.im ^ 2)) :=
      continuous_const.mul (((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).log fun t =>
        (by nlinarith [sq_nonneg (t - z.re), sq_pos_of_ne_zero him] : (t - z.re) ^ 2 + z.im ^ 2 ≠ 0))
    have hsub : IntervalIntegrable
        (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((t - z.re) ^ 2 + z.im ^ 2) - Real.log |t|) volume (-M) M :=
      (hcont.intervalIntegrable (-M) M).sub
        (by simpa [sub_zero] using intervalIntegrable_log_abs_sub (-M) M 0)
    exact hsub.congr_ae (ae_restrict_of_ae ((log_one_sub_div_ae_eq_complex him).mono fun _ h => h.symm))

private lemma integral_log_abs_self {M : ℝ} (hM : 0 < M) :
    ∫ t in (-M)..M, Real.log |t| = 2 * M * Real.log M - 2 * M := by
  have h := integral_log_abs_sub hM 0
  rw [zero_div, gLog_zero, mul_zero, add_zero] at h
  simpa [zero_sub, abs_neg] using h

private lemma I1_real_eq {M : ℝ} (hM : 0 < M) (a : ℝ) :
    I1 M (a : ℂ) = M * gLog (a / M) := by
  unfold I1
  rw [intervalIntegral.integral_congr_ae (log_one_sub_div_ae_eq_real.mono fun _ h _ => h),
    intervalIntegral.integral_sub (intervalIntegrable_log_abs_sub (-M) M a)
      (by simpa [sub_zero] using intervalIntegrable_log_abs_sub (-M) M 0),
    integral_log_abs_self hM]
  have h1 : ∫ t in (-M)..M, Real.log |t - a| = ∫ t in (-M)..M, Real.log |a - t| := by
    refine intervalIntegral.integral_congr fun t _ => ?_; rw [abs_sub_comm]
  rw [h1, integral_log_abs_sub hM a]
  ring

private lemma I1_complex_eq {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z.im ≠ 0) :
    let a := z.re
    let b := |z.im|
    I1 M z = (M / 2) * ((1 - a / M) * Real.log ((1 - a / M) ^ 2 + (b / M) ^ 2) +
        (1 + a / M) * Real.log ((1 + a / M) ^ 2 + (b / M) ^ 2)) +
      b * (Real.arctan ((M - a) / b) + Real.arctan ((M + a) / b)) := by
  intro a b
  have hb : 0 < b := abs_pos.mpr hz
  have hb2 : b ^ 2 = z.im ^ 2 := sq_abs z.im
  unfold I1
  rw [intervalIntegral.integral_congr_ae ((log_one_sub_div_ae_eq_complex hz).mono fun _ h _ => h)]
  have hcont : Continuous (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((t - a) ^ 2 + z.im ^ 2)) :=
    continuous_const.mul (((continuous_id.sub continuous_const).pow 2 |>.add continuous_const).log fun t =>
      (by nlinarith [sq_nonneg (t - a), sq_pos_of_ne_zero hz] : (t - a) ^ 2 + z.im ^ 2 ≠ 0))
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable (-M) M)
    (by simpa [sub_zero] using intervalIntegrable_log_abs_sub (-M) M 0),
    integral_log_abs_self hM]
  let F : ℝ → ℝ := fun t =>
    ((t - a) / 2) * Real.log ((t - a) ^ 2 + b ^ 2) - (t - a) + b * Real.arctan ((t - a) / b)
  have hderiv : ∀ t : ℝ, HasDerivAt F ((1 / 2 : ℝ) * Real.log ((t - a) ^ 2 + z.im ^ 2)) t := by
    intro t
    have hpos : 0 < (t - a) ^ 2 + b ^ 2 := by positivity
    have hd_sub : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
    have hd_half : HasDerivAt (fun s : ℝ => (s - a) / 2) (1 / 2) t := hd_sub.div_const 2
    have hd_sq : HasDerivAt (fun s : ℝ => (s - a) ^ 2 + b ^ 2) (2 * (t - a)) t := by
      have h1 := (hd_sub.pow 2).add_const (b ^ 2)
      simpa using h1
    have hd_log : HasDerivAt (fun s : ℝ => Real.log ((s - a) ^ 2 + b ^ 2))
        (2 * (t - a) / ((t - a) ^ 2 + b ^ 2)) t := hd_sq.log hpos.ne'
    have hd_prod := hd_half.mul hd_log
    have hd_arc := ((Real.hasDerivAt_arctan ((t - a) / b)).comp t (hd_sub.div_const b)).const_mul b
    have hF := (hd_prod.sub hd_sub).add hd_arc
    refine hF.congr_deriv ?_
    rw [hb2]
    have hpos' : (t - a) ^ 2 + z.im ^ 2 ≠ 0 := by rw [← hb2]; exact hpos.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    have hden : b ^ 2 + (t - a) ^ 2 ≠ 0 := by linarith
    field_simp [hb_ne, hpos', hden]
    rw [hb2]; ring
  have hFTC : ∫ t in (-M)..M, (1 / 2 : ℝ) * Real.log ((t - a) ^ 2 + z.im ^ 2) = F M - F (-M) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable (-M) M)
  rw [hFTC]
  dsimp only [F]
  have hneg_arc : Real.arctan ((-M - a) / b) = -Real.arctan ((M + a) / b) := by
    rw [show (-M - a) / b = -((M + a) / b) by ring, Real.arctan_neg]
  rw [hneg_arc]
  have hlog1 : Real.log ((M - a) ^ 2 + b ^ 2) - 2 * Real.log M =
      Real.log ((1 - a / M) ^ 2 + (b / M) ^ 2) := by
    have hpos1 : 0 < (M - a) ^ 2 + b ^ 2 := by positivity
    rw [show 2 * Real.log M = Real.log (M ^ 2) by rw [Real.log_pow]; ring,
      ← Real.log_div hpos1.ne' (pow_pos hM 2).ne']
    congr 1; field_simp [hM.ne']
  have hlog2 : Real.log ((-M - a) ^ 2 + b ^ 2) - 2 * Real.log M =
      Real.log ((1 + a / M) ^ 2 + (b / M) ^ 2) := by
    have hpos2 : 0 < (-M - a) ^ 2 + b ^ 2 := by positivity
    rw [show 2 * Real.log M = Real.log (M ^ 2) by rw [Real.log_pow]; ring,
      ← Real.log_div hpos2.ne' (pow_pos hM 2).ne']
    congr 1; field_simp [hM.ne']; ring
  rw [← hlog1, ← hlog2]
  field_simp [hM.ne']
  ring

lemma I1_nonneg {M : ℝ} (hM : 0 < M) (z : ℂ) : 0 ≤ I1 M z := by
  by_cases him : z.im = 0
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz, I1_real_eq hM]
    exact mul_nonneg hM.le (gLog_nonneg _)
  · have hle : I1 M (z.re : ℂ) ≤ I1 M z := by
      unfold I1
      refine intervalIntegral.integral_mono_ae_restrict (by linarith)
        (intervalIntegrable_log_one_sub_div hM (z.re : ℂ))
        (intervalIntegrable_log_one_sub_div hM z) ?_
      filter_upwards [ae_restrict_of_ae log_one_sub_div_ae_eq_real,
        ae_restrict_of_ae (log_one_sub_div_ae_eq_complex him),
        ae_restrict_of_ae (show ∀ᵐ t : ℝ ∂volume, t ≠ z.re by rw [ae_iff]; simp)] with t h1 h2 hne
      rw [h1, h2]
      have hpos1 : 0 < (t - z.re) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have hlog : Real.log |t - z.re| ≤ (1 / 2 : ℝ) * Real.log ((t - z.re) ^ 2 + z.im ^ 2) := by
        rw [show Real.log |t - z.re| = (1 / 2 : ℝ) * Real.log ((t - z.re) ^ 2) by
          rw [Real.log_pow, Real.log_abs]; ring]
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log hpos1 (by linarith [sq_nonneg z.im])) (by norm_num)
      linarith
    have h0 : 0 ≤ I1 M (z.re : ℂ) := by
      rw [I1_real_eq hM]; exact mul_nonneg hM.le (gLog_nonneg _)
    linarith

private lemma I1_complex_squeeze {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z.im ≠ 0) (hbig : 2 * ‖z‖ ≤ M) :
    |z.im| * (Real.arctan ((M - z.re) / |z.im|) + Real.arctan ((M + z.re) / |z.im|)) ≤ I1 M z ∧
    I1 M z ≤ 3 * ‖z‖ ^ 2 / M +
      |z.im| * (Real.arctan ((M - z.re) / |z.im|) + Real.arctan ((M + z.re) / |z.im|)) := by
  rw [I1_complex_eq hM hz]
  set u := z.re / M
  set v := |z.im| / M
  have hu_le : |u| ≤ 1 / 2 := by
    dsimp only [u]
    rw [abs_div, abs_of_pos hM, div_le_iff₀ hM]
    have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    linarith
  have h1mu : 0 < 1 - u := by linarith [(abs_le.mp hu_le).2]
  have h1pu : 0 < 1 + u := by linarith [(abs_le.mp hu_le).1]
  have hv_pos : 0 < v := div_pos (abs_pos.mpr hz) hM
  have hlo : 0 ≤ (M / 2) * ((1 - u) * Real.log ((1 - u) ^ 2 + v ^ 2) +
      (1 + u) * Real.log ((1 + u) ^ 2 + v ^ 2)) := by
    have h1 : 2 * Real.log |1 - u| ≤ Real.log ((1 - u) ^ 2 + v ^ 2) := by
      rw [show 2 * Real.log |1 - u| = Real.log ((1 - u) ^ 2) by rw [Real.log_pow, Real.log_abs]; ring]
      exact Real.log_le_log (sq_pos_of_pos h1mu) (by linarith [sq_nonneg v])
    have h2 : 2 * Real.log |1 + u| ≤ Real.log ((1 + u) ^ 2 + v ^ 2) := by
      rw [show 2 * Real.log |1 + u| = Real.log ((1 + u) ^ 2) by rw [Real.log_pow, Real.log_abs]; ring]
      exact Real.log_le_log (sq_pos_of_pos h1pu) (by linarith [sq_nonneg v])
    have hg : 0 ≤ gLog u := gLog_nonneg u
    unfold gLog at hg
    have hsum : 2 * ((1 - u) * Real.log |1 - u| + (1 + u) * Real.log |1 + u|) ≤
        (1 - u) * Real.log ((1 - u) ^ 2 + v ^ 2) + (1 + u) * Real.log ((1 + u) ^ 2 + v ^ 2) := by
      nlinarith
    nlinarith
  have hhi : (M / 2) * ((1 - u) * Real.log ((1 - u) ^ 2 + v ^ 2) +
      (1 + u) * Real.log ((1 + u) ^ 2 + v ^ 2)) ≤ 3 * ‖z‖ ^ 2 / M := by
    have h1 : Real.log ((1 - u) ^ 2 + v ^ 2) ≤ (1 - u) ^ 2 + v ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log ((1 + u) ^ 2 + v ^ 2) ≤ (1 + u) ^ 2 + v ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hsum : (1 - u) * Real.log ((1 - u) ^ 2 + v ^ 2) + (1 + u) * Real.log ((1 + u) ^ 2 + v ^ 2) ≤
        6 * (u ^ 2 + v ^ 2) := by
      have hmul : (1 - u) * Real.log ((1 - u) ^ 2 + v ^ 2) + (1 + u) * Real.log ((1 + u) ^ 2 + v ^ 2) ≤
          (1 - u) * ((1 - u) ^ 2 + v ^ 2 - 1) + (1 + u) * ((1 + u) ^ 2 + v ^ 2 - 1) := by
        nlinarith
      have halg : (1 - u) * ((1 - u) ^ 2 + v ^ 2 - 1) + (1 + u) * ((1 + u) ^ 2 + v ^ 2 - 1) =
          6 * u ^ 2 + 2 * v ^ 2 := by ring
      nlinarith [sq_nonneg v]
    have huv : u ^ 2 + v ^ 2 = ‖z‖ ^ 2 / M ^ 2 := by
      dsimp only [u, v]
      rw [Complex.sq_norm, Complex.normSq_apply, div_pow, div_pow, sq_abs]
      ring
    have hstep : (M / 2) * ((1 - u) * Real.log ((1 - u) ^ 2 + v ^ 2) +
        (1 + u) * Real.log ((1 + u) ^ 2 + v ^ 2)) ≤ (M / 2) * (6 * (‖z‖ ^ 2 / M ^ 2)) := by
      rw [← huv]; nlinarith
    calc _ ≤ (M / 2) * (6 * (‖z‖ ^ 2 / M ^ 2)) := hstep
      _ = 3 * ‖z‖ ^ 2 / M := by field_simp [hM.ne']; ring
  exact ⟨by linarith, by linarith⟩

lemma I1_le {M : ℝ} (hM : 0 < M) (z : ℂ) : I1 M z ≤ 12 * ‖z‖ := by
  by_cases hbig : 2 * ‖z‖ ≤ M
  · by_cases him : z.im = 0
    · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      have hnorm : ‖z‖ = |z.re| := by
        conv_lhs => rw [hz]
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hI1 : I1 M z = M * gLog (z.re / M) := by
        conv_lhs => rw [hz]
        exact I1_real_eq hM z.re
      rw [hI1]
      have hg := gLog_le_sq (z.re / M)
      have h1 : M * gLog (z.re / M) ≤ 24 * z.re ^ 2 / M := by
        calc M * gLog (z.re / M) ≤ M * (24 * (z.re / M) ^ 2) := mul_le_mul_of_nonneg_left hg hM.le
          _ = 24 * z.re ^ 2 / M := by field_simp [hM.ne']
      have h2 : 24 * z.re ^ 2 / M ≤ 12 * |z.re| := by
        rw [div_le_iff₀ hM, ← sq_abs z.re]
        rw [hnorm] at hbig
        nlinarith [abs_nonneg z.re]
      rw [hnorm]; linarith
    · have hsq := (I1_complex_squeeze hM him hbig).2
      have h1 : 3 * ‖z‖ ^ 2 / M ≤ (3 / 2 : ℝ) * ‖z‖ := by
        rw [div_le_iff₀ hM]; nlinarith [norm_nonneg z]
      have harc1 : Real.arctan ((M - z.re) / |z.im|) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have harc2 : Real.arctan ((M + z.re) / |z.im|) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hpi : Real.pi < 4 := by linarith [Real.pi_lt_four]
      have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      nlinarith [abs_nonneg z.im]
  · push Not at hbig
    have hznorm : 0 < ‖z‖ := by linarith
    have hint_rhs : IntervalIntegrable (fun t : ℝ => 2 * √‖z‖ * |t| ^ (-(1 / 2 : ℝ))) volume (-M) M := by
      have hp : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume 0 M := by
        refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [Set.uIoc_of_le hM.le] at ht; rw [abs_of_pos ht.1]
      have hn : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-M) 0 := by
        simpa only [zero_sub, abs_neg, neg_zero] using (hp.comp_sub_left 0).symm
      exact (hn.trans hp).const_mul (2 * √‖z‖)
    have hle : I1 M z ≤ ∫ t in (-M)..M, 2 * √‖z‖ * |t| ^ (-(1 / 2 : ℝ)) := by
      unfold I1
      refine intervalIntegral.integral_mono_ae_restrict (by linarith)
        (intervalIntegrable_log_one_sub_div hM z) hint_rhs ?_
      have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne0] with t ht0
      by_cases h0 : (1 : ℂ) - z / (t : ℂ) = 0
      · rw [h0, norm_zero, Real.log_zero]; positivity
      · have hpos : 0 < ‖(1 : ℂ) - z / (t : ℂ)‖ := norm_pos_iff.mpr h0
        have htri : ‖(1 : ℂ) - z / (t : ℂ)‖ ≤ 1 + ‖z‖ / |t| := by
          calc ‖(1 : ℂ) - z / (t : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖z / (t : ℂ)‖ := norm_sub_le _ _
            _ = 1 + ‖z‖ / |t| := by rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs]
        have hxnn : 0 ≤ ‖z‖ / |t| := by positivity
        have hlog_le : Real.log (1 + ‖z‖ / |t|) ≤ 2 * √(‖z‖ / |t|) := by
          have hsq1 : Real.log (1 + ‖z‖ / |t|) = 2 * Real.log (√(1 + ‖z‖ / |t|)) := by
            rw [Real.log_sqrt (by linarith)]; ring
          have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 1 + ‖z‖ / |t|))
          have h3 : √(1 + ‖z‖ / |t|) - 1 ≤ √(‖z‖ / |t|) := by
            have hsq_le : 1 + ‖z‖ / |t| ≤ (1 + √(‖z‖ / |t|)) ^ 2 := by
              nlinarith [Real.sq_sqrt hxnn, Real.sqrt_nonneg (‖z‖ / |t|)]
            have := Real.sqrt_le_sqrt hsq_le
            rw [Real.sqrt_sq (by positivity)] at this
            linarith
          linarith
        have hrpow_eq : √(‖z‖ / |t|) = √‖z‖ * |t| ^ (-(1 / 2 : ℝ)) := by
          rw [Real.sqrt_div (norm_nonneg z), Real.sqrt_eq_rpow |t|, Real.rpow_neg (abs_nonneg t), div_eq_mul_inv]
        calc Real.log ‖(1 : ℂ) - z / (t : ℂ)‖ ≤ Real.log (1 + ‖z‖ / |t|) := Real.log_le_log hpos htri
          _ ≤ 2 * √(‖z‖ / |t|) := hlog_le
          _ = 2 * √‖z‖ * |t| ^ (-(1 / 2 : ℝ)) := by rw [hrpow_eq]; ring
    have heval : ∫ t in (-M)..M, 2 * √‖z‖ * |t| ^ (-(1 / 2 : ℝ)) = 8 * √‖z‖ * √M := by
      rw [intervalIntegral.integral_const_mul]
      have hp : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume 0 M := by
        refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [Set.uIoc_of_le hM.le] at ht; rw [abs_of_pos ht.1]
      have hn : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-M) 0 := by
        simpa only [zero_sub, abs_neg, neg_zero] using (hp.comp_sub_left 0).symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hn hp]
      have hsym : ∫ t in (-M)..0, |t| ^ (-(1 / 2 : ℝ)) = ∫ t in (0 : ℝ)..M, |t| ^ (-(1 / 2 : ℝ)) := by
        have h := intervalIntegral.integral_comp_neg (a := -M) (b := 0) (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ)))
        simp only [neg_zero, neg_neg, abs_neg] at h
        exact h
      have hpos_val : ∫ t in (0 : ℝ)..M, |t| ^ (-(1 / 2 : ℝ)) = 2 * √M := by
        have hcongr : ∫ t in (0 : ℝ)..M, |t| ^ (-(1 / 2 : ℝ)) = ∫ t in (0 : ℝ)..M, t ^ (-(1 / 2 : ℝ)) := by
          refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ht => ?_)
          rw [Set.uIoc_of_le hM.le] at ht; rw [abs_of_pos ht.1]
        rw [hcongr, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
          ← Real.sqrt_eq_rpow]
        ring
      rw [hsym, hpos_val]; ring
    rw [heval] at hle
    have hsqrt_le : 8 * √‖z‖ * √M ≤ 12 * ‖z‖ := by
      have hsq : (8 * √‖z‖ * √M) ^ 2 ≤ (12 * ‖z‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hznorm.le, Real.sq_sqrt hM.le]
        nlinarith
      nlinarith [sq_nonneg (12 * ‖z‖ - 8 * √‖z‖ * √M), Real.sqrt_nonneg ‖z‖, Real.sqrt_nonneg M]
    linarith

theorem I1_tendsto (z : ℂ) : Tendsto (fun M : ℝ => I1 M z) atTop (𝓝 (Real.pi * |z.im|)) := by
  by_cases him : z.im = 0
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [him, abs_zero, mul_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun M : ℝ => 24 * z.re ^ 2 / M) atTop (𝓝 0) by
        simpa only [mul_zero] using
          (tendsto_inv_atTop_zero.const_mul (24 * z.re ^ 2)).congr (fun M => (div_eq_mul_inv _ M).symm)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      exact I1_nonneg hM z
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
      rw [hz, I1_real_eq hM]
      calc M * gLog (z.re / M) ≤ M * (24 * (z.re / M) ^ 2) := mul_le_mul_of_nonneg_left (gLog_le_sq _) hM.le
        _ = 24 * z.re ^ 2 / M := by field_simp [hM.ne']
  · have hb : 0 < |z.im| := abs_pos.mpr him
    have harc_m : Tendsto (fun M : ℝ => Real.arctan ((M - z.re) / |z.im|)) atTop (𝓝 (Real.pi / 2)) := by
      have hlin : Tendsto (fun M : ℝ => (M - z.re) / |z.im|) atTop atTop :=
        (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hb
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin
    have harc_p : Tendsto (fun M : ℝ => Real.arctan ((M + z.re) / |z.im|)) atTop (𝓝 (Real.pi / 2)) := by
      have hlin : Tendsto (fun M : ℝ => (M + z.re) / |z.im|) atTop atTop :=
        (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hb
      exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin
    have hlo_lim : Tendsto (fun M : ℝ => |z.im| * (Real.arctan ((M - z.re) / |z.im|) +
        Real.arctan ((M + z.re) / |z.im|))) atTop (𝓝 (Real.pi * |z.im|)) := by
      have h := (harc_m.add harc_p).const_mul |z.im|
      convert h using 2; ring
    have hhi_lim : Tendsto (fun M : ℝ => 3 * ‖z‖ ^ 2 / M +
        |z.im| * (Real.arctan ((M - z.re) / |z.im|) + Real.arctan ((M + z.re) / |z.im|)))
        atTop (𝓝 (Real.pi * |z.im|)) := by
      have h0 : Tendsto (fun M : ℝ => 3 * ‖z‖ ^ 2 / M) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_inv_atTop_zero.const_mul (3 * ‖z‖ ^ 2)).congr (fun M => (div_eq_mul_inv _ M).symm)
      simpa [zero_add] using h0.add hlo_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 (2 * ‖z‖))] with M hM
      exact (I1_complex_squeeze (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hM))
        him (le_trans (le_max_right _ _) hM)).1
    · filter_upwards [eventually_ge_atTop (max 1 (2 * ‖z‖))] with M hM
      exact (I1_complex_squeeze (lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hM))
        him (le_trans (le_max_right _ _) hM)).2

private lemma integral_multiset_log_one_sub_div {M : ℝ} (hM : 0 < M) (s : Multiset ℂ) :
    IntervalIntegrable (fun t : ℝ => (s.map (fun μ => Real.log ‖(1 : ℂ) - μ / (t : ℂ)‖)).sum)
      volume (-M) M ∧
    ∫ t in (-M)..M, (s.map (fun μ => Real.log ‖(1 : ℂ) - μ / (t : ℂ)‖)).sum =
      (s.map (fun μ => I1 M μ)).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [intervalIntegrable_const]
  | cons μ s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hμ := intervalIntegrable_log_one_sub_div hM μ
    refine ⟨hμ.add ih.1, ?_⟩
    rw [intervalIntegral.integral_add hμ ih.1, ih.2]
    rfl

lemma integral_log_det_one_sub_inv_smul {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) {M : ℝ} (hM : 0 < M) :
    IntervalIntegrable (fun t : ℝ => Real.log ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (t : ℂ)⁻¹ • K).det‖)
      volume (-M) M ∧
    ∫ t in (-M)..M, Real.log ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (t : ℂ)⁻¹ • K).det‖ =
      (K.charpoly.roots.map (fun μ => I1 M μ)).sum := by
  have hae : ∀ᵐ t : ℝ ∂volume,
      Real.log ‖((1 : Matrix (Fin n) (Fin n) ℂ) - (t : ℂ)⁻¹ • K).det‖ =
        (K.charpoly.roots.map (fun μ => Real.log ‖(1 : ℂ) - μ / (t : ℂ)‖)).sum := by
    have hfin : ({t : ℝ | t = 0 ∨ (t : ℂ) ∈ K.charpoly.roots}).Finite := by
      refine (Set.finite_singleton (0 : ℝ)).union ?_
      refine (K.charpoly.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset ?_
      intro t ht
      exact Multiset.mem_toFinset.mpr ht
    have hnot : ∀ᵐ t : ℝ ∂volume, t ∉ ({t : ℝ | t = 0 ∨ (t : ℂ) ∈ K.charpoly.roots}) := by
      rw [ae_iff]; simp only [Set.mem_setOf_eq, not_not]
      exact hfin.countable.measure_zero volume
    filter_upwards [hnot] with t ht
    simp only [not_or] at ht
    have hdet := det_one_add_smul_eq_prod_roots K (-(t : ℂ)⁻¹)
    rw [show (1 : Matrix (Fin n) (Fin n) ℂ) + (-(t : ℂ)⁻¹) • K =
        (1 : Matrix (Fin n) (Fin n) ℂ) - (t : ℂ)⁻¹ • K by rw [neg_smul, sub_eq_add_neg]] at hdet
    rw [hdet]
    have hmap : ∀ (s : Multiset ℂ), (∀ μ ∈ s, (1 : ℂ) + -(t : ℂ)⁻¹ * μ ≠ 0) →
        Real.log ‖(s.map (fun μ => (1 : ℂ) + -(t : ℂ)⁻¹ * μ)).prod‖ =
          (s.map (fun μ => Real.log ‖(1 : ℂ) - μ / (t : ℂ)‖)).sum := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons μ s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul]
        have hμ0 : (1 : ℂ) + -(t : ℂ)⁻¹ * μ ≠ 0 := hs μ (Multiset.mem_cons_self _ _)
        have hs0 : (s.map (fun μ => (1 : ℂ) + -(t : ℂ)⁻¹ * μ)).prod ≠ 0 := by
          refine Multiset.prod_ne_zero fun h0 => ?_
          rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
          exact hs a (Multiset.mem_cons_of_mem ha) ha0
        rw [Real.log_mul (norm_ne_zero_iff.mpr hμ0) (norm_ne_zero_iff.mpr hs0),
          ih fun a ha => hs a (Multiset.mem_cons_of_mem ha)]
        congr 2; ring
    refine hmap K.charpoly.roots fun μ hμ h0 => ?_
    have hteq : (t : ℂ) = μ := by
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1
      have h1 : (t : ℂ) * ((1 : ℂ) + -(t : ℂ)⁻¹ * μ) = 0 := by rw [h0, mul_zero]
      have h2 : (t : ℂ) * ((1 : ℂ) + -(t : ℂ)⁻¹ * μ) = (t : ℂ) - μ := by
        field_simp [htC]; ring
      rw [h2, sub_eq_zero] at h1; exact h1
    exact ht.2 (hteq ▸ hμ)
  have hms := integral_multiset_log_one_sub_div hM K.charpoly.roots
  refine ⟨hms.1.congr_ae (ae_restrict_of_ae (hae.mono fun _ h => h.symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h _ => h), hms.2]


/-- Squared Euclidean norm of a vector in C^n. -/
private noncomputable def vecNormSq {n : ℕ} (u : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ‖u i‖ ^ 2

private lemma vecNormSq_nonneg {n : ℕ} (u : Fin n → ℂ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma vecNormSq_pos_of_ne_zero {n : ℕ} {u : Fin n → ℂ} (hu : u ≠ 0) :
    0 < vecNormSq u := by
  have hex : ∃ i, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  rcases hex with ⟨i, hi⟩
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i))

private lemma vecNormSq_smul {n : ℕ} (c : ℂ) (u : Fin n → ℂ) :
    vecNormSq (c • u) = ‖c‖ ^ 2 * vecNormSq u := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

private lemma vecNormSq_mulVec_le_frobNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    vecNormSq (M *ᵥ u) ≤ (frobNorm M) ^ 2 * vecNormSq u := by
  unfold vecNormSq frobNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(M *ᵥ u) i‖ ≤ ∑ j : Fin n, ‖M i j‖ * ‖u j‖ := by
    calc ‖∑ j : Fin n, M i j * u j‖ ≤ ∑ j : Fin n, ‖M i j * u j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖M i j‖ * ‖u j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n => ‖M i j‖) (fun j : Fin n => ‖u j‖)
  calc ‖(M *ᵥ u) i‖ ^ 2 ≤ (∑ j : Fin n, ‖M i j‖ * ‖u j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j : Fin n, ‖M i j‖ ^ 2) * (∑ j : Fin n, ‖u j‖ ^ 2) := hcs

private lemma quadForm_norm_le_frobNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :
    ‖∑ i : Fin n, conj (u i) * (M *ᵥ u) i‖ ≤ frobNorm M * vecNormSq u := by
  have h1 : ‖∑ i : Fin n, conj (u i) * (M *ᵥ u) i‖ ≤ ∑ i : Fin n, ‖u i‖ * ‖(M *ᵥ u) i‖ := by
    calc ‖∑ i : Fin n, conj (u i) * (M *ᵥ u) i‖
        ≤ ∑ i : Fin n, ‖conj (u i) * (M *ᵥ u) i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖u i‖ * ‖(M *ᵥ u) i‖ := Finset.sum_congr rfl fun i _ => by
          rw [norm_mul, Complex.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => ‖u i‖) (fun i : Fin n => ‖(M *ᵥ u) i‖)
  have hmv := vecNormSq_mulVec_le_frobNorm M u
  have hsq : ‖∑ i : Fin n, conj (u i) * (M *ᵥ u) i‖ ^ 2 ≤ (frobNorm M * vecNormSq u) ^ 2 := by
    calc ‖∑ i : Fin n, conj (u i) * (M *ᵥ u) i‖ ^ 2
        ≤ (∑ i : Fin n, ‖u i‖ * ‖(M *ᵥ u) i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ vecNormSq u * vecNormSq (M *ᵥ u) := hcs
      _ ≤ vecNormSq u * ((frobNorm M) ^ 2 * vecNormSq u) := mul_le_mul_of_nonneg_left hmv (vecNormSq_nonneg u)
      _ = (frobNorm M * vecNormSq u) ^ 2 := by ring
  nlinarith [norm_nonneg (∑ i : Fin n, conj (u i) * (M *ᵥ u) i),
    mul_nonneg (frobNorm_nonneg M) (vecNormSq_nonneg u),
    sq_nonneg (frobNorm M * vecNormSq u - ‖∑ i : Fin n, conj (u i) * (M *ᵥ u) i‖)]

private lemma quadForm_im_eq_zero_of_hermitian {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (u : Fin n → ℂ) :
    (∑ i : Fin n, conj (u i) * (H *ᵥ u) i).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : conj (H j i) = H i j := by
    have := congrFun (congrFun hH.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hij]; ring

private lemma vecNormSq_hermitian_mulVec_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (u : Fin n → ℂ) :
    (vecNormSq (H *ᵥ u) : ℂ) = ∑ i : Fin n, conj (u i) * ((H * H) *ᵥ u) i := by
  unfold vecNormSq
  push_cast
  have hconj : ∀ k : Fin n, ((‖(H *ᵥ u) k‖ : ℂ) ^ 2) = conj ((H *ᵥ u) k) * (H *ᵥ u) k := fun k =>
    (Complex.conj_mul' ((H *ᵥ u) k)).symm
  simp_rw [hconj, Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hik : conj (H k i) = H i k := by
    have := congrFun (congrFun hH.eq i) k
    simpa [Matrix.conjTranspose_apply] using this
  rw [hik]; ring


/-! ### Section 2: Elliptic Skew Slice HMat, C1Mat, and Nonnegative Density rhoMat -/

/-- Skew Hermitian slice H_{a,b} = b A - a B. -/
noncomputable def HMat {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (a b : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (b : ℂ) • A - (a : ℂ) • B

lemma HMat_isHermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : ℝ) :
    (HMat A B a b).IsHermitian := by
  unfold Matrix.IsHermitian HMat
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hA.eq, hB.eq]
  simp only [RCLike.star_def, Complex.conj_ofReal]

lemma HMat_det_ne_zero {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) :
    (HMat A B a b).det ≠ 0 := by
  intro h0
  rcases (Matrix.exists_mulVec_eq_zero_iff (M := HMat A B a b)).mpr h0 with ⟨u, hu, hmul⟩
  have hge := hEllip a b u
  rw [hmul, show vecNormSq (0 : Fin d → ℂ) = 0 by unfold vecNormSq; simp] at hge
  have hpos_r2 : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    exact hab ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  have hpos_u : 0 < vecNormSq u := vecNormSq_pos_of_ne_zero hu
  have hpos_lhs : 0 < ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u := by positivity
  linarith

/-- P_{a,b} = I - (a A + b B) / (a^2 + b^2) and C_1(a,b) = P_{a,b} H_{a,b}^{-1}. -/
noncomputable def PMat {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (a b : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (1 : Matrix (Fin d) (Fin d) ℂ) -
    (((a ^ 2 + b ^ 2)⁻¹ : ℝ) : ℂ) • ((a : ℂ) • A + (b : ℂ) • B)

lemma PMat_isHermitian {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : ℝ) :
    (PMat A B a b).IsHermitian := by
  unfold Matrix.IsHermitian PMat
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, hA.eq, hB.eq]
  simp only [RCLike.star_def, Complex.conj_ofReal]

noncomputable def C1Mat {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (a b : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  PMat A B a b * (HMat A B a b)⁻¹

/-- Nonnegative density rhoMat(a, b) = (1 / (2 pi)) * sum_{mu in spec C1(a,b)} |Im mu|. -/
noncomputable def rhoMat {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (a b : ℝ) : ℝ :=
  if a = 0 ∧ b = 0 then 0
  else (1 / (2 * Real.pi)) *
    ((C1Mat A B a b).charpoly.roots.map (fun μ => |μ.im|)).sum

lemma rhoMat_nonneg {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (a b : ℝ) :
    0 ≤ rhoMat A B a b := by
  unfold rhoMat; split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Multiset.sum_nonneg fun x hx => ?_)
    rcases Multiset.mem_map.mp hx with ⟨μ, _, rfl⟩; exact abs_nonneg _

private lemma frobNorm_real_smul {d : ℕ} (c : ℝ) (X : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm ((c : ℂ) • X) = |c| * frobNorm X := by
  unfold frobNorm
  have hsum : ∑ i : Fin d, ∑ j : Fin d, ‖((c : ℂ) • X) i j‖ ^ 2 =
      |c| ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]

private lemma frobNorm_PMat_shift_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) :
    frobNorm ((((a ^ 2 + b ^ 2)⁻¹ : ℝ) : ℂ) • ((a : ℂ) • A + (b : ℂ) • B)) ≤
      (frobNorm A + frobNorm B) / √(a ^ 2 + b ^ 2) := by
  have hr2_pos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    exact hab ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  set r := √(a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr2 : a ^ 2 + b ^ 2 = r ^ 2 := (Real.sq_sqrt hr2_pos.le).symm
  have ha_le : |a| ≤ r := by dsimp only [r]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  have hb_le : |b| ≤ r := by dsimp only [r]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a])
  rw [frobNorm_real_smul, abs_of_pos (inv_pos.mpr hr2_pos)]
  have htri := frobNorm_add_le ((a : ℂ) • A) ((b : ℂ) • B)
  rw [frobNorm_real_smul, frobNorm_real_smul] at htri
  have hA_nn := frobNorm_nonneg A; have hB_nn := frobNorm_nonneg B
  have h1 : (a ^ 2 + b ^ 2)⁻¹ * frobNorm ((a : ℂ) • A + (b : ℂ) • B) ≤
      (a ^ 2 + b ^ 2)⁻¹ * (r * (frobNorm A + frobNorm B)) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  calc _ ≤ (a ^ 2 + b ^ 2)⁻¹ * (r * (frobNorm A + frobNorm B)) := h1
    _ = (frobNorm A + frobNorm B) / r := by rw [hr2]; field_simp [hr_pos.ne']

private lemma exists_eigenvector_C1 {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) {μ : ℂ} (hμ : μ ∈ (C1Mat A B a b).charpoly.roots) :
    ∃ u : Fin d → ℂ, u ≠ 0 ∧ PMat A B a b *ᵥ u = μ • (HMat A B a b *ᵥ u) := by
  have hroot : (C1Mat A B a b).charpoly.IsRoot μ := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hμ
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at hroot
  have hdet0 : (μ • (1 : Matrix (Fin d) (Fin d) ℂ) - C1Mat A B a b).det = 0 := by
    have hdiag : Matrix.scalar (Fin d) μ = μ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rwa [hdiag] at hroot
  rcases (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0 with ⟨v, hv, hmul⟩
  have hCv : C1Mat A B a b *ᵥ v = μ • v :=
    (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hmul)).symm
  have hunit : IsUnit (HMat A B a b).det := isUnit_iff_ne_zero.mpr (HMat_det_ne_zero hε hEllip hab)
  let u : Fin d → ℂ := (HMat A B a b)⁻¹ *ᵥ v
  have hHu : HMat A B a b *ᵥ u = v := by
    dsimp only [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hu : u ≠ 0 := fun h0 => hv (by rw [h0, Matrix.mulVec_zero] at hHu; exact hHu.symm)
  exact ⟨u, hu, by rw [hHu, ← hCv]; unfold C1Mat; rw [Matrix.mulVec_mulVec]⟩

lemma rhoMat_eq_zero_of_large {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    {a b : ℝ} (hbig : frobNorm A + frobNorm B < √(a ^ 2 + b ^ 2)) :
    rhoMat A B a b = 0 := by
  have hr_pos : 0 < √(a ^ 2 + b ^ 2) := lt_of_le_of_lt (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) hbig
  have hab : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; simp at hr_pos
  unfold rhoMat; rw [if_neg hab]
  have hzero : ∀ μ ∈ (C1Mat A B a b).charpoly.roots, |μ.im| = 0 := fun μ hμ => by
    rcases exists_eigenvector_C1 hε hEllip hab hμ with ⟨u, hu, heq⟩
    have hP_im := quadForm_im_eq_zero_of_hermitian (PMat_isHermitian hA hB a b) u
    have hH_im := quadForm_im_eq_zero_of_hermitian (HMat_isHermitian hA hB a b) u
    have hq_eq : ∑ i : Fin d, conj (u i) * (PMat A B a b *ᵥ u) i =
        μ * ∑ i : Fin d, conj (u i) * (HMat A B a b *ᵥ u) i := by
      rw [heq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    let M : Matrix (Fin d) (Fin d) ℂ := (((a ^ 2 + b ^ 2)⁻¹ : ℝ) : ℂ) • ((a : ℂ) • A + (b : ℂ) • B)
    have hP_split : ∑ i : Fin d, conj (u i) * (PMat A B a b *ᵥ u) i =
        (vecNormSq u : ℂ) - ∑ i : Fin d, conj (u i) * (M *ᵥ u) i := by
      have h1 : ∀ i : Fin d, conj (u i) * (PMat A B a b *ᵥ u) i = conj (u i) * u i - conj (u i) * (M *ᵥ u) i :=
        fun i => by unfold PMat; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, mul_sub]
      simp_rw [h1, Finset.sum_sub_distrib, Complex.conj_mul']; unfold vecNormSq; push_cast; rfl
    have hlt1 : frobNorm M < 1 := lt_of_le_of_lt (frobNorm_PMat_shift_le A B hab) ((div_lt_one hr_pos).mpr hbig)
    have hre_M : (∑ i : Fin d, conj (u i) * (M *ᵥ u) i).re ≤ frobNorm M * vecNormSq u :=
      le_trans (Complex.re_le_norm _) (quadForm_norm_le_frobNorm M u)
    have hre_P_pos : 0 < (∑ i : Fin d, conj (u i) * (PMat A B a b *ᵥ u) i).re := by
      rw [hP_split, Complex.sub_re, Complex.ofReal_re]; nlinarith [vecNormSq_pos_of_ne_zero hu]
    have hH_re_ne : (∑ i : Fin d, conj (u i) * (HMat A B a b *ᵥ u) i).re ≠ 0 := fun h0 => by
      have hre := congrArg Complex.re hq_eq
      rw [Complex.mul_re, h0, hH_im, mul_zero, mul_zero, sub_zero] at hre; linarith
    have him_eq := congrArg Complex.im hq_eq
    rw [hP_im, Complex.mul_im, hH_im, mul_zero, zero_add] at him_eq
    rw [(mul_eq_zero.mp him_eq.symm).resolve_right hH_re_ne, abs_zero]
  have haux : ∀ s : Multiset ℝ, (∀ x ∈ s, x = 0) → s.sum = 0 := fun s => by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons x s ih => intro hx; simp [hx x (Multiset.mem_cons_self _ _), ih fun y hy => hx y (Multiset.mem_cons_of_mem hy)]
  rw [haux _ fun x hx => by rcases Multiset.mem_map.mp hx with ⟨μ, hμ, rfl⟩; exact hzero μ hμ, mul_zero]

lemma C1Mat_root_norm_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) {μ : ℂ} (hμ : μ ∈ (C1Mat A B a b).charpoly.roots) :
    ‖μ‖ ≤ (√(a ^ 2 + b ^ 2) + (frobNorm A + frobNorm B)) / (ε * (a ^ 2 + b ^ 2)) := by
  have hr2_pos : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    exact hab ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  have hr_pos : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr hr2_pos
  rcases exists_eigenvector_C1 hε hEllip hab hμ with ⟨u, hu, heq⟩
  have hHu := hEllip a b u
  let M : Matrix (Fin d) (Fin d) ℂ := (((a ^ 2 + b ^ 2)⁻¹ : ℝ) : ℂ) • ((a : ℂ) • A + (b : ℂ) • B)
  have hPu : vecNormSq (PMat A B a b *ᵥ u) ≤ (1 + (frobNorm A + frobNorm B) / √(a ^ 2 + b ^ 2)) ^ 2 * vecNormSq u := by
    have htri : √(vecNormSq (PMat A B a b *ᵥ u)) ≤ √(vecNormSq u) + √(vecNormSq (M *ᵥ u)) := by
      have hsq_le : vecNormSq (PMat A B a b *ᵥ u) ≤ (√(vecNormSq u) + √(vecNormSq (M *ᵥ u))) ^ 2 := by
        have hstep : ∀ i : Fin d, ‖(PMat A B a b *ᵥ u) i‖ ^ 2 ≤ ‖u i‖ ^ 2 + 2 * ‖u i‖ * ‖(M *ᵥ u) i‖ + ‖(M *ᵥ u) i‖ ^ 2 := fun i => by
          have h1 : ‖(PMat A B a b *ᵥ u) i‖ ≤ ‖u i‖ + ‖(M *ᵥ u) i‖ := by
            unfold PMat; rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; exact norm_sub_le _ _
          nlinarith [norm_nonneg ((PMat A B a b *ᵥ u) i), norm_nonneg (u i), norm_nonneg ((M *ᵥ u) i)]
        have hsum : vecNormSq (PMat A B a b *ᵥ u) ≤ vecNormSq u + 2 * (∑ i : Fin d, ‖u i‖ * ‖(M *ᵥ u) i‖) + vecNormSq (M *ᵥ u) := by
          unfold vecNormSq
          calc ∑ i, ‖(PMat A B a b *ᵥ u) i‖ ^ 2 ≤ ∑ i, (‖u i‖ ^ 2 + 2 * ‖u i‖ * ‖(M *ᵥ u) i‖ + ‖(M *ᵥ u) i‖ ^ 2) :=
                Finset.sum_le_sum fun i _ => hstep i
            _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => ‖u i‖) (fun i : Fin d => ‖(M *ᵥ u) i‖)
        have hcs_rt : ∑ i : Fin d, ‖u i‖ * ‖(M *ᵥ u) i‖ ≤ √(vecNormSq u) * √(vecNormSq (M *ᵥ u)) := by
          have hnn1 : 0 ≤ ∑ i : Fin d, ‖u i‖ * ‖(M *ᵥ u) i‖ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have hrt := Real.sqrt_le_sqrt hcs
          rwa [Real.sqrt_sq hnn1, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hrt
        nlinarith [Real.sq_sqrt (vecNormSq_nonneg u), Real.sq_sqrt (vecNormSq_nonneg (M *ᵥ u))]
      calc _ ≤ √((√(vecNormSq u) + √(vecNormSq (M *ᵥ u))) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = _ := Real.sqrt_sq (by positivity)
    have hMrt : √(vecNormSq (M *ᵥ u)) ≤ frobNorm M * √(vecNormSq u) :=
      le_trans (Real.sqrt_le_sqrt (vecNormSq_mulVec_le_frobNorm M u))
        (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (frobNorm_nonneg _)])
    have htot : √(vecNormSq (PMat A B a b *ᵥ u)) ≤ (1 + (frobNorm A + frobNorm B) / √(a ^ 2 + b ^ 2)) * √(vecNormSq u) := by
      have hf := frobNorm_PMat_shift_le A B hab
      have := Real.sqrt_nonneg (vecNormSq u); nlinarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
    rwa [Real.sq_sqrt (vecNormSq_nonneg _), mul_pow, Real.sq_sqrt (vecNormSq_nonneg _)] at hsq
  have hcomb : ‖μ‖ ^ 2 * (ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u) ≤
      (1 + (frobNorm A + frobNorm B) / √(a ^ 2 + b ^ 2)) ^ 2 * vecNormSq u := by
    calc _ ≤ ‖μ‖ ^ 2 * vecNormSq (HMat A B a b *ᵥ u) := mul_le_mul_of_nonneg_left hHu (sq_nonneg _)
      _ = vecNormSq (μ • (HMat A B a b *ᵥ u)) := (vecNormSq_smul μ _).symm
      _ = vecNormSq (PMat A B a b *ᵥ u) := by rw [← heq]
      _ ≤ _ := hPu
  have hsq2 : (‖μ‖ * (ε * √(a ^ 2 + b ^ 2))) ^ 2 ≤ (1 + (frobNorm A + frobNorm B) / √(a ^ 2 + b ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hr2_pos.le]
    exact le_of_mul_le_mul_right (by linarith) (vecNormSq_pos_of_ne_zero hu)
  have hnn_rhs : 0 ≤ 1 + (frobNorm A + frobNorm B) / √(a ^ 2 + b ^ 2) := by
    have := frobNorm_nonneg A; have := frobNorm_nonneg B; positivity
  have hlin : ‖μ‖ * (ε * √(a ^ 2 + b ^ 2)) ≤ 1 + (frobNorm A + frobNorm B) / √(a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg ((1 + (frobNorm A + frobNorm B) / √(a ^ 2 + b ^ 2)) - ‖μ‖ * (ε * √(a ^ 2 + b ^ 2))), norm_nonneg μ]
  rw [le_div_iff₀ (by positivity)]
  calc ‖μ‖ * (ε * (a ^ 2 + b ^ 2)) = (‖μ‖ * (ε * √(a ^ 2 + b ^ 2))) * √(a ^ 2 + b ^ 2) := by
        conv_lhs => rw [← Real.mul_self_sqrt hr2_pos.le]
        ring
    _ ≤ (1 + (frobNorm A + frobNorm B) / √(a ^ 2 + b ^ 2)) * √(a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_right hlin hr_pos.le
    _ = √(a ^ 2 + b ^ 2) + (frobNorm A + frobNorm B) := by field_simp [hr_pos.ne']

lemma C1Mat_roots_sum_norm_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) :
    ((C1Mat A B a b).charpoly.roots.map norm).sum ≤
      (d : ℝ) * ((√(a ^ 2 + b ^ 2) + (frobNorm A + frobNorm B)) / (ε * (a ^ 2 + b ^ 2))) := by
  set B0 := (√(a ^ 2 + b ^ 2) + (frobNorm A + frobNorm B)) / (ε * (a ^ 2 + b ^ 2))
  have hB0_nn : 0 ≤ B0 := by have := frobNorm_nonneg A; have := frobNorm_nonneg B; positivity
  have h1 : ((C1Mat A B a b).charpoly.roots.map norm).sum ≤ ((C1Mat A B a b).charpoly.roots.card : ℝ) * B0 := by
    have hsum := Multiset.sum_le_card_nsmul _ B0 (fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨μ, hμ, rfl⟩; exact C1Mat_root_norm_le hε hEllip hab hμ)
    rwa [Multiset.card_map, nsmul_eq_mul] at hsum
  have hcard : (C1Mat A B a b).charpoly.roots.card ≤ d :=
    le_trans (Polynomial.card_roots' _) (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  exact le_trans h1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hB0_nn)

lemma rhoMat_le {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) :
    rhoMat A B a b ≤
      (d : ℝ) / (2 * Real.pi) * ((√(a ^ 2 + b ^ 2) + (frobNorm A + frobNorm B)) / (ε * (a ^ 2 + b ^ 2))) := by
  unfold rhoMat; rw [if_neg hab]
  have hsum_le : ((C1Mat A B a b).charpoly.roots.map (fun μ => |μ.im|)).sum ≤ ((C1Mat A B a b).charpoly.roots.map norm).sum := by
    have haux : ∀ s : Multiset ℂ, (s.map (fun μ => |μ.im|)).sum ≤ (s.map norm).sum := fun s => by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons μ s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact add_le_add (Complex.abs_im_le_norm μ) ih
    exact haux _
  calc _ ≤ (1 / (2 * Real.pi)) * ((d : ℝ) * ((√(a ^ 2 + b ^ 2) + (frobNorm A + frobNorm B)) / (ε * (a ^ 2 + b ^ 2)))) :=
        mul_le_mul_of_nonneg_left (le_trans hsum_le (C1Mat_roots_sum_norm_le hε hEllip hab)) (by positivity)
    _ = _ := by ring

lemma tendsto_integral_log_det_C1 {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) :
    Tendsto (fun M : ℝ => (1 / (2 * Real.pi ^ 2)) *
        ∫ t in (-M)..M, Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B a b).det‖)
      atTop (𝓝 (rhoMat A B a b)) := by
  have hlim_sum : ∀ s : Multiset ℂ, Tendsto (fun M : ℝ => (s.map (fun μ => I1 M μ)).sum) atTop
      (𝓝 (Real.pi * (s.map (fun μ => |μ.im|)).sum)) := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons μ s ih => simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]; exact (I1_tendsto μ).add ih
  have hbase := (hlim_sum (C1Mat A B a b).charpoly.roots).const_mul (1 / (2 * Real.pi ^ 2))
  rw [show (1 / (2 * Real.pi ^ 2)) * (Real.pi * ((C1Mat A B a b).charpoly.roots.map (fun μ => |μ.im|)).sum) =
      rhoMat A B a b by unfold rhoMat; rw [if_neg hab]; field_simp [Real.pi_pos.ne']] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  rw [(integral_log_det_one_sub_inv_smul (C1Mat A B a b) hM).2]

private lemma continuousOn_C1Mat {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u)) :
    ContinuousOn (fun w : ℝ × ℝ => C1Mat A B w.1 w.2) ({(0, 0)}ᶜ) := by
  have hH_cont : Continuous (fun w : ℝ × ℝ => HMat A B w.1 w.2) :=
    (Complex.continuous_ofReal.comp continuous_snd |>.smul continuous_const).sub
      (Complex.continuous_ofReal.comp continuous_fst |>.smul continuous_const)
  have hP_cont : ContinuousOn (fun w : ℝ × ℝ => PMat A B w.1 w.2) ({(0, 0)}ᶜ) := by
    unfold PMat
    have hinv : ContinuousOn (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2)⁻¹) ({(0, 0)}ᶜ) :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn.inv₀ fun w hw h0 => by
        simp only [Pi.add_apply, Pi.pow_apply] at h0; apply hw
        ext <;> dsimp only <;> nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact continuousOn_const.sub ((Complex.continuous_ofReal.comp_continuousOn hinv).smul
      ((Complex.continuous_ofReal.comp continuous_fst |>.smul continuous_const).add
        (Complex.continuous_ofReal.comp continuous_snd |>.smul continuous_const)).continuousOn)
  have hHinv_cont : ContinuousOn (fun w : ℝ × ℝ => (HMat A B w.1 w.2)⁻¹) ({(0, 0)}ᶜ) := by
    simp_rw [show ∀ w : ℝ × ℝ, (HMat A B w.1 w.2)⁻¹ = (HMat A B w.1 w.2).det⁻¹ • (HMat A B w.1 w.2).adjugate
      from fun w => by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
    have hdet_cont : Continuous (fun w : ℝ × ℝ => (HMat A B w.1 w.2).det) :=
      Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => (continuous_apply j).comp ((continuous_apply i).comp hH_cont))
    have hadj_cont : Continuous (fun w : ℝ × ℝ => (HMat A B w.1 w.2).adjugate) :=
      continuous_pi fun i => continuous_pi fun j => by
        simp only [Matrix.adjugate_apply]
        refine Continuous.matrix_det (continuous_pi fun r => continuous_pi fun s => ?_)
        by_cases hr : r = j
        · subst hr; simp [Matrix.updateRow_self]; exact continuous_const
        · simp [Matrix.updateRow_ne hr]; exact (continuous_apply s).comp ((continuous_apply r).comp hH_cont)
    exact (hdet_cont.continuousOn.inv₀ fun w (hw : w ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ))) => HMat_det_ne_zero hε hEllip fun ⟨h1, h2⟩ => hw (Prod.ext h1 h2)).smul
      hadj_cont.continuousOn
  exact hP_cont.mul hHinv_cont

private lemma measurable_det_one_sub_inv_smul_C1 {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ((1 : Matrix (Fin d) (Fin d) ℂ) - (p.2 : ℂ)⁻¹ • C1Mat A B p.1.1 p.1.2).det) := by
  have hH : ∀ i j : Fin d, Measurable (fun w : ℝ × ℝ => HMat A B w.1 w.2 i j) := fun i j => by
    unfold HMat
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((Complex.continuous_ofReal.comp continuous_snd).measurable.mul measurable_const).sub
      ((Complex.continuous_ofReal.comp continuous_fst).measurable.mul measurable_const)
  have hdet_m : ∀ (f : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ),
      (∀ i j, Measurable (fun w => f w i j)) → Measurable (fun w => (f w).det) := fun f hf => by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun i _ => hf (σ i) i)
  have hP : ∀ i j : Fin d, Measurable (fun w : ℝ × ℝ => PMat A B w.1 w.2 i j) := fun i j => by
    unfold PMat
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hinv : Measurable (fun w : ℝ × ℝ => (((w.1 ^ 2 + w.2 ^ 2)⁻¹ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable.inv)
    exact measurable_const.sub (hinv.mul
      (((Complex.continuous_ofReal.comp continuous_fst).measurable.mul measurable_const).add
        ((Complex.continuous_ofReal.comp continuous_snd).measurable.mul measurable_const)))
  have hHinv : ∀ i j : Fin d, Measurable (fun w : ℝ × ℝ => (HMat A B w.1 w.2)⁻¹ i j) := fun i j => by
    have hrew : (fun w : ℝ × ℝ => (HMat A B w.1 w.2)⁻¹ i j) =
        fun w => (HMat A B w.1 w.2).det⁻¹ * (HMat A B w.1 w.2).adjugate i j := by
      funext w
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hrew]
    refine (hdet_m (fun w => HMat A B w.1 w.2) hH).inv.mul ?_
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => ?_)
    by_cases hk : σ k = j
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact measurable_const
    · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact hH (σ k) k
  have hC1 : ∀ i j : Fin d, Measurable (fun w : ℝ × ℝ => C1Mat A B w.1 w.2 i j) := fun i j => by
    unfold C1Mat
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun k _ => (hP i k).mul (hHinv k j)
  have hM : ∀ i j : Fin d, Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ((1 : Matrix (Fin d) (Fin d) ℂ) - (p.2 : ℂ)⁻¹ • C1Mat A B p.1.1 p.1.2) i j) := fun i j => by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.sub
      (((Complex.continuous_ofReal.comp continuous_snd).measurable.inv).mul
        ((hC1 i j).comp measurable_fst))
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ =>
    measurable_const.mul (Finset.measurable_prod _ fun i _ => hM (σ i) i)

lemma aestronglyMeasurable_rhoMat {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ} (_hε : 0 < ε)
    (_hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u)) :
    AEStronglyMeasurable (fun w : ℝ × ℝ => rhoMat A B w.1 w.2) (volume.prod volume) := by
  let F : ℕ → ℝ × ℝ → ℝ := fun n w => (1 / (2 * Real.pi ^ 2)) *
    ∫ t in Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1), Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B w.1 w.2).det‖
  have hlog_meas : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) - (p.2 : ℂ)⁻¹ • C1Mat A B p.1.1 p.1.2).det‖) :=
    Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_det_one_sub_inv_smul_C1 A B))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.prod volume) := fun n =>
    (hlog_meas.aestronglyMeasurable.integral_prod_right').const_mul _
  have hae_ne : ∀ᵐ w : ℝ × ℝ ∂(volume.prod volume), ¬ (w.1 = 0 ∧ w.2 = 0) := by
    rw [ae_iff]; exact measure_mono_null (fun w h => by push Not at h; exact Prod.ext h.1 h.2) (measure_singleton (0, 0))
  refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas ?_
  filter_upwards [hae_ne] with w hw
  refine ((tendsto_integral_log_det_C1 (A := A) (B := B) hw).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr fun n => ?_
  dsimp only [Function.comp_def, F]; rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n])]


/-! ### Section 3: Elementary Transfer Identity for Cut-Off Functions -/

/-- Measure-preserving 2D rotation on R x R and its integral change-of-variables lemma. -/
private lemma measurePreserving_rot (θ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => (rot1 θ p.1 p.2, rot2 θ p.1 p.2))
      (volume.prod volume) (volume.prod volume) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (rot1 θ p.1 p.2, rot2 θ p.1 p.2)
      map_add' := fun a b => by ext <;> simp [rot1, rot2] <;> ring
      map_smul' := fun c a => by ext <;> simp [rot1, rot2] <;> ring }
  let Linv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => (rot1 (-θ) q.1 q.2, rot2 (-θ) q.1 q.2)
      map_add' := fun a b => by ext <;> simp [rot1, rot2] <;> ring
      map_smul' := fun c a => by ext <;> simp [rot1, rot2] <;> ring }
  have hmeas : Measurable (fun p : ℝ × ℝ => L p) :=
    (((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)).prodMk
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))).measurable
  have hdet : LinearMap.det Linv = 1 := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) Linv, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd, Linv, rot1, rot2]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  refine ⟨hmeas, ?_⟩
  ext s hs
  change (Measure.map (fun p : ℝ × ℝ => L p) (volume.prod volume)) s = (volume.prod volume) s
  rw [Measure.map_apply hmeas hs]
  have hpre : (fun p => L p) ⁻¹' s = Linv '' s := by
    ext p; simp only [Set.mem_preimage, Set.mem_image]; constructor
    · intro hp; refine ⟨L p, hp, ?_⟩
      ext <;> simp only [L, Linv, LinearMap.coe_mk, AddHom.coe_mk, rot1, rot2, Real.cos_neg, Real.sin_neg]
      · linear_combination p.1 * Real.cos_sq_add_sin_sq θ
      · linear_combination p.2 * Real.cos_sq_add_sin_sq θ
    · rintro ⟨q, hq, rfl⟩
      have : L (Linv q) = q := by
        ext <;> simp only [L, Linv, LinearMap.coe_mk, AddHom.coe_mk, rot1, rot2, Real.cos_neg, Real.sin_neg]
        · linear_combination q.1 * Real.cos_sq_add_sin_sq θ
        · linear_combination q.2 * Real.cos_sq_add_sin_sq θ
      rwa [this]
  change volume ((fun p => L p) ⁻¹' s) = volume s
  rw [hpre, Measure.addHaar_image_linearMap volume Linv s, hdet, abs_one, ENNReal.ofReal_one, one_mul]

private lemma integral_rot_eq (θ : ℝ) (g : ℝ × ℝ → ℝ) :
    ∫ w : ℝ × ℝ, g w = ∫ p : ℝ × ℝ, g (rot1 θ p.1 p.2, rot2 θ p.1 p.2) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p => (rot1 θ p.1 p.2, rot2 θ p.1 p.2)
      invFun := fun q => (rot1 (-θ) q.1 q.2, rot2 (-θ) q.1 q.2)
      left_inv := fun p => by
        ext <;> simp only [rot1, rot2, Real.cos_neg, Real.sin_neg]
        · linear_combination p.1 * Real.cos_sq_add_sin_sq θ
        · linear_combination p.2 * Real.cos_sq_add_sin_sq θ
      right_inv := fun q => by
        ext <;> simp only [rot1, rot2, Real.cos_neg, Real.sin_neg]
        · linear_combination q.1 * Real.cos_sq_add_sin_sq θ
        · linear_combination q.2 * Real.cos_sq_add_sin_sq θ
      measurable_toFun := (measurePreserving_rot θ).measurable
      measurable_invFun := (measurePreserving_rot (-θ)).measurable }
  exact ((measurePreserving_rot θ).integral_comp' (f := e) g).symm

private lemma integrable_rot_comp (θ : ℝ) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (volume.prod volume)) :
    Integrable (fun p : ℝ × ℝ => g (rot1 θ p.1 p.2, rot2 θ p.1 p.2)) (volume.prod volume) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p => (rot1 θ p.1 p.2, rot2 θ p.1 p.2)
      invFun := fun q => (rot1 (-θ) q.1 q.2, rot2 (-θ) q.1 q.2)
      left_inv := fun p => by
        ext <;> simp only [rot1, rot2, Real.cos_neg, Real.sin_neg]
        · linear_combination p.1 * Real.cos_sq_add_sin_sq θ
        · linear_combination p.2 * Real.cos_sq_add_sin_sq θ
      right_inv := fun q => by
        ext <;> simp only [rot1, rot2, Real.cos_neg, Real.sin_neg]
        · linear_combination q.1 * Real.cos_sq_add_sin_sq θ
        · linear_combination q.2 * Real.cos_sq_add_sin_sq θ
      measurable_toFun := (measurePreserving_rot θ).measurable
      measurable_invFun := (measurePreserving_rot (-θ)).measurable }
  exact ((measurePreserving_rot θ).integrable_comp_emb e.measurableEmbedding).mpr hg

/-- Exact angular integral: int_0^pi log |a cos theta + b sin theta| dtheta = pi * (log r - log 2). -/
private lemma integral_log_abs_cos_add_sin {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) :
    IntervalIntegrable (fun θ : ℝ => Real.log |a * Real.cos θ + b * Real.sin θ|) volume 0 Real.pi ∧
    ∫ θ in (0 : ℝ)..Real.pi, Real.log |a * Real.cos θ + b * Real.sin θ| =
      Real.pi * (Real.log √(a ^ 2 + b ^ 2) - Real.log 2) := by
  have hr2 : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    exact hab ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  set r := √(a ^ 2 + b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2
  have hbr_mem : b / r ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by
    rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg a]))
  let α : ℝ := if 0 ≤ a then Real.arccos (b / r) else -Real.arccos (b / r)
  have hcos_α : Real.cos α = b / r := by
    dsimp only [α]; split_ifs
    · exact Real.cos_arccos hbr_mem.1 hbr_mem.2
    · rw [Real.cos_neg]; exact Real.cos_arccos hbr_mem.1 hbr_mem.2
  have hsin_α : Real.sin α = a / r := by
    dsimp only [α]
    have hsq : 1 - (b / r) ^ 2 = (a / r) ^ 2 := by
      have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hr2.le
      field_simp [hr_pos.ne']; linarith
    split_ifs with ha
    · rw [Real.sin_arccos, hsq, Real.sqrt_sq (div_nonneg ha hr_pos.le)]
    · push Not at ha
      rw [Real.sin_neg, Real.sin_arccos, hsq, show (a / r) ^ 2 = (-(a / r)) ^ 2 by ring,
        Real.sqrt_sq (by have : a / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha.le hr_pos.le; linarith)]; ring
  have hrew : ∀ θ : ℝ, a * Real.cos θ + b * Real.sin θ = r * Real.sin (θ + α) := fun θ => by
    rw [Real.sin_add, hcos_α, hsin_α]; field_simp [hr_pos.ne']; ring
  have hper : Function.Periodic (fun θ : ℝ => Real.log |Real.sin θ|) Real.pi := fun θ => by
    dsimp only; rw [Real.sin_add_pi, abs_neg]
  have hbase_int : IntervalIntegrable (fun θ : ℝ => Real.log |Real.sin θ|) volume 0 Real.pi := by
    refine integral_log_sin_zero_pi.1.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩)]
  have hshift_int : IntervalIntegrable (fun θ : ℝ => Real.log |Real.sin (θ + α)|) volume 0 Real.pi := by
    -- Split [α, π + α] via periodicity on a covering interval [kπ, (k+2)π]
    have hper_int : ∀ k : ℤ, IntervalIntegrable (fun t : ℝ => Real.log |Real.sin t|) volume
        ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) := fun k => by
      have hk := hbase_int.comp_sub_right ((k : ℝ) * Real.pi)
      rw [zero_add, show Real.pi + (k : ℝ) * Real.pi = ((k : ℝ) + 1) * Real.pi by ring] at hk
      refine hk.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t _
      have hp := hper.int_mul (-k) t
      simpa [sub_eq_add_neg, neg_mul] using hp
    have hshift0 : IntervalIntegrable (fun t : ℝ => Real.log |Real.sin t|) volume α (Real.pi + α) := by
      set k : ℤ := ⌊α / Real.pi⌋
      have hk1 : (k : ℝ) * Real.pi ≤ α := by
        have := Int.floor_le (α / Real.pi)
        exact (le_div_iff₀ Real.pi_pos).mp this
      have hk2 : α < ((k : ℝ) + 1) * Real.pi := by
        have := Int.lt_floor_add_one (α / Real.pi)
        exact (div_lt_iff₀ Real.pi_pos).mp this
      have h2 := (hper_int k).trans (by
        have h' := hper_int (k + 1)
        simpa [Int.cast_add, Int.cast_one, add_assoc] using h')
      refine h2.mono_set (uIcc_subset_uIcc ?_ ?_)
      · rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨hk1, by linarith [Real.pi_pos]⟩
      · rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    simpa [zero_add, add_comm Real.pi α] using hshift0.comp_add_right α
  have hae_sin : ∀ᵐ θ : ℝ ∂volume, Real.sin (θ + α) ≠ 0 := by
    have hcnt : ({θ : ℝ | Real.sin (θ + α) = 0}).Countable :=
      (Set.countable_range (fun k : ℤ => (k : ℝ) * Real.pi - α)).mono fun θ hθ => by
        rcases Real.sin_eq_zero_iff.mp hθ with ⟨k, hk⟩; exact ⟨k, by linarith⟩
    rw [ae_iff]; simp only [not_not]; exact hcnt.measure_zero volume
  have hlog_eq : ∀ᵐ θ : ℝ ∂volume,
      Real.log |a * Real.cos θ + b * Real.sin θ| = Real.log r + Real.log |Real.sin (θ + α)| := by
    filter_upwards [hae_sin] with θ hθ
    rw [hrew θ, abs_mul, abs_of_pos hr_pos, Real.log_mul hr_pos.ne' (abs_ne_zero.mpr hθ)]
  refine ⟨(intervalIntegrable_const.add hshift_int).congr_ae (ae_restrict_of_ae (hlog_eq.mono fun _ h => h.symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae (hlog_eq.mono fun _ h _ => h),
    intervalIntegral.integral_add intervalIntegrable_const hshift_int,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hshift_eq : ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.sin (θ + α)| = -Real.pi * Real.log 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => Real.log |Real.sin t|) α,
      zero_add, add_comm Real.pi α, hper.intervalIntegral_add_eq α 0, zero_add]
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.sin θ| =
        ∫ θ in (0 : ℝ)..Real.pi, Real.log (Real.sin θ) :=
      intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun θ hθ => by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩)])
    rw [hcongr, integral_log_sin_zero_pi.2]
  rw [hshift_eq]; ring

/-- Uniform support, measurability, and scale bounds for Qfun and lapFun. -/
private lemma Qfun_eq_zero_of_outside {p δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (V : ℝ → ℝ → ℝ)
    {x y : ℝ} (hout : √(x ^ 2 + y ^ 2) ≤ δ ∨ 2 * R ≤ √(x ^ 2 + y ^ 2)) :
    Qfun p δ R V x y = 0 := by
  unfold Qfun; dsimp only
  rcases hout with h1 | h2
  · rw [radCutoff_eq_zero_of_le hδ h1, radCutoff'_eq_zero_of_mem hδ hR (Or.inl h1),
      radCutoff''_eq_zero_of_mem hδ hR (Or.inl h1)]; ring
  · rw [radCutoff_eq_zero_of_ge hR h2, radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inr h2)),
      radCutoff''_eq_zero_of_mem hδ hR (Or.inr (Or.inr h2))]; ring

private lemma lapFun_eq_zero_of_outside {p δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (V lapV : ℝ → ℝ → ℝ)
    {x y : ℝ} (hout : √(x ^ 2 + y ^ 2) ≤ δ ∨ 2 * R ≤ √(x ^ 2 + y ^ 2)) :
    lapFun p δ R V lapV x y = 0 := by
  unfold lapFun; dsimp only; split_ifs with h0
  · rfl
  · rcases hout with h1 | h2
    · rw [radCutoff_eq_zero_of_le hδ h1, radCutoff'_eq_zero_of_mem hδ hR (Or.inl h1),
        radCutoff''_eq_zero_of_mem hδ hR (Or.inl h1)]; ring
    · rw [radCutoff_eq_zero_of_ge hR h2, radCutoff'_eq_zero_of_mem hδ hR (Or.inr (Or.inr h2)),
        radCutoff''_eq_zero_of_mem hδ hR (Or.inr (Or.inr h2))]; ring

private lemma Qfun_abs_le {p δ R : ℝ} (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    {V : ℝ → ℝ → ℝ} {CV : ℝ} (hCV : 0 ≤ CV) (hV_bd : ∀ x y, |V x y| ≤ CV * (x ^ 2 + y ^ 2) ^ (p / 2))
    (x y : ℝ) :
    |Qfun p δ R V x y| ≤ (p * (p + 1) + 4 * (2 * p + 2) + 60) * CV * (x ^ 2 + y ^ 2) ^ (p / 2) := by
  unfold Qfun; dsimp only; set r := √(x ^ 2 + y ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hc0 := radCutoff_bounds δ R r
  have hc1 := radCutoff'_scale_bound hδ h2 hr_nn
  have hc2 := radCutoff''_scale_bound hδ h2 hr_nn
  have hfac : |p * (p + 1) * radCutoff δ R r + (2 * p + 2) * r * radCutoff' δ R r +
      r ^ 2 * radCutoff'' δ R r| ≤ p * (p + 1) + 4 * (2 * p + 2) + 60 := by
    have h1 : |p * (p + 1) * radCutoff δ R r| ≤ p * (p + 1) := by
      have hpp : 0 ≤ p * (p + 1) := by positivity
      rw [abs_of_nonneg (mul_nonneg hpp hc0.1)]
      exact mul_le_of_le_one_right hpp hc0.2
    have h2' : |(2 * p + 2) * r * radCutoff' δ R r| ≤ 4 * (2 * p + 2) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (by linarith)]; nlinarith
    calc _ ≤ |p * (p + 1) * radCutoff δ R r + (2 * p + 2) * r * radCutoff' δ R r| + |r ^ 2 * radCutoff'' δ R r| := abs_add_le _ _
      _ ≤ |p * (p + 1) * radCutoff δ R r| + |(2 * p + 2) * r * radCutoff' δ R r| + |r ^ 2 * radCutoff'' δ R r| := by
          linarith [abs_add_le (p * (p + 1) * radCutoff δ R r) ((2 * p + 2) * r * radCutoff' δ R r)]
      _ ≤ _ := by linarith
  rw [abs_mul]
  calc _ ≤ (p * (p + 1) + 4 * (2 * p + 2) + 60) * (CV * (x ^ 2 + y ^ 2) ^ (p / 2)) :=
        mul_le_mul hfac (hV_bd x y) (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma lapFun_abs_le {p δ R : ℝ} (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    {V lapV : ℝ → ℝ → ℝ} {CV CL : ℝ} (hCV : 0 ≤ CV) (hCL : 0 ≤ CL)
    (hV_bd : ∀ x y, |V x y| ≤ CV * (x ^ 2 + y ^ 2) ^ (p / 2))
    (hlap_bd : ∀ x y, |lapV x y| ≤ CL * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2))
    (x y : ℝ) :
    |lapFun p δ R V lapV x y| ≤ (CL + (60 + 4 * (2 * p + 1)) * CV) * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by
  unfold lapFun; dsimp only; set r := √(x ^ 2 + y ^ 2); split_ifs with hr0
  · rw [abs_zero]; positivity
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hr2_pos : 0 < x ^ 2 + y ^ 2 := by rw [← hr_sq]; positivity
    have hc0 := radCutoff_bounds δ R r
    have hc1 := radCutoff'_scale_bound hδ h2 hr_pos.le
    have hc2 := radCutoff''_scale_bound hδ h2 hr_pos.le
    have h1 : |radCutoff δ R r * lapV x y| ≤ CL * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by
      rw [abs_mul, abs_of_nonneg hc0.1]
      exact le_trans (mul_le_mul hc0.2 (hlap_bd x y) (abs_nonneg _) zero_le_one) (by rw [one_mul])
    have hrad_bd : |radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r| ≤ (60 + 4 * (2 * p + 1)) / r ^ 2 := by
      have ha : |radCutoff'' δ R r| ≤ 60 / r ^ 2 := by
        rw [le_div_iff₀ (pow_pos hr_pos 2), mul_comm, ← abs_of_pos (pow_pos hr_pos 2), ← abs_mul]; exact hc2
      have hb : |(2 * p + 1) / r * radCutoff' δ R r| ≤ 4 * (2 * p + 1) / r ^ 2 := by
        rw [show (2 * p + 1) / r * radCutoff' δ R r = (2 * p + 1) * (r * radCutoff' δ R r) / r ^ 2 by field_simp [hr_pos.ne'],
          abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * p + 1), abs_of_pos (pow_pos hr_pos 2)]
        exact div_le_div_of_nonneg_right (by nlinarith) (pow_pos hr_pos 2).le
      calc _ ≤ |radCutoff'' δ R r| + |(2 * p + 1) / r * radCutoff' δ R r| := abs_add_le _ _
        _ ≤ 60 / r ^ 2 + 4 * (2 * p + 1) / r ^ 2 := add_le_add ha hb
        _ = (60 + 4 * (2 * p + 1)) / r ^ 2 := (add_div _ _ _).symm
    have hpow : (x ^ 2 + y ^ 2) ^ (p / 2) / r ^ 2 = (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by
      rw [hr_sq, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr2_pos]; congr 1; ring
    have h2' : |(radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r) * V x y| ≤
        (60 + 4 * (2 * p + 1)) * CV * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2) := by
      rw [abs_mul]
      calc _ ≤ ((60 + 4 * (2 * p + 1)) / r ^ 2) * (CV * (x ^ 2 + y ^ 2) ^ (p / 2)) :=
            mul_le_mul hrad_bd (hV_bd x y) (abs_nonneg _) (by positivity)
        _ = (60 + 4 * (2 * p + 1)) * CV * ((x ^ 2 + y ^ 2) ^ (p / 2) / r ^ 2) := by ring
        _ = _ := by rw [hpow]
    calc _ ≤ |radCutoff δ R r * lapV x y| + |(radCutoff'' δ R r + (2 * p + 1) / r * radCutoff' δ R r) * V x y| := abs_add_le _ _
      _ ≤ _ := by linarith

private lemma measurable_Qfun {p δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {V : ℝ → ℝ → ℝ}
    (hV_meas : Measurable (fun w : ℝ × ℝ => V w.1 w.2)) :
    Measurable (fun w : ℝ × ℝ => Qfun p δ R V w.1 w.2) := by
  unfold Qfun
  have hr : Measurable (fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)) :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hc0 : Continuous (radCutoff δ R) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff hδ hR t).continuousAt
  have hc1 : Continuous (radCutoff' δ R) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff' hδ hR t).continuousAt
  exact (((measurable_const.mul (hc0.measurable.comp hr)).add
    ((measurable_const.mul hr).mul (hc1.measurable.comp hr))).add
    ((hr.pow_const 2).mul (continuous_radCutoff''.measurable.comp hr))).mul hV_meas

private lemma measurable_lapFun {p δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) {V lapV : ℝ → ℝ → ℝ}
    (hV_meas : Measurable (fun w : ℝ × ℝ => V w.1 w.2))
    (hlap_meas : Measurable (fun w : ℝ × ℝ => lapV w.1 w.2)) :
    Measurable (fun w : ℝ × ℝ => lapFun p δ R V lapV w.1 w.2) := by
  unfold lapFun
  have hr : Measurable (fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)) :=
    (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  have hc0 : Continuous (radCutoff δ R) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff hδ hR t).continuousAt
  have hc1 : Continuous (radCutoff' δ R) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_radCutoff' hδ hR t).continuousAt
  exact Measurable.ite (measurableSet_eq_fun hr measurable_const) measurable_const
    (((hc0.measurable.comp hr).mul hlap_meas).add
      (((continuous_radCutoff''.measurable.comp hr).add ((measurable_const.div hr).mul (hc1.measurable.comp hr))).mul hV_meas))

/-- Ray-vanishing in polar coordinates: int_{R^2} Qfun(w) * (c(w) / |w|) dw = 0. -/
private lemma integral_Qfun_div_r_eq_zero {p δ R : ℝ} (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    {V : ℝ → ℝ → ℝ} (hV_hom : ∀ r > 0, ∀ x y, V (r * x) (r * y) = r ^ p * V x y)
    (hV_meas : Measurable (fun w : ℝ × ℝ => V w.1 w.2))
    {CV : ℝ} (hCV : 0 ≤ CV) (hV_bd : ∀ x y, |V x y| ≤ CV * (x ^ 2 + y ^ 2) ^ (p / 2))
    {c : ℝ × ℝ → ℝ} (hc_meas : Measurable c)
    {Bc : ℝ} (hBc : 0 ≤ Bc) (hc_bd : ∀ w, |c w| ≤ Bc)
    (hc_rad : ∀ r > 0, ∀ φ : ℝ, c (r * Real.cos φ, r * Real.sin φ) = c (Real.cos φ, Real.sin φ)) :
    ∫ w : ℝ × ℝ, Qfun p δ R V w.1 w.2 * (c w / √(w.1 ^ 2 + w.2 ^ 2)) = 0 := by
  have hR : 0 < R := by linarith
  rw [← integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  let G : ℝ × ℝ → ℝ := fun q =>
    q.1 * (Qfun p δ R V (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) *
      (c (q.1 * Real.cos q.2, q.1 * Real.sin q.2) / √((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2)))
  have hG_meas : Measurable G := by
    have hpol : Measurable (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) :=
      ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).measurable
    have hsq : Measurable (fun q : ℝ × ℝ => √((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2)) :=
      (Real.continuous_sqrt.comp (((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).pow 2).add
        ((continuous_fst.mul (Real.continuous_sin.comp continuous_snd)).pow 2))).measurable
    exact measurable_fst.mul (((measurable_Qfun hδ hR hV_meas).comp hpol).mul ((hc_meas.comp hpol).div hsq))
  set B0 : ℝ := (p * (p + 1) + 4 * (2 * p + 2) + 60) * CV * (2 * R) ^ p * Bc
  have hG_int : Integrable G ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    have h1' : Integrable (fun r : ℝ => (Ioc δ (2 * R)).indicator (fun _ => B0) r) (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrableOn_const (C := B0) (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc).restrict
    have h2' : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
      integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)
    have hdom_int : Integrable (fun q : ℝ × ℝ => (Ioc δ (2 * R)).indicator (fun _ => B0) q.1 * (1 : ℝ))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
      h1'.mul_prod h2'
    refine hdom_int.mono' hG_meas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with q hq
    have hq_pos : 0 < q.1 := Set.mem_Ioi.mp hq
    dsimp only [G]; rw [mul_one]
    have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      linear_combination q.1 ^ 2 * Real.cos_sq_add_sin_sq q.2
    have hrt : √((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) = q.1 := by rw [hsq, Real.sqrt_sq hq_pos.le]
    rw [hrt, show q.1 * (Qfun p δ R V (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) *
        (c (q.1 * Real.cos q.2, q.1 * Real.sin q.2) / q.1)) =
        Qfun p δ R V (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) * c (q.1 * Real.cos q.2, q.1 * Real.sin q.2) by
      field_simp [hq_pos.ne']]
    by_cases hmem : q.1 ∈ Ioc δ (2 * R)
    · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
      have hQbd := Qfun_abs_le hp hδ h2 hCV hV_bd (q.1 * Real.cos q.2) (q.1 * Real.sin q.2)
      rw [hsq, show (q.1 ^ 2) ^ (p / 2) = q.1 ^ p by
        rw [← Real.rpow_natCast q.1 2, ← Real.rpow_mul hq_pos.le]; congr 1; ring] at hQbd
      exact mul_le_mul (le_trans hQbd (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq_pos.le hmem.2 (by linarith)) (by positivity)))
        (hc_bd _) (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hmem, Real.norm_eq_abs, abs_mul]
      have hout : √((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) ≤ δ ∨
          2 * R ≤ √((q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2) := by
        rw [hrt]; simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hmem
        rcases hmem with h1 | h2'; exact Or.inl h1; exact Or.inr h2'.le
      rw [Qfun_eq_zero_of_outside hδ hR V hout, abs_zero, zero_mul]
  have hcongr : ∫ q : ℝ × ℝ,
      q.1 • (Qfun p δ R V (polarCoord.symm q).1 (polarCoord.symm q).2 *
        (c (polarCoord.symm q) / √((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) =
      ∫ q : ℝ × ℝ, G q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) :=
    integral_congr_ae (Filter.Eventually.of_forall fun q => by simp [G, polarCoord_symm_apply, smul_eq_mul])
  rw [hcongr, MeasureTheory.integral_prod_symm _ hG_int]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun φ => ?_)
  have hinner : ∫ r : ℝ in Ioi (0 : ℝ), G (r, φ) =
      (∫ r : ℝ in Ioi (0 : ℝ), Qfun p δ R V (r * Real.cos φ) (r * Real.sin φ)) * c (Real.cos φ, Real.sin φ) := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    dsimp only [G]
    have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
    have hrt : √((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) = r := by rw [hsq, Real.sqrt_sq (Set.mem_Ioi.mp hr).le]
    rw [hrt, hc_rad r (Set.mem_Ioi.mp hr) φ]; field_simp [(Set.mem_Ioi.mp hr).ne']
  dsimp only
  rw [hinner, integral_Qfun_ray hp hδ h2 hV_hom φ, zero_mul]; rfl

/-- Uniform bound on |log ‖det HMat(a/r, b/r)‖| on the unit circle. -/
private lemma log_det_HMat_unit_bound {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u)) :
    ∃ KH : ℝ, 0 ≤ KH ∧ ∀ a b : ℝ, ¬ (a = 0 ∧ b = 0) →
      |Real.log ‖(HMat A B (a / √(a ^ 2 + b ^ 2)) (b / √(a ^ 2 + b ^ 2))).det‖| ≤ KH := by
  set R0 := frobNorm (A) + frobNorm (B) + 1
  have hR0_pos : 0 < R0 := by have := frobNorm_nonneg (A); have := frobNorm_nonneg (B); linarith
  refine ⟨(d : ℝ) * max |Real.log ε| |Real.log R0|, by positivity, fun a b hab => ?_⟩
  set r := √(a ^ 2 + b ^ 2)
  have hr2 : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    exact hab ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2
  have hunit : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    have hsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hr2.le
    field_simp [hr_pos.ne']; linarith
  set H := HMat A B (a / r) (b / r)
  have hH : H.IsHermitian := HMat_isHermitian hA hB (a / r) (b / r)
  have hdet_eq : ‖H.det‖ = ∏ k : Fin d, |hH.eigenvalues k| := by
    rw [hH.det_eq_prod_eigenvalues, norm_prod]
    exact Finset.prod_congr rfl fun k _ => by rw [RCLike.norm_ofReal]
  have heig_lo : ∀ k : Fin d, ε ≤ |hH.eigenvalues k| := fun k => by
    let v : Fin d → ℂ := (hH.eigenvectorBasis k).ofLp
    have hv_ne : v ≠ 0 := by
      intro h0; have h1 := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k k
      rw [if_pos rfl, PiLp.inner_apply] at h1
      change ∑ i : Fin d, @inner ℂ _ _ (v i) (v i) = 1 at h1
      simp [h0] at h1
    have hmul : H *ᵥ v = ((hH.eigenvalues k : ℝ) : ℂ) • v := by
      ext i; simpa [v, Complex.real_smul] using congrFun (hH.mulVec_eigenvectorBasis k) i
    have hge := hEllip (a / r) (b / r) v
    rw [hunit, mul_one, hmul, vecNormSq_smul, Complex.norm_real, Real.norm_eq_abs] at hge
    have hsq : ε ^ 2 ≤ |hH.eigenvalues k| ^ 2 := le_of_mul_le_mul_right hge (vecNormSq_pos_of_ne_zero hv_ne)
    nlinarith [abs_nonneg (hH.eigenvalues k), sq_nonneg (|hH.eigenvalues k| - ε)]
  have heig_hi : ∀ k : Fin d, |hH.eigenvalues k| ≤ R0 := fun k => by
    have h1 : |hH.eigenvalues k| ≤ frobNorm H := by
      have hsort : sortedEig hH ((Tuple.sort hH.eigenvalues).symm k) = hH.eigenvalues k := by simp [sortedEig]
      rw [← hsort]; exact abs_sortedEig_le_frobNorm hH _
    have hsc : ∀ (c : ℝ) (X : Matrix (Fin d) (Fin d) ℂ), frobNorm ((c : ℂ) • X) = |c| * frobNorm X := by
      intro c X; unfold frobNorm
      have hsum : ∑ i : Fin d, ∑ j : Fin d, ‖((c : ℂ) • X) i j‖ ^ 2 =
          |c| ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply, mul_pow]
      rw [hsum, Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]
    have htri : frobNorm H ≤ |b / r| * frobNorm (A) + |a / r| * frobNorm (B) := by
      dsimp only [H, HMat]; rw [sub_eq_add_neg]
      have h := frobNorm_add_le (((b / r : ℝ) : ℂ) • A) (-(((a / r : ℝ) : ℂ) • B))
      rwa [frobNorm_neg, hsc, hsc] at h
    have ha1 : |a / r| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (b / r)])
    have hb1 : |b / r| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by linarith [sq_nonneg (a / r)])
    have := frobNorm_nonneg (A); have := frobNorm_nonneg (B); dsimp only [R0]; nlinarith
  have hprod_lo : ε ^ d ≤ ‖H.det‖ := by
    rw [hdet_eq]
    calc ε ^ d = ∏ _k : Fin d, ε := by simp
      _ ≤ ∏ k : Fin d, |hH.eigenvalues k| := Finset.prod_le_prod (fun _ _ => hε.le) (fun k _ => heig_lo k)
  have hprod_hi : ‖H.det‖ ≤ R0 ^ d := by
    rw [hdet_eq]
    calc ∏ k : Fin d, |hH.eigenvalues k| ≤ ∏ _k : Fin d, R0 := Finset.prod_le_prod (fun k _ => abs_nonneg _) (fun k _ => heig_hi k)
      _ = R0 ^ d := by simp
  have hlog_lo : (d : ℝ) * Real.log ε ≤ Real.log ‖H.det‖ := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hε _) hprod_lo
  have hlog_hi : Real.log ‖H.det‖ ≤ (d : ℝ) * Real.log R0 := by
    rw [← Real.log_pow]; exact Real.log_le_log (lt_of_lt_of_le (pow_pos hε _) hprod_lo) hprod_hi
  rw [abs_le]
  have hM1 : -max |Real.log ε| |Real.log R0| ≤ Real.log ε := by
    have := neg_abs_le (Real.log ε); have := le_max_left |Real.log ε| |Real.log R0|; linarith
  have hM2 : Real.log R0 ≤ max |Real.log ε| |Real.log R0| := le_trans (le_abs_self _) (le_max_right _ _)
  have hN_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact closed form for int_{-M}^M log ‖det(t * HMat(a,b))‖ dt. -/
private lemma integral_log_det_t_HMat {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) {M : ℝ} (hM : 0 < M) :
    let r := √(a ^ 2 + b ^ 2)
    IntervalIntegrable (fun t : ℝ => Real.log ‖((t : ℂ) • HMat A B a b).det‖) volume (-M) M ∧
    ∫ t in (-M)..M, Real.log ‖((t : ℂ) • HMat A B a b).det‖ =
      2 * M * (Real.log ‖(HMat A B (a / r) (b / r)).det‖ +
        (d : ℝ) * Real.log (M * r) - (d : ℝ)) := by
  intro r
  have hr2 : 0 < a ^ 2 + b ^ 2 := by
    by_contra hle; push Not at hle
    exact hab ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2
  have hscale : HMat A B a b = (r : ℂ) • HMat A B (a / r) (b / r) := by
    unfold HMat; rw [smul_sub, smul_smul, smul_smul]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    rw [show (r : ℂ) * ((b / r : ℝ) : ℂ) = (b : ℂ) by rw [Complex.ofReal_div]; field_simp [hrC],
      show (r : ℂ) * ((a / r : ℝ) : ℂ) = (a : ℂ) by rw [Complex.ofReal_div]; field_simp [hrC]]
  have hunit_ne : ¬ (a / r = 0 ∧ b / r = 0) := by
    rintro ⟨h1, h2⟩
    exact hab ⟨(div_eq_zero_iff.mp h1).resolve_right hr_pos.ne', (div_eq_zero_iff.mp h2).resolve_right hr_pos.ne'⟩
  have hdet_ne : (HMat A B (a / r) (b / r)).det ≠ 0 := HMat_det_ne_zero hε hEllip hunit_ne
  have hae : ∀ᵐ t : ℝ ∂volume, Real.log ‖((t : ℂ) • HMat A B a b).det‖ =
      Real.log ‖(HMat A B (a / r) (b / r)).det‖ + (d : ℝ) * Real.log r +
        (d : ℝ) * Real.log |t| := by
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by rw [ae_iff]; simp] with t ht0
    rw [hscale, smul_smul, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos,
      Real.log_mul (pow_pos (mul_pos (abs_pos.mpr ht0) hr_pos) _).ne' (norm_ne_zero_iff.mpr hdet_ne),
      Real.log_pow, Real.log_mul (abs_pos.mpr ht0).ne' hr_pos.ne']; ring
  have hlog0 : IntervalIntegrable (fun t : ℝ => Real.log |t|) volume (-M) M := by
    simpa [sub_zero] using intervalIntegrable_log_abs_sub (-M) M 0
  have hint_rhs : IntervalIntegrable (fun t : ℝ => Real.log ‖(HMat A B (a / r) (b / r)).det‖ +
      (d : ℝ) * Real.log r + (d : ℝ) * Real.log |t|) volume (-M) M :=
    intervalIntegrable_const.add (hlog0.const_mul (d : ℝ))
  refine ⟨hint_rhs.congr_ae (ae_restrict_of_ae (hae.mono fun _ h => h.symm)), ?_⟩
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h _ => h),
    intervalIntegral.integral_add intervalIntegrable_const (hlog0.const_mul (d : ℝ)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_log_abs_self hM, smul_eq_mul, Real.log_mul hM.ne' hr_pos.ne']; ring

set_option maxHeartbeats 400000 in
/-- Core 1D change of variable t(theta) = (-a sin theta + b cos theta) / (r^2 (a cos theta + b sin theta)). -/
private lemma integral_t_to_theta {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    {a b η : ℝ} (hη : 0 < η) (hr_gt : η < √(a ^ 2 + b ^ 2)) :
    let r := √(a ^ 2 + b ^ 2)
    let M := √(r ^ 2 - η ^ 2) / (η * r ^ 2)
    (∫ t in (-M)..M, Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) -
        (t : ℂ)⁻¹ • C1Mat A B a b).det‖) +
      (∫ t in (-M)..M, Real.log ‖((t : ℂ) • HMat A B a b).det‖) =
    ∫ θ in {θ ∈ Ioo (0 : ℝ) Real.pi | η < |a * Real.cos θ + b * Real.sin θ|},
      (Real.log ‖(hermitianSlice (A) (B) θ -
        ((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ -
        (d : ℝ) * Real.log |a * Real.cos θ + b * Real.sin θ|) /
      (a * Real.cos θ + b * Real.sin θ) ^ 2 := by
  intro r M
  have hr_pos : 0 < r := lt_trans hη hr_gt
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr2_pos : 0 < a ^ 2 + b ^ 2 := by rw [← hr2]; positivity
  have hab : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; simp at hr2_pos
  have hM_pos : 0 < M := div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by positivity)
  have hH_det_ne : (HMat A B a b).det ≠ 0 := HMat_det_ne_zero hε hEllip hab
  have hH_unit : IsUnit (HMat A B a b).det := isUnit_iff_ne_zero.mpr hH_det_ne
  let g : ℝ → ℝ := fun t => Real.log ‖((t : ℂ) • HMat A B a b - PMat A B a b).det‖
  let BadT : Set ℝ := {t : ℝ | t = 0 ∨ (t : ℂ) ∈ (C1Mat A B a b).charpoly.roots}
  have hBad_fin : BadT.Finite := (Set.finite_singleton (0 : ℝ)).union
    (((C1Mat A B a b).charpoly.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset
      fun t ht => Multiset.mem_toFinset.mpr ht)
  have hmat_prod : ∀ t : ℝ, t ≠ 0 →
      ((1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B a b) *
        ((t : ℂ) • HMat A B a b) = (t : ℂ) • HMat A B a b - PMat A B a b := fun t ht => by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    unfold C1Mat
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ htC, one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH_unit, Matrix.mul_one]
  have hd1_ne : ∀ t : ℝ, t ∉ BadT →
      ((1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B a b).det ≠ 0 := fun t ht => by
    simp only [BadT, Set.mem_setOf_eq, not_or] at ht
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1
    have hdet := det_one_add_smul_eq_prod_roots (C1Mat A B a b) (-(t : ℂ)⁻¹)
    rw [show (1 : Matrix (Fin d) (Fin d) ℂ) + (-(t : ℂ)⁻¹) • C1Mat A B a b =
        (1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B a b by
      rw [neg_smul, sub_eq_add_neg]] at hdet
    rw [hdet]
    refine Multiset.prod_ne_zero fun h0 => ?_
    rcases Multiset.mem_map.mp h0 with ⟨μ, hμ, hμ0⟩
    have hteq : (t : ℂ) = μ := by
      have h1 : (t : ℂ) * ((1 : ℂ) + -(t : ℂ)⁻¹ * μ) = 0 := by rw [hμ0, mul_zero]
      have h2 : (t : ℂ) * ((1 : ℂ) + -(t : ℂ)⁻¹ * μ) = (t : ℂ) - μ := by field_simp [htC]; ring
      rw [h2, sub_eq_zero] at h1; exact h1
    exact ht.2 (hteq ▸ hμ)
  have hfac_t : ∀ᵐ t : ℝ ∂volume,
      Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B a b).det‖ +
        Real.log ‖((t : ℂ) • HMat A B a b).det‖ = g t := by
    have hnot : ∀ᵐ t : ℝ ∂volume, t ∉ BadT := by rw [ae_iff]; simp only [not_not]; exact hBad_fin.countable.measure_zero volume
    filter_upwards [hnot] with t ht
    have ht0 : t ≠ 0 := fun h => ht (Or.inl h)
    have hd2 : ((t : ℂ) • HMat A B a b).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht0)) hH_det_ne
    dsimp only [g]
    rw [← hmat_prod t ht0, Matrix.det_mul, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (hd1_ne t ht)) (norm_ne_zero_iff.mpr hd2)]
  rw [← intervalIntegral.integral_add (integral_log_det_one_sub_inv_smul (C1Mat A B a b) hM_pos).1
      (integral_log_det_t_HMat hε hEllip hab hM_pos).1,
    intervalIntegral.integral_congr_ae (hfac_t.mono fun _ h _ => h),
    intervalIntegral.integral_of_le (by linarith)]
  let S : Set ℝ := {θ ∈ Ioo (0 : ℝ) Real.pi | η < |a * Real.cos θ + b * Real.sin θ|}
  have hS_meas : MeasurableSet S :=
    (isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_abs.comp
      ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin))))).measurableSet
  let tFun : ℝ → ℝ := fun θ => (-a * Real.sin θ + b * Real.cos θ) / ((a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ))
  have ht_deriv : ∀ θ ∈ S, HasDerivWithinAt tFun (-(1 / (a * Real.cos θ + b * Real.sin θ) ^ 2)) S θ := fun θ hθ => by
    have hx_ne : a * Real.cos θ + b * Real.sin θ ≠ 0 := abs_pos.mp (lt_trans hη hθ.2)
    have hnum : HasDerivAt (fun s : ℝ => -a * Real.sin s + b * Real.cos s) (-a * Real.cos θ + b * (-Real.sin θ)) θ :=
      ((Real.hasDerivAt_sin θ).const_mul (-a)).add ((Real.hasDerivAt_cos θ).const_mul b)
    have hden : HasDerivAt (fun s : ℝ => (a ^ 2 + b ^ 2) * (a * Real.cos s + b * Real.sin s))
        ((a ^ 2 + b ^ 2) * (a * (-Real.sin θ) + b * Real.cos θ)) θ :=
      (((Real.hasDerivAt_cos θ).const_mul a).add ((Real.hasDerivAt_sin θ).const_mul b)).const_mul _
    refine ((hnum.div hden (mul_ne_zero hr2_pos.ne' hx_ne)).congr_deriv ?_).hasDerivWithinAt
    field_simp [hr2_pos.ne', hx_ne]; linear_combination -(a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq θ
  have ht_inj : Set.InjOn tFun S := fun θ₁ hθ₁ θ₂ hθ₂ hEq => by
    have hx1 : a * Real.cos θ₁ + b * Real.sin θ₁ ≠ 0 := abs_pos.mp (lt_trans hη hθ₁.2)
    have hx2 : a * Real.cos θ₂ + b * Real.sin θ₂ ≠ 0 := abs_pos.mp (lt_trans hη hθ₂.2)
    dsimp only [tFun] at hEq
    rw [div_eq_div_iff (mul_ne_zero hr2_pos.ne' hx1) (mul_ne_zero hr2_pos.ne' hx2)] at hEq
    have hsin0 : Real.sin (θ₂ - θ₁) = 0 :=
      (mul_eq_zero.mp (show (a ^ 2 + b ^ 2) ^ 2 * Real.sin (θ₂ - θ₁) = 0 by rw [Real.sin_sub]; linear_combination hEq)).resolve_left
        (pow_ne_zero 2 hr2_pos.ne')
    rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, hθ₁.1.2, hθ₂.1.1]
    have hk_lt : (k : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos, hθ₁.1.1, hθ₂.1.2]
    have : (-1 : ℤ) < k := Int.cast_lt.mp (by simpa using hk_gt)
    have : k < (1 : ℤ) := Int.cast_lt.mp (by simpa using hk_lt)
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, zero_mul] at hk; linarith
  have himg_sub : tFun '' S ⊆ Ioo (-M) M := by
    rintro t ⟨θ, hθ, rfl⟩
    set x := a * Real.cos θ + b * Real.sin θ; set y := -a * Real.sin θ + b * Real.cos θ
    have hxy_sq : x ^ 2 + y ^ 2 = r ^ 2 := by rw [hr2]; dsimp only [x, y]; linear_combination (a ^ 2 + b ^ 2) * Real.cos_sq_add_sin_sq θ
    have hx2_gt : η ^ 2 < x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x, hθ.2]
    have hsq_lt : (tFun θ) ^ 2 < M ^ 2 := by
      dsimp only [tFun, M]; rw [← hr2, div_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ r ^ 2 - η ^ 2)]
      change y ^ 2 / ((r ^ 2) ^ 2 * x ^ 2) < (r ^ 2 - η ^ 2) / (η ^ 2 * (r ^ 2) ^ 2)
      have hx2_pos : 0 < x ^ 2 := by nlinarith
      rw [div_lt_div_iff₀ (by positivity) (by positivity), show y ^ 2 = r ^ 2 - x ^ 2 by linarith]
      have hdiff : (r ^ 2 - η ^ 2) * ((r ^ 2) ^ 2 * x ^ 2) - (r ^ 2 - x ^ 2) * (η ^ 2 * (r ^ 2) ^ 2) =
          r ^ 6 * (x ^ 2 - η ^ 2) := by ring
      have hpos6 : 0 < r ^ 6 * (x ^ 2 - η ^ 2) := mul_pos (pow_pos hr_pos 6) (by linarith)
      linarith
    exact abs_lt.mp (by nlinarith [sq_abs (tFun θ), abs_nonneg (tFun θ)])
  let texcl : ℝ := b / ((a ^ 2 + b ^ 2) * a)
  have hsub_img : Ioo (-M) M \ {texcl} ⊆ tFun '' S := by
    intro t ⟨ht_mem, ht_ne⟩
    have ht_sq : t ^ 2 < (r ^ 2 - η ^ 2) / (η ^ 2 * r ^ 4) := by
      have h1 : t ^ 2 < M ^ 2 := by nlinarith [sq_abs t, abs_nonneg t, abs_lt.mpr ht_mem]
      have hM2 : M ^ 2 = (r ^ 2 - η ^ 2) / (η ^ 2 * r ^ 4) := by
        dsimp only [M]; rw [div_pow, mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ r ^ 2 - η ^ 2)]; ring
      linarith
    set u := a + t * (a ^ 2 + b ^ 2) * b; set v := b - t * (a ^ 2 + b ^ 2) * a
    have hv_ne : v ≠ 0 := by
      intro hv0; by_cases ha0 : a = 0
      · dsimp only [v] at hv0; rw [ha0, mul_zero, sub_zero] at hv0; exact hab ⟨ha0, hv0⟩
      · apply ht_ne; rw [Set.mem_singleton_iff]; dsimp only [v, texcl] at hv0 ⊢
        field_simp [mul_ne_zero hr2_pos.ne' ha0]; linarith
    let sgn : ℝ := if 0 < v then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hsv_pos : 0 < sgn * v := by
      dsimp only [sgn]; split_ifs with hv
      · linarith
      · push Not at hv; have := lt_of_le_of_ne hv hv_ne; linarith
    have huv_sq : u ^ 2 + v ^ 2 = r ^ 2 * (1 + t ^ 2 * r ^ 4) := by dsimp only [u, v]; rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]; ring
    set L := √(u ^ 2 + v ^ 2)
    have hL_pos : 0 < L := Real.sqrt_pos.mpr (by rw [huv_sq]; positivity)
    have hL_sq : L ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
    set q := sgn * u / L
    have hq_mem : q ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by
      have h1 : q ^ 2 < 1 := by
        dsimp only [q]; rw [div_pow, mul_pow, hsgn_sq, one_mul, div_lt_one (pow_pos hL_pos 2), hL_sq]
        nlinarith [sq_pos_of_ne_zero hv_ne]
      nlinarith [sq_abs q, abs_nonneg q])
    set θ := Real.arccos q
    have hθ_oo : θ ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨by rw [← Real.arccos_one]; exact Real.arccos_lt_arccos hq_mem.1.le hq_mem.2 le_rfl,
       by rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl hq_mem.1 hq_mem.2.le⟩
    have hcos_θ : Real.cos θ = sgn * u / L := Real.cos_arccos hq_mem.1.le hq_mem.2.le
    have hsin_θ : Real.sin θ = sgn * v / L := by
      rw [Real.sin_arccos, show 1 - q ^ 2 = (sgn * v / L) ^ 2 by
        dsimp only [q]; rw [div_pow, div_pow, mul_pow, mul_pow, hsgn_sq, one_mul, one_mul]; field_simp [hL_pos.ne']; linarith,
        Real.sqrt_sq (div_nonneg hsv_pos.le hL_pos.le)]
    have hx_eq : a * Real.cos θ + b * Real.sin θ = sgn * r ^ 2 / L := by
      rw [hcos_θ, hsin_θ]; dsimp only [u, v]; rw [hr2]; field_simp [hL_pos.ne']; ring
    have hy_eq : -a * Real.sin θ + b * Real.cos θ = sgn * t * r ^ 4 / L := by
      rw [hcos_θ, hsin_θ]; dsimp only [u, v]; rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2]; field_simp [hL_pos.ne']; ring
    have hx_gt : η < |a * Real.cos θ + b * Real.sin θ| := by
      rw [hx_eq, abs_div, abs_mul, abs_of_pos hL_pos, abs_of_pos (pow_pos hr_pos 2),
        show |sgn| = 1 by dsimp only [sgn]; split_ifs <;> norm_num, one_mul, lt_div_iff₀ hL_pos]
      have h1 := (lt_div_iff₀ (by positivity : 0 < η ^ 2 * r ^ 4)).mp ht_sq
      have hsq' : (η * L) ^ 2 < (r ^ 2) ^ 2 := by rw [mul_pow, hL_sq, huv_sq]; nlinarith [pow_pos hr_pos 2]
      nlinarith [mul_pos hη hL_pos, pow_pos hr_pos 2]
    refine ⟨θ, ⟨hθ_oo, hx_gt⟩, ?_⟩
    dsimp only [tFun]; rw [hx_eq, hy_eq, ← hr2]
    have hsgn_ne : sgn ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
    field_simp [hL_pos.ne', hr_pos.ne', hsgn_ne]
  have hae_set : (tFun '' S : Set ℝ) =ᵐ[volume] Ioc (-M) M := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun t ht => by exfalso; exact ht.2 ⟨(himg_sub ht.1).1, (himg_sub ht.1).2.le⟩) measure_empty, ?_⟩
    refine measure_mono_null (fun t (ht : t ∈ Ioc (-M) M \ tFun '' S) => show t ∈ ({M, texcl} : Set ℝ) by
      by_cases hM_eq : t = M; · exact Or.inl hM_eq
      · right; by_contra hne; exact ht.2 (hsub_img ⟨⟨ht.1.1, lt_of_le_of_ne ht.1.2 hM_eq⟩, hne⟩))
      ((Set.toFinite ({M, texcl} : Set ℝ)).countable.measure_zero volume)
  rw [← MeasureTheory.setIntegral_congr_set hae_set,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul hS_meas ht_deriv ht_inj g]
  have hae_S : ∀ᵐ θ : ℝ ∂volume.restrict S, θ ∈ S ∧ tFun θ ∉ BadT := by
    have hnot : ∀ᵐ θ : ℝ ∂volume, θ ∉ S ∩ tFun ⁻¹' BadT := by
      have hpre_fin : (S ∩ tFun ⁻¹' BadT).Finite :=
        Set.Finite.of_finite_image (hBad_fin.subset fun y ⟨_, hx, hy⟩ => hy ▸ hx.2)
          (ht_inj.mono Set.inter_subset_left)
      rw [ae_iff]; simp only [not_not]; exact hpre_fin.countable.measure_zero volume
    filter_upwards [ae_restrict_mem hS_meas, ae_restrict_of_ae hnot] with θ hθ hθnot
    exact ⟨hθ, fun hbad => hθnot ⟨hθ, hbad⟩⟩
  refine integral_congr_ae ?_
  filter_upwards [hae_S] with θ ⟨hθ, htgood⟩
  set x := a * Real.cos θ + b * Real.sin θ
  have hx_ne : x ≠ 0 := abs_pos.mp (lt_trans hη hθ.2)
  rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / x ^ 2)]
  have hmat_eq : (tFun θ : ℂ) • HMat A B a b - PMat A B a b =
      ((x⁻¹ : ℝ) : ℂ) • (hermitianSlice (A) (B) θ -
        (x : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    unfold HMat PMat hermitianSlice
    have hx_ne' : a * Real.cos θ + b * Real.sin θ ≠ 0 := hx_ne
    have hcoeffA : (tFun θ : ℂ) * (b : ℂ) + (((a ^ 2 + b ^ 2)⁻¹ : ℝ) : ℂ) * (a : ℂ) =
        ((x⁻¹ : ℝ) : ℂ) * (Real.cos θ : ℂ) := by
      have hR : tFun θ * b + (a ^ 2 + b ^ 2)⁻¹ * a = x⁻¹ * Real.cos θ := by
        have hden : (a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ) ≠ 0 := mul_ne_zero hr2_pos.ne' hx_ne'
        apply mul_left_cancel₀ hden
        dsimp only [tFun, x]
        have h1 : (a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ) *
            ((-a * Real.sin θ + b * Real.cos θ) / ((a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ)) * b) =
            (-a * Real.sin θ + b * Real.cos θ) * b := by
          rw [← mul_assoc, mul_div_cancel₀ _ hden]
        have h2 : (a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ) * ((a ^ 2 + b ^ 2)⁻¹ * a) =
            (a * Real.cos θ + b * Real.sin θ) * a := by
          rw [mul_comm (a ^ 2 + b ^ 2) (a * Real.cos θ + b * Real.sin θ),
            mul_assoc (a * Real.cos θ + b * Real.sin θ), ← mul_assoc (a ^ 2 + b ^ 2),
            mul_inv_cancel₀ hr2_pos.ne', one_mul]
        have h3 : (a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ) *
            ((a * Real.cos θ + b * Real.sin θ)⁻¹ * Real.cos θ) = (a ^ 2 + b ^ 2) * Real.cos θ := by
          rw [mul_assoc (a ^ 2 + b ^ 2), ← mul_assoc (a * Real.cos θ + b * Real.sin θ),
            mul_inv_cancel₀ hx_ne', one_mul]
        rw [mul_add, h1, h2, h3]; ring
      have hC := congrArg (Complex.ofReal) hR
      simpa only [Complex.ofReal_add, Complex.ofReal_mul] using hC
    have hcoeffB : -(tFun θ : ℂ) * (a : ℂ) + (((a ^ 2 + b ^ 2)⁻¹ : ℝ) : ℂ) * (b : ℂ) =
        ((x⁻¹ : ℝ) : ℂ) * (Real.sin θ : ℂ) := by
      have hR : -(tFun θ) * a + (a ^ 2 + b ^ 2)⁻¹ * b = x⁻¹ * Real.sin θ := by
        have hden : (a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ) ≠ 0 := mul_ne_zero hr2_pos.ne' hx_ne'
        apply mul_left_cancel₀ hden
        dsimp only [tFun, x]
        have h1 : (a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ) *
            (-((-a * Real.sin θ + b * Real.cos θ) / ((a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ))) * a) =
            -((-a * Real.sin θ + b * Real.cos θ) * a) := by
          rw [neg_mul, mul_neg, ← mul_assoc, mul_div_cancel₀ _ hden]
        have h2 : (a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ) * ((a ^ 2 + b ^ 2)⁻¹ * b) =
            (a * Real.cos θ + b * Real.sin θ) * b := by
          rw [mul_comm (a ^ 2 + b ^ 2) (a * Real.cos θ + b * Real.sin θ),
            mul_assoc (a * Real.cos θ + b * Real.sin θ), ← mul_assoc (a ^ 2 + b ^ 2),
            mul_inv_cancel₀ hr2_pos.ne', one_mul]
        have h3 : (a ^ 2 + b ^ 2) * (a * Real.cos θ + b * Real.sin θ) *
            ((a * Real.cos θ + b * Real.sin θ)⁻¹ * Real.sin θ) = (a ^ 2 + b ^ 2) * Real.sin θ := by
          rw [mul_assoc (a ^ 2 + b ^ 2), ← mul_assoc (a * Real.cos θ + b * Real.sin θ),
            mul_inv_cancel₀ hx_ne', one_mul]
        rw [mul_add, h1, h2, h3]; ring
      have hC := congrArg (Complex.ofReal) hR
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg] using hC
    have hcoeff1 : ((x⁻¹ : ℝ) : ℂ) * (x : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hx_ne, Complex.ofReal_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · linear_combination (A i j) * hcoeffA + (B i j) * hcoeffB + (1 : ℂ) * hcoeff1
    · linear_combination (A i j) * hcoeffA + (B i j) * hcoeffB
  have hdet_slice_ne : (hermitianSlice (A) (B) θ -
      (x : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det ≠ 0 := by
    intro h0
    have hg0 : ((tFun θ : ℂ) • HMat A B a b - PMat A B a b).det = 0 := by
      rw [hmat_eq, Matrix.det_smul, h0, mul_zero]
    have ht0 : tFun θ ≠ 0 := fun h => htgood (Or.inl h)
    rw [← hmat_prod (tFun θ) ht0, Matrix.det_mul] at hg0
    have hd2 : ((tFun θ : ℂ) • HMat A B a b).det ≠ 0 := by
      rw [Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht0)) hH_det_ne
    exact hd1_ne (tFun θ) htgood ((mul_eq_zero.mp hg0).resolve_right hd2)
  dsimp only [g]
  rw [hmat_eq, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_inv,
    Real.log_mul (pow_pos (inv_pos.mpr (abs_pos.mpr hx_ne)) _).ne' (norm_ne_zero_iff.mpr hdet_slice_ne),
    Real.log_pow, Real.log_inv]; ring

/-- Uniform L1 bound on int_{-2R}^{2R} |log ‖det(H_theta - x I)‖| dx. -/
private lemma integral_abs_log_det_slice_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Integrable (fun x : ℝ => Real.log ‖(hermitianSlice A B θ -
        (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖) (volume.restrict (Ioc (-2 * R) (2 * R))) ∧
    ∫ x in Ioc (-2 * R) (2 * R),
      |Real.log ‖(hermitianSlice A B θ - (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖| ≤
      (n : ℝ) * (4 * R * Real.log (1 + frobNorm A + frobNorm B + 2 * R) + 8 * √(4 * R)) := by
  have hH : (hermitianSlice A B θ).IsHermitian := hermitianSlice_isHermitian hA hB θ
  set C0 : ℝ := 1 + frobNorm A + frobNorm B + 2 * R
  have hC0_ge : 1 ≤ C0 := by have := frobNorm_nonneg A; have := frobNorm_nonneg B; linarith
  have hae : ∀ᵐ x : ℝ ∂volume, Real.log ‖(hermitianSlice A B θ - (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖ =
      ∑ k : Fin n, Real.log |sortedEig hH k - x| := by
    have hnot : ∀ᵐ x : ℝ ∂volume, x ∉ ({x : ℝ | ∃ k : Fin n, sortedEig hH k = x}) := by
      rw [ae_iff]; simp only [not_not]
      exact (Set.finite_range (sortedEig hH)).countable.measure_zero volume
    filter_upwards [hnot] with x hx
    rw [norm_det_hermitian_sub_real hH x]
    exact Real.log_prod fun k _ => abs_ne_zero.mpr (sub_ne_zero.mpr fun h => hx ⟨k, h⟩)
  have hterm_int : ∀ k : Fin n, Integrable (fun x : ℝ => Real.log |sortedEig hH k - x|)
      (volume.restrict (Ioc (-2 * R) (2 * R))) := fun k =>
    (intervalIntegrable_log_abs_sub (-2 * R) (2 * R) (sortedEig hH k)).1.congr
      (Filter.Eventually.of_forall fun x => by dsimp only; rw [abs_sub_comm])
  have hint_sum : Integrable (fun x : ℝ => ∑ k : Fin n, Real.log |sortedEig hH k - x|)
      (volume.restrict (Ioc (-2 * R) (2 * R))) := integrable_finsetSum _ fun k _ => hterm_int k
  refine ⟨hint_sum.congr (ae_restrict_of_ae (hae.mono fun _ h => h.symm)), ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae (hae.mono fun _ h => by rw [h]))]
  have htri := integral_mono_ae hint_sum.abs (integrable_finsetSum _ fun k _ => (hterm_int k).abs)
    (Filter.Eventually.of_forall fun x => Finset.abs_sum_le_sum_abs _ _)
  have heach : ∀ k : Fin n, ∫ x in Ioc (-2 * R) (2 * R), |Real.log (|sortedEig hH k - x|)| ≤
      4 * R * Real.log C0 + 8 * √(4 * R) := fun k => by
    set ck := sortedEig hH k
    have hck_le : |ck| ≤ frobNorm A + frobNorm B := by
      have hsc : ∀ (c : ℝ) (X : Matrix (Fin n) (Fin n) ℂ), frobNorm ((c : ℂ) • X) = |c| * frobNorm X := by
        intro c X; unfold frobNorm
        have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖((c : ℂ) • X) i j‖ ^ 2 =
            |c| ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ‖X i j‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply, mul_pow]
        rw [hsum, Real.sqrt_mul (sq_nonneg |c|), Real.sqrt_sq (abs_nonneg c)]
      have htr := frobNorm_add_le ((Real.cos θ : ℂ) • A) ((Real.sin θ : ℂ) • B)
      rw [hsc, hsc] at htr
      have := Real.abs_cos_le_one θ; have := Real.abs_sin_le_one θ
      have := frobNorm_nonneg A; have := frobNorm_nonneg B
      have h1 := abs_sortedEig_le_frobNorm hH k
      change |ck| ≤ frobNorm (hermitianSlice A B θ) at h1
      unfold hermitianSlice at h1; nlinarith
    have hinv_int : Integrable (fun x : ℝ => 2 * |x - ck| ^ (-(1 / 2 : ℝ)))
        (volume.restrict (Ioc (-2 * R) (2 * R))) := by
      have hpos : ∀ M0 : ℝ, 0 ≤ M0 → IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-M0) M0 := fun M0 hM0 => by
        have hp : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume 0 M0 := by
          refine (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [Set.uIoc_of_le hM0] at ht; rw [abs_of_pos ht.1]
        have hneg : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-M0) 0 := by
          simpa only [zero_sub, abs_neg, neg_zero] using (hp.comp_sub_left 0).symm
        exact hneg.trans hp
      set M0 := max |-2 * R - ck| |2 * R - ck| + 1
      have hM0_nn : 0 ≤ M0 := by positivity
      have h1 : IntervalIntegrable (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) volume (-2 * R - ck) (2 * R - ck) :=
        (hpos M0 hM0_nn).mono_set (uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by have := neg_abs_le (-2 * R - ck); have := le_max_left |-2 * R - ck| |2 * R - ck|; linarith,
            by have := le_abs_self (-2 * R - ck); have := le_max_left |-2 * R - ck| |2 * R - ck|; linarith⟩)
          (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by have := neg_abs_le (2 * R - ck); have := le_max_right |-2 * R - ck| |2 * R - ck|; linarith,
            by have := le_abs_self (2 * R - ck); have := le_max_right |-2 * R - ck| |2 * R - ck|; linarith⟩))
      exact ((by simpa [sub_add_cancel] using h1.comp_sub_right ck :
        IntervalIntegrable (fun x : ℝ => |x - ck| ^ (-(1 / 2 : ℝ))) volume (-2 * R) (2 * R)).const_mul 2).1
    have hconst : Integrable (fun _ : ℝ => Real.log C0) (volume.restrict (Ioc (-2 * R) (2 * R))) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hle := integral_mono_ae (hterm_int k).abs (hconst.add hinv_int) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (show ∀ᵐ x : ℝ ∂volume, x ≠ ck by rw [ae_iff]; simp)]
        with x hx hxne
      dsimp only [Pi.add_apply]
      have hpos_d : 0 < |ck - x| := abs_pos.mpr (sub_ne_zero.mpr hxne.symm)
      have hx_le : |x| ≤ 2 * R := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hup : Real.log |ck - x| ≤ Real.log C0 := Real.log_le_log hpos_d (by
        calc |ck - x| ≤ |ck| + |x| := abs_sub ck x
          _ ≤ C0 := by dsimp only [C0]; linarith)
      have hlo : -(2 * |x - ck| ^ (-(1 / 2 : ℝ))) ≤ Real.log |ck - x| := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos_d (-(1 / 2 : ℝ)))
        rw [Real.log_rpow hpos_d] at h1; rw [abs_sub_comm x ck]; linarith
      have := Real.log_nonneg hC0_ge; have : 0 ≤ 2 * |x - ck| ^ (-(1 / 2 : ℝ)) := by positivity
      rw [abs_le]; exact ⟨by linarith, by linarith⟩)
    change _ ≤ ∫ x in Ioc (-2 * R) (2 * R), (Real.log C0 + 2 * |x - ck| ^ (-(1 / 2 : ℝ))) at hle
    rw [integral_add hconst hinv_int, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (by linarith), integral_const_mul] at hle
    have hsqrt := integral_inv_sqrt_abs_sub_le (show 0 < 2 * R by linarith) ck
    rw [show -(2 * R) = -2 * R by ring, show 2 * (2 * R) = 4 * R by ring] at hsqrt; linarith
  calc _ ≤ ∑ k : Fin n, ∫ x in Ioc (-2 * R) (2 * R), |Real.log (|sortedEig hH k - x|)| := by
        rw [← integral_finsetSum _ fun k _ => (hterm_int k).abs]; exact htri
    _ ≤ ∑ _k : Fin n, (4 * R * Real.log C0 + 8 * √(4 * R)) := Finset.sum_le_sum fun k _ => heach k
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Reusable joint integrability helper: bounded disk-supported f(w) * log ‖det(H_θ - (v_θ·w)I)‖ on R^2 × Ioo 0 π. -/
private lemma integrable_mul_log_det_slice {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {R0 Bf : ℝ} (hR0 : 0 < R0) (hBf : 0 ≤ Bf)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    (hf_supp : ∀ w : ℝ × ℝ, 2 * R0 ≤ √(w.1 ^ 2 + w.2 ^ 2) → f w = 0)
    (hf_bd : ∀ w : ℝ × ℝ, |f w| ≤ Bf) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => f q.1 * Real.log ‖(hermitianSlice A B q.2 -
        ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖)
      ((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => f q.1 * Real.log ‖(hermitianSlice A B q.2 -
      ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖) := by
    have hcont_det : Continuous (fun q : (ℝ × ℝ) × ℝ => (hermitianSlice A B q.2 -
        ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det) := by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      simp only [hermitianSlice, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      fun_prop
    exact (hf_meas.comp measurable_fst).mul (Real.measurable_log.comp (continuous_norm.comp hcont_det).measurable)
  rw [MeasureTheory.integrable_prod_iff' hm.aestronglyMeasurable]
  have hslice : ∀ θ : ℝ,
      Integrable (fun w : ℝ × ℝ => f w * Real.log ‖(hermitianSlice A B θ -
        ((w.1 * Real.cos θ + w.2 * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖) (volume.prod volume) ∧
      ∫ w : ℝ × ℝ, ‖f w * Real.log ‖(hermitianSlice A B θ -
        ((w.1 * Real.cos θ + w.2 * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖‖ ≤
        Bf * (4 * R0) * ((n : ℝ) * (4 * R0 * Real.log (1 + frobNorm A + frobNorm B + 2 * R0) + 8 * √(4 * R0))) := fun θ => by
    have hrot_fn : ∀ p : ℝ × ℝ, (rot1 θ p.1 p.2) * Real.cos θ + (rot2 θ p.1 p.2) * Real.sin θ = p.1 := fun p => by
      dsimp only [rot1, rot2]; linear_combination p.1 * Real.cos_sq_add_sin_sq θ
    have hbox : Integrable (fun p : ℝ × ℝ =>
        (Ioc (-2 * R0) (2 * R0)).indicator (fun x => Bf * |Real.log ‖(hermitianSlice A B θ -
          (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖|) p.1 *
        (Ioc (-2 * R0) (2 * R0)).indicator (fun _ => (1 : ℝ)) p.2) (volume.prod volume) := by
      have h1 : Integrable (fun x : ℝ => Bf * |Real.log ‖(hermitianSlice A B θ -
          (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖|) (volume.restrict (Ioc (-2 * R0) (2 * R0))) :=
        (integral_abs_log_det_slice_le hA hB hR0 θ).1.abs.const_mul Bf
      have h2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (-2 * R0) (2 * R0))) :=
        integrableOn_const measure_Ioc_lt_top.ne
      exact (IntegrableOn.integrable_indicator h1 measurableSet_Ioc).mul_prod
        (IntegrableOn.integrable_indicator h2 measurableSet_Ioc)
    have hdom : ∀ p : ℝ × ℝ, ‖f (rot1 θ p.1 p.2, rot2 θ p.1 p.2) *
        Real.log ‖(hermitianSlice A B θ - (((rot1 θ p.1 p.2) * Real.cos θ + (rot2 θ p.1 p.2) * Real.sin θ : ℝ) : ℂ) •
          (1 : Matrix (Fin n) (Fin n) ℂ)).det‖‖ ≤
        (Ioc (-2 * R0) (2 * R0)).indicator (fun x => Bf * |Real.log ‖(hermitianSlice A B θ -
          (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖|) p.1 *
        (Ioc (-2 * R0) (2 * R0)).indicator (fun _ => (1 : ℝ)) p.2 := fun p => by
      rw [hrot_fn p, Real.norm_eq_abs, abs_mul]
      by_cases hout : 2 * R0 ≤ √((rot1 θ p.1 p.2) ^ 2 + (rot2 θ p.1 p.2) ^ 2)
      · rw [hf_supp _ hout, abs_zero, zero_mul]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      · push Not at hout; rw [rot_sq_add] at hout
        have hp1 : p.1 ∈ Ioc (-2 * R0) (2 * R0) := by
          have h : |p.1| < 2 * R0 := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2])) hout
          exact ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2.le⟩
        have hp2 : p.2 ∈ Ioc (-2 * R0) (2 * R0) := by
          have h : |p.2| < 2 * R0 := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1])) hout
          exact ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2.le⟩
        rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2, mul_one]
        exact mul_le_mul_of_nonneg_right (hf_bd _) (abs_nonneg _)
    have hrot_int : Integrable (fun p : ℝ × ℝ => f (rot1 θ p.1 p.2, rot2 θ p.1 p.2) *
        Real.log ‖(hermitianSlice A B θ - (((rot1 θ p.1 p.2) * Real.cos θ + (rot2 θ p.1 p.2) * Real.sin θ : ℝ) : ℂ) •
          (1 : Matrix (Fin n) (Fin n) ℂ)).det‖) (volume.prod volume) :=
      hbox.mono' ((hm.comp (measurable_id.prodMk measurable_const)).comp (measurePreserving_rot θ).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall hdom)
    have hint_w : Integrable (fun w : ℝ × ℝ => f w * Real.log ‖(hermitianSlice A B θ -
        ((w.1 * Real.cos θ + w.2 * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖) (volume.prod volume) :=
      (integrable_rot_comp (-θ) hrot_int).congr (Filter.Eventually.of_forall fun w => by
        have hw1 : rot1 θ (rot1 (-θ) w.1 w.2) (rot2 (-θ) w.1 w.2) = w.1 := by
          simp only [rot1, rot2, Real.cos_neg, Real.sin_neg]; linear_combination w.1 * Real.cos_sq_add_sin_sq θ
        have hw2 : rot2 θ (rot1 (-θ) w.1 w.2) (rot2 (-θ) w.1 w.2) = w.2 := by
          simp only [rot1, rot2, Real.cos_neg, Real.sin_neg]; linear_combination w.2 * Real.cos_sq_add_sin_sq θ
        dsimp only; rw [hw1, hw2])
    refine ⟨hint_w, ?_⟩
    rw [integral_rot_eq θ]
    calc _ ≤ ∫ p : ℝ × ℝ,
          (Ioc (-2 * R0) (2 * R0)).indicator (fun x => Bf * |Real.log ‖(hermitianSlice A B θ -
            (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖|) p.1 *
          (Ioc (-2 * R0) (2 * R0)).indicator (fun _ => (1 : ℝ)) p.2 := integral_mono hrot_int.norm hbox hdom
      _ = Bf * (4 * R0) * ∫ x in Ioc (-2 * R0) (2 * R0), |Real.log ‖(hermitianSlice A B θ -
            (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det‖| := by
          rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul, integral_indicator measurableSet_Ioc, integral_const_mul,
            integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le (by linarith)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_abs_log_det_slice_le hA hB hR0 θ).2 (by positivity)
  refine ⟨Filter.Eventually.of_forall fun θ => (hslice θ).1, ?_⟩
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := Bf * (4 * R0) *
    ((n : ℝ) * (4 * R0 * Real.log (1 + frobNorm A + frobNorm B + 2 * R0) + 8 * √(4 * R0))))).mono'
    ((hm.comp measurable_swap).aestronglyMeasurable.norm.integral_prod_right') (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact (hslice θ).2)

private lemma transfer_step_J_meas {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {p δ R ηval : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hη_pos : 0 < ηval) (hη_lt : ηval < δ / 2)
    {V : ℝ → ℝ → ℝ} (hV_meas : Measurable (fun w : ℝ × ℝ => V w.1 w.2)) :
    AEStronglyMeasurable (fun w : ℝ × ℝ =>
      if δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R then
        (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2 *
          ∫ t in (-(√((√(w.1 ^ 2 + w.2 ^ 2)) ^ 2 - ηval ^ 2) / (ηval * (√(w.1 ^ 2 + w.2 ^ 2)) ^ 2)))..
            (√((√(w.1 ^ 2 + w.2 ^ 2)) ^ 2 - ηval ^ 2) / (ηval * (√(w.1 ^ 2 + w.2 ^ 2)) ^ 2)),
            Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B w.1 w.2).det‖
      else 0) (volume.prod volume) := by
  let Ann : Set (ℝ × ℝ) := {w | δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R}
  have hAnn_meas : MeasurableSet Ann :=
    ((isOpen_lt continuous_const (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).inter
      (isOpen_lt (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))) continuous_const)).measurableSet
  let M : ℝ × ℝ → ℝ := fun w => √((√(w.1 ^ 2 + w.2 ^ 2)) ^ 2 - ηval ^ 2) / (ηval * (√(w.1 ^ 2 + w.2 ^ 2)) ^ 2)
  have hM_pos : ∀ w ∈ Ann, 0 < M w := fun w hw => by
    have hlt : ηval < √(w.1 ^ 2 + w.2 ^ 2) := lt_trans (lt_trans hη_lt (by linarith only [hδ])) hw.1
    exact div_pos (Real.sqrt_pos.mpr (by nlinarith only [hη_pos, hlt]))
      (mul_pos hη_pos (sq_pos_of_pos (lt_trans hδ hw.1)))
  have hM_meas : Measurable M := by
    have hr_m : Measurable (fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)) :=
      (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
    exact (Real.continuous_sqrt.measurable.comp ((hr_m.pow_const 2).sub measurable_const)).div
      (measurable_const.mul (hr_m.pow_const 2))
  let Fdet : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) - (p.2 : ℂ)⁻¹ • C1Mat A B p.1.1 p.1.2).det‖
  let mapM : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q => (q.1, M q.1 * q.2)
  have hFdet_meas : Measurable Fdet :=
    Real.measurable_log.comp (continuous_norm.measurable.comp (measurable_det_one_sub_inv_smul_C1 A B))
  have hmapM_meas : Measurable mapM :=
    measurable_fst.prodMk ((hM_meas.comp measurable_fst).mul measurable_snd)
  have hG_meas : Measurable (Fdet ∘ mapM) := hFdet_meas.comp hmapM_meas
  have hG_int_m : AEStronglyMeasurable (fun w : ℝ × ℝ => ∫ s in Ioc (-1 : ℝ) 1, (Fdet ∘ mapM) (w, s)) (volume.prod volume) :=
    hG_meas.aestronglyMeasurable.integral_prod_right'
  have h1 : AEStronglyMeasurable (fun w : ℝ × ℝ => (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2) (volume.prod volume) :=
    (measurable_Qfun hδ hR hV_meas).aestronglyMeasurable.const_mul (1 / (2 * Real.pi ^ 2))
  have h2 : AEStronglyMeasurable (fun w : ℝ × ℝ => M w * ∫ s in Ioc (-1 : ℝ) 1, (Fdet ∘ mapM) (w, s)) (volume.prod volume) :=
    hM_meas.aestronglyMeasurable.mul hG_int_m
  have hprod_m : AEStronglyMeasurable
      (fun w : ℝ × ℝ => ((1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2) * (M w * ∫ s in Ioc (-1 : ℝ) 1, (Fdet ∘ mapM) (w, s)))
      (volume.prod volume) := h1.mul h2
  refine (hprod_m.indicator hAnn_meas).congr (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Ann
  · have hw' : δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R := hw
    dsimp only; rw [Set.indicator_of_mem hw, if_pos hw']
    congr 1
    have hMp := hM_pos w hw
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
      (f := fun t : ℝ => Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B w.1 w.2).det‖) hMp.ne'
    simp only [mul_neg, mul_one] at hcomp
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    change M w * ∫ s in (-1 : ℝ)..1, Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) -
      ((M w * s : ℝ) : ℂ)⁻¹ • C1Mat A B w.1 w.2).det‖ = _
    rw [hcomp, smul_eq_mul, mul_inv_cancel_left₀ hMp.ne']
  · have hwn : ¬ (δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R) := hw
    dsimp only; rw [Set.indicator_of_notMem hw, if_neg hwn]

private lemma transfer_step_J_bound {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {ε p δ R ηval BQ : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    (hδ : 0 < δ) (hR : 0 < R) (hη_pos : 0 < ηval) (hη_lt : ηval < δ / 2)
    {V : ℝ → ℝ → ℝ} (hBQ_nn : 0 ≤ BQ)
    (hQ_bd : ∀ w : ℝ × ℝ, δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R → |Qfun p δ R V w.1 w.2| ≤ BQ)
    (w : ℝ × ℝ) :
    let M := √((√(w.1 ^ 2 + w.2 ^ 2)) ^ 2 - ηval ^ 2) / (ηval * (√(w.1 ^ 2 + w.2 ^ 2)) ^ 2)
    let DJ := (1 / (2 * Real.pi ^ 2)) * BQ * (12 * (d : ℝ) * ((2 * R + (frobNorm A + frobNorm B)) / (ε * δ ^ 2)))
    ‖if δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R then
        (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2 *
          ∫ t in (-M)..M, Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B w.1 w.2).det‖
      else 0‖ ≤ (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator (fun _ => DJ) w := by
  intro M DJ
  have hR1_nn : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  have hDJ_nn : 0 ≤ DJ := by
    dsimp only [DJ]
    exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two (sq_nonneg _))) hBQ_nn)
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d))
        (div_nonneg (by linarith only [hR, hR1_nn]) (mul_nonneg hε.le (sq_nonneg δ))))
  split_ifs with hw
  · have hmem : w ∈ Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R) := by
      have h1 : |w.1| < 2 * R := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg w.2])) hw.2
      have h2 : |w.2| < 2 * R := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg w.1])) hw.2
      exact ⟨⟨by linarith only [(abs_lt.mp h1).1], (abs_lt.mp h1).2.le⟩,
        ⟨by linarith only [(abs_lt.mp h2).1], (abs_lt.mp h2).2.le⟩⟩
    rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (div_pos one_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)))]
    have hr_pos : 0 < √(w.1 ^ 2 + w.2 ^ 2) := lt_trans hδ hw.1
    have hlt : ηval < √(w.1 ^ 2 + w.2 ^ 2) := lt_trans (lt_trans hη_lt (by linarith only [hδ])) hw.1
    have hMp : 0 < M := div_pos (Real.sqrt_pos.mpr (by nlinarith only [hη_pos, hlt])) (mul_pos hη_pos (sq_pos_of_pos hr_pos))
    have hab : ¬ (w.1 = 0 ∧ w.2 = 0) := by rintro ⟨h1, h2⟩; rw [h1, h2] at hr_pos; simp at hr_pos
    rw [(integral_log_det_one_sub_inv_smul (C1Mat A B w.1 w.2) hMp).2]
    have hnn : 0 ≤ ((C1Mat A B w.1 w.2).charpoly.roots.map (fun μ => I1 M μ)).sum :=
      Multiset.sum_nonneg fun x hx => by rcases Multiset.mem_map.mp hx with ⟨μ, _, rfl⟩; exact I1_nonneg hMp μ
    rw [abs_of_nonneg hnn]
    have hsum_le : ((C1Mat A B w.1 w.2).charpoly.roots.map (fun μ => I1 M μ)).sum ≤
        12 * ((C1Mat A B w.1 w.2).charpoly.roots.map norm).sum := by
      have haux : ∀ s : Multiset ℂ, (s.map (fun μ => I1 M μ)).sum ≤ 12 * (s.map norm).sum := fun s => by
        induction s using Multiset.induction_on with
        | empty => simp
        | cons μ s ih => simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]; exact add_le_add (I1_le hMp μ) ih
      exact haux _
    have hfrac : (√(w.1 ^ 2 + w.2 ^ 2) + (frobNorm A + frobNorm B)) / (ε * (w.1 ^ 2 + w.2 ^ 2)) ≤
        (2 * R + (frobNorm A + frobNorm B)) / (ε * δ ^ 2) := by
      have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg w.1) (sq_nonneg w.2))
      have hr2_ge : δ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by nlinarith only [hsq, hw.1, hδ]
      exact div_le_div₀ (by linarith only [hR, hR1_nn]) (by linarith only [hw.2])
        (mul_pos hε (sq_pos_of_pos hδ)) (mul_le_mul_of_nonneg_left hr2_ge hε.le)
    have hsum_le2 : ((C1Mat A B w.1 w.2).charpoly.roots.map (fun μ => I1 M μ)).sum ≤
        12 * (d : ℝ) * ((√(w.1 ^ 2 + w.2 ^ 2) + (frobNorm A + frobNorm B)) / (ε * (w.1 ^ 2 + w.2 ^ 2))) := by
      rw [mul_assoc]
      exact le_trans hsum_le (mul_le_mul_of_nonneg_left (C1Mat_roots_sum_norm_le hε hEllip hab) (by norm_num))
    have hinner := le_trans hsum_le2 (mul_le_mul_of_nonneg_left hfrac (mul_nonneg (by norm_num) (Nat.cast_nonneg d)))
    have hc_nn : 0 ≤ 1 / (2 * Real.pi ^ 2) := div_nonneg zero_le_one (mul_nonneg zero_le_two (sq_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hQ_bd w hw) hc_nn) hinner hnn (mul_nonneg hc_nn hBQ_nn)
  · rw [norm_zero]; exact Set.indicator_nonneg (fun _ _ => hDJ_nn) _

/-- Step 3A: Integrability and convergence of J_eta -> int Qfun * rho_eps. -/
private lemma transfer_step_J {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {ε p δ R : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    {V : ℝ → ℝ → ℝ} (hV_meas : Measurable (fun w : ℝ × ℝ => V w.1 w.2))
    {CV : ℝ} (hCV : 0 ≤ CV) (hV_bd : ∀ x y, |V x y| ≤ CV * (x ^ 2 + y ^ 2) ^ (p / 2)) :
    let η : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 2))
    let Mη : ℕ → ℝ × ℝ → ℝ := fun n w => √((√(w.1 ^ 2 + w.2 ^ 2)) ^ 2 - (η n) ^ 2) / (η n * (√(w.1 ^ 2 + w.2 ^ 2)) ^ 2)
    let Jf : ℕ → ℝ × ℝ → ℝ := fun n w =>
      if δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R then
        (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2 *
          ∫ t in (-Mη n w)..(Mη n w), Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) -
            (t : ℂ)⁻¹ • C1Mat A B w.1 w.2).det‖
      else 0
    (∀ n, Integrable (Jf n) (volume.prod volume)) ∧
    Tendsto (fun n => ∫ w : ℝ × ℝ, Jf n w) atTop
      (𝓝 (∫ w : ℝ × ℝ, Qfun p δ R V w.1 w.2 * rhoMat A B w.1 w.2)) := by
  intro η Mη Jf
  have hR : 0 < R := by linarith only [hδ, h2]
  have hη_pos : ∀ n, 0 < η n := fun n => div_pos hδ (by positivity)
  have hη_lt : ∀ n, η n < δ / 2 := fun n => by
    dsimp only [η]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith only [hδ, Nat.cast_nonneg (α := ℝ) n]
  have hη_tend : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_mul_atTop zero_lt_two
    convert (tendsto_inv_atTop_zero.comp h1).const_mul δ using 1
    · ext n; dsimp only [η, Function.comp_def]; ring
    · simp
  let BQ : ℝ := (p * (p + 1) + 4 * (2 * p + 2) + 60) * CV * (2 * R) ^ p
  have hBQ_nn : 0 ≤ BQ := by
    dsimp only [BQ]
    have hp0 : 0 < p := by linarith only [hp]
    positivity
  have hQ_bd : ∀ w : ℝ × ℝ, δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R → |Qfun p δ R V w.1 w.2| ≤ BQ := fun w hw => by
    have h1 := Qfun_abs_le hp hδ h2 hCV hV_bd w.1 w.2
    have hpow : (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) ≤ (2 * R) ^ p := by
      rw [show (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) = √(w.1 ^ 2 + w.2 ^ 2) ^ p by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (add_nonneg (sq_nonneg w.1) (sq_nonneg w.2))]; congr 1; ring]
      exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hw.2.le (by linarith only [hp])
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by nlinarith only [hp]) hCV))
  let DJ : ℝ := (1 / (2 * Real.pi ^ 2)) * BQ * (12 * (d : ℝ) * ((2 * R + (frobNorm A + frobNorm B)) / (ε * δ ^ 2)))
  have hBox_int : Integrable (fun w : ℝ × ℝ => (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator (fun _ => DJ) w)
      (volume.prod volume) := by
    have hfin : (volume.prod volume) (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    exact (integrableOn_const hfin.ne).integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioc)
  have hJf_meas : ∀ n, AEStronglyMeasurable (Jf n) (volume.prod volume) := fun n =>
    transfer_step_J_meas A B hδ hR (hη_pos n) (hη_lt n) hV_meas
  have hJf_bd : ∀ n, ∀ᵐ w : ℝ × ℝ ∂(volume.prod volume),
      ‖Jf n w‖ ≤ (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator (fun _ => DJ) w := fun n =>
    Filter.Eventually.of_forall fun w =>
      transfer_step_J_bound hε hEllip hδ hR (hη_pos n) (hη_lt n) hBQ_nn hQ_bd w
  refine ⟨fun n => hBox_int.mono' (hJf_meas n) (hJf_bd n), ?_⟩
  simp_rw [Measure.volume_eq_prod]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := Jf) (bound := fun w : ℝ × ℝ => (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator (fun _ => DJ) w)
    hJf_meas hBox_int hJf_bd (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R
  · let r := √(w.1 ^ 2 + w.2 ^ 2)
    have hr_gt : δ < r := hw.1
    have hr_pos : 0 < r := lt_trans hδ hr_gt
    have hab : ¬ (w.1 = 0 ∧ w.2 = 0) := by rintro ⟨h1, h2⟩; dsimp only [r] at hr_pos; rw [h1, h2] at hr_pos; simp at hr_pos
    have hM_top : Tendsto (fun n => Mη n w) atTop atTop := by
      have h1 : ∀ n, 1 / (2 * r * η n) ≤ Mη n w := fun n => by
        dsimp only [Mη]
        have hrt : r / 2 ≤ √(r ^ 2 - (η n) ^ 2) := by
          have := Real.sqrt_le_sqrt (show r ^ 2 / 4 ≤ r ^ 2 - (η n) ^ 2 by nlinarith only [hη_pos n, hη_lt n, hr_gt, hδ])
          rwa [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
        change 1 / (2 * r * η n) ≤ √(r ^ 2 - (η n) ^ 2) / (η n * r ^ 2)
        have hd1 : 0 < 2 * r * η n := mul_pos (mul_pos two_pos hr_pos) (hη_pos n)
        have hd2 : 0 < η n * r ^ 2 := mul_pos (hη_pos n) (sq_pos_of_pos hr_pos)
        rw [div_le_div_iff₀ hd1 hd2]
        have hstep := mul_le_mul_of_nonneg_right hrt hd1.le
        linarith only [hstep]
      have hinv : Tendsto (fun n => 1 / (2 * r * η n)) atTop atTop := by
        have hmul : Tendsto (fun n => 2 * r * η n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
          ⟨by simpa only [mul_zero] using hη_tend.const_mul (2 * r),
           Filter.Eventually.of_forall fun n => mul_pos (mul_pos two_pos hr_pos) (hη_pos n)⟩
        simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hmul
      exact tendsto_atTop_mono h1 hinv
    refine (((tendsto_integral_log_det_C1 (A := A) (B := B) hab).comp hM_top).const_mul (Qfun p δ R V w.1 w.2)).congr fun n => ?_
    dsimp only [Jf, Function.comp_def]; rw [if_pos hw]; ring
  · have hout : √(w.1 ^ 2 + w.2 ^ 2) ≤ δ ∨ 2 * R ≤ √(w.1 ^ 2 + w.2 ^ 2) := by
      push Not at hw; exact le_or_gt (√(w.1 ^ 2 + w.2 ^ 2)) δ |>.imp id (fun h => hw h)
    rw [Qfun_eq_zero_of_outside hδ hR V hout, zero_mul]
    simp_rw [show ∀ n, Jf n w = 0 from fun n => by dsimp only [Jf]; rw [if_neg hw]]
    exact tendsto_const_nhds

/-- Step 3B: Integrability and vanishing ∫ Bf n → 0 via polar-ray cancellation + O(η(1+|log η|)) remainder. -/
private lemma transfer_step_B {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ε p δ R : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    {V : ℝ → ℝ → ℝ} (hV_hom : ∀ r > 0, ∀ x y, V (r * x) (r * y) = r ^ p * V x y)
    (hV_meas : Measurable (fun w : ℝ × ℝ => V w.1 w.2))
    {CV : ℝ} (hCV : 0 ≤ CV) (hV_bd : ∀ x y, |V x y| ≤ CV * (x ^ 2 + y ^ 2) ^ (p / 2)) :
    let η : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 2))
    let Mη : ℕ → ℝ × ℝ → ℝ := fun n w => √((√(w.1 ^ 2 + w.2 ^ 2)) ^ 2 - (η n) ^ 2) / (η n * (√(w.1 ^ 2 + w.2 ^ 2)) ^ 2)
    let Bf : ℕ → ℝ × ℝ → ℝ := fun n w =>
      if δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R then
        (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2 *
          ∫ t in (-Mη n w)..(Mη n w), Real.log ‖((t : ℂ) • HMat A B w.1 w.2).det‖
      else 0
    (∀ n, Integrable (Bf n) (volume.prod volume)) ∧
    Tendsto (fun n => ∫ w : ℝ × ℝ, Bf n w) atTop (𝓝 0) := by
  intro η Mη Bf
  have hR : 0 < R := by linarith
  let N : ℕ := d
  have hη_pos : ∀ n, 0 < η n := fun n => by dsimp only [η]; positivity
  have hη_lt : ∀ n, η n < δ / 2 := fun n => by
    dsimp only [η]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hη_tend : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_mul_atTop zero_lt_two
    convert (tendsto_inv_atTop_zero.comp h1).const_mul δ using 1
    · ext n; dsimp only [η, Function.comp_def]; ring
    · simp
  let Ann : Set (ℝ × ℝ) := {w | δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R}
  have hAnn_meas : MeasurableSet Ann :=
    ((isOpen_lt continuous_const (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).inter
      (isOpen_lt (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))) continuous_const)).measurableSet
  have hAnn_sub : Ann ⊆ Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R) := fun w hw => by
    have h1 : |w.1| < 2 * R := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])) hw.2
    have h2 : |w.2| < 2 * R := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])) hw.2
    exact ⟨⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2.le⟩,
      ⟨by linarith [(abs_lt.mp h2).1], (abs_lt.mp h2).2.le⟩⟩
  set BQ : ℝ := (p * (p + 1) + 4 * (2 * p + 2) + 60) * CV * (2 * R) ^ p
  have hQ_bd : ∀ w ∈ Ann, |Qfun p δ R V w.1 w.2| ≤ BQ := fun w hw => by
    have h1 := Qfun_abs_le hp hδ h2 hCV hV_bd w.1 w.2
    have hpow : (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) ≤ (2 * R) ^ p := by
      rw [show (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) = √(w.1 ^ 2 + w.2 ^ 2) ^ p by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring]
      exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hw.2.le (by linarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hBox_int : ∀ c : ℝ, Integrable (fun w : ℝ × ℝ =>
      (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator (fun _ => c) w) (volume.prod volume) := fun c => by
    have hfin : (volume.prod volume) (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    exact (integrableOn_const hfin.ne).integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioc)
  rcases log_det_HMat_unit_bound hA hB hε hEllip with ⟨KH, hKH_nn, hKH_bd⟩
  let cHat : ℝ × ℝ → ℝ := fun w =>
    if w.1 = 0 ∧ w.2 = 0 then 0
    else Real.log ‖(HMat A B (w.1 / √(w.1 ^ 2 + w.2 ^ 2)) (w.2 / √(w.1 ^ 2 + w.2 ^ 2))).det‖
  have hcHat_meas : Measurable cHat := by
    have hset : MeasurableSet {w : ℝ × ℝ | w.1 = 0 ∧ w.2 = 0} :=
      (measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_eq_fun measurable_snd measurable_const)
    have hr_m : Measurable (fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)) :=
      (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
    have hH_m : ∀ i j : Fin d, Measurable (fun w : ℝ × ℝ =>
        HMat A B (w.1 / √(w.1 ^ 2 + w.2 ^ 2)) (w.2 / √(w.1 ^ 2 + w.2 ^ 2)) i j) := fun i j => by
      unfold HMat
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((Complex.continuous_ofReal.measurable.comp (measurable_snd.div hr_m)).mul measurable_const).sub
        ((Complex.continuous_ofReal.measurable.comp (measurable_fst.div hr_m)).mul measurable_const)
    have hdet_m : Measurable (fun w : ℝ × ℝ =>
        (HMat A B (w.1 / √(w.1 ^ 2 + w.2 ^ 2)) (w.2 / √(w.1 ^ 2 + w.2 ^ 2))).det) := by
      simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      exact Finset.measurable_sum _ fun σ _ =>
        measurable_const.mul (Finset.measurable_prod _ fun i _ => hH_m (σ i) i)
    exact Measurable.ite hset measurable_const (Real.measurable_log.comp (continuous_norm.measurable.comp hdet_m))
  let Rem : ℕ → ℝ × ℝ → ℝ := fun n w =>
    if δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R then
      let r := √(w.1 ^ 2 + w.2 ^ 2); let s := √(1 - (η n / r) ^ 2)
      (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2 *
        ((2 / (η n * r)) * ((s - 1) * (cHat w + (N : ℝ) * Real.log (1 / η n) - (N : ℝ)) + (N : ℝ) * s * Real.log s))
    else 0
  let Cn : ℕ → ℝ := fun n => (1 / (2 * Real.pi ^ 2)) * BQ * ((2 / (η n * δ)) *
    ((η n / δ) ^ 2 * (KH + (N : ℝ) * |Real.log (1 / η n)| + (N : ℝ)) + 2 * (N : ℝ) * (η n / δ) ^ 2))
  have hRem_pt : ∀ n w, ‖Rem n w‖ ≤ (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator (fun _ => Cn n) w := fun n w => by
    dsimp only [Rem]; split_ifs with hw
    · rw [Set.indicator_of_mem (hAnn_sub hw), Real.norm_eq_abs]
      set r := √(w.1 ^ 2 + w.2 ^ 2); set s := √(1 - (η n / r) ^ 2)
      have hr_gt : η n / r < 1 / 2 := by rw [div_lt_iff₀ (lt_trans hδ hw.1)]; linarith [hη_lt n, hw.1]
      have hnn_er : 0 ≤ η n / r := div_nonneg (hη_pos n).le (lt_trans hδ hw.1).le
      have h1s_pos : 0 < 1 - (η n / r) ^ 2 := by nlinarith
      have hs_ge : 1 / 2 ≤ s := by
        have := Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤ 1 - (η n / r) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
      have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg (η n / r)])
      have h1ms : |s - 1| ≤ (η n / δ) ^ 2 := by
        rw [abs_of_nonpos (by linarith)]
        have hsq : 1 - s ^ 2 = (η n / r) ^ 2 := by rw [Real.sq_sqrt h1s_pos.le]; ring
        have hle2 : η n / r ≤ η n / δ := div_le_div_of_nonneg_left (hη_pos n).le hδ hw.1.le
        nlinarith
      have hslog : |s * Real.log s| ≤ 2 * (η n / δ) ^ 2 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < s), abs_of_nonpos (Real.log_nonpos (by linarith) hs_le)]
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < s)); rw [Real.log_inv] at h1
        have h2 : -Real.log s ≤ (1 - s) / s := by rw [show s⁻¹ - 1 = (1 - s) / s by field_simp [(by linarith : s ≠ 0)]] at h1; linarith
        have h3 : s * (-Real.log s) ≤ 1 - s := le_trans (mul_le_mul_of_nonneg_left h2 (by linarith)) (by rw [mul_div_cancel₀ _ (by linarith)])
        have : 1 - s ≤ (η n / δ) ^ 2 := by rwa [abs_of_nonpos (by linarith), neg_sub] at h1ms
        linarith [sq_nonneg (η n / δ)]
      have hcH : |cHat w| ≤ KH := by
        dsimp only [cHat]
        split_ifs with hw0
        · rw [abs_zero]; exact hKH_nn
        · exact hKH_bd w.1 w.2 hw0
      have hN_abs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
      have hc_bd : |cHat w + (N : ℝ) * Real.log (1 / η n) - (N : ℝ)| ≤ KH + (N : ℝ) * |Real.log (1 / η n)| + (N : ℝ) := by
        calc _ ≤ |cHat w + (N : ℝ) * Real.log (1 / η n)| + |(N : ℝ)| := abs_sub _ _
          _ ≤ |cHat w| + |(N : ℝ) * Real.log (1 / η n)| + (N : ℝ) := by rw [hN_abs]; linarith [abs_add_le (cHat w) ((N : ℝ) * Real.log (1 / η n))]
          _ ≤ _ := by rw [abs_mul, hN_abs]; linarith
      have hbr : |(s - 1) * (cHat w + (N : ℝ) * Real.log (1 / η n) - (N : ℝ)) + (N : ℝ) * s * Real.log s| ≤
          (η n / δ) ^ 2 * (KH + (N : ℝ) * |Real.log (1 / η n)| + (N : ℝ)) + 2 * (N : ℝ) * (η n / δ) ^ 2 := by
        calc _ ≤ |(s - 1) * (cHat w + (N : ℝ) * Real.log (1 / η n) - (N : ℝ))| + |(N : ℝ) * (s * Real.log s)| := by rw [mul_assoc (N : ℝ)]; exact abs_add_le _ _
          _ = |s - 1| * |cHat w + (N : ℝ) * Real.log (1 / η n) - (N : ℝ)| + (N : ℝ) * |s * Real.log s| := by rw [abs_mul, abs_mul, hN_abs]
          _ ≤ _ := by linarith [mul_le_mul h1ms hc_bd (abs_nonneg _) (by positivity), mul_le_mul_of_nonneg_left hslog (Nat.cast_nonneg N)]
      have hfac : |2 / (η n * r)| ≤ 2 / (η n * δ) := by
        rw [abs_of_pos (by have := hη_pos n; have := lt_trans hδ hw.1; positivity)]
        exact div_le_div_of_nonneg_left zero_le_two (by have := hη_pos n; positivity) (mul_le_mul_of_nonneg_left hw.1.le (hη_pos n).le)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi ^ 2))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hQ_bd w hw) (by positivity))
        (mul_le_mul hfac hbr (abs_nonneg _) (by have := hη_pos n; positivity)) (by positivity) (by positivity)
    · rw [norm_zero]; exact Set.indicator_nonneg (fun _ _ => by have := hη_pos n; positivity) _
  have hRem_int : ∀ n, Integrable (Rem n) (volume.prod volume) := fun n => by
    have hr_m : Measurable (fun w : ℝ × ℝ => √(w.1 ^ 2 + w.2 ^ 2)) :=
      (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
    have hs_m : Measurable (fun w : ℝ × ℝ => √(1 - (η n / √(w.1 ^ 2 + w.2 ^ 2)) ^ 2)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.sub ((measurable_const.div hr_m).pow_const 2))
    have hm : Measurable (Rem n) := Measurable.ite hAnn_meas
      ((measurable_const.mul (measurable_Qfun hδ hR hV_meas)).mul ((measurable_const.div (measurable_const.mul hr_m)).mul
        (((hs_m.sub measurable_const).mul ((hcHat_meas.add measurable_const).sub measurable_const)).add
          ((measurable_const.mul hs_m).mul (Real.measurable_log.comp hs_m))))) measurable_const
    exact (hBox_int (Cn n)).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall (hRem_pt n))
  have hB_decomp : ∀ n, Integrable (Bf n) (volume.prod volume) ∧ ∫ w : ℝ × ℝ, Bf n w = ∫ w : ℝ × ℝ, Rem n w := fun n => by
    let cn : ℝ × ℝ → ℝ := fun w => (1 / (2 * Real.pi ^ 2)) * (2 / η n) * (cHat w + (N : ℝ) * Real.log (1 / η n) - (N : ℝ))
    have hcn_bd : ∀ w, |cn w| ≤ (1 / (2 * Real.pi ^ 2)) * (2 / η n) * (KH + (N : ℝ) * |Real.log (1 / η n)| + (N : ℝ)) := fun w => by
      dsimp only [cn]; rw [abs_mul, abs_of_pos (by have := hη_pos n; positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by have := hη_pos n; positivity)
      have hcH : |cHat w| ≤ KH := by
        dsimp only [cHat]
        split_ifs with hw0
        · rw [abs_zero]; exact hKH_nn
        · exact hKH_bd w.1 w.2 hw0
      have hN_abs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
      calc _ ≤ |cHat w + (N : ℝ) * Real.log (1 / η n)| + |(N : ℝ)| := abs_sub _ _
        _ ≤ |cHat w| + |(N : ℝ) * Real.log (1 / η n)| + (N : ℝ) := by rw [hN_abs]; linarith [abs_add_le (cHat w) ((N : ℝ) * Real.log (1 / η n))]
        _ ≤ _ := by rw [abs_mul, hN_abs]; linarith
    have hcn_zero : ∫ w : ℝ × ℝ, Qfun p δ R V w.1 w.2 * (cn w / √(w.1 ^ 2 + w.2 ^ 2)) = 0 :=
      integral_Qfun_div_r_eq_zero hp hδ h2 hV_hom hV_meas hCV hV_bd
        (((hcHat_meas.add measurable_const).sub measurable_const).const_mul _) (by have := hη_pos n; positivity) hcn_bd
        (fun r hr φ => by
          dsimp only [cn, cHat]
          have hne1 : ¬ (r * Real.cos φ = 0 ∧ r * Real.sin φ = 0) := by
            rintro ⟨h1, h2⟩; have := Real.cos_sq_add_sin_sq φ
            rw [(mul_eq_zero.mp h1).resolve_left hr.ne', (mul_eq_zero.mp h2).resolve_left hr.ne'] at this; norm_num at this
          have hne2 : ¬ (Real.cos φ = 0 ∧ Real.sin φ = 0) := by
            rintro ⟨h1, h2⟩; have := Real.cos_sq_add_sin_sq φ; rw [h1, h2] at this; norm_num at this
          rw [if_neg hne1, if_neg hne2]
          have hrt1 : √((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) = r := by
            rw [show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 by linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ, Real.sqrt_sq hr.le]
          have hrt2 : √((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) = 1 := by rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]
          rw [hrt1, hrt2, mul_div_cancel_left₀ _ hr.ne', mul_div_cancel_left₀ _ hr.ne', div_one, div_one])
    have hsplit : ∀ w : ℝ × ℝ, Bf n w = Qfun p δ R V w.1 w.2 * (cn w / √(w.1 ^ 2 + w.2 ^ 2)) + Rem n w := fun w => by
      by_cases hw : w ∈ Ann
      · set r := √(w.1 ^ 2 + w.2 ^ 2)
        have hr_pos : 0 < r := lt_trans hδ hw.1
        have hab : ¬ (w.1 = 0 ∧ w.2 = 0) := by rintro ⟨h1, h2⟩; dsimp only [r] at hr_pos; rw [h1, h2] at hr_pos; simp at hr_pos
        have hη_lt_r : η n < r := lt_trans (lt_trans (hη_lt n) (by linarith)) hw.1
        have hMp : 0 < Mη n w := div_pos (Real.sqrt_pos.mpr (by nlinarith [hη_pos n])) (by have := hη_pos n; positivity)
        have hw' : δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R := hw
        dsimp only [Bf, Rem, cn]; rw [if_pos hw', if_pos hw', (integral_log_det_t_HMat hε hEllip hab hMp).2]
        rw [show cHat w = Real.log ‖(HMat A B (w.1 / r) (w.2 / r)).det‖ by dsimp only [cHat]; rw [if_neg hab]]
        set s := √(1 - (η n / r) ^ 2)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
          have : η n / r < 1 := (div_lt_one hr_pos).mpr hη_lt_r
          have : 0 ≤ η n / r := div_nonneg (hη_pos n).le hr_pos.le; nlinarith)
        have hM_eq : Mη n w = s / (η n * r) := by
          change √(r ^ 2 - (η n) ^ 2) / (η n * r ^ 2) = s / (η n * r)
          dsimp only [s]
          rw [show r ^ 2 - (η n) ^ 2 = r ^ 2 * (1 - (η n / r) ^ 2) by field_simp [hr_pos.ne'],
            Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]; field_simp [hr_pos.ne', (hη_pos n).ne']
        rw [show Mη n w * r = s * (1 / η n) by rw [hM_eq]; field_simp [hr_pos.ne', (hη_pos n).ne'],
          Real.log_mul hs_pos.ne' (one_div_pos.mpr (hη_pos n)).ne', hM_eq]
        have hr_pos' : 0 < √(w.1 ^ 2 + w.2 ^ 2) := hr_pos
        dsimp only [r, N]
        field_simp [hr_pos'.ne', (hη_pos n).ne']; ring
      · have hout : √(w.1 ^ 2 + w.2 ^ 2) ≤ δ ∨ 2 * R ≤ √(w.1 ^ 2 + w.2 ^ 2) := by
          dsimp only [Ann] at hw; simp only [Set.mem_setOf_eq, not_and_or, not_lt] at hw; exact hw
        have hwn : ¬ (δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R) := hw
        dsimp only [Bf, Rem]; rw [if_neg hwn, if_neg hwn, Qfun_eq_zero_of_outside hδ hR V hout, zero_mul, zero_add]
    have hint_main : Integrable (fun w : ℝ × ℝ => Qfun p δ R V w.1 w.2 * (cn w / √(w.1 ^ 2 + w.2 ^ 2))) (volume.prod volume) := by
      have hm : Measurable (fun w : ℝ × ℝ => Qfun p δ R V w.1 w.2 * (cn w / √(w.1 ^ 2 + w.2 ^ 2))) :=
        (measurable_Qfun hδ hR hV_meas).mul ((((hcHat_meas.add measurable_const).sub measurable_const).const_mul _).div
          (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable)
      refine (hBox_int (BQ * ((1 / (2 * Real.pi ^ 2)) * (2 / η n) * (KH + (N : ℝ) * |Real.log (1 / η n)| + (N : ℝ)) / δ))).mono'
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
      by_cases hw : w ∈ Ann
      · rw [Set.indicator_of_mem (hAnn_sub hw), Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (lt_trans hδ hw.1)]
        exact mul_le_mul (hQ_bd w hw) (div_le_div₀ (by have := hη_pos n; positivity) (hcn_bd w) hδ hw.1.le) (by positivity) (by positivity)
      · have hout : √(w.1 ^ 2 + w.2 ^ 2) ≤ δ ∨ 2 * R ≤ √(w.1 ^ 2 + w.2 ^ 2) := by
          dsimp only [Ann] at hw; simp only [Set.mem_setOf_eq, not_and_or, not_lt] at hw; exact hw
        rw [Qfun_eq_zero_of_outside hδ hR V hout, zero_mul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by have := hη_pos n; positivity) _
    refine ⟨(hint_main.add (hRem_int n)).congr (Filter.Eventually.of_forall fun w => (hsplit w).symm), ?_⟩
    rw [Measure.volume_eq_prod, integral_congr_ae (Filter.Eventually.of_forall hsplit),
      integral_add hint_main (hRem_int n), ← Measure.volume_eq_prod, hcn_zero, zero_add]
  refine ⟨fun n => (hB_decomp n).1, ?_⟩
  simp_rw [fun n => (hB_decomp n).2]
  have hη_log : Tendsto (fun n => η n * |Real.log (1 / η n)|) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa [Real.sqrt_zero, mul_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hη_tend).const_mul 2)
    filter_upwards [hη_tend.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have hp' := hη_pos n
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp'.le (abs_nonneg _)),
      abs_of_nonneg (Real.log_nonneg ((one_le_div hp').mpr hn.le))]
    have h1 : Real.log (1 / η n) = 2 * Real.log (1 / √(η n)) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, div_pow, one_pow, Real.sq_sqrt hp'.le]
    have h2' := Real.log_le_sub_one_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hp'))
    have h4 : η n * (1 / √(η n)) = √(η n) := by rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr hp').ne', Real.mul_self_sqrt hp'.le]
    nlinarith
  have hCn_lim : Tendsto (fun n => 16 * R ^ 2 * Cn n) atTop (𝓝 0) := by
    have hrew : ∀ n, 16 * R ^ 2 * Cn n = (16 * R ^ 2) * ((1 / (2 * Real.pi ^ 2)) * BQ * ((2 / δ ^ 3) *
        (η n * (KH + (N : ℝ) + 2 * (N : ℝ)) + (N : ℝ) * (η n * |Real.log (1 / η n)|)))) := fun n => by
      dsimp only [Cn]; field_simp [hδ.ne', (hη_pos n).ne']; ring
    simp_rw [hrew]
    have h1 : Tendsto (fun n => η n * (KH + (N : ℝ) + 2 * (N : ℝ))) atTop (𝓝 0) := by
      simpa only [zero_mul] using hη_tend.mul_const (KH + (N : ℝ) + 2 * (N : ℝ))
    have h2' : Tendsto (fun n => (N : ℝ) * (η n * |Real.log (1 / η n)|)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hη_log.const_mul (N : ℝ)
    simpa only [add_zero, mul_zero] using (((h1.add h2').const_mul (2 / δ ^ 3)).const_mul ((1 / (2 * Real.pi ^ 2)) * BQ)).const_mul (16 * R ^ 2)
  refine squeeze_zero_norm (fun n => ?_) hCn_lim
  have hbox_val : ∫ w : ℝ × ℝ, (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator (fun _ => Cn n) w = 16 * R ^ 2 * Cn n := by
    rw [integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc), setIntegral_const, smul_eq_mul,
      Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
      Real.volume_real_Ioc_of_le (by linarith)]; ring
  rw [← hbox_val]
  exact le_trans (norm_integral_le_integral_norm _) (integral_mono (hRem_int n).norm (hBox_int (Cn n)) (hRem_pt n))

/-- Step 3C: Fubini + rotation + line-identity reduction ∫ Af n → (1/(2π)) ∫ Psi * lapFun. -/
private lemma transfer_step_A {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {p δ R : ℝ} (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    {V lapV : ℝ → ℝ → ℝ}
    (hV_meas : Measurable (fun w : ℝ × ℝ => V w.1 w.2))
    (hlap_meas : Measurable (fun w : ℝ × ℝ => lapV w.1 w.2))
    {CV CL : ℝ} (hCV : 0 ≤ CV) (hCL : 0 ≤ CL)
    (hV_bd : ∀ x y, |V x y| ≤ CV * (x ^ 2 + y ^ 2) ^ (p / 2))
    (hlap_bd : ∀ x y, |lapV x y| ≤ CL * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2))
    (hLine : ∀ θ x : ℝ, x ≠ 0 →
      ∫ y : ℝ, Qfun p δ R V (rot1 θ x y) (rot2 θ x y) =
        x ^ 2 * ∫ y : ℝ, lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y)) :
    let η : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 2))
    let Af : ℕ → ℝ × ℝ → ℝ := fun n w =>
      if δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R then
        (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2 *
          ∫ θ in {θ ∈ Ioo (0 : ℝ) Real.pi | η n < |w.1 * Real.cos θ + w.2 * Real.sin θ|},
            (Real.log ‖(hermitianSlice (A) (B) θ -
              ((w.1 * Real.cos θ + w.2 * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ -
              (d : ℝ) * Real.log |w.1 * Real.cos θ + w.2 * Real.sin θ|) /
            (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2
      else 0
    Tendsto (fun n => ∫ w : ℝ × ℝ, Af n w) atTop
      (𝓝 ((1 / (2 * Real.pi)) *
        ∫ w : ℝ × ℝ, Psi (A) (B) w.1 w.2 * lapFun p δ R V lapV w.1 w.2)) := by
  intro η Af
  have hR : 0 < R := by linarith
  let A1 := A; let B1 := B; let N : ℕ := d
  have hA1 : A1.IsHermitian := hA
  have hB1 : B1.IsHermitian := hB
  have hdet1 := hdet
  have hη_pos : ∀ n, 0 < η n := fun n => by dsimp only [η]; positivity
  have hη_tend : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_mul_atTop zero_lt_two
    convert (tendsto_inv_atTop_zero.comp h1).const_mul δ using 1
    · ext n; dsimp only [η, Function.comp_def]; ring
    · simp
  have hQ_meas := measurable_Qfun (p := p) hδ hR hV_meas
  have hL_meas := measurable_lapFun (p := p) hδ hR hV_meas hlap_meas
  let Ann : Set (ℝ × ℝ) := {w | δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R}
  have hAnn_meas : MeasurableSet Ann :=
    ((isOpen_lt continuous_const (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))).inter
      (isOpen_lt (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))) continuous_const)).measurableSet
  have hAnn_sub : Ann ⊆ Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R) := fun w hw => by
    have h1 : |w.1| < 2 * R := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])) hw.2
    have h2 : |w.2| < 2 * R := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])) hw.2
    exact ⟨⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2.le⟩,
      ⟨by linarith [(abs_lt.mp h2).1], (abs_lt.mp h2).2.le⟩⟩
  set BQ : ℝ := (p * (p + 1) + 4 * (2 * p + 2) + 60) * CV * (2 * R) ^ p
  have hQ_bd : ∀ w : ℝ × ℝ, |Qfun p δ R V w.1 w.2| ≤ BQ := fun w => by
    by_cases hout : √(w.1 ^ 2 + w.2 ^ 2) ≤ δ ∨ 2 * R ≤ √(w.1 ^ 2 + w.2 ^ 2)
    · rw [Qfun_eq_zero_of_outside hδ hR V hout, abs_zero]; positivity
    · push Not at hout
      have hpow : (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) ≤ (2 * R) ^ p := by
        rw [show (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) = √(w.1 ^ 2 + w.2 ^ 2) ^ p by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hout.2.le (by linarith)
      exact le_trans (Qfun_abs_le hp hδ h2 hCV hV_bd w.1 w.2) (mul_le_mul_of_nonneg_left hpow (by positivity))
  set BL : ℝ := (CL + (60 + 4 * (2 * p + 1)) * CV) * (2 * R) ^ (p - 2)
  have hL_bd : ∀ w : ℝ × ℝ, |lapFun p δ R V lapV w.1 w.2| ≤ BL := fun w => by
    by_cases hout : √(w.1 ^ 2 + w.2 ^ 2) ≤ δ ∨ 2 * R ≤ √(w.1 ^ 2 + w.2 ^ 2)
    · rw [lapFun_eq_zero_of_outside hδ hR V lapV hout, abs_zero]; positivity
    · push Not at hout
      have hpow : (w.1 ^ 2 + w.2 ^ 2) ^ ((p - 2) / 2) ≤ (2 * R) ^ (p - 2) := by
        rw [show (w.1 ^ 2 + w.2 ^ 2) ^ ((p - 2) / 2) = √(w.1 ^ 2 + w.2 ^ 2) ^ (p - 2) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hout.2.le (by linarith)
      exact le_trans (lapFun_abs_le hp hδ h2 hCV hCL hV_bd hlap_bd w.1 w.2) (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hBox_int : ∀ c : ℝ, Integrable (fun w : ℝ × ℝ =>
      (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator (fun _ => c) w) (volume.prod volume) := fun c => by
    have hfin : (volume.prod volume) (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    exact (integrableOn_const hfin.ne).integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioc)
  let Dfn : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    Real.log ‖(hermitianSlice A1 B1 q.2 -
      ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det‖ -
      (N : ℝ) * Real.log |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2|
  have hD_meas : Measurable Dfn := by
    have hcont_det : Continuous (fun q : (ℝ × ℝ) × ℝ => (hermitianSlice A1 B1 q.2 -
        ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det) := by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      simp only [hermitianSlice, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; fun_prop
    exact (Real.measurable_log.comp (continuous_norm.comp hcont_det).measurable).sub
      (measurable_const.mul (Real.measurable_log.comp (continuous_abs.comp
        ((continuous_fst.fst.mul (Real.continuous_cos.comp continuous_snd)).add
          (continuous_fst.snd.mul (Real.continuous_sin.comp continuous_snd)))).measurable))
  -- Joint integrability of lapFun * Dfn using our reusable helper!
  have hLapD_joint : Integrable (fun q : (ℝ × ℝ) × ℝ => lapFun p δ R V lapV q.1.1 q.1.2 * Dfn q)
      ((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
    have hT1 := integrable_mul_log_det_slice hA1 hB1 hR (by positivity) hL_meas
      (fun w hw => lapFun_eq_zero_of_outside hδ hR V lapV (Or.inr hw)) hL_bd
    have hT2 : Integrable (fun q : (ℝ × ℝ) × ℝ =>
        lapFun p δ R V lapV q.1.1 q.1.2 * ((N : ℝ) * Real.log |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2|))
        ((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
      have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          lapFun p δ R V lapV q.1.1 q.1.2 * ((N : ℝ) * Real.log |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2|)) :=
        (hL_meas.comp measurable_fst).mul (measurable_const.mul (Real.measurable_log.comp (continuous_abs.comp
          ((continuous_fst.fst.mul (Real.continuous_cos.comp continuous_snd)).add
            (continuous_fst.snd.mul (Real.continuous_sin.comp continuous_snd)))).measurable))
      rw [MeasureTheory.integrable_prod_iff hm2.aestronglyMeasurable]
      have hw_bd : ∀ w : ℝ × ℝ,
          Integrable (fun θ : ℝ => lapFun p δ R V lapV w.1 w.2 * ((N : ℝ) * Real.log |w.1 * Real.cos θ + w.2 * Real.sin θ|))
            (volume.restrict (Ioo (0 : ℝ) Real.pi)) ∧
          ∫ θ in Ioo (0 : ℝ) Real.pi, ‖lapFun p δ R V lapV w.1 w.2 * ((N : ℝ) * Real.log |w.1 * Real.cos θ + w.2 * Real.sin θ|)‖ ≤
            (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator
              (fun _ => BL * (N : ℝ) * (Real.pi * max |Real.log δ| |Real.log (2 * R)| + Real.pi * Real.log 2)) w := fun w => by
        by_cases hw : w ∈ Ann
        · have hr_pos : 0 < √(w.1 ^ 2 + w.2 ^ 2) := lt_trans hδ hw.1
          have hab : ¬ (w.1 = 0 ∧ w.2 = 0) := by rintro ⟨h1, h2⟩; rw [h1, h2] at hr_pos; simp at hr_pos
          have hint0 : Integrable (fun θ : ℝ => Real.log |w.1 * Real.cos θ + w.2 * Real.sin θ|)
              (volume.restrict (Ioo (0 : ℝ) Real.pi)) := (integral_log_abs_cos_add_sin hab).1.1.mono_set Ioo_subset_Ioc_self
          refine ⟨(hint0.const_mul (N : ℝ)).const_mul _, ?_⟩
          rw [Set.indicator_of_mem (hAnn_sub hw)]
          have hconst_i : Integrable (fun _ : ℝ => |Real.log √(w.1 ^ 2 + w.2 ^ 2)| + Real.log √(w.1 ^ 2 + w.2 ^ 2))
              (volume.restrict (Ioo (0 : ℝ) Real.pi)) := integrableOn_const measure_Ioo_lt_top.ne
          have hint_abs : ∫ θ in Ioo (0 : ℝ) Real.pi, |Real.log (|w.1 * Real.cos θ + w.2 * Real.sin θ|)| ≤
              Real.pi * |Real.log √(w.1 ^ 2 + w.2 ^ 2)| + Real.pi * Real.log 2 := by
            have hmono := integral_mono_ae hint0.abs (hconst_i.sub hint0)
              (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ => by
                dsimp only [Pi.sub_apply]
                by_cases h0 : w.1 * Real.cos θ + w.2 * Real.sin θ = 0
                · rw [h0, abs_zero, Real.log_zero, abs_zero, sub_zero]; linarith [neg_abs_le (Real.log √(w.1 ^ 2 + w.2 ^ 2))]
                · have hcs : |w.1 * Real.cos θ + w.2 * Real.sin θ| ≤ √(w.1 ^ 2 + w.2 ^ 2) := by
                    rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
                    have hid : (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2 + (-w.1 * Real.sin θ + w.2 * Real.cos θ) ^ 2 =
                        (w.1 ^ 2 + w.2 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                    rw [Real.cos_sq_add_sin_sq, mul_one] at hid
                    linarith [sq_nonneg (-w.1 * Real.sin θ + w.2 * Real.cos θ)]
                  have hlog := Real.log_le_log (abs_pos.mpr h0) hcs
                  rw [abs_le]; exact ⟨by linarith [neg_abs_le (Real.log √(w.1 ^ 2 + w.2 ^ 2))],
                    by linarith [le_abs_self (Real.log √(w.1 ^ 2 + w.2 ^ 2))]⟩)
            change _ ≤ ∫ θ in Ioo (0 : ℝ) Real.pi,
              ((|Real.log √(w.1 ^ 2 + w.2 ^ 2)| + Real.log √(w.1 ^ 2 + w.2 ^ 2)) -
                Real.log |w.1 * Real.cos θ + w.2 * Real.sin θ|) at hmono
            have hval : ∫ θ in Ioo (0 : ℝ) Real.pi, Real.log |w.1 * Real.cos θ + w.2 * Real.sin θ| =
                Real.pi * (Real.log √(w.1 ^ 2 + w.2 ^ 2) - Real.log 2) := by
              rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le,
                (integral_log_abs_cos_add_sin hab).2]
            rw [integral_sub hconst_i hint0, setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le Real.pi_pos.le,
              sub_zero, hval] at hmono; linarith
          have hlog_r : |Real.log √(w.1 ^ 2 + w.2 ^ 2)| ≤ max |Real.log δ| |Real.log (2 * R)| := by
            rw [abs_le]; exact ⟨by linarith [Real.log_le_log hδ hw.1.le, neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (2 * R)|],
              by linarith [Real.log_le_log hr_pos hw.2.le, le_abs_self (Real.log (2 * R)), le_max_right |Real.log δ| |Real.log (2 * R)|]⟩
          have hrew : ∫ θ in Ioo (0 : ℝ) Real.pi, ‖lapFun p δ R V lapV w.1 w.2 * ((N : ℝ) * Real.log |w.1 * Real.cos θ + w.2 * Real.sin θ|)‖ =
              |lapFun p δ R V lapV w.1 w.2| * (N : ℝ) * ∫ θ in Ioo (0 : ℝ) Real.pi, |Real.log (|w.1 * Real.cos θ + w.2 * Real.sin θ|)| := by
            rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_mul, show |(N : ℝ)| = (N : ℝ) from abs_of_nonneg (Nat.cast_nonneg N)]; ring
          rw [hrew]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hL_bd w) (Nat.cast_nonneg N))
            (by nlinarith [Real.pi_pos]) (integral_nonneg fun _ => abs_nonneg _) (by positivity)
        · have hout : √(w.1 ^ 2 + w.2 ^ 2) ≤ δ ∨ 2 * R ≤ √(w.1 ^ 2 + w.2 ^ 2) := by
            dsimp only [Ann] at hw; simp only [Set.mem_setOf_eq, not_and_or, not_lt] at hw; exact hw
          simp only [lapFun_eq_zero_of_outside hδ hR V lapV hout, zero_mul, norm_zero, integral_zero]
          exact ⟨integrable_zero _ _ _, Set.indicator_nonneg (fun _ _ => by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity) _⟩
      exact ⟨Filter.Eventually.of_forall fun w => (hw_bd w).1, (hBox_int _).mono' (hm2.aestronglyMeasurable.norm.integral_prod_right')
        (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact (hw_bd w).2)⟩
    exact (hT1.sub hT2).congr (Filter.Eventually.of_forall fun q => by dsimp only [Dfn, Pi.sub_apply]; ring)
  -- For each n, Fubini + rotation + hLine turns ∫ Af n into truncated ∫ lapFun * Dfn!
  have hA_eq : ∀ n, ∫ w : ℝ × ℝ, Af n w = (1 / (2 * Real.pi ^ 2)) *
      ∫ q : (ℝ × ℝ) × ℝ,
        (if η n < |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2| then lapFun p δ R V lapV q.1.1 q.1.2 * Dfn q else 0)
        ∂((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) := fun n => by
    let Kn : (ℝ × ℝ) × ℝ → ℝ := fun q =>
      if q.1 ∈ Ann ∧ η n < |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2| then
        Qfun p δ R V q.1.1 q.1.2 * Dfn q / (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2) ^ 2 else 0
    have hS_joint : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1 ∈ Ann ∧ η n < |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2|} :=
      (hAnn_meas.preimage measurable_fst).inter (isOpen_lt continuous_const (continuous_abs.comp
        ((continuous_fst.fst.mul (Real.continuous_cos.comp continuous_snd)).add
          (continuous_fst.snd.mul (Real.continuous_sin.comp continuous_snd))))).measurableSet
    have hKn_m : Measurable Kn := Measurable.ite hS_joint
      (((hQ_meas.comp measurable_fst).mul hD_meas).div
        (((measurable_fst.fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).add
          (measurable_fst.snd.mul (Real.continuous_sin.measurable.comp measurable_snd))).pow_const 2)) measurable_const
    have hKn_joint : Integrable Kn ((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
      -- Dominate |Kn| by (Ann.indicator (BQ/(η n)^2)) * (|log ‖det‖| + N * max(|log(η n)|, |log(2R)|))
      have hK1 := (integrable_mul_log_det_slice hA1 hB1 hR (Bf := BQ / (η n) ^ 2) (by have := hη_pos n; positivity)
        (measurable_const.indicator hAnn_meas : Measurable (Ann.indicator (fun _ => BQ / (η n) ^ 2)))
        (fun w hw => Set.indicator_of_notMem (fun h => not_lt.mpr hw h.2) _)
        (fun w => by
          by_cases hw : w ∈ Ann
          · rw [Set.indicator_of_mem hw, abs_of_nonneg (by have := hη_pos n; positivity)]
          · rw [Set.indicator_of_notMem hw, abs_zero]; have := hη_pos n; positivity)).norm
      set Llog : ℝ := (BQ / (η n) ^ 2) * (N : ℝ) * max |Real.log (η n)| |Real.log (2 * R)|
      have hK2 : Integrable (fun q : (ℝ × ℝ) × ℝ =>
          (Ioc (-2 * R) (2 * R) ×ˢ Ioc (-2 * R) (2 * R)).indicator (fun _ => Llog) q.1 * (1 : ℝ))
          ((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) :=
        (hBox_int Llog).mul_prod (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      refine (hK1.add hK2).mono' hKn_m.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
      dsimp only [Kn, Pi.add_apply]; split_ifs with hq
      · have hden_pos : 0 < (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2) ^ 2 :=
          sq_pos_of_ne_zero (abs_pos.mp (lt_trans (hη_pos n) hq.2))
        have hLHS : ‖Qfun p δ R V q.1.1 q.1.2 * Dfn q / (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2) ^ 2‖ =
            |Qfun p δ R V q.1.1 q.1.2| * |Dfn q| / (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2) ^ 2 := by
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden_pos]
        have hRHS1 : ‖Ann.indicator (fun _ => BQ / (η n) ^ 2) q.1 *
            Real.log ‖(hermitianSlice A1 B1 q.2 -
              ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det‖‖ =
            (BQ / (η n) ^ 2) * |Real.log ‖(hermitianSlice A1 B1 q.2 -
              ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det‖| := by
          rw [Set.indicator_of_mem hq.1, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by have := hη_pos n; positivity : 0 ≤ BQ / (η n) ^ 2)]
        rw [hLHS, hRHS1, Set.indicator_of_mem (hAnn_sub hq.1), mul_one]
        have hQ_div : |Qfun p δ R V q.1.1 q.1.2| / (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2) ^ 2 ≤ BQ / (η n) ^ 2 :=
          div_le_div₀ (by positivity) (hQ_bd q.1) (pow_pos (hη_pos n) 2) (by nlinarith [sq_abs (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2), hη_pos n, hq.2])
        have hv_le : |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2| ≤ 2 * R := by
          have h1 : |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2| ≤ √(q.1.1 ^ 2 + q.1.2 ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
            have hid : (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2) ^ 2 + (-q.1.1 * Real.sin q.2 + q.1.2 * Real.cos q.2) ^ 2 =
                (q.1.1 ^ 2 + q.1.2 ^ 2) * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
            rw [Real.cos_sq_add_sin_sq, mul_one] at hid
            linarith [sq_nonneg (-q.1.1 * Real.sin q.2 + q.1.2 * Real.cos q.2)]
          linarith [hq.1.2]
        have hlog_v : |Real.log (|q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2|)| ≤ max |Real.log (η n)| |Real.log (2 * R)| := by
          rw [abs_le]
          exact ⟨by linarith [Real.log_le_log (hη_pos n) hq.2.le, neg_abs_le (Real.log (η n)), le_max_left |Real.log (η n)| |Real.log (2 * R)|],
            by linarith [Real.log_le_log (lt_trans (hη_pos n) hq.2) hv_le, le_abs_self (Real.log (2 * R)), le_max_right |Real.log (η n)| |Real.log (2 * R)|]⟩
        have hD_le : |Dfn q| ≤ |Real.log ‖(hermitianSlice A1 B1 q.2 -
            ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det‖| +
            (N : ℝ) * max |Real.log (η n)| |Real.log (2 * R)| := by
          dsimp only [Dfn]
          calc _ ≤ _ + |(N : ℝ) * Real.log (|q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2|)| := abs_sub _ _
            _ ≤ _ := by
              rw [abs_mul, show |(N : ℝ)| = (N : ℝ) from abs_of_nonneg (Nat.cast_nonneg N)]
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_v (Nat.cast_nonneg N))
        calc |Qfun p δ R V q.1.1 q.1.2| * |Dfn q| / (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2) ^ 2
            = (|Qfun p δ R V q.1.1 q.1.2| / (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2) ^ 2) * |Dfn q| := by ring
          _ ≤ (BQ / (η n) ^ 2) * (|Real.log ‖(hermitianSlice A1 B1 q.2 -
                ((q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det‖| +
              (N : ℝ) * max |Real.log (η n)| |Real.log (2 * R)|) :=
              mul_le_mul hQ_div hD_le (abs_nonneg _) (by have := hη_pos n; positivity)
          _ = _ := by dsimp only [Llog]; ring
      · rw [norm_zero]; exact add_nonneg (norm_nonneg _) (mul_nonneg (Set.indicator_nonneg (fun _ _ => by have := hη_pos n; positivity) _) zero_le_one)
    have hAf_rew : ∫ w : ℝ × ℝ, Af n w = (1 / (2 * Real.pi ^ 2)) * ∫ w : ℝ × ℝ, ∫ θ in Ioo (0 : ℝ) Real.pi, Kn (w, θ) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only [Af, Kn]; by_cases hw : w ∈ Ann
      · have hw' : δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R := hw
        rw [if_pos hw', mul_assoc]; congr 1
        have hopen_w : MeasurableSet {θ : ℝ | η n < |w.1 * Real.cos θ + w.2 * Real.sin θ|} :=
          (isOpen_lt continuous_const (continuous_abs.comp ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)))).measurableSet
        change Qfun p δ R V w.1 w.2 * ∫ θ in Ioo (0 : ℝ) Real.pi ∩ {θ : ℝ | η n < |w.1 * Real.cos θ + w.2 * Real.sin θ|},
          Dfn (w, θ) / (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2 = _
        rw [Set.inter_comm, ← Measure.restrict_restrict hopen_w, ← integral_indicator hopen_w, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
        by_cases hθ : η n < |w.1 * Real.cos θ + w.2 * Real.sin θ|
        · simp [Set.indicator_of_mem hθ, hw, hθ, mul_div_assoc]
        · simp [Set.indicator_of_notMem hθ, hw, hθ]
      · have hwn : ¬ (δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R) := hw
        rw [if_neg hwn, integral_eq_zero_of_ae (Filter.Eventually.of_forall fun θ => by
          rw [if_neg (fun h => hw h.1)]; rfl), mul_zero]
    have hLap_ind_joint : Integrable (fun q : (ℝ × ℝ) × ℝ =>
        if η n < |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2| then lapFun p δ R V lapV q.1.1 q.1.2 * Dfn q else 0)
        ((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) := by
      have hopen_q : IsOpen {q : (ℝ × ℝ) × ℝ | η n < |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp ((continuous_fst.fst.mul (Real.continuous_cos.comp continuous_snd)).add
          (continuous_fst.snd.mul (Real.continuous_sin.comp continuous_snd))))
      exact (hLapD_joint.indicator hopen_q.measurableSet).congr (Filter.Eventually.of_forall fun q => by
        by_cases hq : η n < |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2|
        · simp [Set.indicator_of_mem hq, hq]
        · simp [Set.indicator_of_notMem hq, hq])
    rw [hAf_rew, Measure.volume_eq_prod, MeasureTheory.integral_integral_swap hKn_joint,
      MeasureTheory.integral_prod_symm _ hLap_ind_joint]
    congr 1
    refine integral_congr_ae ?_
    -- For a.e. θ ∈ Ioo 0 π, both slices are integrable (from Fubini!), rotate by θ, apply Fubini + hLine!
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (MeasureTheory.integrable_prod_iff' hKn_joint.aestronglyMeasurable).mp hKn_joint |>.1,
      (MeasureTheory.integrable_prod_iff' hLap_ind_joint.aestronglyMeasurable).mp hLap_ind_joint |>.1] with θ _ hKn_sl hLap_sl
    rw [← Measure.volume_eq_prod]
    conv_lhs => rw [integral_rot_eq θ]
    conv_rhs => rw [integral_rot_eq θ]
    rw [Measure.volume_eq_prod]
    have hrot_fn : ∀ p : ℝ × ℝ, (rot1 θ p.1 p.2) * Real.cos θ + (rot2 θ p.1 p.2) * Real.sin θ = p.1 := fun p => by
      dsimp only [rot1, rot2]; linear_combination p.1 * Real.cos_sq_add_sin_sq θ
    rw [MeasureTheory.integral_prod _ (integrable_rot_comp θ ⟨hKn_sl.1, hKn_sl.2⟩),
      MeasureTheory.integral_prod _ (integrable_rot_comp θ ⟨hLap_sl.1, hLap_sl.2⟩)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : η n < |x|
    · have hx_ne : x ≠ 0 := abs_pos.mp (lt_trans (hη_pos n) hx)
      set dx : ℝ := Real.log ‖(hermitianSlice A1 B1 θ - (x : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det‖ - (N : ℝ) * Real.log |x|
      have hLHS_y : ∫ y : ℝ, Kn ((rot1 θ x y, rot2 θ x y), θ) = (dx / x ^ 2) * ∫ y : ℝ, Qfun p δ R V (rot1 θ x y) (rot2 θ x y) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only [Kn, Dfn]; rw [hrot_fn (x, y)]
        by_cases hy : (rot1 θ x y, rot2 θ x y) ∈ Ann
        · rw [if_pos ⟨hy, hx⟩]; dsimp only [dx]; ring
        · rw [if_neg (fun h => hy h.1)]
          have hout : √((rot1 θ x y) ^ 2 + (rot2 θ x y) ^ 2) ≤ δ ∨ 2 * R ≤ √((rot1 θ x y) ^ 2 + (rot2 θ x y) ^ 2) := by
            dsimp only [Ann] at hy; simp only [Set.mem_setOf_eq, not_and_or, not_lt] at hy; exact hy
          rw [Qfun_eq_zero_of_outside hδ hR V hout, mul_zero]
      have hRHS_y : ∫ y : ℝ, (if η n < |(rot1 θ x y) * Real.cos θ + (rot2 θ x y) * Real.sin θ| then
            lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y) * Dfn ((rot1 θ x y, rot2 θ x y), θ) else 0) =
          dx * ∫ y : ℝ, lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y) := by
        rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only [Dfn]; rw [hrot_fn (x, y), if_pos hx]; dsimp only [dx]; ring
      rw [hLHS_y, hRHS_y, hLine θ x hx_ne]; field_simp [hx_ne]
    · simp_rw [show ∀ y : ℝ, Kn ((rot1 θ x y, rot2 θ x y), θ) = 0 from fun y => by dsimp only [Kn]; rw [hrot_fn (x, y), if_neg (fun h => hx h.2)],
        show ∀ y : ℝ, (if η n < |(rot1 θ x y) * Real.cos θ + (rot2 θ x y) * Real.sin θ| then
            lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y) * Dfn ((rot1 θ x y, rot2 θ x y), θ) else 0) = 0 from fun y => by
          rw [hrot_fn (x, y), if_neg hx]]
  simp_rw [hA_eq]
  have hDCT_prod : Tendsto (fun n =>
      ∫ q : (ℝ × ℝ) × ℝ,
        (if η n < |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2| then lapFun p δ R V lapV q.1.1 q.1.2 * Dfn q else 0)
        ∂((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi)))) atTop
      (𝓝 (∫ q : (ℝ × ℝ) × ℝ,
        lapFun p δ R V lapV q.1.1 q.1.2 * Dfn q
        ∂((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))))) := by
    let Sn : ℕ → Set ((ℝ × ℝ) × ℝ) := fun n => {q | η n < |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2|}
    have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n =>
      (isOpen_lt continuous_const (continuous_abs.comp
        ((continuous_fst.fst.mul (Real.continuous_cos.comp continuous_snd)).add
          (continuous_fst.snd.mul (Real.continuous_sin.comp continuous_snd))))).measurableSet
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun q => ‖lapFun p δ R V lapV q.1.1 q.1.2 * Dfn q‖)
      (fun n => (hLapD_joint.indicator (hSn_meas n)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun q => by by_cases hq : η n < |q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2| <;> simp [Sn, Set.indicator, hq]))
      hLapD_joint.norm (fun n => Filter.Eventually.of_forall fun q => by
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _) ?_
    have hae_nz : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))),
        q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 ≠ 0 := by
      have hne_meas : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2 ≠ 0} :=
        (isClosed_eq
          ((continuous_fst.fst.mul (Real.continuous_cos.comp continuous_snd)).add
            (continuous_fst.snd.mul (Real.continuous_sin.comp continuous_snd))) continuous_const).measurableSet.compl
      rw [Measure.ae_prod_iff_ae_ae hne_meas]
      have hne0 : ∀ᵐ w : ℝ × ℝ ∂(volume.prod volume), ¬ (w.1 = 0 ∧ w.2 = 0) := by
        rw [ae_iff]; exact measure_mono_null (fun w h => by push Not at h; exact Prod.ext h.1 h.2) (measure_singleton (0, 0))
      filter_upwards [hne0] with w hw
      refine ae_restrict_of_ae ?_
      have hcnt : ({θ : ℝ | w.1 * Real.cos θ + w.2 * Real.sin θ = 0}).Countable := by
        by_cases hb0 : w.2 = 0
        · exact (Set.countable_range (fun k : ℤ => (2 * (k : ℝ) + 1) * (Real.pi / 2))).mono fun θ hθ => by
            simp only [Set.mem_setOf_eq, hb0, zero_mul, add_zero] at hθ
            rcases Real.cos_eq_zero_iff.mp ((mul_eq_zero.mp hθ).resolve_left (fun h => hw ⟨h, hb0⟩)) with ⟨k, hk⟩; exact ⟨k, by linarith⟩
        · exact (Set.countable_range (fun k : ℤ => Real.arctan (-w.1 / w.2) + (k : ℝ) * Real.pi)).mono fun θ hθ => by
            simp only [Set.mem_setOf_eq] at hθ
            have hcos_ne : Real.cos θ ≠ 0 := fun hc0 => by
              rw [hc0, mul_zero, zero_add] at hθ
              have := Real.cos_sq_add_sin_sq θ; rw [hc0, (mul_eq_zero.mp hθ).resolve_left hb0] at this; norm_num at this
            have hsin0 : Real.sin (θ - Real.arctan (-w.1 / w.2)) = 0 := by
              rw [Real.sin_sub]
              have hca : 0 < Real.cos (Real.arctan (-w.1 / w.2)) := Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
              have hta := Real.tan_arctan (-w.1 / w.2); rw [Real.tan_eq_sin_div_cos] at hta
              have h1 : Real.sin θ = (-w.1 / w.2) * Real.cos θ := by field_simp [hb0]; linarith
              have h2' : Real.sin (Real.arctan (-w.1 / w.2)) = (-w.1 / w.2) * Real.cos (Real.arctan (-w.1 / w.2)) :=
                (div_eq_iff hca.ne').mp hta
              rw [h1, h2']; ring
            rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩; exact ⟨k, by linarith⟩
      rw [ae_iff]; simp only [not_not]; exact hcnt.measure_zero volume
    filter_upwards [hae_nz] with q hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hη_tend.eventually (Iio_mem_nhds (abs_pos.mpr hq))] with n hn; exact (if_pos hn).symm
  have hlim_val : (1 / (2 * Real.pi ^ 2)) *
      ∫ q : (ℝ × ℝ) × ℝ,
        lapFun p δ R V lapV q.1.1 q.1.2 * Dfn q
        ∂((volume.prod volume).prod (volume.restrict (Ioo (0 : ℝ) Real.pi))) =
      (1 / (2 * Real.pi)) * ∫ w : ℝ × ℝ, Psi A1 B1 w.1 w.2 * lapFun p δ R V lapV w.1 w.2 := by
    rw [MeasureTheory.integral_prod _ hLapD_joint]
    have hinner_w : ∀ᵐ w : ℝ × ℝ ∂(volume.prod volume),
        ∫ θ in Ioo (0 : ℝ) Real.pi, lapFun p δ R V lapV w.1 w.2 * Dfn (w, θ) =
          Real.pi * (Psi A1 B1 w.1 w.2 * lapFun p δ R V lapV w.1 w.2) := by
      have hne0 : ∀ᵐ w : ℝ × ℝ ∂(volume.prod volume), ¬ (w.1 = 0 ∧ w.2 = 0) := by
        rw [ae_iff]; exact measure_mono_null (fun w h => by push Not at h; exact Prod.ext h.1 h.2) (measure_singleton (0, 0))
      filter_upwards [hne0] with w hw
      rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
      let f : ℝ → ℝ := fun θ => Real.log ‖(hermitianSlice A1 B1 θ -
        ((w.1 * Real.cos θ + w.2 * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).det‖
      have hper : Function.Periodic f Real.pi := fun θ => by
        dsimp only [f, hermitianSlice]
        have hneg : (Real.cos (θ + Real.pi) : ℂ) • A1 + (Real.sin (θ + Real.pi) : ℂ) • B1 -
            ((w.1 * Real.cos (θ + Real.pi) + w.2 * Real.sin (θ + Real.pi) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
            -((Real.cos θ : ℂ) • A1 + (Real.sin θ : ℂ) • B1 -
              ((w.1 * Real.cos θ + w.2 * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
          rw [Real.cos_add_pi, Real.sin_add_pi]; ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
            Matrix.one_apply, smul_eq_mul, Complex.ofReal_neg]; push_cast; ring
        rw [hneg, Matrix.det_neg, Fintype.card_fin, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hf_int := (Psi_eq_sum_roots_and_integrable hA1 hB1 hdet1 hw).1
      have h1 : IntervalIntegrable f volume 0 Real.pi := hf_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)))
      have h2' : IntervalIntegrable f volume Real.pi (2 * Real.pi) := hf_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨by positivity, by linarith [Real.pi_pos]⟩)))
      have h2pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, f θ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2',
          show ∫ θ in Real.pi..(2 * Real.pi), f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ by
            simpa [zero_add, two_mul] using hper.intervalIntegral_add_eq Real.pi 0]; ring
      have hPsi_def : Psi A1 B1 w.1 w.2 = (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) +
          (N : ℝ) * Real.log 2 - (N : ℝ) * ((1 / 2 : ℝ) * Real.log (w.1 ^ 2 + w.2 ^ 2)) := by
        unfold Psi; rw [if_neg hw]; dsimp only [f, N]; ring
      rw [h2pi] at hPsi_def
      have hpi_half : ∫ θ in (0 : ℝ)..Real.pi, f θ = Real.pi * Psi A1 B1 w.1 w.2 - (N : ℝ) * Real.pi * Real.log 2 +
          (N : ℝ) * Real.pi * Real.log √(w.1 ^ 2 + w.2 ^ 2) := by
        rw [Real.log_sqrt (by positivity)]; field_simp [Real.pi_pos.ne'] at hPsi_def; linarith
      change lapFun p δ R V lapV w.1 w.2 * ∫ θ in (0 : ℝ)..Real.pi, (f θ - (N : ℝ) * Real.log |w.1 * Real.cos θ + w.2 * Real.sin θ|) = _
      rw [intervalIntegral.integral_sub h1 ((integral_log_abs_cos_add_sin hw).1.const_mul (N : ℝ)),
        hpi_half, intervalIntegral.integral_const_mul, (integral_log_abs_cos_add_sin hw).2]; ring
    rw [integral_congr_ae hinner_w, integral_const_mul, ← Measure.volume_eq_prod]; field_simp [Real.pi_pos.ne']
  rw [← hlim_val]; exact hDCT_prod.const_mul (1 / (2 * Real.pi ^ 2))

/-- The fundamental cutoff transfer identity. -/
theorem transfer_identity_cutoff {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {ε p δ R : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    (hp : 2 < p) (hδ : 0 < δ) (h2 : 2 * δ ≤ R)
    {V lapV : ℝ → ℝ → ℝ}
    (hV_hom : ∀ r > 0, ∀ x y, V (r * x) (r * y) = r ^ p * V x y)
    (hV_meas : Measurable (fun w : ℝ × ℝ => V w.1 w.2))
    (hlap_meas : Measurable (fun w : ℝ × ℝ => lapV w.1 w.2))
    {CV CL : ℝ} (hCV : 0 ≤ CV) (hCL : 0 ≤ CL)
    (hV_bd : ∀ x y, |V x y| ≤ CV * (x ^ 2 + y ^ 2) ^ (p / 2))
    (hlap_bd : ∀ x y, |lapV x y| ≤ CL * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2))
    (hLine : ∀ θ x : ℝ, x ≠ 0 →
      ∫ y : ℝ, Qfun p δ R V (rot1 θ x y) (rot2 θ x y) =
        x ^ 2 * ∫ y : ℝ, lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y)) :
    ∫ w : ℝ × ℝ, Qfun p δ R V w.1 w.2 * rhoMat A B w.1 w.2 =
      (1 / (2 * Real.pi)) *
        ∫ w : ℝ × ℝ, Psi (A) (B) w.1 w.2 * lapFun p δ R V lapV w.1 w.2 := by
  let η : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 2))
  let Mη : ℕ → ℝ × ℝ → ℝ := fun n w => √((√(w.1 ^ 2 + w.2 ^ 2)) ^ 2 - (η n) ^ 2) / (η n * (√(w.1 ^ 2 + w.2 ^ 2)) ^ 2)
  let Jf : ℕ → ℝ × ℝ → ℝ := fun n w =>
    if δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R then
      (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2 *
        ∫ t in (-Mη n w)..(Mη n w), Real.log ‖((1 : Matrix (Fin d) (Fin d) ℂ) - (t : ℂ)⁻¹ • C1Mat A B w.1 w.2).det‖
    else 0
  let Bf : ℕ → ℝ × ℝ → ℝ := fun n w =>
    if δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R then
      (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2 *
        ∫ t in (-Mη n w)..(Mη n w), Real.log ‖((t : ℂ) • HMat A B w.1 w.2).det‖
    else 0
  let Af : ℕ → ℝ × ℝ → ℝ := fun n w =>
    if δ < √(w.1 ^ 2 + w.2 ^ 2) ∧ √(w.1 ^ 2 + w.2 ^ 2) < 2 * R then
      (1 / (2 * Real.pi ^ 2)) * Qfun p δ R V w.1 w.2 *
        ∫ θ in {θ ∈ Ioo (0 : ℝ) Real.pi | η n < |w.1 * Real.cos θ + w.2 * Real.sin θ|},
          (Real.log ‖(hermitianSlice A B θ -
            ((w.1 * Real.cos θ + w.2 * Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).det‖ -
            (d : ℝ) * Real.log |w.1 * Real.cos θ + w.2 * Real.sin θ|) /
          (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2
    else 0
  have hJ : (∀ n, Integrable (Jf n) (volume.prod volume)) ∧
      Tendsto (fun n => ∫ w : ℝ × ℝ, Jf n w) atTop (𝓝 (∫ w : ℝ × ℝ, Qfun p δ R V w.1 w.2 * rhoMat A B w.1 w.2)) :=
    transfer_step_J hε hEllip hp hδ h2 hV_meas hCV hV_bd
  have hB' : (∀ n, Integrable (Bf n) (volume.prod volume)) ∧
      Tendsto (fun n => ∫ w : ℝ × ℝ, Bf n w) atTop (𝓝 0) :=
    transfer_step_B hA hB hε hEllip hp hδ h2 hV_hom hV_meas hCV hV_bd
  have hA' : Tendsto (fun n => ∫ w : ℝ × ℝ, Af n w) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ w : ℝ × ℝ, Psi A B w.1 w.2 * lapFun p δ R V lapV w.1 w.2)) :=
    transfer_step_A hA hB hdet hp hδ h2 hV_meas hlap_meas hCV hCL hV_bd hlap_bd hLine
  have hsum_eq : ∀ n, (∫ w : ℝ × ℝ, Jf n w) + (∫ w : ℝ × ℝ, Bf n w) = ∫ w : ℝ × ℝ, Af n w := fun n => by
    rw [Measure.volume_eq_prod, ← integral_add (hJ.1 n) (hB'.1 n)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only [Jf, Bf, Af]; split_ifs with hw
    · rw [← mul_add]; congr 1
      have hη_pos : 0 < η n := by dsimp only [η]; positivity
      have hη_lt : η n < δ / 2 := by
        dsimp only [η]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact integral_t_to_theta hε hEllip hη_pos (lt_trans (lt_trans hη_lt (by linarith)) hw.1)
    · ring
  have hLHS : Tendsto (fun n => (∫ w : ℝ × ℝ, Jf n w) + (∫ w : ℝ × ℝ, Bf n w)) atTop
      (𝓝 (∫ w : ℝ × ℝ, Qfun p δ R V w.1 w.2 * rhoMat A B w.1 w.2)) := by
    simpa [add_zero] using hJ.2.add hB'.2
  exact tendsto_nhds_unique (hLHS.congr hsum_eq) hA'

/-! ### Section 4: Limit δ → 0⁺, Superharmonic Comparison, and ε → 0⁺ → nilpotent_schatten_bound -/

set_option maxHeartbeats 400000 in
/-- Passing δ → 0⁺ with fixed R = frobNorm A_eps + frobNorm B_eps + 2 gives the exact un-cutoff transfer identity. -/
private lemma transfer_identity_limit {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {ε p : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ, ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u))
    (hp : 2 < p)
    {V lapV : ℝ → ℝ → ℝ}
    (hV_hom : ∀ r > 0, ∀ x y, V (r * x) (r * y) = r ^ p * V x y)
    (hV_meas : Measurable (fun w : ℝ × ℝ => V w.1 w.2))
    (hlap_meas : Measurable (fun w : ℝ × ℝ => lapV w.1 w.2))
    {CV CL : ℝ} (hCV : 0 ≤ CV) (hCL : 0 ≤ CL)
    (hV_bd : ∀ x y, |V x y| ≤ CV * (x ^ 2 + y ^ 2) ^ (p / 2))
    (hlap_bd : ∀ x y, |lapV x y| ≤ CL * (x ^ 2 + y ^ 2) ^ ((p - 2) / 2))
    (hLine : ∀ δ R : ℝ, 0 < δ → 2 * δ ≤ R → ∀ θ x : ℝ, x ≠ 0 →
      ∫ y : ℝ, Qfun p δ R V (rot1 θ x y) (rot2 θ x y) =
        x ^ 2 * ∫ y : ℝ, lapFun p δ R V lapV (rot1 θ x y) (rot2 θ x y)) :
    Integrable (fun w : ℝ × ℝ => V w.1 w.2 * rhoMat A B w.1 w.2) (volume.prod volume) ∧
    p * (p + 1) * ∫ w : ℝ × ℝ, V w.1 w.2 * rhoMat A B w.1 w.2 =
      (1 / (2 * Real.pi)) * ∫ w : ℝ × ℝ, Psi (A) (B) w.1 w.2 * lapV w.1 w.2 := by
  let A1 := A; let B1 := B; let N : ℕ := d
  have hA1 := hA; have hB1 := hB; have hdet1 := hdet
  set R1 := frobNorm A1 + frobNorm B1
  have hR1_nn : 0 ≤ R1 := add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)
  set R := R1 + 2
  have hR_pos : 0 < R := by linarith
  let δn : ℕ → ℝ := fun n => R / (2 * ((n : ℝ) + 2))
  have hδ_pos : ∀ n, 0 < δn n := fun n => by dsimp only [δn]; positivity
  have h2δ_le : ∀ n, 2 * δn n ≤ R := fun n => by
    dsimp only [δn]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_tend : Tendsto δn atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).const_mul_atTop zero_lt_two
    convert (tendsto_inv_atTop_zero.comp h1).const_mul R using 1
    · ext n; dsimp only [δn, Function.comp_def]; ring
    · simp
  have hne0 : ∀ᵐ w : ℝ × ℝ ∂(volume.prod volume), ¬ (w.1 = 0 ∧ w.2 = 0) := by
    rw [ae_iff]; exact measure_mono_null (fun w h => by push Not at h; exact Prod.ext h.1 h.2) (measure_singleton (0, 0))
  -- Domination bound for V * rhoMat and Qfun * rhoMat on disk r ≤ R1 (and 0 outside!)
  set K_rho : ℝ := (N : ℝ) / (2 * Real.pi) * ((2 * R1) / ε) * R1 ^ (p - 2)
  have hBox_R1 : ∀ c : ℝ, Integrable (fun w : ℝ × ℝ => (Ioc (-R) R ×ˢ Ioc (-R) R).indicator (fun _ => c) w)
      (volume.prod volume) := fun c => by
    have hfin : (volume.prod volume) (Ioc (-R) R ×ˢ Ioc (-R) R) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    exact (integrableOn_const hfin.ne).integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioc)
  have hrho_pow_bd : ∀ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) * rhoMat A B w.1 w.2 ≤
      (Ioc (-R) R ×ˢ Ioc (-R) R).indicator (fun _ => K_rho) w := fun w => by
    by_cases hw : w.1 = 0 ∧ w.2 = 0
    · rw [hw.1, hw.2, rhoMat, if_pos ⟨rfl, rfl⟩, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · by_cases hbig : R1 < √(w.1 ^ 2 + w.2 ^ 2)
      · rw [rhoMat_eq_zero_of_large hA hB hε hEllip hbig, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
      · push Not at hbig
        have hr_le_R : √(w.1 ^ 2 + w.2 ^ 2) < R := by linarith
        have hmem : w ∈ Ioc (-R) R ×ˢ Ioc (-R) R := by
          have h1 : |w.1| < R := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])) hr_le_R
          have h2 : |w.2| < R := lt_of_le_of_lt (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])) hr_le_R
          exact ⟨⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2.le⟩,
      ⟨by linarith [(abs_lt.mp h2).1], (abs_lt.mp h2).2.le⟩⟩
        rw [Set.indicator_of_mem hmem]
        have hr2_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
          by_contra hle; push Not at hle; exact hw ⟨by nlinarith [sq_nonneg w.1, sq_nonneg w.2], by nlinarith [sq_nonneg w.1, sq_nonneg w.2]⟩
        have hpow_div : (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) / (w.1 ^ 2 + w.2 ^ 2) = √(w.1 ^ 2 + w.2 ^ 2) ^ (p - 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr2_pos, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hr2_pos.le]; congr 1; ring
        have hrp_le : √(w.1 ^ 2 + w.2 ^ 2) ^ (p - 2) ≤ R1 ^ (p - 2) :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) hbig (by linarith)
        have hrho_le := rhoMat_le hε hEllip hw
        calc (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) * rhoMat A B w.1 w.2
            ≤ (w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) * ((N : ℝ) / (2 * Real.pi) * ((√(w.1 ^ 2 + w.2 ^ 2) + R1) / (ε * (w.1 ^ 2 + w.2 ^ 2)))) :=
              mul_le_mul_of_nonneg_left hrho_le (by positivity)
          _ = (N : ℝ) / (2 * Real.pi) * ((√(w.1 ^ 2 + w.2 ^ 2) + R1) / ε) * ((w.1 ^ 2 + w.2 ^ 2) ^ (p / 2) / (w.1 ^ 2 + w.2 ^ 2)) := by
              field_simp [hε.ne', hr2_pos.ne', Real.pi_pos.ne']
          _ = (N : ℝ) / (2 * Real.pi) * ((√(w.1 ^ 2 + w.2 ^ 2) + R1) / ε) * √(w.1 ^ 2 + w.2 ^ 2) ^ (p - 2) := by rw [hpow_div]
          _ ≤ (N : ℝ) / (2 * Real.pi) * ((2 * R1) / ε) * R1 ^ (p - 2) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hε.le) (by positivity))
                hrp_le (by positivity) (by positivity)
  have hVrho_int : Integrable (fun w : ℝ × ℝ => V w.1 w.2 * rhoMat A B w.1 w.2) (volume.prod volume) := by
    refine ((hBox_R1 K_rho).const_mul CV).mono' (hV_meas.aestronglyMeasurable.mul (aestronglyMeasurable_rhoMat hε hEllip))
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rhoMat_nonneg A B w.1 w.2)]
    exact le_trans (mul_le_mul_of_nonneg_right (hV_bd w.1 w.2) (rhoMat_nonneg _ _ _ _))
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hrho_pow_bd w) hCV)
  -- LHS DCT: ∫ Qfun(δn, R) * rhoMat → p(p+1) * ∫ V * rhoMat
  set CQ : ℝ := (p * (p + 1) + 4 * (2 * p + 2) + 60) * CV
  have hLHS_lim : Tendsto (fun n => ∫ w : ℝ × ℝ, Qfun p (δn n) R V w.1 w.2 * rhoMat A B w.1 w.2) atTop
      (𝓝 (p * (p + 1) * ∫ w : ℝ × ℝ, V w.1 w.2 * rhoMat A B w.1 w.2)) := by
    simp_rw [Measure.volume_eq_prod]
    rw [← integral_const_mul]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun w => CQ * (Ioc (-R) R ×ˢ Ioc (-R) R).indicator (fun _ => K_rho) w)
      (fun n => (measurable_Qfun (hδ_pos n) hR_pos hV_meas).aestronglyMeasurable.mul (aestronglyMeasurable_rhoMat hε hEllip))
      ((hBox_R1 K_rho).const_mul CQ)
      (fun n => Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rhoMat_nonneg _ _ _ _)]
        exact le_trans (mul_le_mul_of_nonneg_right (Qfun_abs_le hp (hδ_pos n) (h2δ_le n) hCV hV_bd w.1 w.2) (rhoMat_nonneg _ _ _ _))
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hrho_pow_bd w) (by positivity))) ?_
    filter_upwards [hne0] with w hw
    by_cases hbig : R1 < √(w.1 ^ 2 + w.2 ^ 2)
    · simp_rw [rhoMat_eq_zero_of_large hA hB hε hEllip hbig, mul_zero]; exact tendsto_const_nhds
    · push Not at hbig
      have hr_pos : 0 < √(w.1 ^ 2 + w.2 ^ 2) := Real.sqrt_pos.mpr (by
        by_contra hle; push Not at hle; exact hw ⟨by nlinarith [sq_nonneg w.1, sq_nonneg w.2], by nlinarith [sq_nonneg w.1, sq_nonneg w.2]⟩)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδ_tend.eventually (Iio_mem_nhds (half_pos hr_pos))] with n hn
      unfold Qfun; dsimp only
      have h2d : 2 * δn n ≤ √(w.1 ^ 2 + w.2 ^ 2) := by linarith
      have hrR : √(w.1 ^ 2 + w.2 ^ 2) ≤ R := by linarith
      rw [radCutoff_eq_one (hδ_pos n) hR_pos h2d hrR,
        radCutoff'_eq_zero_of_mem (hδ_pos n) hR_pos (Or.inr (Or.inl ⟨h2d, hrR⟩)),
        radCutoff''_eq_zero_of_mem (hδ_pos n) hR_pos (Or.inr (Or.inl ⟨h2d, hrR⟩))]
      ring
  -- RHS DCT: (1/(2π)) ∫ Psi * lapFun(δn, R) → (1/(2π)) ∫ Psi * lapV
  set CL' : ℝ := (CL + (60 + 4 * (2 * p + 1)) * CV) * R1 ^ (p - 2)
  have hPsi_dom : Integrable (fun w : ℝ × ℝ => Psi A1 B1 w.1 w.2 * CL') (volume.prod volume) :=
    integrable_Psi_mul_of_bounded hA1 hB1 hdet1 aestronglyMeasurable_const (M := CL') fun _ _ =>
      (abs_of_nonneg (by positivity)).le
  have hPsi_m : AEStronglyMeasurable (fun w : ℝ × ℝ => Psi A1 B1 w.1 w.2) (volume.prod volume) :=
    ((integrable_Psi_mul_of_bounded hA1 hB1 hdet1 (f := fun _ => (1 : ℝ))
      aestronglyMeasurable_const (M := 1) fun _ _ => by norm_num).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun w => mul_one _)
  have hRHS_lim : Tendsto (fun n => (1 / (2 * Real.pi)) *
        ∫ w : ℝ × ℝ, Psi A1 B1 w.1 w.2 * lapFun p (δn n) R V lapV w.1 w.2) atTop
      (𝓝 ((1 / (2 * Real.pi)) * ∫ w : ℝ × ℝ, Psi A1 B1 w.1 w.2 * lapV w.1 w.2)) := by
    simp_rw [Measure.volume_eq_prod]
    refine (MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n (w : ℝ × ℝ) => Psi A1 B1 w.1 w.2 * lapFun p (δn n) R V lapV w.1 w.2)
      (fun (w : ℝ × ℝ) => Psi A1 B1 w.1 w.2 * CL')
      (fun n => hPsi_m.mul (measurable_lapFun (hδ_pos n) hR_pos hV_meas hlap_meas).aestronglyMeasurable)
      hPsi_dom
      (fun n => Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Psi_nonneg hA1 hB1 hdet1 w.1 w.2)]
        by_cases hbig : R1 < √(w.1 ^ 2 + w.2 ^ 2)
        · rw [Psi_eq_zero_of_large hA1 hB1 hdet1 (show frobNorm A1 + frobNorm B1 < √(w.1 ^ 2 + w.2 ^ 2) from hbig), zero_mul, zero_mul]
        · push Not at hbig
          have hpow : (w.1 ^ 2 + w.2 ^ 2) ^ ((p - 2) / 2) ≤ R1 ^ (p - 2) := by
            rw [show (w.1 ^ 2 + w.2 ^ 2) ^ ((p - 2) / 2) = √(w.1 ^ 2 + w.2 ^ 2) ^ (p - 2) by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring]
            exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hbig (by linarith)
          exact mul_le_mul_of_nonneg_left
            (le_trans (lapFun_abs_le hp (hδ_pos n) (h2δ_le n) hCV hCL hV_bd hlap_bd w.1 w.2)
              (mul_le_mul_of_nonneg_left hpow (by positivity))) (Psi_nonneg hA1 hB1 hdet1 w.1 w.2)) ?_).const_mul (1 / (2 * Real.pi))
    filter_upwards [hne0] with w hw
    by_cases hbig : R1 < √(w.1 ^ 2 + w.2 ^ 2)
    · dsimp only [A1, B1]
      simp_rw [Psi_eq_zero_of_large hA hB hdet (show frobNorm A + frobNorm B < √(w.1 ^ 2 + w.2 ^ 2) from hbig), zero_mul]
      exact tendsto_const_nhds
    · push Not at hbig
      have hr_pos : 0 < √(w.1 ^ 2 + w.2 ^ 2) := Real.sqrt_pos.mpr (by
        by_contra hle; push Not at hle; exact hw ⟨by nlinarith [sq_nonneg w.1, sq_nonneg w.2], by nlinarith [sq_nonneg w.1, sq_nonneg w.2]⟩)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hδ_tend.eventually (Iio_mem_nhds (half_pos hr_pos))] with n hn
      unfold lapFun; dsimp only
      have h2d : 2 * δn n ≤ √(w.1 ^ 2 + w.2 ^ 2) := by linarith
      have hrR : √(w.1 ^ 2 + w.2 ^ 2) ≤ R := by linarith
      rw [if_neg hr_pos.ne', radCutoff_eq_one (hδ_pos n) hR_pos h2d hrR,
        radCutoff'_eq_zero_of_mem (hδ_pos n) hR_pos (Or.inr (Or.inl ⟨h2d, hrR⟩)),
        radCutoff''_eq_zero_of_mem (hδ_pos n) hR_pos (Or.inr (Or.inl ⟨h2d, hrR⟩))]
      ring
  have heq : ∀ n, ∫ w : ℝ × ℝ, Qfun p (δn n) R V w.1 w.2 * rhoMat A B w.1 w.2 =
      (1 / (2 * Real.pi)) * ∫ w : ℝ × ℝ, Psi A1 B1 w.1 w.2 * lapFun p (δn n) R V lapV w.1 w.2 := fun n =>
    transfer_identity_cutoff hA hB hdet hε hEllip hp (hδ_pos n) (h2δ_le n) hV_hom hV_meas hlap_meas hCV hCL hV_bd hlap_bd
      (hLine (δn n) R (hδ_pos n) (h2δ_le n))
  exact ⟨hVrho_int, tendsto_nhds_unique (hLHS_lim.congr heq) hRHS_lim⟩


/-- Superharmonic Pichorides transfer inequality on Psi for any elliptic nilpotent pair (A, B). -/
theorem elliptic_transfer_bound {p : ℝ} (hp : 2 < p)
    {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdet : ∀ w : ℂ, (A + Complex.I • B - w • (1 : Matrix (Fin d) (Fin d) ℂ)).det = (-w) ^ d)
    {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ a b : ℝ, ∀ u : Fin d → ℂ,
      ε ^ 2 * (a ^ 2 + b ^ 2) * (∑ i : Fin d, ‖u i‖ ^ 2) ≤
        ∑ i : Fin d, ‖(((b : ℂ) • A - (a : ℂ) • B) *ᵥ u) i‖ ^ 2) :
    (1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi A B z.1 z.2 * (p * (p - 1) * |z.2| ^ (p - 2))) ≤
      ((Real.tan (Real.pi / (2 * p)))⁻¹) ^ p *
        ((1 / (2 * Real.pi)) * (∫ z : ℝ × ℝ, Psi A B z.1 z.2 * (p * (p - 1) * |z.1| ^ (p - 2)))) := by
  have hEl : ∀ a b : ℝ, ∀ u : Fin d → ℂ,
      ε ^ 2 * (a ^ 2 + b ^ 2) * vecNormSq u ≤ vecNormSq (HMat A B a b *ᵥ u) := hEllip
  have hX := transfer_identity_limit hA hB hdet hε hEl hp
    (V := fun x _ => |x| ^ p) (lapV := fun x _ => p * (p - 1) * |x| ^ (p - 2))
    (fun r hr x _ => by rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg x)])
    ((continuous_abs.comp continuous_fst).rpow_const fun _ => Or.inr (by linarith)).measurable
    (continuous_const.mul ((continuous_abs.comp continuous_fst).rpow_const fun _ => Or.inr (by linarith))).measurable
    (CV := 1) (CL := p * (p - 1)) zero_le_one (by nlinarith)
    (fun x y => by
      rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
        show |x| ^ p = (x ^ 2) ^ (p / 2) by rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg x)]; congr 1; ring]
      exact Real.rpow_le_rpow (sq_nonneg x) (by linarith [sq_nonneg y]) (by linarith))
    (fun x y => by
      rw [abs_of_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg (abs_nonneg x) _)),
        show |x| ^ (p - 2) = (x ^ 2) ^ ((p - 2) / 2) by rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg x)]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg x) (by linarith [sq_nonneg y]) (by linarith)) (by nlinarith))
    (fun δ R hδ h2 => integral_Qfun_line_absX hp hδ h2)
  have hY := transfer_identity_limit hA hB hdet hε hEl hp
    (V := fun _ y => |y| ^ p) (lapV := fun _ y => p * (p - 1) * |y| ^ (p - 2))
    (fun r hr _ y => by rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg y)])
    ((continuous_abs.comp continuous_snd).rpow_const fun _ => Or.inr (by linarith)).measurable
    (continuous_const.mul ((continuous_abs.comp continuous_snd).rpow_const fun _ => Or.inr (by linarith))).measurable
    (CV := 1) (CL := p * (p - 1)) zero_le_one (by nlinarith)
    (fun x y => by
      rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _),
        show |y| ^ p = (y ^ 2) ^ (p / 2) by rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg y)]; congr 1; ring]
      exact Real.rpow_le_rpow (sq_nonneg y) (by linarith [sq_nonneg x]) (by linarith))
    (fun x y => by
      rw [abs_of_nonneg (mul_nonneg (by nlinarith) (Real.rpow_nonneg (abs_nonneg y) _)),
        show |y| ^ (p - 2) = (y ^ 2) ^ ((p - 2) / 2) by rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg y)]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg y) (by linarith [sq_nonneg x]) (by linarith)) (by nlinarith))
    (fun δ R hδ h2 => integral_Qfun_line_absY hp hδ h2)
  have hUp_meas : Measurable (fun w : ℝ × ℝ => Up p w.1 w.2) := by
    unfold Up
    have hset : MeasurableSet {w : ℝ × ℝ | |w.2| ≤ Cp p * |w.1|} :=
      measurableSet_le (continuous_abs.comp continuous_snd).measurable (measurable_const.mul (continuous_abs.comp continuous_fst).measurable)
    refine Measurable.ite hset
      ((((continuous_abs.comp continuous_snd).rpow_const fun _ => Or.inr (by linarith)).measurable).sub
        (measurable_const.mul (((continuous_abs.comp continuous_fst).rpow_const fun _ => Or.inr (by linarith)).measurable)))
      (measurable_const.mul ((((((continuous_fst.pow 2).add (continuous_snd.pow 2)).rpow_const fun _ => Or.inr (by linarith)).measurable)).mul
        (Real.continuous_cos.measurable.comp (measurable_const.mul (Real.continuous_arctan.measurable.comp (measurable_fst.div measurable_snd))))))
  have hlapUp_meas : Measurable (fun w : ℝ × ℝ => lapUp p w.1 w.2) := by
    unfold lapUp
    have hset : MeasurableSet {w : ℝ × ℝ | |w.2| ≤ Cp p * |w.1|} :=
      measurableSet_le (continuous_abs.comp continuous_snd).measurable (measurable_const.mul (continuous_abs.comp continuous_fst).measurable)
    have hp2 : (0 : ℝ) ≤ p - 2 := by linarith
    have hm1 : Measurable (fun w : ℝ × ℝ => |w.2| ^ (p - 2)) :=
      ((continuous_abs.comp continuous_snd).rpow_const (fun _ => Or.inr hp2)).measurable
    have hm2 : Measurable (fun w : ℝ × ℝ => (Cp p) ^ p * |w.1| ^ (p - 2)) :=
      measurable_const.mul ((continuous_abs.comp continuous_fst).rpow_const (fun _ => Or.inr hp2)).measurable
    exact Measurable.ite hset (measurable_const.mul (hm1.sub hm2)) measurable_const
  have hCp_nn : 0 ≤ Cp p := (lt_trans zero_lt_one (Cp_gt_one hp)).le
  have hU := transfer_identity_limit hA hB hdet hε hEl hp
    (V := Up p) (lapV := lapUp p) (fun r hr x y => Up_homog hp hr x y) hUp_meas hlapUp_meas
    (CV := 1 + (Cp p) ^ p + betaP p) (CL := p * (p - 1) * (1 + (Cp p) ^ p))
    (by have := betaP_pos hp; have := Real.rpow_nonneg hCp_nn p; linarith)
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith [Real.rpow_nonneg hCp_nn p]))
    (fun x y => Up_abs_le hp x y) (fun x y => lapUp_abs_le hp x y)
    (fun δ R hδ h2 => integral_Qfun_line_Up hp hδ h2)
  have hU_nonpos : p * (p + 1) * ∫ w : ℝ × ℝ, Up p w.1 w.2 * rhoMat A B w.1 w.2 ≤ 0 := by
    rw [hU.2]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (integral_nonpos fun w => ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (Psi_nonneg hA hB hdet w.1 w.2) (lapUp_nonpos hp w.1 w.2)
  have hcomp : ∫ w : ℝ × ℝ, (|w.2| ^ p - (Cp p) ^ p * |w.1| ^ p) * rhoMat A B w.1 w.2 ≤
      ∫ w : ℝ × ℝ, Up p w.1 w.2 * rhoMat A B w.1 w.2 := by
    rw [Measure.volume_eq_prod]
    exact integral_mono ((hY.1.sub (hX.1.const_mul ((Cp p) ^ p))).congr (Filter.Eventually.of_forall fun w => by dsimp only [Pi.sub_apply]; ring))
      hU.1 (fun w => mul_le_mul_of_nonneg_right (Up_ge p hp w.1 w.2) (rhoMat_nonneg A B w.1 w.2))
  have hsplit : ∫ w : ℝ × ℝ, (|w.2| ^ p - (Cp p) ^ p * |w.1| ^ p) * rhoMat A B w.1 w.2 =
      (∫ w : ℝ × ℝ, |w.2| ^ p * rhoMat A B w.1 w.2) -
        (Cp p) ^ p * ∫ w : ℝ × ℝ, |w.1| ^ p * rhoMat A B w.1 w.2 := by
    simp_rw [Measure.volume_eq_prod]
    rw [← integral_const_mul]
    have hsub := integral_sub hY.1 (hX.1.const_mul ((Cp p) ^ p))
    rw [← hsub]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
  rw [hsplit] at hcomp
  have hpp_pos : 0 < p * (p + 1) := by positivity
  have hstep : p * (p + 1) * (∫ w : ℝ × ℝ, |w.2| ^ p * rhoMat A B w.1 w.2) ≤
      (Cp p) ^ p * (p * (p + 1) * ∫ w : ℝ × ℝ, |w.1| ^ p * rhoMat A B w.1 w.2) := by nlinarith
  rw [hX.2, hY.2] at hstep
  unfold Cp at hstep
  exact hstep

end Arxiv2210Team

theorem OMA.solution : OMA.R_arxiv_2210_00027_R2.H2 := by
  intro p hp d A B hA hB hdet hEllip
  rcases hEllip with ⟨ε, hε, hEl⟩
  exact Arxiv2210Team.elliptic_transfer_bound hp hA hB hdet hε hEl
