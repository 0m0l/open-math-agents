import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Normalize the chord disk and use a signed projection of the eighth exterior coefficient. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Polynomial Complex Metric Set
open scoped InnerProductSpace

/-- Signed projection bound for a normalized centered octic. -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 8 → q.coeff (8-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
    ∀ u : ℂ, ‖u‖ = 1 →
    (∀ z : ℂ, q.derivative.IsRoot z → 0 ≤ ⟪q.eval z, u⟫_ℝ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (8+1),
      q.coeff k * t^(8-k) * (g t)^k = 1) →
    H 0 = 1 → deriv H 0 = 0 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
      -(53/100:ℝ) ≤ ⟪iteratedDeriv 8 H 0 / ((Nat.factorial 8) : ℂ), u⟫_ℝ

/-- Existence of the exterior multiplier and the normalized Jacobian root. -/
def H2 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 8 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
    ∃ g H : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (8+1),
      q.coeff k * t^(8-k) * (g t)^k = 1) ∧
    H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (Metric.ball 0 1) ∧
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t)

/-- Affine change of the eighth exterior coefficient. -/
def H3 : Prop :=
  ∀ p q : ℂ[X], p.Monic → p.natDegree = 8 → q.natDegree = 8 →
    ∀ a c : ℂ, a ≠ 0 → ‖a‖ ≤ 1 → (∀ z : ℂ, q.eval z = (a^8)⁻¹ * (p.eval (a*z) - c)) →
    ∀ g H gq Hq : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (8+1),
      p.coeff k * t^(8-k) * (g t)^k = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    gq 0 = 1 → AnalyticOnNhd ℂ gq (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (8+1),
      q.coeff k * t^(8-k) * (gq t)^k = 1) →
    Hq 0 = 1 → AnalyticOnNhd ℂ Hq (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, Hq t ^ 2 = gq t - t * deriv gq t) →
      iteratedDeriv 8 H 0 / ((Nat.factorial 8) : ℂ) =
        ((1-(8:ℂ)⁻¹)/2) * c + a^8 * (iteratedDeriv 8 Hq 0 / ((Nat.factorial 8) : ℂ))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 p hp hd hc hunit c δ hδ hs hsq hball g H hg0 hga hg hH0 hHa hH
  have hC : 0<‖c‖ := by
    by_contra! hf
    have hz := le_antisymm hf (norm_nonneg c)
    rw [hz] at hsq
    nlinarith only [hsq,pow_le_pow_left₀ hδ.le hs 2]
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = δ := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = ‖c‖ := ⟨_, rfl⟩
  have hρ : 0<ρ := by rw [hρd]; positivity
  have hρ1 : ρ≤1 := by rw [hρd]; linarith only [hs]
  obtain ⟨u, hud⟩ : ∃ u : ℂ, u = (‖c‖⁻¹:ℝ) • c := ⟨_, rfl⟩
  have hu : ‖u‖=1 := by
    rw [hud, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hC), inv_mul_cancel₀ hC.ne']
  have hcdir : (‖c‖:ℝ) • u=c := by
    rw [hud, smul_smul, mul_inv_cancel₀ hC.ne', one_smul]
  obtain ⟨w, hwd⟩ : ∃ w : ℂ, w = s • u := ⟨_, rfl⟩
  have hw : ⟪w,u⟫_ℝ=s := by
    rw [hwd, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hgeom (z : ℂ) (hz : p.derivative.IsRoot z) :
      ‖c‖ ≤ ⟪p.eval z,u⟫_ℝ ∧ ‖p.eval z-w‖≤ρ := by
    have hball' : ‖p.eval z - ‖c‖ • u‖ ≤ δ := by rw [hcdir]; exact hball z hz
    have hh := (sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hball'
    rw [norm_sub_sq_real, hunit z hz, norm_smul, Real.norm_eq_abs, abs_of_pos hC, hu,
      real_inner_smul_right] at hh
    refine ⟨?_, ?_⟩
    · by_contra! h
      nlinarith only [hh, hsq, mul_pos hC (sub_pos.mpr h)]
    · simpa only [hwd, hsd, hρd, hcdir] using hball z hz
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (ρ:ℂ) (by decide : 0<8)
  have ha₀ : a≠0 := by
    intro h
    rw [h,zero_pow (by decide : 8≠0)] at ha
    exact hρ.ne' (Complex.ofReal_eq_zero.mp ha.symm)
  have han : ‖a‖^8=ρ := by
    rw [←norm_pow,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
  have has := (pow_le_one_iff_of_nonneg (norm_nonneg a) (by decide : 8≠0)).mp (han.le.trans hρ1)
  have ha9 : a^8 ≠ 0 := pow_ne_zero 8 ha₀
  obtain ⟨q, hqd⟩ : ∃ q : ℂ[X], q = C (a^8)⁻¹ * (p - C w).comp (C a * X) := ⟨_, rfl⟩
  have hdsub : (p - C w).natDegree = 8 := natDegree_sub_C.trans hd
  have hdq : q.natDegree=8 := by
    rw [hqd, natDegree_C_mul (inv_ne_zero ha9), natDegree_comp, hdsub, natDegree_C_mul_X a ha₀]
  have hcoef (k : ℕ) : q.coeff k = (a^8)⁻¹ * ((p - C w).coeff k * a^k) := by
    rw [hqd, coeff_C_mul, comp_C_mul_X_coeff]
  have hp9 : p.coeff 8 = 1 := by rw [← hd]; exact hp.coeff_natDegree
  have hq : q.Monic := by
    rw [Monic, leadingCoeff, hdq, hcoef, coeff_sub, coeff_C, if_neg (by decide), sub_zero, hp9,
      one_mul, inv_mul_cancel₀ ha9]
  have hc7 : p.coeff 7 = 0 := by simpa using hc
  have hcq : q.coeff (8-1) = 0 := by
    rw [show 8-1 = 7 from rfl, hcoef, coeff_sub, coeff_C, if_neg (by decide), sub_zero, hc7,
      zero_mul, mul_zero]
  have heval (z : ℂ) : q.eval z=(a^8)⁻¹*(p.eval (a*z)-w) := by
    rw [hqd, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, eval_sub, eval_C]
  have hev (z : ℂ) : q.eval z=(ρ⁻¹:ℝ) • (p.eval (a*z)-w) := by
    rw [heval,ha,Complex.real_smul,Complex.ofReal_inv]
  have hcrit (z : ℂ) (hz : q.derivative.IsRoot z) : p.derivative.IsRoot (a*z) := by
    have h : q.derivative.eval z = (a^8)⁻¹ * (a * p.derivative.eval (a*z)) := by
      rw [hqd, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp,
        derivative_sub, derivative_C, sub_zero, eval_mul, eval_C, eval_mul, eval_comp,
        eval_mul, eval_C, eval_X, derivative_C_mul_X, eval_C]
    rw [IsRoot.def, h] at hz
    rw [IsRoot.def]
    rcases mul_eq_zero.mp hz with h0 | h0
    · exact absurd h0 (inv_ne_zero ha9)
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 ha₀
      · exact h1
  have hcv (z : ℂ) (hz : q.derivative.IsRoot z) : ‖q.eval z‖≤1 := by
    rw [hev,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),←div_eq_inv_mul]
    exact (div_le_one hρ).mpr (hgeom _ (hcrit _ hz)).2
  have hproj (z : ℂ) (hz : q.derivative.IsRoot z) : 0≤⟪q.eval z,u⟫_ℝ := by
    rw [hev,real_inner_smul_left,inner_sub_left,hw]
    calc
      0 = ρ⁻¹*(‖c‖-s) := by rw [hsd, sub_self, mul_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right (hgeom _ (hcrit _ hz)).1 _)
        (inv_nonneg.mpr hρ.le)
  obtain ⟨gq,Hq,hgq0,hgqa,hgq,hHq0,hHq1,hHqa,hHq⟩ := h2 q hq hdq hcv
  have hlow := h1 q hq hdq hcq hcv u hu hproj gq Hq hgq0 hgqa hgq hHq0 hHq1 hHqa hHq
  have he := h3 p q hp hd hdq a w ha₀ has heval g H gq Hq hg0 hga hg hH0 hHa hH
    hgq0 hgqa hgq hHq0 hHqa hHq
  have he' : iteratedDeriv 8 H 0 / ((Nat.factorial 8) : ℂ) =
      (7/16:ℝ) • w+ρ • (iteratedDeriv 8 Hq 0 / ((Nat.factorial 8) : ℂ)) := by
    rw [he,ha,Complex.real_smul,Complex.real_smul]
    push_cast; ring
  have hn := real_inner_le_norm (iteratedDeriv 8 H 0 / ((Nat.factorial 8) : ℂ)) u
  rw [hu,mul_one] at hn
  have hh : ⟪iteratedDeriv 8 H 0 / ((Nat.factorial 8) : ℂ),u⟫_ℝ =
      (7/16)*s+ρ*⟪iteratedDeriv 8 Hq 0 / ((Nat.factorial 8) : ℂ),u⟫_ℝ := by
    rw [he',inner_add_left,real_inner_smul_left,hw,real_inner_smul_left]
  rw [hh] at hn
  have hx := mul_le_mul_of_nonneg_left hlow hρ.le
  have e716 : ((1-(8:ℝ)⁻¹)/2) = 7/16 := by norm_num
  rw [e716]
  rw [hρd] at hx
  rw [hρd, hsd] at hn
  linarith only [hx,hn]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
