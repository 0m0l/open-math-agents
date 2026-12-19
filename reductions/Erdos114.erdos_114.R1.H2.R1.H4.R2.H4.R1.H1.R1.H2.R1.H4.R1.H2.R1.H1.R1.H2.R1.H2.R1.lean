import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Shift the chord disk towards its arc, normalize the shifted polynomial,
and split the ninth exterior coefficient bound into a projection bound for the
normalized polynomial, existence of the exterior data, and the affine
coefficient identity. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Polynomial Complex Metric Set
open scoped InnerProductSpace

/-- Signed projection bound for a normalized centered nonic. -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → q.coeff (9-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
    ∀ u : ℂ, ‖u‖ = 1 →
    (∀ z : ℂ, q.derivative.IsRoot z → -(10/27:ℝ) ≤ ⟪q.eval z, u⟫_ℝ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (g t)^k = 1) →
    H 0 = 1 → deriv H 0 = 0 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
      -(292/243:ℝ) ≤ ⟪iteratedDeriv 9 H 0 / ((Nat.factorial 9) : ℂ), u⟫_ℝ

/-- Existence of the exterior multiplier and the normalized Jacobian root. -/
def H2 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
    ∃ g H : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (g t)^k = 1) ∧
    H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (Metric.ball 0 1) ∧
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t)

/-- Affine change of the ninth exterior coefficient. -/
def H3 : Prop :=
  ∀ p q : ℂ[X], p.Monic → p.natDegree = 9 → q.natDegree = 9 →
    ∀ a c : ℂ, a ≠ 0 → ‖a‖ ≤ 1 → (∀ z : ℂ, q.eval z = (a^9)⁻¹ * (p.eval (a*z) - c)) →
    ∀ g H gq Hq : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      p.coeff k * t^(9-k) * (g t)^k = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    gq 0 = 1 → AnalyticOnNhd ℂ gq (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (gq t)^k = 1) →
    Hq 0 = 1 → AnalyticOnNhd ℂ Hq (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, Hq t ^ 2 = gq t - t * deriv gq t) →
      iteratedDeriv 9 H 0 / ((Nat.factorial 9) : ℂ) =
        ((1-(9:ℂ)⁻¹)/2) * c + a^9 * (iteratedDeriv 9 Hq 0 / ((Nat.factorial 9) : ℂ))

private lemma shifted_chord (u v : ℂ) (C δ : ℝ) (hu : ‖u‖=1)
    (hv : ‖v‖=1) (hC : 0<C) (hδ : 0<δ) (hsq : C^2+δ^2=1)
    (hball : ‖v-C • u‖≤δ) :
    C ≤ ⟪v,u⟫_ℝ ∧ ‖v-(C+(2/5)*δ) • u‖ ≤ (27/25)*δ := by
  have hs := (sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hball
  rw [norm_sub_sq_real,hv,norm_smul,Real.norm_eq_abs,abs_of_pos hC,hu,
    real_inner_smul_right] at hs
  have hproj : C ≤ ⟪v,u⟫_ℝ := by
    by_contra! h
    nlinarith only [hs,hsq,mul_pos hC (sub_pos.mpr h)]
  refine ⟨hproj,?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,hv,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hu,
    real_inner_smul_right]
  nlinarith only [hs, mul_nonneg hδ.le (sub_nonneg.mpr hproj),sq_nonneg δ]

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 p hp hd hc hunit c δ hδ hs hsq hball g H hg0 hga hg hH0 hHa hH
  have hC : 0<‖c‖ := by
    by_contra! hf
    have hz := le_antisymm hf (norm_nonneg c)
    rw [hz] at hsq
    nlinarith only [hsq,pow_le_pow_left₀ hδ.le hs 2]
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = 27/25*δ := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = ‖c‖+2/5*δ := ⟨_, rfl⟩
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
    have h := shifted_chord u (p.eval z) ‖c‖ δ hu (hunit z hz) hC hδ hsq
      (by rw [hcdir]; exact hball z hz)
    rw [hwd, hsd, hρd]
    exact h
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (ρ:ℂ) (by decide : 0<9)
  have ha₀ : a≠0 := by
    intro h
    rw [h,zero_pow (by decide : 9≠0)] at ha
    exact hρ.ne' (Complex.ofReal_eq_zero.mp ha.symm)
  have han : ‖a‖^9=ρ := by
    rw [←norm_pow,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
  have has := (pow_le_one_iff_of_nonneg (norm_nonneg a) (by decide : 9≠0)).mp (han.le.trans hρ1)
  have ha9 : a^9 ≠ 0 := pow_ne_zero 9 ha₀
  obtain ⟨q, hqd⟩ : ∃ q : ℂ[X], q = C (a^9)⁻¹ * (p - C w).comp (C a * X) := ⟨_, rfl⟩
  have hdsub : (p - C w).natDegree = 9 := natDegree_sub_C.trans hd
  have hdq : q.natDegree=9 := by
    rw [hqd, natDegree_C_mul (inv_ne_zero ha9), natDegree_comp, hdsub, natDegree_C_mul_X a ha₀]
  have hcoef (k : ℕ) : q.coeff k = (a^9)⁻¹ * ((p - C w).coeff k * a^k) := by
    rw [hqd, coeff_C_mul, comp_C_mul_X_coeff]
  have hp9 : p.coeff 9 = 1 := by rw [← hd]; exact hp.coeff_natDegree
  have hq : q.Monic := by
    rw [Monic, leadingCoeff, hdq, hcoef, coeff_sub, coeff_C, if_neg (by decide), sub_zero, hp9,
      one_mul, inv_mul_cancel₀ ha9]
  have hc8 : p.coeff 8 = 0 := by simpa using hc
  have hcq : q.coeff (9-1) = 0 := by
    rw [show 9-1 = 8 from rfl, hcoef, coeff_sub, coeff_C, if_neg (by decide), sub_zero, hc8,
      zero_mul, mul_zero]
  have heval (z : ℂ) : q.eval z=(a^9)⁻¹*(p.eval (a*z)-w) := by
    rw [hqd, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, eval_sub, eval_C]
  have hev (z : ℂ) : q.eval z=(ρ⁻¹:ℝ) • (p.eval (a*z)-w) := by
    rw [heval,ha,Complex.real_smul,Complex.ofReal_inv]
  have hcrit (z : ℂ) (hz : q.derivative.IsRoot z) : p.derivative.IsRoot (a*z) := by
    have h : q.derivative.eval z = (a^9)⁻¹ * (a * p.derivative.eval (a*z)) := by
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
  have hproj (z : ℂ) (hz : q.derivative.IsRoot z) : -(10/27:ℝ)≤⟪q.eval z,u⟫_ℝ := by
    rw [hev,real_inner_smul_left,inner_sub_left,hw]
    calc
      -(10/27:ℝ) = ρ⁻¹*(‖c‖-s) := by rw [hρd, hsd]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right (hgeom _ (hcrit _ hz)).1 _)
        (inv_nonneg.mpr hρ.le)
  obtain ⟨gq,Hq,hgq0,hgqa,hgq,hHq0,hHq1,hHqa,hHq⟩ := h2 q hq hdq hcv
  have hlow := h1 q hq hdq hcq hcv u hu hproj gq Hq hgq0 hgqa hgq hHq0 hHq1 hHqa hHq
  have he := h3 p q hp hd hdq a w ha₀ has heval g H gq Hq hg0 hga hg hH0 hHa hH
    hgq0 hgqa hgq hHq0 hHqa hHq
  have he' : iteratedDeriv 9 H 0 / ((Nat.factorial 9) : ℂ) =
      (4/9:ℝ) • w+ρ • (iteratedDeriv 9 Hq 0 / ((Nat.factorial 9) : ℂ)) := by
    rw [he,ha,Complex.real_smul,Complex.real_smul]
    push_cast; ring
  have hn := real_inner_le_norm (iteratedDeriv 9 H 0 / ((Nat.factorial 9) : ℂ)) u
  rw [hu,mul_one] at hn
  have hh : ⟪iteratedDeriv 9 H 0 / ((Nat.factorial 9) : ℂ),u⟫_ℝ =
      (4/9)*s+ρ*⟪iteratedDeriv 9 Hq 0 / ((Nat.factorial 9) : ℂ),u⟫_ℝ := by
    rw [he',inner_add_left,real_inner_smul_left,hw,real_inner_smul_left]
  rw [hh] at hn
  have hx := mul_le_mul_of_nonneg_left hlow hρ.le
  have e49 : ((1-(9:ℝ)⁻¹)/2) = 4/9 := by norm_num
  rw [e49]
  rw [hρd] at hx
  rw [hρd, hsd] at hn
  linarith only [hx,hn]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
