import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Composed from the merged reduction and its child proofs.

/-! Normalize the chord disk and use a signed projection of the eighth exterior coefficient. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Polynomial Complex Metric Set
open scoped InnerProductSpace

/- Signed projection bound for a normalized centered octic. -/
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

/- Existence of the exterior multiplier and the normalized Jacobian root. -/
def H2 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 8 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
    ∃ g H : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (8+1),
      q.coeff k * t^(8-k) * (g t)^k = 1) ∧
    H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (Metric.ball 0 1) ∧
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t)

/- Affine change of the eighth exterior coefficient. -/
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

namespace Child0

namespace Erdos114H4R2H3ArcH1

noncomputable section

open Complex Polynomial Real Metric Set Finset Filter MeasureTheory
open scoped Topology BigOperators ENNReal ComplexConjugate InnerProductSpace

private def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree - 1) = 0
private def IsCriticalPoint (p : ℂ[X]) (z : ℂ) : Prop := p.derivative.eval z = 0
private theorem reverse_eval_zero (p : ℂ[X]) (hp : p.Monic) : p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hp.leadingCoeff]

private theorem reverse_eval_inverse (p : ℂ[X]) (t : ℂ) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let : Invertible t⁻¹ := invertibleOfNonzero (inv_ne_zero ht)
  simpa using p.eval₂_reverse_mul_pow (RingHom.id ℂ) t⁻¹

private theorem fiber_polynomial_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    p - C w ≠ 0 := by
  intro h
  have hd := congrArg Polynomial.natDegree h
  rw [natDegree_sub_C, natDegree_zero] at hd
  omega

section
open MvPolynomial

theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, MvPolynomial.eval_X, hsum] using! HasDerivAt.mul hP (hf j)

def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P

theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H

end

/- In reciprocal exterior coordinates the equation p(f(w))=w^n is
the nonsingular polynomial equation H(t,y)=1, with t=1/w and y=t*f(w). -/
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j

theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]

theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]

theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)

theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]

theorem iteratedDeriv_id_mul_deriv_zero (n : ℕ)
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun t : ℂ => t * deriv f t) 0 =
      (n : ℂ) * iteratedDeriv n f 0 := by
  by_cases hn : n = 0
  · subst n; simp
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.deriv.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · simp only [iteratedDeriv_fun_id_zero, ite_true, mul_one, Nat.choose_one_right]
    rw [← iteratedDeriv_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  · intro i hi hi1
    simp only [iteratedDeriv_fun_id_zero, if_neg hi1, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

def analyticTaylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem analyticTaylorSeries_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem analyticTaylorSeries_coeff_zero (f : ℂ → ℂ) :
    PowerSeries.coeff 0 (analyticTaylorSeries f) = f 0 := by simp

theorem analyticTaylorSeries_congr (f g : ℂ → ℂ) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    analyticTaylorSeries f = analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, he.iteratedDeriv_eq n]

@[simp] theorem analyticTaylorSeries_const (c : ℂ) :
    analyticTaylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [analyticTaylorSeries_coeff, iteratedDeriv_const, hn, PowerSeries.coeff_C]

@[simp] theorem analyticTaylorSeries_id :
    analyticTaylorSeries (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n; norm_num
  · simp [hn]

theorem analyticTaylorSeries_add (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t + g t) = analyticTaylorSeries f + analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_add,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem analyticTaylorSeries_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t - g t) = analyticTaylorSeries f - analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem analyticTaylorSeries_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t * g t) = analyticTaylorSeries f * analyticTaylorSeries g := by
  ext n
  rw [analyticTaylorSeries_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [analyticTaylorSeries_coeff]
  rw [Nat.cast_choose ℂ (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

theorem analyticTaylorSeries_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticTaylorSeries (fun t => f t ^ k) = analyticTaylorSeries f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [analyticTaylorSeries_mul (fun t => f t ^ k) f hk hf, ih]

theorem analyticTaylorSeries_id_mul_deriv (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries (fun t => t * deriv f t)) =
      (n : ℂ) * PowerSeries.coeff n (analyticTaylorSeries f) := by
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_id_mul_deriv_zero n f hf]
  ring

theorem polar_symm_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r,θ)=circleMap 0 r θ := by
  apply Complex.ext <;> simp [Complex.polarCoord_symm_apply,circleMap_zero_re,circleMap_zero_im,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]

theorem integrable_polar_transform (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Set.Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hpolar : Measurable (fun x : ℝ × ℝ => Complex.polarCoord.symm x) := by
    simp only [Complex.polarCoord_symm_apply]
    fun_prop
  refine ⟨(measurable_fst.mul (hm.comp hpolar)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he := Complex.lintegral_comp_polarCoord_symm (fun z => ENNReal.ofReal ‖f z‖)
  have hnorm :
      (∫⁻ x : ℝ × ℝ in Set.Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ‖x.1*f (Complex.polarCoord.symm x)‖)=
      ∫⁻ z : ℂ, ENNReal.ofReal ‖f z‖ := by
    rw [← he,polarCoord_target]
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro x hx
    change ENNReal.ofReal |x.1*f (Complex.polarCoord.symm x)| =
      ENNReal.ofReal x.1 * ENNReal.ofReal |f (Complex.polarCoord.symm x)|
    rw [abs_mul,abs_of_pos hx.1,ENNReal.ofReal_mul hx.1.le]
  rw [hnorm]
  exact (hasFiniteIntegral_iff_norm f).mp hi.hasFiniteIntegral

theorem integral_polar_angle_eq_circleAverage (f : ℂ → ℝ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, f (Complex.polarCoord.symm (r,θ))) =
      2*Real.pi*circleAverage f 0 r := by
  simp_rw [polar_symm_circleMap]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have he := ((periodic_circleMap 0 r).comp f).intervalIntegral_add_eq (-Real.pi) 0
  have hπ : -Real.pi+2*Real.pi=Real.pi := by ring
  simp only [hπ,zero_add,Function.comp_def] at he
  rw [he,circleAverage,smul_eq_mul]
  field_simp

theorem integral_complex_circleAverage (f : ℂ → ℝ) (hm : Measurable f) (hi : Integrable f) :
    (∫ z : ℂ, f z) = ∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage f 0 r := by
  have ht := integrable_polar_transform f hm hi
  rw [← Complex.integral_comp_polarCoord_symm f,polarCoord_target]
  simp only [smul_eq_mul]
  have ht' : IntegrableOn (fun x : ℝ × ℝ => x.1*f (Complex.polarCoord.symm x))
      (Set.Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using ht
  have hprod := setIntegral_prod _ ht'
  simp only [← Measure.volume_eq_prod] at hprod
  rw [hprod]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change (∫ θ in Ioo (-Real.pi) Real.pi, r*f (Complex.polarCoord.symm (r,θ))) = _
  rw [integral_const_mul,integral_polar_angle_eq_circleAverage]
  ring

theorem circleAverage_norm_indicator (f : ℂ → ℝ) (S : Set ℝ) (r : ℝ) (hr : 0 ≤ r) :
    circleAverage ((fun z : ℂ => ‖z‖) ⁻¹' S |>.indicator f) 0 r =
      S.indicator (fun t => circleAverage f 0 t) r := by
  classical
  by_cases hrs : r ∈ S
  · rw [Set.indicator_of_mem hrs]
    apply circleAverage_congr_sphere
    intro z hz
    have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
    exact Set.indicator_of_mem (show z ∈ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
  · rw [Set.indicator_of_notMem hrs]
    calc
      _ = circleAverage (fun _ : ℂ => (0:ℝ)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        have hn : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_nonneg hr] using hz
        exact Set.indicator_of_notMem (show z ∉ (fun z : ℂ => ‖z‖) ⁻¹' S by simpa [hn]) f
      _ = 0 := circleAverage_const 0 0 r

theorem integral_annulus_circleAverage (f : ℂ → ℝ) (hm : Measurable f)
    (a b : ℝ) (ha : 0 ≤ a)
    (hi : IntegrableOn f ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b)) :
    (∫ z in (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b, f z)=
      ∫ r in Ioo a b, 2*Real.pi*r*circleAverage f 0 r := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  have hS : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have hind := integral_complex_circleAverage (S.indicator f)
    (hm.indicator hS) (hi.integrable_indicator hS)
  rw [integral_indicator hS] at hind
  rw [hind]
  have he : (∫ r in Ioi (0:ℝ), 2*Real.pi*r*circleAverage (S.indicator f) 0 r)=
      ∫ r in Ioi (0:ℝ), (Ioo a b).indicator
        (fun r => 2*Real.pi*r*circleAverage f 0 r) r := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [show circleAverage (S.indicator f) 0 r=
      (Ioo a b).indicator (fun t => circleAverage f 0 t) r from
        circleAverage_norm_indicator f (Ioo a b) r hr.le]
    by_cases hab : r ∈ Ioo a b <;> simp [Set.indicator,hab]
  rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo]
  have hsub : Ioo a b ⊆ Ioi (0:ℝ) := by intro r hr; exact ha.trans_lt hr.1
  rw [Set.inter_eq_left.mpr hsub]

/- Fourier coefficients on a geometric circle, with normalized angular
measure. The index is initially integral; holomorphy removes the negative
indices in the later coefficient formula. -/
def circleFourierCoeff (f : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (fun θ => f (circleMap 0 r θ)) k

theorem circle_parseval (f : ℂ → ℂ) (r : ℝ)
    (hf : ContinuousOn f (sphere (0 : ℂ) |r|)) :
    HasSum (fun k : ℤ => ‖circleFourierCoeff f r k‖ ^ 2)
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have hc : Continuous (fun θ => f (circleMap 0 r θ)) :=
    hf.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.continuousOn
  have hlp : MemLp (fun θ => f (circleMap 0 r θ)) 2
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    apply MemLp.of_bound hc.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    exact hB θ ⟨hθ.1.le, hθ.2⟩
  simpa only [circleFourierCoeff, Real.circleAverage, sub_zero]
    using hasSum_sq_fourierCoeffOn (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hlp

theorem fourier_two_pi_one (θ : ℝ) :
    fourier 1 (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp
  <;> ring

theorem fourier_two_pi_nat (k : ℕ) (θ : ℝ) :
    fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) = Complex.exp (θ * I) ^ k := by
  induction k with
  | zero => simp [fourier_zero]
  | succ k hk =>
      rw [Nat.cast_add, Nat.cast_one, fourier_add, hk, fourier_two_pi_one, pow_succ]

theorem circleFourierCoeff_nonneg_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k *
      Real.circleAverage (fun z => f z / z ^ k) 0 r := by
  have hphase (θ : ℝ) :
      fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) =
        (r : ℂ) ^ k / (circleMap 0 r θ) ^ k := by
    rw [fourier_neg, fourier_two_pi_nat, map_pow, ← Complex.exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, circleMap, zero_add, smul_eq_mul]
    rw [mul_pow, mul_neg, Complex.exp_neg, inv_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r k =
        Real.circleAverage (fun z => ((r : ℂ) ^ k / z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = (r : ℂ) ^ k * Real.circleAverage (fun z => f z / z ^ k) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring

theorem circle_cauchy_coefficient (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    Real.circleAverage (fun z => f z / z ^ k) 0 r =
      iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [Real.circleAverage_eq_circleIntegral hr.ne']
  have he : (∮ z in C(0, r), (z - 0)⁻¹ • (f z / z ^ k)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • f z := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz0 : z ≠ 0 := ne_of_mem_sphere hz hr.ne'
    simp only [sub_zero, smul_eq_mul, pow_succ]
    field_simp
  rw [he, hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul hr k]
  simp only [smul_eq_mul]
  field_simp

theorem circleFourierCoeff_eq_taylor (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) :
    circleFourierCoeff f r k = (r : ℂ) ^ k * (iteratedDeriv k f 0 / (k.factorial : ℂ)) := by
  rw [circleFourierCoeff_nonneg_formula f r hr.ne', circle_cauchy_coefficient f r hr hf]

theorem circleFourierCoeff_negative_formula (f : ℂ → ℂ) (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    circleFourierCoeff f r (-(k : ℤ)) = ((r : ℂ) ^ k)⁻¹ *
      Real.circleAverage (fun z => z ^ k * f z) 0 r := by
  have hphase (θ : ℝ) :
      fourier (k : ℤ) (θ : AddCircle (2 * Real.pi)) =
        ((r : ℂ) ^ k)⁻¹ * (circleMap 0 r θ) ^ k := by
    rw [fourier_two_pi_nat]
    simp only [circleMap, zero_add, mul_pow]
    field_simp [hr]
  calc
    circleFourierCoeff f r (-(k : ℤ)) =
        Real.circleAverage (fun z => (((r : ℂ) ^ k)⁻¹ * z ^ k) * f z) 0 r := by
      rw [circleFourierCoeff, fourierCoeffOn_eq_integral, Real.circleAverage]
      simp only [sub_zero, one_div, smul_eq_mul, neg_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro θ _
      simpa only [fourier_coe_apply, sub_zero] using
        congrArg (fun u : ℂ => u * f (circleMap 0 r θ)) (hphase θ)
    _ = ((r : ℂ) ^ k)⁻¹ * Real.circleAverage (fun z => z ^ k * f z) 0 r := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      apply Real.circleAverage_congr_sphere
      intro z _
      simp only [smul_eq_mul]
      ring

theorem circleFourierCoeff_negative_eq_zero (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) (k : ℕ) (hk : 0 < k) :
    circleFourierCoeff f r (-(k : ℤ)) = 0 := by
  rw [circleFourierCoeff_negative_formula f r hr.ne']
  have hpoly : AnalyticOnNhd ℂ (fun z => z ^ k * f z) (closedBall (0 : ℂ) r) :=
    (analyticOnNhd_id.pow k).mul hf
  have H : Real.circleAverage (fun z => z ^ k * f z) 0 r = 0 := by
    have H := circleAverage_of_differentiable_on_off_countable
      (f := fun z => z ^ k * f z) (c := (0 : ℂ)) (R := r)
      (s := (∅ : Set ℂ)) countable_empty
      (by simpa only [abs_of_pos hr] using hpoly.continuousOn)
      (by intro z hz; exact (hpoly z (ball_subset_closedBall (by simpa only [abs_of_pos hr] using hz.1))).differentiableAt)
    simpa only [zero_pow hk.ne', zero_mul] using H
  rw [H, mul_zero]

/- Parseval for an analytic function, with the actual Taylor
coefficients at zero and the correct powers of the circle radius. -/
theorem analytic_circle_parseval (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r)) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  have H := (circle_parseval f r (by
    rw [abs_of_pos hr]
    exact hf.continuousOn.mono sphere_subset_closedBall)).nat_add_neg_add_one
  apply H.congr
  intro S
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by norm_cast,
    circleFourierCoeff_negative_eq_zero f r hr hf (k + 1) (by omega),
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    circleFourierCoeff_eq_taylor f r hr hf, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  rw [← pow_mul]
  ring

theorem complex_real_derivative_det (d : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = ‖d‖^2 := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

theorem implicit_root_hasDerivAt (P : MvPolynomial (Fin 2) ℂ) (g : ℂ → ℂ)
    (b z : ℂ) (hg : AnalyticAt ℂ g z)
    (heq : ∀ᶠ t in 𝓝 z, bivariateEval P t (g t) = b)
    (hne : bivariateEval (MvPolynomial.pderiv 1 P) z (g z) ≠ 0) :
    HasDerivAt g (-bivariateEval (MvPolynomial.pderiv 0 P) z (g z) *
      (bivariateEval (MvPolynomial.pderiv 1 P) z (g z))⁻¹) z := by
  have hd := bivariateEval_hasDerivAt P (fun t => t) g 1 (deriv g z) z
    (hasDerivAt_id z) hg.differentiableAt.hasDerivAt
  have hz := (hasDerivAt_const z b).congr_of_eventuallyEq heq
  have H := hd.unique hz
  simp only [mul_one] at H
  have hder : deriv g z = -bivariateEval (MvPolynomial.pderiv 0 P) z (g z) *
      (bivariateEval (MvPolynomial.pderiv 1 P) z (g z))⁻¹ := by
    apply (mul_right_cancel₀ hne)
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    linear_combination H
  rw [← hder]
  exact hg.differentiableAt.hasDerivAt

section GlobalBranchSection
noncomputable def Hpoly (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * v ^ k

noncomputable def Hpoly_u (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * ((n - k : ℕ) : ℂ) * u ^ (n - k - 1) * v ^ k

noncomputable def Hpoly_v (n : ℕ) (G : ℂ[X]) (u v : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), G.coeff k * u ^ (n - k) * ((k : ℂ) * v ^ (k - 1))

lemma Hpoly_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly n G 0 v = v ^ n := by
  unfold Hpoly
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_v_zero {n : ℕ} {G : ℂ[X]} (hGm : G.Monic) (hGd : G.natDegree = n) (v : ℂ) :
    Hpoly_v n G 0 v = (n : ℂ) * v ^ (n - 1) := by
  unfold Hpoly_v
  rw [Finset.sum_eq_single n]
  · have hc : G.coeff n = 1 := by rw [← hGd]; exact hGm.leadingCoeff
    simp [hc]
  · intro k hk hne
    have hlt : k < n := by
      have := Finset.mem_range.mp hk
      omega
    have hpos : 0 < n - k := by omega
    rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma Hpoly_eq_mul_eval {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly n G u v = u ^ n * G.eval (v / u) := by
  unfold Hpoly
  rw [Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [div_pow]
  have hpow : u ^ n = u ^ (n - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
  have huk : u ^ k ≠ 0 := pow_ne_zero k hu
  rw [hpow]
  field_simp [huk]

lemma eval_derivative_eq_sum {n : ℕ} {G : ℂ[X]} (hGd : G.natDegree = n) (x : ℂ) :
    G.derivative.eval x = ∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1)) := by
  have h1 : HasDerivAt (fun z : ℂ => G.eval z) (G.derivative.eval x) x := G.hasDerivAt x
  have h2 : HasDerivAt (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k)
      (∑ k ∈ Finset.range (n + 1), G.coeff k * ((k : ℂ) * x ^ (k - 1))) x :=
    HasDerivAt.fun_sum (u := Finset.range (n + 1))
      (A := fun k z => G.coeff k * z ^ k)
      (A' := fun k => G.coeff k * ((k : ℂ) * x ^ (k - 1)))
      (fun k _ => (hasDerivAt_pow k x).const_mul (G.coeff k))
  have heq : (fun z : ℂ => G.eval z) = (fun z : ℂ => ∑ k ∈ Finset.range (n + 1), G.coeff k * z ^ k) := by
    ext z
    exact Polynomial.eval_eq_sum_range' (by omega : G.natDegree < n + 1) z
  rw [heq] at h1
  exact h1.unique h2

lemma Hpoly_v_eq_mul_deriv {n : ℕ} (hn : 1 ≤ n) {G : ℂ[X]} (hGd : G.natDegree = n)
    {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    Hpoly_v n G u v = u ^ (n - 1) * G.derivative.eval (v / u) := by
  unfold Hpoly_v
  rw [eval_derivative_eq_sum hGd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · rw [div_pow]
    have hpow : u ^ (n - 1) = u ^ (n - k) * u ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have huk : u ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hu
    rw [hpow]
    field_simp [huk]

lemma Hpoly_v_ne_zero_of_eq_one {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hH : Hpoly n G u v = 1) :
    Hpoly_v n G u v ≠ 0 := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [Hpoly_zero hGm hGd] at hH
    rw [Hpoly_v_zero hGm hGd]
    have hv0 : v ≠ 0 := by
      intro hv
      rw [hv, zero_pow (by omega)] at hH
      exact zero_ne_one hH
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hv0)
  · rw [Hpoly_eq_mul_eval hGd hu0] at hH
    rw [Hpoly_v_eq_mul_deriv (by omega) hGd hu0]
    refine mul_ne_zero (pow_ne_zero _ hu0) ?_
    intro hroot
    have hle : ‖G.eval (v / u)‖ ≤ 1 := hGcrit (v / u) hroot
    have hu_lt : ‖u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hnorm := congr_arg norm hH
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow_lt : ‖u‖ ^ n < 1 := pow_lt_one₀ hu_pos.le hu_lt (by omega)
    have hprod_lt : ‖u‖ ^ n * ‖G.eval (v / u)‖ < 1 := by
      calc ‖u‖ ^ n * ‖G.eval (v / u)‖ ≤ ‖u‖ ^ n * 1 :=
            mul_le_mul_of_nonneg_left hle (pow_nonneg hu_pos.le n)
        _ = ‖u‖ ^ n := mul_one _
        _ < 1 := hpow_lt
    linarith

lemma hasStrictFDerivAt_Hpoly (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => Hpoly n G p.1 p.2)
      (Hpoly_u n G u₀ v₀ • ContinuousLinearMap.fst ℂ ℂ ℂ +
        Hpoly_v n G u₀ v₀ • ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasStrictFDerivAt (fun p : ℂ × ℂ => G.coeff k * p.1 ^ (n - k) * p.2 ^ k)
        ((G.coeff k * ((n - k : ℕ) : ℂ) * u₀ ^ (n - k - 1) * v₀ ^ k) •
            ContinuousLinearMap.fst ℂ ℂ ℂ +
          (G.coeff k * u₀ ^ (n - k) * ((k : ℂ) * v₀ ^ (k - 1))) •
            ContinuousLinearMap.snd ℂ ℂ ℂ) (u₀, v₀) := by
    intro k _
    have h1 := (hasStrictDerivAt_pow (n - k) u₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h2 := (hasStrictDerivAt_pow k v₀).comp_hasStrictFDerivAt (u₀, v₀)
      (hasStrictFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀)))
    have h1c := h1.const_mul (G.coeff k)
    have hmul := h1c.mul h2
    refine hmul.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨du, dv⟩
    simp only [FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring
  have hsum := HasStrictFDerivAt.fun_sum hterm
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  simp only [FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Hpoly_u, Hpoly_v,
    Finset.sum_add_distrib, Finset.sum_mul]

/- Invertible lower-triangular linear map (du, dv) ↦ (du, a * du + b * dv) when b ≠ 0. -/
noncomputable def lowerTriCLE (a b : ℂ) (hb : b ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toFun p := (p.1, a * p.1 + b * p.2)
  invFun p := (p.1, b⁻¹ * (p.2 - a * p.1))
  map_add' p q := by
    ext
    · simp
    · simp; ring
  map_smul' c p := by
    ext
    · simp
    · simp; ring
  left_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  right_inv p := by
    ext
    · rfl
    · dsimp; field_simp [hb]; ring
  continuous_toFun :=
    continuous_fst.prodMk ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_const.mul (continuous_snd.sub (continuous_const.mul continuous_fst)))

/- Invertible scalar multiplication CLE on ℂ. -/
lemma hasStrictFDerivAt_Phi (n : ℕ) (G : ℂ[X]) (u₀ v₀ : ℂ) (hb : Hpoly_v n G u₀ v₀ ≠ 0) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => (p.1, Hpoly n G p.1 p.2))
      ((lowerTriCLE (Hpoly_u n G u₀ v₀) (Hpoly_v n G u₀ v₀) hb : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
      (u₀, v₀) := by
  have h := (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (u₀, v₀))).prodMk
    (hasStrictFDerivAt_Hpoly n G u₀ v₀)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨du, dv⟩
  ext <;> simp [lowerTriCLE]

/- Local implicit function theorem for H(u, v) = 1 at any (u₀, v₀) with u₀ ∈ ball 0 1. -/
lemma exists_local_implicit {n : ℕ} (hn : 2 ≤ n) {G : ℂ[X]}
    (hGm : G.Monic) (hGd : G.natDegree = n)
    (hGcrit : ∀ x : ℂ, G.derivative.IsRoot x → ‖G.eval x‖ ≤ 1)
    {u₀ v₀ : ℂ} (hu₀ : u₀ ∈ ball (0 : ℂ) 1) (hH₀ : Hpoly n G u₀ v₀ = 1) :
    ∃ (δ ε : ℝ) (ψ : ℂ → ℂ),
      0 < δ ∧ 0 < ε ∧ ball u₀ δ ⊆ ball (0 : ℂ) 1 ∧
      ψ u₀ = v₀ ∧
      DifferentiableOn ℂ ψ (ball u₀ δ) ∧
      (∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1) ∧
      (∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ ε, Hpoly n G u v = 1 → v = ψ u) := by
  have hb : Hpoly_v n G u₀ v₀ ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hu₀ hH₀
  let Φ : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, Hpoly n G p.1 p.2)
  have hΦ := hasStrictFDerivAt_Phi n G u₀ v₀ hb
  let e := hΦ.toOpenPartialHomeomorph Φ
  have hsrc : (u₀, v₀) ∈ e.source := hΦ.mem_toOpenPartialHomeomorph_source
  have htgt : (u₀, (1 : ℂ)) ∈ e.target := by
    have h1 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
    rw [← h1]
    exact e.map_source hsrc
  have hsrc_open : IsOpen e.source := e.open_source
  rw [Metric.isOpen_iff] at hsrc_open
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hsrc_open (u₀, v₀) hsrc
  have htgt_open : IsOpen e.target := e.open_target
  rw [Metric.isOpen_iff] at htgt_open
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := htgt_open (u₀, (1 : ℂ)) htgt
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.isOpen_iff.mp isOpen_ball u₀ hu₀
  let δ := min (min r₁ r₂) r₃
  have hδ_pos : 0 < δ := lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos
  have hδ_sub : ball u₀ δ ⊆ ball (0 : ℂ) 1 :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₃_sub
  let ψ : ℂ → ℂ := fun u => (e.symm (u, (1 : ℂ))).2
  have hmem_tgt : ∀ u ∈ ball u₀ δ, (u, (1 : ℂ)) ∈ e.target := by
    intro u hu
    apply hr₂_sub
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    have h1 : dist u u₀ < δ := Metric.mem_ball.mp hu
    exact max_lt (lt_of_lt_of_le h1 (le_trans (min_le_left _ _) (min_le_right _ _))) hr₂_pos
  have hsymm_eq : ∀ u ∈ ball u₀ δ, e.symm (u, (1 : ℂ)) = (u, ψ u) := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    have hfst : (e.symm (u, (1 : ℂ))).1 = u := congr_arg Prod.fst hri
    exact Prod.ext hfst rfl
  have hH_eq : ∀ u ∈ ball u₀ δ, Hpoly n G u (ψ u) = 1 := by
    intro u hu
    have hri : Φ (e.symm (u, (1 : ℂ))) = (u, (1 : ℂ)) := e.right_inv (hmem_tgt u hu)
    rw [hsymm_eq u hu] at hri
    exact congr_arg Prod.snd hri
  have hψ₀ : ψ u₀ = v₀ := by
    have h1 : e.symm (u₀, (1 : ℂ)) = (u₀, v₀) := by
      have h2 : Φ (u₀, v₀) = (u₀, 1) := Prod.ext rfl hH₀
      rw [← h2]
      exact e.left_inv hsrc
    exact congr_arg Prod.snd h1
  have hdiff : DifferentiableOn ℂ ψ (ball u₀ δ) := by
    intro u hu
    have hbu : u ∈ ball (0 : ℂ) 1 := hδ_sub hu
    have hbu_H : Hpoly n G u (ψ u) = 1 := hH_eq u hu
    have hbu_v : Hpoly_v n G u (ψ u) ≠ 0 := Hpoly_v_ne_zero_of_eq_one hn hGm hGd hGcrit hbu hbu_H
    have hΦu := hasStrictFDerivAt_Phi n G u (ψ u) hbu_v
    have hinv_fderiv : HasFDerivAt e.symm
        ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v).symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
        (u, (1 : ℂ)) := by
      have hcont : ContinuousAt e.symm (u, (1 : ℂ)) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hmem_tgt u hu))
      have hleft : ∀ᶠ y in nhds (u, (1 : ℂ)), Φ (e.symm y) = y := by
        filter_upwards [e.open_target.mem_nhds (hmem_tgt u hu)] with y hy
        exact e.right_inv hy
      have hΦu' : HasFDerivAt Φ
          ((lowerTriCLE (Hpoly_u n G u (ψ u)) (Hpoly_v n G u (ψ u)) hbu_v : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)))
          (e.symm (u, (1 : ℂ))) := by
        rw [hsymm_eq u hu]
        exact hΦu.hasFDerivAt
      exact hΦu'.of_local_left_inverse hcont hleft
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => (e.symm (w, (1 : ℂ))).2) u := by
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w, (1 : ℂ))) u :=
        differentiableAt_id.prodMk (differentiableAt_const (1 : ℂ))
      have h2 : DifferentiableAt ℂ e.symm (u, (1 : ℂ)) := hinv_fderiv.differentiableAt
      exact (differentiableAt_snd (𝕜 := ℂ)).comp u (h2.comp u h1)
    exact hcomp.differentiableWithinAt
  have huniq : ∀ u ∈ ball u₀ δ, ∀ v ∈ ball v₀ r₁, Hpoly n G u v = 1 → v = ψ u := by
    intro u hu v hv hHuv
    have huv_src : (u, v) ∈ e.source := by
      apply hr₁_sub
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt
        (lt_of_lt_of_le (Metric.mem_ball.mp hu) (le_trans (min_le_left _ _) (min_le_left _ _)))
        (Metric.mem_ball.mp hv)
    have h1 : e.symm (u, (1 : ℂ)) = (u, v) := by
      have h2 : Φ (u, v) = (u, 1) := Prod.ext rfl hHuv
      rw [← h2]
      exact e.left_inv huv_src
    exact (congr_arg Prod.snd h1).symm
  exact ⟨δ, r₁, ψ, hδ_pos, hr₁_pos, hδ_sub, hψ₀, hdiff, hH_eq, huniq⟩

/- Uniqueness of continuous solutions of H(u, φ u) = 1 on any connected open subset of ball 0 1. -/
end GlobalBranchSection

section PowerSeriesAndSqrt

/- Power series expansion on the open unit disk for any holomorphic function on ball 0 1. -/

theorem Hpoly_eq_bivariateEval (p : ℂ[X]) (t y : ℂ) :
    Hpoly p.natDegree p t y = bivariateEval (homogenizedPolynomial p) t y := by
  unfold Hpoly homogenizedPolynomial bivariateEval
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  symm
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (p.le_natDegree_of_mem_supp j hj))
  · intro j _ hj
    have hz : p.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
    simp [hz]

def inverseFromMultiplier (g : ℂ → ℂ) (w : ℂ) : ℂ := w * g w⁻¹

theorem inverseFromMultiplier_power (p : ℂ[X]) (g : ℂ → ℂ)
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (w : ℂ) (hw : 1 < ‖w‖) : p.eval (inverseFromMultiplier g w) = w ^ p.natDegree := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have H := hg w⁻¹ ht
  rw [homogenizedPolynomial_eval_nonzero p w⁻¹ (g w⁻¹) (inv_ne_zero hw0)] at H
  simp only [div_inv_eq_mul, inv_pow] at H
  have H' := ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hw0)).mp H).symm
  simpa only [inverseFromMultiplier, mul_comm] using H'

theorem inverseFromMultiplier_injOn (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    InjOn (inverseFromMultiplier g) {w : ℂ | 1 < ‖w‖} := by
  intro w hw v hv heq
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hv0 : v ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hv)
  have hpw := inverseFromMultiplier_power p g hg w hw
  have hpv := inverseFromMultiplier_power p g hg v hv
  have hpowers : v ^ p.natDegree = w ^ p.natDegree := by rw [← hpv, ← hpw, heq]
  set ω : ℂ := v / w
  have hω : ω ^ p.natDegree = 1 := by
    rw [div_pow, hpowers, div_self (pow_ne_zero _ hw0)]
  have hω_norm : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
  have ht₀ : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  let h₂ : ℂ → ℂ := fun t => ω * g (t / ω)
  have hh₂_ball : ∀ t ∈ ball (0 : ℂ) 1, t / ω ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball, dist_zero_right] at ht ⊢
    rw [norm_div, hω_norm, div_one]
    exact ht
  have hh₂_an : AnalyticOnNhd ℂ h₂ (ball (0 : ℂ) 1) := by
    intro t ht
    have htdiv : AnalyticAt ℂ (fun z : ℂ => z / ω) t := analyticAt_id.div analyticAt_const hω0
    exact analyticAt_const.mul ((hga _ (hh₂_ball t ht)).comp (f := fun z : ℂ => z / ω) (x := t) htdiv)
  have hh₂_H : ∀ t ∈ ball (0 : ℂ) 1, Hpoly p.natDegree p t (h₂ t) = 1 := by
    intro t ht
    rw [Hpoly_eq_bivariateEval]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [h₂, zero_div, hg0, mul_one, homogenizedPolynomial_eval_zero p hp, hω]
    · rw [homogenizedPolynomial_eval_nonzero p t (h₂ t) ht0]
      have hg_tw := hg (t / ω) (hh₂_ball t ht)
      rw [homogenizedPolynomial_eval_nonzero p (t / ω) (g (t / ω)) (div_ne_zero ht0 hω0)] at hg_tw
      have harg : h₂ t / t = g (t / ω) / (t / ω) := by
        dsimp only [h₂]; field_simp [ht0, hω0]
      have hpow : t ^ p.natDegree = (t / ω) ^ p.natDegree := by
        rw [div_pow, hω, div_one]
      rw [harg, hpow]
      exact hg_tw
  have hg_H : ∀ t ∈ ball (0 : ℂ) 1, Hpoly p.natDegree p t (g t) = 1 := by
    intro t ht; rw [Hpoly_eq_bivariateEval]; exact hg t ht
  have heq_t₀ : g w⁻¹ = h₂ w⁻¹ := by
    have hi : w⁻¹ / ω = v⁻¹ := by dsimp only [ω]; field_simp [hw0, hv0]
    dsimp only [h₂]
    rw [hi]
    apply mul_left_cancel₀ hw0
    calc w * g w⁻¹ = v * g v⁻¹ := heq
      _ = w * (ω * g v⁻¹) := by dsimp only [ω]; field_simp [hw0]
  obtain ⟨δ, ε, ψ, hδ, hε, hsub, _, _, _, huniq⟩ :=
    exists_local_implicit hn hp rfl (fun x hx => hcv x hx) ht₀ (hg_H w⁻¹ ht₀)
  have hcont_g : ContinuousAt g w⁻¹ := (hga w⁻¹ ht₀).continuousAt
  have hcont_h₂ : ContinuousAt h₂ w⁻¹ := (hh₂_an w⁻¹ ht₀).continuousAt
  have hev : g =ᶠ[𝓝 w⁻¹] h₂ := by
    have hg_near : ∀ᶠ t in 𝓝 w⁻¹, g t ∈ ball (g w⁻¹) ε :=
      hcont_g.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    have hh₂_near : ∀ᶠ t in 𝓝 w⁻¹, h₂ t ∈ ball (g w⁻¹) ε := by
      rw [heq_t₀]
      exact hcont_h₂.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ), hg_near, hh₂_near] with t ht hgt hh₂t
    have ht1 : t ∈ ball (0 : ℂ) 1 := hsub ht
    rw [huniq t ht (g t) hgt (hg_H t ht1), huniq t ht (h₂ t) hh₂t (hh₂_H t ht1)]
  have hall : EqOn g h₂ (ball (0 : ℂ) 1) :=
    hga.eqOn_of_preconnected_of_eventuallyEq hh₂_an (convex_ball (0 : ℂ) 1).isPreconnected ht₀ hev
  have h0 : g 0 = h₂ 0 := hall (mem_ball_self zero_lt_one)
  simp only [h₂, zero_div, hg0, mul_one] at h0
  exact ((div_eq_one_iff_eq hw0).mp h0.symm).symm

end PowerSeriesAndSqrt

/- A normalized inverse near infinity accounts for every point in each
large fiber. There is no omitted-sheet assumption. -/
theorem exterior_inverse_fiber (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hinj : Set.InjOn f {w | R ≤ ‖w‖})
    (hpower : ∀ w, R ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : R ≤ ‖w‖) :
    {z : ℂ | p.eval z = w ^ p.natDegree} =
      (fun u => f (u * w)) '' (nthRootsFinset p.natDegree (1 : ℂ) : Set ℂ) := by
  classical
  let U := nthRootsFinset p.natDegree (1 : ℂ)
  let S := U.image (fun u => f (u * w))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hR.trans_le hw)
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
  have hbound (u : ℂ) (hu : u ∈ U) : R ≤ ‖u * w‖ := by
    simpa [norm_mul, hunit u hu] using hw
  have hcard : S.card = p.natDegree := by
    rw [Finset.card_image_of_injOn]
    · exact (Complex.isPrimitiveRoot_exp p.natDegree hn.ne').card_nthRootsFinset
    · intro u hu v hv heq
      exact mul_right_cancel₀ hw0 (hinj (hbound u hu) (hbound v hv) heq)
  have hroots : (p - C (w ^ p.natDegree)).roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      rw [eval_sub, eval_C, hpower _ (hbound u hu), mul_pow,
        (mem_nthRootsFinset hn 1).mp hu, one_mul, sub_self]
    · rw [natDegree_sub_C, hcard]
    · exact fiber_polynomial_ne_zero p hn _
  ext z
  have hmem : (p.eval z = w ^ p.natDegree) ↔ z ∈ (p - C (w ^ p.natDegree)).roots := by
    rw [mem_roots (fiber_polynomial_ne_zero p hn _)]
    simp only [IsRoot, eval_sub, eval_C, sub_eq_zero]
  change (p.eval z = w ^ p.natDegree) ↔ _
  rw [hmem, hroots]
  simp [S, U]

/- The derivative of the inverse map, expressed in the reciprocal
coordinate, extends holomorphically across the origin. -/
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t

theorem exteriorJacobian_analytic (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (exteriorJacobian g) (ball (0 : ℂ) 1) := by
  intro t ht
  exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)

theorem inverseFromMultiplier_hasDerivAt (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
    HasDerivAt (inverseFromMultiplier g) (exteriorJacobian g w⁻¹) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw0))
  convert! hd using 1
  simp only [exteriorJacobian, Function.comp_apply, one_mul, id_eq]
  field_simp
  ring

theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp

theorem homogenizedPolynomial_eval_one (p : ℂ[X]) (hp : p.Monic) (t : ℂ) :
    bivariateEval (homogenizedPolynomial p) t 1 = p.reverse.eval t := by
  by_cases ht : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp, one_pow, reverse_eval_zero p hp]
  · rw [homogenizedPolynomial_eval_nonzero p t 1 ht, one_div,
      ← reverse_eval_inverse p t ht]
    calc
      t ^ p.natDegree * (p.reverse.eval t * t⁻¹ ^ p.natDegree) =
          p.reverse.eval t * (t ^ p.natDegree * t⁻¹ ^ p.natDegree) := by ring
      _ = p.reverse.eval t := by rw [← mul_pow, mul_inv_cancel₀ ht, one_pow, mul_one]

theorem homogenizedPolynomial_partial_y_origin (p : ℂ[X]) (hp : p.Monic) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) 0 1 = p.natDegree := by
  rw [homogenizedPolynomial_partial_y, scaleRoots_zero, hp.leadingCoeff, one_smul,
    derivative_X_pow]
  simp

theorem homogenizedPolynomial_partial_t_origin (p : ℂ[X]) (hp : p.Monic) :
    bivariateEval (MvPolynomial.pderiv 0 (homogenizedPolynomial p)) 0 1 = p.nextCoeff := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun t : ℂ => t) (fun _ : ℂ => (1 : ℂ)) 1 0 0 (hasDerivAt_id 0) (hasDerivAt_const 0 1)
  simp only [mul_one, mul_zero, add_zero] at H
  have heq : (fun t : ℂ => bivariateEval (homogenizedPolynomial p) t 1) = p.reverse.eval :=
    funext (homogenizedPolynomial_eval_one p hp)
  rw [heq] at H
  have hd := H.unique (p.reverse.hasDerivAt 0)
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at hd
  simpa [coeff_one_reverse] using hd

theorem exterior_multiplier_derivative_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (g : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    HasDerivAt g (-(p.nextCoeff / p.natDegree)) 0 := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have H := implicit_root_hasDerivAt (homogenizedPolynomial p) g 1 0 (hga 0 h0)
    (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hg)
    (by rw [hg0, homogenizedPolynomial_partial_y_origin p hp]
        exact Nat.cast_ne_zero.mpr hn.ne')
  simpa only [hg0, homogenizedPolynomial_partial_t_origin p hp,
    homogenizedPolynomial_partial_y_origin p hp, div_eq_mul_inv, neg_mul] using H

/- The chosen branch has no linear term when p is centered. Thus the
normalization at infinity is f(w)=w+O(1/w), rather than merely f(w)/w→1. -/
theorem exterior_inverse_level_image (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (r : ℝ) (hr : 1 < r) :
    {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} = f '' sphere (0 : ℂ) r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hi : InjOn f {w : ℂ | r ≤ ‖w‖} := hinj.mono (fun _ hw => hr.trans_le hw)
  have hpw : ∀ w, r ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
    fun w hw => hpower w (hr.trans_le hw)
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p.eval z) hn
    have hnorm : ‖w‖ ^ p.natDegree = r ^ p.natDegree := by
      rw [← norm_pow, hw]
      exact hz
    have hwr : ‖w‖ = r := le_antisymm
      (le_of_pow_le_pow_left₀ hn.ne' hr0.le hnorm.le)
      (le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg w) hnorm.ge)
    have hzfiber : z ∈ {z : ℂ | p.eval z = w ^ p.natDegree} := hw.symm
    rw [exterior_inverse_fiber p hn f r hr0 hi hpw w hwr.ge] at hzfiber
    obtain ⟨u, hu, hzu⟩ := hzfiber
    have hunorm := Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp hu) hn.ne'
    refine ⟨u * w, ?_, hzu⟩
    simp only [mem_sphere, dist_zero_right, norm_mul, hunorm, one_mul, hwr]
  · rintro ⟨w, hw, rfl⟩
    have hwr : ‖w‖ = r := by simpa only [mem_sphere, dist_zero_right] using hw
    change ‖p.eval (f w)‖ = r ^ p.natDegree
    rw [hpower w (by simpa only [hwr] using hr), norm_pow, hwr]

theorem circleAverage_reciprocal (f : ℂ → ℝ) (r : ℝ) :
    circleAverage (fun z : ℂ => f z⁻¹) 0 r = circleAverage f 0 r⁻¹ := by
  conv_lhs => rw [circleAverage_eq_circleAverage_zero_one]
  conv_rhs => rw [circleAverage_eq_circleAverage_zero_one]
  simp only [add_zero,mul_inv_rev,Complex.ofReal_inv]
  simpa only [mul_comm] using
    (circleAverage_zero_one_congr_inv (f:=fun z : ℂ => f ((r:ℂ)⁻¹*z)))

/- The coefficient of order k in the exterior derivative is (1-k) times
the coefficient of order k in the inverse multiplier. -/
theorem exteriorJacobian_taylor_coeff (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    PowerSeries.coeff k (analyticTaylorSeries (exteriorJacobian g)) =
      (1-(k:ℂ))*PowerSeries.coeff k (analyticTaylorSeries g) := by
  change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t-t*deriv g t))=_
  rw [analyticTaylorSeries_sub g (fun t => t*deriv g t) hg (analyticAt_id.mul hg.deriv),
    map_sub,analyticTaylorSeries_id_mul_deriv g hg]
  ring

theorem exterior_area_circle_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1)) (r : ℝ) (hr : 1<r) (N : ℕ) :
    1+∑ j∈range N, (j+1:ℝ)^2 * ‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2 *
      r⁻¹^(2*(j+2)) ≤ circleAverage (fun z : ℂ => ‖exteriorJacobian g z⁻¹‖^2) 0 r := by
  rw [circleAverage_reciprocal (fun z => ‖exteriorJacobian g z‖^2) r]
  have hr0 := zero_lt_one.trans hr
  have hf := (exteriorJacobian_analytic g hg).mono
    (closedBall_subset_ball ((inv_lt_one₀ hr0).mpr hr))
  have H := analytic_circle_parseval (exteriorJacobian g) _ (inv_pos.mpr hr0) hf
  have h := H.summable.sum_le_tsum (range (2+N)) (fun j _ => by positivity)
  rw [H.tsum_eq,Finset.sum_range_add] at h
  have hag := hg _ (mem_ball_self zero_lt_one)
  have he (j : ℕ) : iteratedDeriv (2+j) (exteriorJacobian g) 0 / ((2+j).factorial:ℂ) =
      -(j+1:ℂ)*PowerSeries.coeff (j+2) (analyticTaylorSeries g) := by
    rw [← analyticTaylorSeries_coeff,exteriorJacobian_taylor_coeff g hag,
      show 2+j=j+2 by omega]
    push_cast; ring
  have hz := (exteriorJacobian_hasDerivAt_zero g hag).deriv
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,iteratedDeriv_zero,
    iteratedDeriv_one,zero_add,add_zero,mul_zero,pow_zero,Nat.factorial_zero,Nat.factorial_one,
    Nat.cast_one,div_one,hz,norm_zero,zero_pow (by decide : 2≠0),zero_mul,mul_one] at h
  have e0 : exteriorJacobian g 0=1 := by simp [exteriorJacobian,hg0]
  simp only [e0,norm_one,one_pow] at h
  apply le_of_eq_of_le _ h
  congr 1
  apply sum_congr rfl
  intro j _
  rw [he,norm_mul,norm_neg,mul_pow,show 2+j=j+2 by omega]
  have hj : ‖(j:ℂ)+1‖=(j:ℝ)+1 := by
    have hreal : (j:ℂ)+1=(((j:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [hreal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hj]

/- Integrating an individual nonconstant Laurent mode gives its
contribution to the area between two level curves. -/
theorem integral_exterior_area_mode (j : ℕ) (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, 2*x*(j+1:ℝ)^2 * x⁻¹^(2*(j+2))) =
      (j+1:ℝ)*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1))) := by
  let m : ℤ := -(2*((j:ℤ)+1))-1
  have hm : m≠-1 := by dsimp [m]; omega
  have hzero : (0:ℝ)∉uIcc a b := by rw [uIcc_of_le hab]; exact fun h => (ha.not_ge h.1)
  have he : (∫ x in a..b, 2*x*(j+1:ℝ)^2*x⁻¹^(2*(j+2))) =
      2*(j+1:ℝ)^2*(∫ x in a..b, x^m) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hx0 : x≠0 := (ha.trans_le hx.1).ne'
    have hz : x*x⁻¹^(2*(j+2))=x^m := by
      calc
        _ = x^(1:ℤ) * x^(-((2*(j+2):ℕ):ℤ)) := by
          rw [zpow_one,zpow_neg,zpow_natCast,inv_pow]
        _ = _ := by rw [←zpow_add₀ hx0]; congr 1
    linear_combination 2*((j:ℝ)+1)^2*hz
  rw [he,integral_zpow (.inr ⟨hm,hzero⟩)]
  have hme : m+1=-((2*(j+1):ℕ):ℤ) := by dsimp [m]; omega
  rw [hme,zpow_neg,zpow_neg,zpow_natCast,zpow_natCast,inv_pow,inv_pow]
  dsimp only [m]; push_cast
  field_simp <;> ring

private theorem integral_exterior_modes_sum (c : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b, 2*x*(1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)))) =
      b^2-a^2+∑ j∈range N, (j+1:ℝ)*c j*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1))) := by
  let f (j : ℕ) (x : ℝ) := (2*x*(j+1:ℝ)^2*x⁻¹^(2*(j+2)))*c j
  have hcont (j : ℕ) : ContinuousOn (f j) (Icc a b) := by
    intro x hx
    have hx0 : x≠0 := (ha.trans_le hx.1).ne'
    dsimp only [f]
    fun_prop
  have he : (fun x : ℝ => 2*x*(1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)))) =
      fun x => 2*x+∑ j∈range N, f j x := by
    funext x
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [f]; ring
  rw [he,intervalIntegral.integral_add
    (f:=(fun x : ℝ => 2*x)) (g:=(fun x : ℝ => ∑ j∈range N, f j x))
    ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((continuousOn_finsetSum _ (fun j _ => hcont j)).intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_finsetSum (fun j _ => (hcont j).intervalIntegrable_of_Icc hab)]
  congr 1
  · rw [intervalIntegral.integral_const_mul,integral_id]; ring
  · apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    rw [intervalIntegral.integral_mul_const,integral_exterior_area_mode j a b ha hab]; ring

/- Integrating the finite Fourier lower bound across a source annulus
bounds the area of its image. The inverse is assumed univalent there. -/
theorem exterior_annular_area_lower (g : ℂ → ℂ) (hg0 : g 0=1)
    (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hinj : InjOn (inverseFromMultiplier g) {w : ℂ | 1<‖w‖})
    (N : ℕ) (a b : ℝ) (ha : 1<a) (hab : a≤b) :
    Real.pi*(b^2-a^2+∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2*
      (a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1)))) ≤
      (volume (inverseFromMultiplier g '' ((fun z : ℂ => ‖z‖) ⁻¹' Ioo a b))).toReal := by
  classical
  let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a b
  let V := (fun z : ℂ => ‖z‖) ⁻¹' Icc a b
  let d := fun z : ℂ => exteriorJacobian g z⁻¹
  let f := fun z : ℂ => ‖d z‖^2
  let c := fun j : ℕ => ‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2
  let F := V.piecewise f (fun _ => 0)
  have ha0 := zero_lt_one.trans ha
  have hclosed : IsClosed V := isClosed_Icc.preimage continuous_norm
  have hcomp := (isCompact_closedBall (0:ℂ) b).of_isClosed_subset hclosed
    (show V⊆closedBall 0 b from fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  have hSm : MeasurableSet S := measurableSet_Ioo.preimage continuous_norm.measurable
  have hSV : S ⊆ V := fun _ h => ⟨h.1.le,h.2.le⟩
  have hfc : ContinuousOn f V := by
    intro z hz
    have hzn : 1<‖z‖ := ha.trans_le hz.1
    have hz0 := norm_pos_iff.mp (zero_lt_one.trans hzn)
    have him : z⁻¹∈ball (0:ℂ) 1 := by
      rw [mem_ball,dist_zero_right,norm_inv]; exact (inv_lt_one₀ (zero_lt_one.trans hzn)).mpr hzn
    exact (((exteriorJacobian_analytic g hg _ him).continuousAt.comp
      (continuousAt_inv₀ hz0)).norm.pow 2).continuousWithinAt
  have hFeq : EqOn F f V := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hFc : ContinuousOn F V := hfc.congr hFeq
  have hFm : Measurable F := hfc.measurable_piecewise continuous_const.continuousOn hclosed.measurableSet
  have hFi := hFc.integrableOn_of_subset_isCompact (μ:=volume) hcomp hSm hSV
    ((measure_mono hSV).trans_lt hcomp.measure_lt_top).ne
  have hrad := integral_annulus_circleAverage F hFm a b ha0.le hFi
  have harea : (volume (inverseFromMultiplier g '' S)).toReal=∫ z in S, F z := by
    let D (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (d z)).restrictScalars ℝ
    have hd (z : ℂ) (hz : z∈S) : HasFDerivWithinAt (inverseFromMultiplier g) (D z) S z :=
      ((inverseFromMultiplier_hasDerivAt g hg z (ha.trans hz.1)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hD := integral_image_eq_integral_abs_det_fderiv_smul volume hSm hd
      (hinj.mono (fun z hz => ha.trans hz.1)) (fun _ : ℂ => (1:ℝ))
    simp only [D,complex_real_derivative_det,abs_sq,smul_eq_mul,mul_one,setIntegral_const,Measure.real] at hD
    rw [hD]
    exact setIntegral_congr_fun hSm (fun z hz => (hFeq (hSV hz)).symm)
  have hs : {z : ℂ | ‖z - 0‖ ∈ Icc a b} = V := by
    ext z
    simp [V]
  have hav : ContinuousOn (circleAverage F 0) (Icc a b) :=
    ContinuousOn.circleAverage (hs.symm ▸ hFc) (fun t ht => ha0.le.trans ht.1)
  have hmajor : ContinuousOn (fun x : ℝ => 2*Real.pi*x*circleAverage F 0 x) (Icc a b) :=
    (continuous_const.mul continuous_id).continuousOn.mul hav
  have hlower : ContinuousOn (fun x : ℝ => Real.pi*(2*x*(1+
      ∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2))))) (Icc a b) := by
    intro x hx
    have hx0 : x≠0 := (ha0.trans_le hx.1).ne'
    fun_prop
  rw [harea,hrad,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
  change Real.pi*(b^2-a^2+∑ j∈range N, (j+1:ℝ)*c j*(a⁻¹^(2*(j+1))-b⁻¹^(2*(j+1)))) ≤ _
  rw [←integral_exterior_modes_sum c N a b ha0 hab,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab (hlower.intervalIntegrable_of_Icc hab)
    (hmajor.intervalIntegrable_of_Icc hab)
  intro x hx
  have hx' : 1<x := ha.trans_le hx.1
  have hav' : circleAverage F 0 x=circleAverage f 0 x := by
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖=x := by simpa only [mem_sphere,dist_zero_right,abs_of_pos (zero_lt_one.trans hx')] using hz
    exact hFeq (by change ‖z‖∈Icc a b; rwa [hz'])
  rw [hav']
  have hmode := exterior_area_circle_lower g hg0 hg x hx' N
  change 1+∑ j∈range N, (j+1:ℝ)^2*c j*x⁻¹^(2*(j+2)) ≤ circleAverage f 0 x at hmode
  have hmul := mul_le_mul_of_nonneg_left hmode
    (show 0≤2*Real.pi*x by positivity)
  linarith only [hmul]

/- The real-linear correction used at the outer boundary of an annulus. -/
def exteriorAreaCorrection (k : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.id - k • Complex.conjLIE.toLinearEquiv.toLinearMap

theorem exteriorAreaCorrection_apply (k z : ℂ) :
    exteriorAreaCorrection k z = z - k * conj z := rfl

theorem exteriorAreaCorrection_det (k : ℂ) :
    LinearMap.det (exteriorAreaCorrection k) = 1 - ‖k‖^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    exteriorAreaCorrection_apply, Complex.normSq_apply]
  <;> ring

/- The maximum of the norm of a real-linear map on a polynomial sublevel
set can be bounded on its boundary. Every outward ray reaches that boundary. -/
theorem sublevel_linear_norm_le (p : ℂ[X]) (hn : 0<p.natDegree) (T B : ℝ) (hB : 0≤B)
    (G : ℂ →ₗ[ℝ] ℂ) (hboundary : ∀ z, ‖p.eval z‖=T → ‖G z‖≤B)
    (z : ℂ) (hz : ‖p.eval z‖≤T) : ‖G z‖≤B := by
  by_cases h : z=0
  · simpa [h] using hB
  have hnorm : Tendsto (fun t : ℝ => ‖t • z‖) atTop atTop := by
    apply Tendsto.congr' _ (tendsto_id.atTop_mul_const (norm_pos_iff.mpr h))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  have ht := p.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp hn) hnorm
  obtain ⟨t,ht1,ht2⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually_ge_atTop T)).exists
  have hcont : Continuous (fun r : ℝ => ‖p.eval (r • z)‖) := by fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht1 hcont.continuousOn
    (show T∈Set.Icc _ _ from ⟨by simpa using hz,ht2⟩)
  have hb := hboundary _ he
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])] at hb
  exact (le_mul_of_one_le_left (norm_nonneg _) hs.1).trans hb

/- The Laurent expansion at infinity through its first negative power,
with a bound uniform on each outer circle. -/
theorem centered_exterior_boundary_remainder (g : ℂ → ℂ) (hga : AnalyticAt ℂ g 0)
    (hg0 : g 0=1) (hg1 : deriv g 0=0) :
    ∃ (a : ℂ) (B : ℝ), 0≤B ∧ ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, ‖w‖=R →
      ‖inverseFromMultiplier g w-w-a/w‖≤B/R^2 := by
  obtain ⟨A,hA,hTaylor⟩ := hga.exists_eventuallyEq_sum_add_pow_mul 3
  let a := iteratedDeriv 2 g 0/2
  let B := ‖A 0‖+1
  have hrep : ∀ᶠ t in 𝓝 (0:ℂ), g t=1+a*t^2+t^3*A t ∧ ‖A t‖≤B := by
    filter_upwards [hTaylor,hA.continuousAt.norm.eventually_le_const
      (show ‖A 0‖<B by dsimp [B]; linarith)] with t ht hb
    refine ⟨?_,hb⟩
    simpa [Finset.sum_range_succ,iteratedDeriv_one,hg0,hg1,a,Nat.factorial_succ,
      mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] using ht
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hrep
  refine ⟨a,B,by dsimp [B]; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (ε⁻¹),eventually_gt_atTop (0:ℝ)] with R hR hR0
  intro w hw
  have hw0 : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne hR0.ne')
  have hi : w⁻¹∈ball (0:ℂ) ε := by
    rw [mem_ball,dist_zero_right,norm_inv,hw]
    exact (inv_lt_comm₀ hR0 hε).mpr hR
  obtain ⟨eq,hb⟩ := he hi
  have heq : inverseFromMultiplier g w-w-a/w=A w⁻¹/w^2 := by
    rw [inverseFromMultiplier,eq]
    field_simp [hw0]; ring
  rw [heq,norm_div,norm_pow,hw]
  exact div_le_div_of_nonneg_right hb (sq_nonneg R)

theorem corrected_exterior_boundary_norm (a v w : ℂ) (R B : ℝ) (hR : 1≤R)
    (hB : 0≤B) (hw : ‖w‖=R) (he : ‖v-w-a/w‖≤B/R^2) :
    ‖exteriorAreaCorrection (a/(R:ℂ)^2) v‖ ≤ R+(B+‖a‖*(‖a‖+B))/R^2 := by
  have hpos : 0<R := by linarith
  have hw0 : w≠0 := norm_ne_zero_iff.mp (hw.trans_ne hpos.ne')
  have hr0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hk : (a/(R:ℂ)^2)*conj w=a/w := by
    have hp : w*conj w=(R:ℂ)^2 := by simpa [hw] using Complex.mul_conj' w
    field_simp [hr0,hw0]
    linear_combination a*hp
  have hv : ‖v-w‖≤‖a‖+B := by
    have hi := norm_add_le (a/w) (v-w-a/w)
    rw [show a/w+(v-w-a/w)=v-w by ring,norm_div,hw] at hi
    exact hi.trans (add_le_add (div_le_self (norm_nonneg a) hR)
      (he.trans (div_le_self hB (one_le_pow₀ hR))))
  have hdiff : exteriorAreaCorrection (a/(R:ℂ)^2) v-w=
      (v-w-a/w)-(a/(R:ℂ)^2)*conj (v-w) := by
    rw [exteriorAreaCorrection_apply,map_sub,←hk]; ring
  have hi := norm_sub_le (v-w-a/w) ((a/(R:ℂ)^2)*conj (v-w))
  rw [←hdiff,norm_mul,norm_conj,norm_div,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos] at hi
  have hi' := hi.trans (add_le_add he (mul_le_mul_of_nonneg_left hv (by positivity)))
  have htri := norm_add_le w (exteriorAreaCorrection (a/(R:ℂ)^2) v-w)
  rw [add_sub_cancel,hw] at htri
  calc
    _ ≤ R+(B/R^2+‖a‖/R^2*(‖a‖+B)) := htri.trans (add_le_add le_rfl hi')
    _ = _ := by ring

/- The area of the sublevel set at radius R is at most π(R²+ε) for all
sufficiently large R. The real-linear correction removes the first Laurent
coefficient on the whole boundary, while its determinant differs from one
by order R⁻⁴. -/
theorem polynomial_sublevel_outer_area (p : ℂ[X]) (hp : p.Monic) (hn : 2≤p.natDegree)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop, (volume {z : ℂ | ‖p.eval z‖≤R^p.natDegree}).toReal ≤
      Real.pi*(R^2+ε) := by
  have hnext : p.nextCoeff=0 := by rw [nextCoeff_of_natDegree_pos (by omega)]; exact hc
  have hg1 : deriv g 0=0 := by
    rw [(exterior_multiplier_derivative_zero p hp (by omega) g hg0 hga hg).deriv,hnext]; simp
  obtain ⟨a,B,hB,hrest⟩ := centered_exterior_boundary_remainder g
    (hga _ (mem_ball_self zero_lt_one)) hg0 hg1
  let K := B+‖a‖*(‖a‖+B)
  have hK : 0≤K := by dsimp [K]; positivity
  let U := ‖a‖^2
  let G (t : ℝ) := 2*K*t+K^2*t^4+U*t^2+ε*U*t^4
  have ht : Tendsto (fun R : ℝ => G R⁻¹) atTop (𝓝 0) := by
    have hgc : Continuous G := by dsimp [G]; fun_prop
    simpa [G,Function.comp_def] using hgc.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have hu : Tendsto (fun R : ℝ => U*(R⁻¹)^4) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 4).const_mul U
  filter_upwards [hrest,eventually_gt_atTop (1:ℝ),ht.eventually_lt_const hε,
    hu.eventually_lt_const zero_lt_one] with R hre hR herr hU
  let k := a/(R:ℂ)^2
  let C := R+K/R^2
  have hR0 : 0<R := zero_lt_one.trans hR
  have hC : 0≤C := by dsimp [C]; positivity
  have hdet : LinearMap.det (exteriorAreaCorrection k)=1-U*(R⁻¹)^4 := by
    rw [exteriorAreaCorrection_det]
    simp only [k,U,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR0]
    ring
  have hdetpos : 0<1-U*(R⁻¹)^4 := by linarith
  have hbd (z : ℂ) (hz : ‖p.eval z‖=R^p.natDegree) : ‖exteriorAreaCorrection k z‖≤C := by
    have hz' : z∈{z : ℂ | ‖p.eval z‖=R^p.natDegree} := hz
    rw [exterior_inverse_level_image p (by omega) _ (inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg)
      (inverseFromMultiplier_power p g hg) R hR] at hz'
    obtain ⟨w,hw,rfl⟩ := hz'
    have hw' : ‖w‖=R := by simpa only [mem_sphere,dist_zero_right] using hw
    exact corrected_exterior_boundary_norm a _ w R B hR.le hB hw' (hre w hw')
  have hsub : {z : ℂ | ‖p.eval z‖≤R^p.natDegree} ⊆ exteriorAreaCorrection k ⁻¹' closedBall 0 C :=
    fun z hz => mem_closedBall_zero_iff.mpr (sublevel_linear_norm_le p (by omega) _ C hC _ hbd z hz)
  have hb := measure_mono (μ:=volume) hsub
  rw [volume.addHaar_preimage_linearMap (hdet ▸ hdetpos.ne') _, hdet,
    abs_of_pos (inv_pos.mpr hdetpos),Complex.volume_closedBall] at hb
  have hreal := ENNReal.toReal_mono (by finiteness) hb
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hdetpos.le),ENNReal.toReal_ofReal hC] at hreal
  have hnum : C^2 ≤ (R^2+ε)*(1-U*(R⁻¹)^4) := by
    have heq : C^2-(R^2+ε)*(1-U*(R⁻¹)^4)=G R⁻¹-ε := by
      dsimp only [C,G]; field_simp [hR0.ne']; ring
    linarith only [heq,herr]
  apply hreal.trans
  have hfrac := (div_le_iff₀ hdetpos).mpr hnum
  calc
    _ = Real.pi*(C^2/(1-U*(R⁻¹)^4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfrac Real.pi_pos.le

/- The exterior area inequality for the normalized inverse used in the
lemniscate comparison. The coefficient of order j+2 of g is the coefficient
of w^(-(j+1)) in the Laurent series of w*g(1/w). -/
theorem polynomial_exterior_area_bound (p : ℂ[X]) (hp : p.Monic) (hn : 2≤p.natDegree)
    (hc : IsCentered p) (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖≤1)
    (g : ℂ → ℂ) (hg0 : g 0=1) (hg : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hgp : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (N : ℕ) :
    ∑ j∈range N, (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2 ≤ 1 := by
  let c := fun j : ℕ => (j+1:ℝ)*‖PowerSeries.coeff (j+2) (analyticTaylorSeries g)‖^2
  let T := fun t : ℝ => ∑ j∈range N, c j * t^(2*(j+1))
  have hTc : Continuous T := continuous_finset_sum _ (fun j _ => continuous_const.mul (continuous_id.pow _))
  have hT0 : T 0=0 := by simp [T]
  have hT1 : T 1=∑ j∈range N, c j := by simp [T]
  have hinj := inverseFromMultiplier_injOn p hp hn hcv g hg0 hg hgp
  have hpos (a : ℝ) (ha : 1<a) : T a⁻¹≤a^2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hlim := ((hTc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))).const_add (a^2+ε)
    rw [hT0,add_zero] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [polynomial_sublevel_outer_area p hp hn hc hcv g hg0 hg hgp ε hε,
      eventually_ge_atTop a] with R hvol haR
    let S := (fun z : ℂ => ‖z‖) ⁻¹' Ioo a R
    let V := {z : ℂ | ‖p.eval z‖≤R^p.natDegree}
    have hcompact : IsCompact V := (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp (by omega))).isCompact_preimage
      (isCompact_closedBall (0:ℂ) (R^p.natDegree)) |>.of_isClosed_subset
      (isClosed_le p.continuous.norm continuous_const)
      (fun z hz => mem_closedBall_zero_iff.mpr hz)
    have hsub : inverseFromMultiplier g '' S ⊆ V := by
      rintro _ ⟨z,hz,rfl⟩
      change ‖p.eval (inverseFromMultiplier g z)‖≤R^p.natDegree
      rw [inverseFromMultiplier_power p g hgp z (ha.trans hz.1),norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz.2.le _
    have h := (exterior_annular_area_lower g hg0 hg hinj N a R ha haR).trans
      ((ENNReal.toReal_mono hcompact.measure_lt_top.ne (measure_mono (μ:=volume) hsub)).trans hvol)
    have hsum : (∑ j∈range N, c j*(a⁻¹^(2*(j+1))-R⁻¹^(2*(j+1)))) = T a⁻¹-T R⁻¹ := by
      simp only [T,mul_sub,Finset.sum_sub_distrib]
    change Real.pi*(R^2-a^2+∑ j∈range N, c j*(a⁻¹^(2*(j+1))-R⁻¹^(2*(j+1)))) ≤ _ at h
    rw [hsum] at h
    have h' := (mul_le_mul_iff_right₀ Real.pi_pos).mp h
    change T a⁻¹≤a^2+ε+T R⁻¹
    linarith only [h']
  have hlimleft : Tendsto (fun a : ℝ => T a⁻¹) (𝓝[>] (1:ℝ)) (𝓝 (T 1)) := by
    have hi : ContinuousAt (fun a : ℝ => T a⁻¹) 1 := hTc.continuousAt.comp (continuousAt_inv₀ one_ne_zero)
    simpa using hi.tendsto.mono_left nhdsWithin_le_nhds
  have hlimright : Tendsto (fun a : ℝ => a^2) (𝓝[>] (1:ℝ)) (𝓝 1) := by
    have hs : Continuous (fun a : ℝ => a^2) := by fun_prop
    simpa only [one_pow] using (hs.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  change (∑ j∈range N, c j) ≤ 1
  rw [←hT1]
  exact le_of_tendsto_of_tendsto hlimleft hlimright
    (Filter.mem_of_superset self_mem_nhdsWithin (fun a ha => hpos a ha))

def monicIteratedDerivative (F : ℂ[X]) (k : ℕ) : ℂ[X] :=
  C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F

theorem iterated_derivative_top_coeff (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (derivative^[k] F).coeff (F.natDegree-k) = (F.natDegree.descFactorial k : ℂ) := by
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, hF.coeff_natDegree,
    nsmul_eq_mul, mul_one]

theorem monicIteratedDerivative_natDegree (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) :
    (monicIteratedDerivative F k).natDegree = F.natDegree-k := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  rw [monicIteratedDerivative, natDegree_C_mul (inv_ne_zero hc)]
  apply natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iterate_derivative F k)
  rw [iterated_derivative_top_coeff F hF k hk]
  exact hc

theorem monicIteratedDerivative_monic (F : ℂ[X]) (hF : F.Monic)
    (k : ℕ) (hk : k ≤ F.natDegree) : (monicIteratedDerivative F k).Monic := by
  have hc : (F.natDegree.descFactorial k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
  change (monicIteratedDerivative F k).leadingCoeff = 1
  rw [← coeff_natDegree, monicIteratedDerivative_natDegree F hF k hk,
    monicIteratedDerivative, coeff_C_mul, iterated_derivative_top_coeff F hF k hk,
    inv_mul_cancel₀ hc]

theorem exists_root_enumeration (P : ℂ[X]) :
    ∃ ξ : Fin P.natDegree → ℂ, (List.ofFn ξ : Multiset ℂ) = P.roots := by
  let L := P.roots.toList
  have hl : L.length = P.natDegree := by
    simp only [L, Multiset.length_toList, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]
  let ξ : Fin P.natDegree → ℂ := fun i => L.get (Fin.cast hl.symm i)
  refine ⟨ξ, ?_⟩
  have he : List.ofFn ξ = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [ξ, List.get_eq_getElem]
  rw [he]
  exact Multiset.coe_toList _

theorem root_enumeration_eval_eq_zero (P : ℂ[X]) {m : ℕ} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (j : Fin m) : P.eval (ξ j) = 0 := by
  apply Polynomial.isRoot_of_mem_roots
  rw [← hξ]
  simp only [Multiset.mem_coe, List.mem_ofFn]
  exact ⟨j, rfl⟩

/- Descending coefficients extended by zero beyond the constant term. -/
def descendingCoeff (P : ℂ[X]) (m j : ℕ) : ℂ :=
  if j≤ m then P.coeff (m-j) else 0

private theorem descendingCoeff_eq_esymm (P : ℂ[X]) (hp : P.Monic)
    (m : ℕ) (hd : P.natDegree=m) (j : ℕ) :
    descendingCoeff P m j = (-1:ℂ)^j * P.roots.esymm j := by
  by_cases hj : j≤ m
  · subst m
    rw [descendingCoeff,if_pos hj,
      Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits P) (Nat.sub_le _ _),
      Nat.sub_sub_self hj,hp.leadingCoeff,one_mul]
  · have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
    simp [descendingCoeff,hj,Multiset.esymm,Multiset.powersetCard_eq_empty j (by omega : P.roots.card<j)]

/- Newton's recurrence before taking norms. It includes powers above
the degree and counts every complex root with its multiplicity. -/
theorem signed_root_power_sum (P : ℂ[X]) (hp : P.Monic) (m : ℕ) (hd : P.natDegree=m)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) (k : ℕ) (hk : 0<k) :
    (∑ i, ξ i^k) = -(k:ℂ)*descendingCoeff P m k -
      ∑ j∈range (k-1), descendingCoeff P m (j+1)*(∑ i, ξ i^(k-(j+1))) := by
  classical
  have h := congrArg (fun q => (MvPolynomial.aeval ξ) q)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) ℂ k hk)
  simp only [MvPolynomial.psum,map_mul,map_sum,map_natCast,map_pow,map_neg,map_one,map_sub,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,Fin.univ_val_map,hξ,MvPolynomial.aeval_X] at h
  rw [h]
  have hlead : (-1:ℂ)^(k+1)*k*P.roots.esymm k= -(k:ℂ)*descendingCoeff P m k := by
    rw [descendingCoeff_eq_esymm P hp m hd k,pow_succ]
    ring
  rw [hlead]
  congr 1
  simp only [sum_filter,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,
    Set.mem_Ioo,lt_irrefl,and_false,ite_false,add_zero]
  conv_lhs => rw [show k=(k-1)+1 by omega,sum_range_succ']
  simp only [lt_irrefl,false_and,ite_false,add_zero,Nat.sub_add_cancel (by omega : 1≤k)]
  apply sum_congr rfl
  intro j hj
  have hpos : 0<j+1 := by omega
  have hlt : j+1<k := by have := mem_range.mp hj; omega
  simp only [hpos,hlt,and_self,ite_true,descendingCoeff_eq_esymm P hp m hd]

/- For critical-point power sums the descending coefficients in Newton's
identities are the coefficients of the monic first derivative. -/
def criticalNewtonCoeff (p : ℂ[X]) (n k : ℕ) : ℂ :=
  ((n-k:ℕ):ℂ)/(n:ℂ)*p.coeff (n-k)

theorem descendingCoeff_monic_derivative (p : ℂ[X]) (n : ℕ) (hn : 0<n)
    (hd : p.natDegree=n) (k : ℕ) :
    descendingCoeff (monicIteratedDerivative p 1) (n-1) k = criticalNewtonCoeff p n k := by
  by_cases hk : k≤n-1
  · simp only [descendingCoeff,if_pos hk,criticalNewtonCoeff,monicIteratedDerivative,hd,
      Nat.descFactorial_one,Function.iterate_one,coeff_C_mul,coeff_derivative,
      ←Nat.cast_succ,show (n-1-k).succ=n-k by omega,show n-1-k+1=n-k by omega,div_eq_mul_inv]
    ring
  · simp [descendingCoeff,hk,criticalNewtonCoeff,Nat.sub_eq_zero_of_le (by omega : n≤k)]

theorem eval_sub_constant_at_critical_point (F : ℂ[X]) (n : ℕ) (hn : 0<n)
    (hdeg : F.natDegree≤n) (z : ℂ) (hz : F.derivative.eval z=0) :
    F.eval z-F.coeff 0 =
      ∑ j∈range (n-1), (1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1)*z^(j+1) := by
  let P := F-C (F.coeff 0)-C (n:ℂ)⁻¹*X*F.derivative
  have hPn : P.natDegree≤n := by
    apply (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_sub_le _ _).trans (max_le hdeg (by simp))
    · apply natDegree_mul_le.trans
      have hX := natDegree_C_mul_le (n:ℂ)⁻¹ (X:ℂ[X])
      have hD := (natDegree_derivative_le F).trans (Nat.sub_le_sub_right hdeg 1)
      rw [natDegree_X] at hX
      omega
  have h₀ : P.coeff 0=0 := by
    simp only [P,coeff_sub,coeff_C_zero,sub_self,mul_assoc,coeff_C_mul,coeff_X_mul_zero,mul_zero]
  have hpos (j : ℕ) : P.coeff (j+1)=(1-((j+1:ℕ):ℂ)/(n:ℂ))*F.coeff (j+1) := by
    simp only [P,coeff_sub,coeff_C_succ,sub_zero,mul_assoc,coeff_C_mul,coeff_X_mul,
      coeff_derivative,Nat.cast_succ,div_eq_mul_inv]
    ring
  have hn₀ : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have htop : P.coeff n=0 := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    change n=a+1 at ha
    rw [ha,hpos,←ha,div_self hn₀,sub_self,zero_mul]
  have he := Polynomial.eval_eq_sum_range' (p:=P) (hPn.trans_lt (Nat.lt_succ_self n)) z
  rw [sum_range_succ,htop,zero_mul,add_zero,show n=n-1+1 by omega,sum_range_succ',h₀,zero_mul,add_zero] at he
  simp only [hpos] at he
  simpa only [P,eval_sub,eval_C,eval_mul,hz,mul_zero,sub_zero] using he

theorem polynomial_sample_power_sums {m : ℕ} (ξ v : Fin m → ℂ)
    (s : Finset ℕ) (b : ℕ → ℂ) (hv : ∀ i, v i=∑ j∈s, b j*ξ i^j) :
    (∑ i, v i) = (∑ j∈s, b j*(∑ i, ξ i^j)) ∧
    (∑ i, (v i)^2) = ∑ j∈s, ∑ k∈s, (b j*b k)*(∑ i, ξ i^(j+k)) := by
  constructor
  ·
    simp only [hv,mul_sum]
    rw [sum_comm]
  · have he (i : Fin m) : (v i)^2 = ∑ j∈s, ∑ k∈s, (b j*b k)*ξ i^(j+k) := by
      rw [hv,sq,sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [pow_add]; ring
    simp_rw [he]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]

/- The coefficient left at order j after subtracting z F'(z)/n. -/
def reducedCriticalCoeff (F : ℂ[X]) (n j : ℕ) : ℂ :=
  (1-(j:ℂ)/(n:ℂ))*F.coeff j

theorem critical_value_as_reduced_sum (F : ℂ[X]) {n : ℕ} (hn : 0<n) (hd : F.natDegree=n)
    (ζ : ℂ) (hζ : IsCriticalPoint F ζ) :
    F.eval ζ-F.coeff 0 = ∑ j∈Ico 1 n, reducedCriticalCoeff F n j * ζ^j := by
  rw [sum_Ico_eq_sum_range]
  simpa only [reducedCriticalCoeff,Nat.add_comm 1] using
    eval_sub_constant_at_critical_point F n hn hd.le ζ hζ

theorem taylor_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i, AnalyticAt ℂ (f i) 0) :
    analyticTaylorSeries (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, analyticTaylorSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [analyticTaylorSeries_add (f i) (fun z => ∑ j ∈ s, f j z) (h i)
      (Finset.analyticAt_fun_sum _ (fun j _ => h j)), ih]

/- Taylor coefficients of the two equations defining the exterior multiplier
and its Jacobian.  All degrees use the same normalization at infinity. -/
theorem exterior_inverse_jet_equations (p : ℂ[X]) (n : ℕ) (hp : p.Monic)
    (hd : p.natDegree=n) (hn : 0<n) (hc : IsCentered p)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    let G := analyticTaylorSeries g
    let U := analyticTaylorSeries H
    PowerSeries.coeff 0 G=1 ∧ PowerSeries.coeff 1 G=0 ∧ PowerSeries.coeff 0 U=1 ∧
    (∀ k, PowerSeries.coeff k (U^2) = (1-(k:ℂ))*PowerSeries.coeff k G) ∧
    (∀ k, (∑ j∈range (n+1), p.coeff j *
      (if n-j ≤ k then PowerSeries.coeff (k-(n-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ)) := by
  classical
  dsimp only
  have h0 : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hag := hga 0 h0
  have haH := hHa 0 h0
  have hnext : p.nextCoeff=0 := by rw [nextCoeff_of_natDegree_pos (by omega)]; exact hc
  have hg1 := (exterior_multiplier_derivative_zero p hp (by omega) g hg0 hga hg).deriv
  refine ⟨by simpa using hg0,by simpa [analyticTaylorSeries_coeff,iteratedDeriv_one,hnext] using hg1,
    by simpa using hH0,?_,?_⟩
  · intro k
    have he := analyticTaylorSeries_congr _ _
      (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hH)
    rw [analyticTaylorSeries_pow H haH 2] at he
    rw [he]
    change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t-t*deriv g t))=_
    rw [analyticTaylorSeries_sub g (fun t => t*deriv g t) hag (analyticAt_id.mul hag.deriv),
      map_sub,analyticTaylorSeries_id_mul_deriv g hag]
    ring
  · let f (j : ℕ) (t : ℂ) : ℂ := p.coeff j*t^(n-j)*g t^j
    have hf (j : ℕ) : AnalyticAt ℂ (f j) 0 :=
      (analyticAt_const.mul (analyticAt_id.pow _)).mul (hag.pow _)
    have he : (fun t => ∑ j∈range (n+1), f j t) =ᶠ[𝓝 (0:ℂ)] (fun _ => 1) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with t ht
      have hh := hg t ht
      simp only [homogenizedPolynomial,bivariateEval,map_sum,map_mul,map_pow,
        MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.cons_val_zero,Matrix.cons_val_one,hd] at hh
      calc
        _ = ∑ j∈p.support, f j t := by
          symm
          apply Finset.sum_subset
          · intro j hj
            exact mem_range.mpr (by have := p.le_natDegree_of_mem_supp j hj; omega)
          · intro j _ hj
            have hz := notMem_support_iff.mp hj
            simp [f,hz]
        _ = 1 := hh
    have hseries := analyticTaylorSeries_congr _ _ he
    rw [taylor_finset_sum _ f hf,analyticTaylorSeries_const,map_one] at hseries
    have hj (j : ℕ) : analyticTaylorSeries (f j) =
        PowerSeries.C (p.coeff j) * (PowerSeries.X^(n-j) * (analyticTaylorSeries g)^j) := by
      change analyticTaylorSeries (fun t => p.coeff j*t^(n-j)*g t^j)=_
      rw [analyticTaylorSeries_mul (fun t : ℂ => p.coeff j*t^(n-j)) (fun t : ℂ => g t^j)
          (analyticAt_const.mul (analyticAt_id.pow _)) (hag.pow _),
        analyticTaylorSeries_mul (fun _ : ℂ => p.coeff j) (fun t : ℂ => t^(n-j))
          analyticAt_const (analyticAt_id.pow _),
        analyticTaylorSeries_const,analyticTaylorSeries_pow g hag,
        analyticTaylorSeries_pow (fun t:ℂ => t) analyticAt_id,analyticTaylorSeries_id,mul_assoc]
    intro k
    have hcoef := congrArg (PowerSeries.coeff k) hseries
    simpa only [map_sum,hj,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul'] using hcoef

/- Newton's identities for the critical points, with the first moment of
their images and the same enumeration (including multiplicities). -/
theorem exists_critical_value_first_moment (p : ℂ[X]) (n : ℕ) (hn : 2≤n)
    (hp : p.Monic) (hd : p.natDegree=n) :
    ∃ (ζ : Fin (n-1) → ℂ) (S : ℕ → ℂ), (∀ i, IsCriticalPoint p (ζ i)) ∧
      (∑ i, p.eval (ζ i)) = (p.derivative.roots.map p.eval).sum ∧
      (∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p n k -
        ∑ j∈range (k-1), criticalNewtonCoeff p n (j+1)*S (k-(j+1))) ∧
      (∑ i, p.eval (ζ i)) = ((n-1:ℕ):ℂ)*p.coeff 0+
        ∑ j∈Ico 1 n, reducedCriticalCoeff p n j*S j := by
  classical
  let P := monicIteratedDerivative p 1
  have hP : P.Monic := monicIteratedDerivative_monic p hp 1 (by omega)
  have hdeg : P.natDegree=n-1 := (monicIteratedDerivative_natDegree p hp 1 (by omega)).trans (by rw [hd])
  have hh := exists_root_enumeration P
  rw [hdeg] at hh
  obtain ⟨ζ,hζ⟩ := hh
  let S (k : ℕ) : ℂ := ∑ i, ζ i^k
  have hcrit (i : Fin (n-1)) : IsCriticalPoint p (ζ i) := by
    have h := root_enumeration_eval_eq_zero P ζ hζ i
    have hpos : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
    simpa [P,monicIteratedDerivative,hd,hpos,IsCriticalPoint] using h
  have hroots_eq : P.roots = p.derivative.roots := by
    have hpos : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hCne : (n : ℂ)⁻¹ ≠ 0 := inv_ne_zero hpos
    unfold P monicIteratedDerivative
    simp only [Function.iterate_one, Nat.descFactorial_one, hd]
    rw [Polynomial.roots_C_mul _ hCne]
  have hsum_multiset : (∑ i, p.eval (ζ i)) = (p.derivative.roots.map p.eval).sum := by
    rw [← hroots_eq, ← hζ, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  refine ⟨ζ,S,hcrit,hsum_multiset,?_,?_⟩
  · intro k hk
    have h := signed_root_power_sum P hP (n-1) hdeg ζ hζ k hk
    simpa only [P,S,descendingCoeff_monic_derivative p n (by omega) hd] using h
  · have h := (polynomial_sample_power_sums ζ (fun i => p.eval (ζ i)-p.coeff 0)
      (Ico 1 n) (reducedCriticalCoeff p n)
      (fun i => critical_value_as_reduced_sum p (by omega) hd _ (hcrit i))).1
    rw [Finset.sum_sub_distrib] at h
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    change _ = _ + ∑ j∈Ico 1 n, reducedCriticalCoeff p n j * ∑ i, ζ i^j
    linear_combination h

def remainder8 (h : ℕ → ℂ) : ℂ :=
  (h 2)*(h 6) + (h 3)*(h 5) + (h 4)^2/2 - (h 2)^2*(h 4) - (h 2)*(h 3)^2 + (h 2)^4/4

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
/- Exact first moment identity for the square root of the inverse derivative. -/
theorem identity8 (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=8)
    (hc : p.coeff 7=0) (G U : PowerSeries ℂ) (S : ℕ → ℂ)
    (g0 : PowerSeries.coeff 0 G=1) (g1 : PowerSeries.coeff 1 G=0)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G)
    (he : ∀ k, (∑ j∈range (8+1), p.coeff j *
      (if 8-j≤k then PowerSeries.coeff (k-(8-j)) (G^j) else 0)) =
      PowerSeries.coeff k (1:PowerSeries ℂ))
    (hs : ∀ k, 0<k → S k= -(k:ℂ)*criticalNewtonCoeff p 8 k -
      ∑ j∈range (k-1), criticalNewtonCoeff p 8 (j+1)*S (k-(j+1))) :
    PowerSeries.coeff 8 U =
      (7*p.coeff 0 + ∑ j∈Ico 1 8, reducedCriticalCoeff p 8 j*S j)/16 +
        remainder8 (fun j => PowerSeries.coeff j U) := by
  let g (j : ℕ) := PowerSeries.coeff j G
  let h (j : ℕ) := PowerSeries.coeff j U
  have htop : p.coeff 8=1 := hd ▸ hp.coeff_natDegree
  have pw (m k : ℕ) : PowerSeries.coeff k (G^(m+1)) =
      ∑ j∈range (k+1), PowerSeries.coeff j (G^m)*PowerSeries.coeff (k-j) G := by
    rw [pow_succ,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have q2_0 : PowerSeries.coeff 0 (G^2) = 1 := by
    rw [pw 1 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_1 : PowerSeries.coeff 1 (G^2) = 0 := by
    rw [pw 1 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_2 : PowerSeries.coeff 2 (G^2) = 2*(g 2) := by
    rw [pw 1 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_3 : PowerSeries.coeff 3 (G^2) = 2*(g 3) := by
    rw [pw 1 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_4 : PowerSeries.coeff 4 (G^2) = 2*(g 4) + (g 2)^2 := by
    rw [pw 1 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_5 : PowerSeries.coeff 5 (G^2) = 2*(g 5) + 2*(g 2)*(g 3) := by
    rw [pw 1 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_6 : PowerSeries.coeff 6 (G^2) = 2*(g 6) + 2*(g 2)*(g 4) + (g 3)^2 := by
    rw [pw 1 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_7 : PowerSeries.coeff 7 (G^2) = 2*(g 7) + 2*(g 2)*(g 5) + 2*(g 3)*(g 4) := by
    rw [pw 1 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q2_8 : PowerSeries.coeff 8 (G^2) = 2*(g 8) + 2*(g 2)*(g 6) + 2*(g 3)*(g 5) + (g 4)^2 := by
    rw [pw 1 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1]
    <;> dsimp only [g]
    <;> ring
  have q3_0 : PowerSeries.coeff 0 (G^3) = 1 := by
    rw [pw 2 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0]
    <;> dsimp only [g]
    <;> ring
  have q3_1 : PowerSeries.coeff 1 (G^3) = 0 := by
    rw [pw 2 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1]
    <;> dsimp only [g]
    <;> ring
  have q3_2 : PowerSeries.coeff 2 (G^3) = 3*(g 2) := by
    rw [pw 2 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2]
    <;> dsimp only [g]
    <;> ring
  have q3_3 : PowerSeries.coeff 3 (G^3) = 3*(g 3) := by
    rw [pw 2 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3]
    <;> dsimp only [g]
    <;> ring
  have q3_4 : PowerSeries.coeff 4 (G^3) = 3*(g 4) + 3*(g 2)^2 := by
    rw [pw 2 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4]
    <;> dsimp only [g]
    <;> ring
  have q3_5 : PowerSeries.coeff 5 (G^3) = 3*(g 5) + 6*(g 2)*(g 3) := by
    rw [pw 2 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5]
    <;> dsimp only [g]
    <;> ring
  have q3_6 : PowerSeries.coeff 6 (G^3) = 3*(g 6) + 6*(g 2)*(g 4) + 3*(g 3)^2 + (g 2)^3 := by
    rw [pw 2 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6]
    <;> dsimp only [g]
    <;> ring
  have q3_7 : PowerSeries.coeff 7 (G^3) = 3*(g 7) + 6*(g 2)*(g 5) + 6*(g 3)*(g 4) + 3*(g 2)^2*(g 3) := by
    rw [pw 2 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6,q2_7]
    <;> dsimp only [g]
    <;> ring
  have q3_8 : PowerSeries.coeff 8 (G^3) = 3*(g 8) + 6*(g 2)*(g 6) + 6*(g 3)*(g 5) + 3*(g 4)^2 + 3*(g 2)^2*(g 4) + 3*(g 2)*(g 3)^2 := by
    rw [pw 2 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q2_0,q2_1,q2_2,q2_3,q2_4,q2_5,q2_6,q2_7,q2_8]
    <;> dsimp only [g]
    <;> ring
  have q4_0 : PowerSeries.coeff 0 (G^4) = 1 := by
    rw [pw 3 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0]
    <;> dsimp only [g]
    <;> ring
  have q4_1 : PowerSeries.coeff 1 (G^4) = 0 := by
    rw [pw 3 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1]
    <;> dsimp only [g]
    <;> ring
  have q4_2 : PowerSeries.coeff 2 (G^4) = 4*(g 2) := by
    rw [pw 3 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2]
    <;> dsimp only [g]
    <;> ring
  have q4_3 : PowerSeries.coeff 3 (G^4) = 4*(g 3) := by
    rw [pw 3 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3]
    <;> dsimp only [g]
    <;> ring
  have q4_4 : PowerSeries.coeff 4 (G^4) = 4*(g 4) + 6*(g 2)^2 := by
    rw [pw 3 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4]
    <;> dsimp only [g]
    <;> ring
  have q4_5 : PowerSeries.coeff 5 (G^4) = 4*(g 5) + 12*(g 2)*(g 3) := by
    rw [pw 3 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5]
    <;> dsimp only [g]
    <;> ring
  have q4_6 : PowerSeries.coeff 6 (G^4) = 4*(g 6) + 12*(g 2)*(g 4) + 6*(g 3)^2 + 4*(g 2)^3 := by
    rw [pw 3 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6]
    <;> dsimp only [g]
    <;> ring
  have q4_7 : PowerSeries.coeff 7 (G^4) = 4*(g 7) + 12*(g 2)*(g 5) + 12*(g 3)*(g 4) + 12*(g 2)^2*(g 3) := by
    rw [pw 3 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6,q3_7]
    <;> dsimp only [g]
    <;> ring
  have q4_8 : PowerSeries.coeff 8 (G^4) = 4*(g 8) + 12*(g 2)*(g 6) + 12*(g 3)*(g 5) + 6*(g 4)^2 + 12*(g 2)^2*(g 4) + 12*(g 2)*(g 3)^2 + (g 2)^4 := by
    rw [pw 3 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q3_0,q3_1,q3_2,q3_3,q3_4,q3_5,q3_6,q3_7,q3_8]
    <;> dsimp only [g]
    <;> ring
  have q5_0 : PowerSeries.coeff 0 (G^5) = 1 := by
    rw [pw 4 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0]
    <;> dsimp only [g]
    <;> ring
  have q5_1 : PowerSeries.coeff 1 (G^5) = 0 := by
    rw [pw 4 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1]
    <;> dsimp only [g]
    <;> ring
  have q5_2 : PowerSeries.coeff 2 (G^5) = 5*(g 2) := by
    rw [pw 4 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2]
    <;> dsimp only [g]
    <;> ring
  have q5_3 : PowerSeries.coeff 3 (G^5) = 5*(g 3) := by
    rw [pw 4 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3]
    <;> dsimp only [g]
    <;> ring
  have q5_4 : PowerSeries.coeff 4 (G^5) = 5*(g 4) + 10*(g 2)^2 := by
    rw [pw 4 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4]
    <;> dsimp only [g]
    <;> ring
  have q5_5 : PowerSeries.coeff 5 (G^5) = 5*(g 5) + 20*(g 2)*(g 3) := by
    rw [pw 4 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5]
    <;> dsimp only [g]
    <;> ring
  have q5_6 : PowerSeries.coeff 6 (G^5) = 5*(g 6) + 20*(g 2)*(g 4) + 10*(g 3)^2 + 10*(g 2)^3 := by
    rw [pw 4 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6]
    <;> dsimp only [g]
    <;> ring
  have q5_7 : PowerSeries.coeff 7 (G^5) = 5*(g 7) + 20*(g 2)*(g 5) + 20*(g 3)*(g 4) + 30*(g 2)^2*(g 3) := by
    rw [pw 4 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6,q4_7]
    <;> dsimp only [g]
    <;> ring
  have q5_8 : PowerSeries.coeff 8 (G^5) = 5*(g 8) + 20*(g 2)*(g 6) + 20*(g 3)*(g 5) + 10*(g 4)^2 + 30*(g 2)^2*(g 4) + 30*(g 2)*(g 3)^2 + 5*(g 2)^4 := by
    rw [pw 4 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q4_0,q4_1,q4_2,q4_3,q4_4,q4_5,q4_6,q4_7,q4_8]
    <;> dsimp only [g]
    <;> ring
  have q6_0 : PowerSeries.coeff 0 (G^6) = 1 := by
    rw [pw 5 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0]
    <;> dsimp only [g]
    <;> ring
  have q6_1 : PowerSeries.coeff 1 (G^6) = 0 := by
    rw [pw 5 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1]
    <;> dsimp only [g]
    <;> ring
  have q6_2 : PowerSeries.coeff 2 (G^6) = 6*(g 2) := by
    rw [pw 5 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2]
    <;> dsimp only [g]
    <;> ring
  have q6_3 : PowerSeries.coeff 3 (G^6) = 6*(g 3) := by
    rw [pw 5 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3]
    <;> dsimp only [g]
    <;> ring
  have q6_4 : PowerSeries.coeff 4 (G^6) = 6*(g 4) + 15*(g 2)^2 := by
    rw [pw 5 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4]
    <;> dsimp only [g]
    <;> ring
  have q6_5 : PowerSeries.coeff 5 (G^6) = 6*(g 5) + 30*(g 2)*(g 3) := by
    rw [pw 5 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5]
    <;> dsimp only [g]
    <;> ring
  have q6_6 : PowerSeries.coeff 6 (G^6) = 6*(g 6) + 30*(g 2)*(g 4) + 15*(g 3)^2 + 20*(g 2)^3 := by
    rw [pw 5 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6]
    <;> dsimp only [g]
    <;> ring
  have q6_7 : PowerSeries.coeff 7 (G^6) = 6*(g 7) + 30*(g 2)*(g 5) + 30*(g 3)*(g 4) + 60*(g 2)^2*(g 3) := by
    rw [pw 5 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6,q5_7]
    <;> dsimp only [g]
    <;> ring
  have q6_8 : PowerSeries.coeff 8 (G^6) = 6*(g 8) + 30*(g 2)*(g 6) + 30*(g 3)*(g 5) + 15*(g 4)^2 + 60*(g 2)^2*(g 4) + 60*(g 2)*(g 3)^2 + 15*(g 2)^4 := by
    rw [pw 5 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q5_0,q5_1,q5_2,q5_3,q5_4,q5_5,q5_6,q5_7,q5_8]
    <;> dsimp only [g]
    <;> ring
  have q7_0 : PowerSeries.coeff 0 (G^7) = 1 := by
    rw [pw 6 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0]
    <;> dsimp only [g]
    <;> ring
  have q7_1 : PowerSeries.coeff 1 (G^7) = 0 := by
    rw [pw 6 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1]
    <;> dsimp only [g]
    <;> ring
  have q7_2 : PowerSeries.coeff 2 (G^7) = 7*(g 2) := by
    rw [pw 6 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2]
    <;> dsimp only [g]
    <;> ring
  have q7_3 : PowerSeries.coeff 3 (G^7) = 7*(g 3) := by
    rw [pw 6 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3]
    <;> dsimp only [g]
    <;> ring
  have q7_4 : PowerSeries.coeff 4 (G^7) = 7*(g 4) + 21*(g 2)^2 := by
    rw [pw 6 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4]
    <;> dsimp only [g]
    <;> ring
  have q7_5 : PowerSeries.coeff 5 (G^7) = 7*(g 5) + 42*(g 2)*(g 3) := by
    rw [pw 6 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5]
    <;> dsimp only [g]
    <;> ring
  have q7_6 : PowerSeries.coeff 6 (G^7) = 7*(g 6) + 42*(g 2)*(g 4) + 21*(g 3)^2 + 35*(g 2)^3 := by
    rw [pw 6 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6]
    <;> dsimp only [g]
    <;> ring
  have q7_7 : PowerSeries.coeff 7 (G^7) = 7*(g 7) + 42*(g 2)*(g 5) + 42*(g 3)*(g 4) + 105*(g 2)^2*(g 3) := by
    rw [pw 6 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6,q6_7]
    <;> dsimp only [g]
    <;> ring
  have q7_8 : PowerSeries.coeff 8 (G^7) = 7*(g 8) + 42*(g 2)*(g 6) + 42*(g 3)*(g 5) + 21*(g 4)^2 + 105*(g 2)^2*(g 4) + 105*(g 2)*(g 3)^2 + 35*(g 2)^4 := by
    rw [pw 6 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q6_0,q6_1,q6_2,q6_3,q6_4,q6_5,q6_6,q6_7,q6_8]
    <;> dsimp only [g]
    <;> ring
  have q8_0 : PowerSeries.coeff 0 (G^8) = 1 := by
    rw [pw 7 0]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0]
    <;> dsimp only [g]
    <;> ring
  have q8_1 : PowerSeries.coeff 1 (G^8) = 0 := by
    rw [pw 7 1]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1]
    <;> dsimp only [g]
    <;> ring
  have q8_2 : PowerSeries.coeff 2 (G^8) = 8*(g 2) := by
    rw [pw 7 2]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2]
    <;> dsimp only [g]
    <;> ring
  have q8_3 : PowerSeries.coeff 3 (G^8) = 8*(g 3) := by
    rw [pw 7 3]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3]
    <;> dsimp only [g]
    <;> ring
  have q8_4 : PowerSeries.coeff 4 (G^8) = 8*(g 4) + 28*(g 2)^2 := by
    rw [pw 7 4]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4]
    <;> dsimp only [g]
    <;> ring
  have q8_5 : PowerSeries.coeff 5 (G^8) = 8*(g 5) + 56*(g 2)*(g 3) := by
    rw [pw 7 5]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5]
    <;> dsimp only [g]
    <;> ring
  have q8_6 : PowerSeries.coeff 6 (G^8) = 8*(g 6) + 56*(g 2)*(g 4) + 28*(g 3)^2 + 56*(g 2)^3 := by
    rw [pw 7 6]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6]
    <;> dsimp only [g]
    <;> ring
  have q8_7 : PowerSeries.coeff 7 (G^8) = 8*(g 7) + 56*(g 2)*(g 5) + 56*(g 3)*(g 4) + 168*(g 2)^2*(g 3) := by
    rw [pw 7 7]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6,q7_7]
    <;> dsimp only [g]
    <;> ring
  have q8_8 : PowerSeries.coeff 8 (G^8) = 8*(g 8) + 56*(g 2)*(g 6) + 56*(g 3)*(g 5) + 28*(g 4)^2 + 168*(g 2)^2*(g 4) + 168*(g 2)*(g 3)^2 + 70*(g 2)^4 := by
    rw [pw 7 8]
    norm_num [Finset.sum_range_succ,pow_one,g0,g1,q7_0,q7_1,q7_2,q7_3,q7_4,q7_5,q7_6,q7_7,q7_8]
    <;> dsimp only [g]
    <;> ring
  have p2 : p.coeff 6 = -8*(g 2) := by
    have eqn := he 2
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_2,q6_0] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p3 : p.coeff 5 = -8*(g 3) := by
    have eqn := he 3
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_3,q6_1,q5_0,p2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p4 : p.coeff 4 = -8*(g 4) + 20*(g 2)^2 := by
    have eqn := he 4
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_4,q6_2,q5_1,q4_0,p2,p3] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p5 : p.coeff 3 = -8*(g 5) + 32*(g 2)*(g 3) := by
    have eqn := he 5
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_5,q6_3,q5_2,q4_1,q3_0,p2,p3,p4] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p6 : p.coeff 2 = -8*(g 6) + 24*(g 2)*(g 4) + 12*(g 3)^2 - 16*(g 2)^3 := by
    have eqn := he 6
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_6,q6_4,q5_3,q4_2,q3_1,q2_0,p2,p3,p4,p5] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p7 : p.coeff 1 = -8*(g 7) + 16*(g 2)*(g 5) + 16*(g 3)*(g 4) - 24*(g 2)^2*(g 3) := by
    have eqn := he 7
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_7,q6_5,q5_4,q4_3,q3_2,q2_1,p2,p3,p4,p5,p6] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have p8 : p.coeff 0 = -8*(g 8) + 8*(g 2)*(g 6) + 8*(g 3)*(g 5) + 4*(g 4)^2 - 8*(g 2)^2*(g 4) - 8*(g 2)*(g 3)^2 + 2*(g 2)^4 := by
    have eqn := he 8
    norm_num [Finset.sum_range_succ,htop,hc,g0,g1,PowerSeries.coeff_one,q8_8,q6_6,q5_5,q4_4,q3_3,q2_2,p2,p3,p4,p5,p6,p7] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn
  have eq1 := hsqrt 1
  norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ,u0] at eq1
  have u1 : PowerSeries.coeff 1 U=0 := eq1
  have gh2 : g 2 = -2*(h 2) := by
    have eqn := hsqrt 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/1
  have gh3 : g 3 = -(h 3) := by
    have eqn := hsqrt 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/2
  have gh4 : g 4 = -2*(h 4)/3 - (h 2)^2/3 := by
    have eqn := hsqrt 4
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/3
  have gh5 : g 5 = -(h 5)/2 - (h 2)*(h 3)/2 := by
    have eqn := hsqrt 5
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/4
  have gh6 : g 6 = -2*(h 6)/5 - 2*(h 2)*(h 4)/5 - (h 3)^2/5 := by
    have eqn := hsqrt 6
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/5
  have gh7 : g 7 = -(h 7)/3 - (h 2)*(h 5)/3 - (h 3)*(h 4)/3 := by
    have eqn := hsqrt 7
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/6
  have gh8 : g 8 = -2*(h 8)/7 - 2*(h 2)*(h 6)/7 - 2*(h 3)*(h 5)/7 - (h 4)^2/7 := by
    have eqn := hsqrt 8
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,u1] at eqn
    dsimp only [g,h]
    linear_combination eqn/7
  have s1 := hs 1 (by decide)
  have s2 := hs 2 (by decide)
  have s3 := hs 3 (by decide)
  have s4 := hs 4 (by decide)
  have s5 := hs 5 (by decide)
  have s6 := hs 6 (by decide)
  norm_num [criticalNewtonCoeff,Finset.sum_range_succ,hc] at s1 s2 s3 s4 s5 s6
  norm_num [reducedCriticalCoeff,Finset.sum_Ico_eq_sum_range,Finset.sum_range_succ,hc,remainder8]
  simp only [s6,s5,s4,s3,s2,s1]
  simp only [p2,p3,p4,p5,p6,p7,p8]
  simp only [gh2,gh3,gh4,gh5,gh6,gh7,gh8]
  dsimp only [h]
  ring

def laurentRemainder8 (g : ℕ → ℂ) : ℂ :=
  5*(g 2)*(g 6)/4 + 2*(g 3)*(g 5) + 9*(g 4)^2/8 + 15*(g 2)^2*(g 4)/16 + 5*(g 2)*(g 3)^2/4 + 11*(g 2)^4/128

theorem laurent_remainder8_of_sqrt (G U : PowerSeries ℂ)
    (u0 : PowerSeries.coeff 0 U=1)
    (hsqrt : ∀ k, PowerSeries.coeff k (U^2)=(1-(k:ℂ))*PowerSeries.coeff k G) :
    remainder8 (fun j => PowerSeries.coeff j U) =
      laurentRemainder8 (fun j => PowerSeries.coeff j G) := by
  let g := fun j => PowerSeries.coeff j G
  have h1 : PowerSeries.coeff 1 U=0 := by
    have eqn := hsqrt 1
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0] at eqn
    exact eqn
  have h2 : PowerSeries.coeff 2 U=-(g 2)/2 := by
    have eqn := hsqrt 2
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h3 : PowerSeries.coeff 3 U=-(g 3) := by
    have eqn := hsqrt 3
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h4 : PowerSeries.coeff 4 U=-3*(g 4)/2 - (g 2)^2/8 := by
    have eqn := hsqrt 4
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2,h3] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h5 : PowerSeries.coeff 5 U=-2*(g 5) - (g 2)*(g 3)/2 := by
    have eqn := hsqrt 5
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2,h3,h4] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  have h6 : PowerSeries.coeff 6 U=-5*(g 6)/2 - 3*(g 2)*(g 4)/4 - (g 3)^2/2 - (g 2)^3/16 := by
    have eqn := hsqrt 6
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,u0,h1,h2,h3,h4,h5] at eqn
    dsimp only [g] at eqn ⊢
    linear_combination eqn/2
  simp only [remainder8,laurentRemainder8,h2,h3,h4,h5,h6]
  dsimp only [g]
  ring

open scoped InnerProductSpace
private theorem octic_remainder_majorant (t y z u v : ℝ) (ht : 0≤t)
    (he : t^2+2*y^2+3*z^2+4*u^2+5*v^2 ≤ 1) :
    5*t*v/4+2*y*u+9*z^2/8+15*t^2*z/16+5*t*y^2/4+11*t^4/128 ≤ 53/100 := by
  have ht1 : t≤1 := by
    nlinarith only [he,sq_nonneg y,sq_nonneg z,sq_nonneg u,sq_nonneg v,sq_nonneg (t-1)]
  let m : ℝ := 3/8+5*t/12
  let k : ℝ := 8/3-80*t/57
  have hm : 0 < m := by dsimp [m]; linarith only [ht]
  have hp := mul_nonneg ht (sub_nonneg.mpr ht1)
  have hd : 0≤8*m^2-5*m*t-1 := by dsimp [m]; nlinarith only [hp,ht1]
  have hk : 0≤ m*k-1 := by dsimp [m,k]; nlinarith only [hp]
  have hyu : 2*y*u+5*t*y^2/4 ≤ 2*m*y^2+4*m*u^2 := by
    apply (mul_le_mul_iff_right₀ (show 0<4*m by positivity)).mp
    nlinarith only [sq_nonneg (4*m*u-y),mul_nonneg hd (sq_nonneg y)]
  have htv : 5*t*v/4 ≤ 5*m*v^2+5*t^2*k/64 := by
    apply (mul_le_mul_iff_right₀ (show 0<64*m by positivity)).mp
    nlinarith only [sq_nonneg (8*m*v-t),mul_nonneg (sq_nonneg t) hk]
  have hz : 9*z^2/8+15*t^2*z/16 ≤ 3*m*z^2+45*t^3/256 := by
    dsimp only [m]
    nlinarith only [mul_nonneg ht (sq_nonneg (z-3*t/8))]
  have hsum := mul_le_mul_of_nonneg_left he hm.le
  have hmajor : 5*t*v/4+2*y*u+9*z^2/8+15*t^2*z/16+5*t*y^2/4+11*t^4/128 ≤
      m*(1-t^2)+5*t^2*k/64+45*t^3/256+11*t^4/128 := by
    linarith only [hyu,htv,hz,hsum]
  have hquart := mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)
  have hpoly : m*(1-t^2)+5*t^2*k/64+45*t^3/256+11*t^4/128 ≤
      3/8+5*t/12-t^2/6-t^3/4 := by
    dsimp only [m,k]
    nlinarith only [hquart,pow_nonneg ht 3]
  have hmax := mul_nonneg (sq_nonneg (t-5/9)) (show 0≤t/4+4/9 by positivity)
  exact hmajor.trans (hpoly.trans (by nlinarith only [hmax]))

/- Bound the eighth logarithmic remainder by the first five terms of the
exterior area inequality. -/
theorem octic_laurent_remainder_bound (g : ℕ → ℂ)
    (he : ∑ j∈range 5, (j+1:ℝ)*‖g (j+2)‖^2 ≤ 1) :
    ‖laurentRemainder8 g‖ ≤ 53/100 := by
  have hadd {a b : ℂ} {A : ℝ} (ha : ‖a‖≤A) : ‖a+b‖≤A+‖b‖ :=
    (norm_add_le _ _).trans (add_le_add ha le_rfl)
  have h : ‖laurentRemainder8 g‖ ≤ ‖5*g 2*g 6/4‖+‖2*g 3*g 5‖+‖9*(g 4)^2/8‖+
      ‖15*(g 2)^2*g 4/16‖+‖5*g 2*(g 3)^2/4‖+‖11*(g 2)^4/128‖ :=
    hadd (hadd (hadd (hadd (norm_add_le _ _))))
  have e : ‖g 2‖^2+2*‖g 3‖^2+3*‖g 4‖^2+4*‖g 5‖^2+5*‖g 6‖^2 ≤ 1 := by
    norm_num [sum_range_succ] at he
    linarith only [he]
  apply h.trans
  simpa [norm_mul,norm_div,norm_pow] using
    octic_remainder_majorant ‖g 2‖ ‖g 3‖ ‖g 4‖ ‖g 5‖ ‖g 6‖ (norm_nonneg _) e

/- With nonnegative critical-value projections the trace term in the
eighth inverse coefficient has nonnegative projection in that direction. -/
theorem octic_normalized_exterior_projection (q : ℂ[X]) (hq : q.Monic)
    (hd : q.natDegree=8) (hc : IsCentered q) (u : ℂ) (hu : ‖u‖=1)
    (hcv : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖≤1)
    (hproj : ∀ ζ, IsCriticalPoint q ζ → 0≤⟪q.eval ζ,u⟫_ℝ)
    (g H : ℂ → ℂ) (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t) :
    -(53/100) ≤ ⟪iteratedDeriv 8 H 0/((8:ℕ).factorial:ℂ),u⟫_ℝ := by
  obtain ⟨g0,g1,u0,hsqrt,he⟩ := exterior_inverse_jet_equations q 8 hq hd (by decide)
    hc g H hg0 hga hg hH0 hHa hH
  obtain ⟨ζ,S,hζ,_,hs,hmean⟩ := exists_critical_value_first_moment q 8 (by decide) hq hd
  have hc7 : q.coeff 7=0 := by simpa [IsCentered,hd] using hc
  have hh := identity8 q hq hd hc7 _ _ S g0 g1 u0 hsqrt he hs
  simp only [Nat.reduceSub,Nat.cast_ofNat] at hmean
  rw [←hmean,laurent_remainder8_of_sqrt _ _ u0 hsqrt] at hh
  let r := laurentRemainder8 (fun j => PowerSeries.coeff j (analyticTaylorSeries g))
  have hr : ‖r‖ ≤ 53/100 := octic_laurent_remainder_bound _
    (polynomial_exterior_area_bound q hq (by omega) hc hcv g hg0 hga hg 5)
  have hcoef : iteratedDeriv 8 H 0/((8:ℕ).factorial:ℂ) =
       (1/16:ℝ) • (∑ i, q.eval (ζ i)) + r := by
    rw [←analyticTaylorSeries_coeff,hh,Complex.real_smul]
    dsimp only [r]; push_cast; ring
  have hm : 0 ≤ ∑ i, ⟪q.eval (ζ i),u⟫_ℝ := sum_nonneg (fun i _ => hproj (ζ i) (hζ i))
  have hn := abs_real_inner_le_norm r u
  rw [hu,mul_one] at hn
  rw [hcoef,inner_add_left,real_inner_smul_left,sum_inner]
  linarith only [hr,(abs_le.mp hn).1,hm]

end
end Erdos114H4R2H3ArcH1

open Polynomial Metric Set
open scoped InnerProductSpace
open Erdos114H4R2H3ArcH1
theorem result : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro q hq hd hc hcv u hu hproj g H hg0 hga hg hH0 hH1 hHa hH
  have hp (t : ℂ) (ht : t ∈ ball 0 1) :
      bivariateEval (homogenizedPolynomial q) t (g t) = 1 := by
    simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hg t ht, ← hd]
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hk)))
    · intro k hk hnk
      rw [notMem_support_iff.mp hnk, zero_mul, zero_mul]
  exact Erdos114H4R2H3ArcH1.octic_normalized_exterior_projection q hq hd
    (by simpa [Erdos114H4R2H3ArcH1.IsCentered, hd] using hc)
    u hu hcv hproj g H hg0 hga hp hH0 hHa hH

end Child0

namespace Child1

noncomputable section
section

open MvPolynomial
open scoped BigOperators

namespace EHP

theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, eval_X, hsum] using! HasDerivAt.mul hP (hf j)

def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P

theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H

theorem bivariateEval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : MvPolynomial (Fin 2) ℂ) (t y : E → ℂ) (z : E)
    (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w => bivariateEval P (t w) (y w)) z := by
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption

theorem bivariateEval_continuous (P : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun x : ℂ × ℂ => bivariateEval P x.1 x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (bivariateEval_analyticAt P Prod.fst Prod.snd x
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x)).continuousAt

end EHP

end
section

/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/- Geometric length, including the possibility of infinity. -/
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)

/- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1

/- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

/- Exact algebraic description of the equality family. -/
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl

@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (model n).eval z = z ^ n - 1 := by simp [model]

@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (extremalPolynomial n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [extremalPolynomial]

/- The unit-modulus formulation is exactly the exponential formulation
in the paper; it does not enlarge the proposed equality family. -/
end EHP

end
section

open Polynomial

namespace EHP

def IsCriticalPoint (p : ℂ[X]) (ζ : ℂ) : Prop := p.derivative.eval ζ = 0

end EHP

end
section

open Polynomial
open scoped MeasureTheory

namespace EHP

end EHP

end
section

open Polynomial

namespace EHP

end EHP

end
section

open Polynomial

namespace EHP

/- A global maximizer, with the admissible degree and leading coefficient
included in its definition. This predicate does not assert existence. -/
end EHP

end
section

open Polynomial Filter
open scoped Topology

namespace EHP

/- Coefficient convergence in a fixed degree allows each root of the limit,
including a multiple root, to be approached by roots of the sequence.
No continuous labeling of all roots is assumed. -/
end EHP

end
section

open Polynomial Filter
open scoped Topology

namespace EHP

/- Coordinates for all monic degree-`n` polynomials; centering is the
vanishing of the final entry. -/
end EHP

end
section

open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

theorem monic_sub_C_of_positive_degree (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w : ℂ) : (p - C w).Monic :=
  hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))

end EHP

end
section

open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

theorem norm_le_of_monic_eval_le (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (C₀ R : ℝ) (hC : 0 ≤ C₀) (hR : 0 ≤ R)
    (hc : ∀ j < p.natDegree, ‖p.coeff j‖ ≤ C₀) (z : ℂ) (hz : ‖p.eval z‖ ≤ R) :
    ‖z‖ ≤ C₀ + R + 1 := by
  let q := p - C (p.eval z)
  let B : ℝ≥0 := ⟨C₀ + R, by positivity⟩
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp hn _
  have hd : q.natDegree = p.natDegree := natDegree_sub_C
  have hcoeff (j : ℕ) (hj : j < q.natDegree) : ‖q.coeff j‖₊ ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ‖q.coeff j‖ ≤ C₀ + R
    have H := hc j (by simpa only [hd] using hj)
    dsimp [q]
    rw [coeff_sub, coeff_C]
    split_ifs with hj0
    · exact (norm_sub_le _ _).trans (add_le_add H hz)
    · simpa only [sub_zero] using H.trans (by linarith)
  have hcb : q.cauchyBound ≤ B + 1 := by
    simp only [cauchyBound, hq.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add (Finset.sup_le (fun j hj => hcoeff j (Finset.mem_range.mp hj))) le_rfl
  have hzroot : q.IsRoot z := by simp [q, IsRoot]
  have H := (hzroot.norm_lt_cauchyBound hq.ne_zero).le.trans hcb
  exact_mod_cast H

/- A fixed bounded target disk has a common bounded inverse image for
the entire coefficient-convergent monic sequence and its limit. -/
end EHP

end
section

open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

/- In reciprocal exterior coordinates the equation p(f(w))=w^n is
the nonsingular polynomial equation H(t,y)=1, with t=1/w and y=t*f(w). -/
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j

theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]

theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]

theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)

theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]

theorem scaleRoots_derivative_eval_mul (p : ℂ[X]) (t y : ℂ) :
    (p.scaleRoots t).derivative.eval (t * y) * t =
      t ^ p.natDegree * p.derivative.eval y := by
  have H₁ := ((p.scaleRoots t).hasDerivAt (t * y)).comp y ((hasDerivAt_id y).const_mul t)
  have H₂ := (p.hasDerivAt y).const_mul (t ^ p.natDegree)
  simp only [mul_one, Function.comp_def] at H₁
  have he : (fun y => (p.scaleRoots t).eval (t * y)) =
      (fun y => t ^ p.natDegree * p.eval y) := funext (fun y => scaleRoots_eval_mul p y t)
  rw [he] at H₁
  exact H₁.unique H₂

theorem homogenizedPolynomial_partial_ne_zero (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (t y : ℂ) (ht : ‖t‖ < 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y ≠ 0 := by
  rw [homogenizedPolynomial_partial_y]
  by_cases ht0 : t = 0
  · subst t
    rw [homogenizedPolynomial_eval_zero p hp] at hy
    have hy0 : y ≠ 0 := by intro he; rw [he, zero_pow hn.ne'] at hy; exact zero_ne_one hy
    rw [scaleRoots_zero, hp.leadingCoeff, one_smul, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hy0)
  · intro hzero
    have he : t * (y / t) = y := by field_simp
    have H := scaleRoots_derivative_eval_mul p t (y / t)
    rw [he, hzero, zero_mul] at H
    have hd : p.derivative.eval (y / t) = 0 :=
      (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ ht0)
    have hv := hcv (y / t) hd
    rw [homogenizedPolynomial_eval_nonzero p t y ht0] at hy
    have hnorm := congrArg norm hy
    rw [norm_mul, norm_pow, norm_one] at hnorm
    have hpow : ‖t‖ ^ p.natDegree < 1 := pow_lt_one₀ (norm_nonneg t) ht hn.ne'
    have Hle := mul_le_mul_of_nonneg_left hv (pow_nonneg (norm_nonneg t) p.natDegree)
    rw [mul_one, hnorm] at Hle
    exact (not_lt_of_ge Hle) hpow

end EHP

end
section

open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

theorem homogenized_root_norm_le (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (t y : ℂ) (ht : ‖t‖ ≤ 1) (hy : bivariateEval (homogenizedPolynomial p) t y = 1) :
    ‖y‖ ≤ ‖Polynomial.toFn p.natDegree p‖ + 2 := by
  have H := norm_le_of_monic_eval_le (p.scaleRoots t) ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    ‖Polynomial.toFn p.natDegree p‖ 1 (norm_nonneg _) zero_le_one
    (fun j hj => ?_) y (by rw [← homogenizedPolynomial_eval, hy, norm_one])
  · linarith
  · rw [coeff_scaleRoots, norm_mul, norm_pow]
    apply (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg t) ht)).trans
    exact norm_le_pi_norm (Polynomial.toFn p.natDegree p)
      ⟨j, by simpa only [natDegree_scaleRoots] using hj⟩

/- The inverse partial derivative is uniformly bounded on each compact
parameter subdisk. Nonvanishing is derived from the critical-value bound. -/
theorem homogenized_implicit_bounds (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (R : ℝ) (hR : 0 < R) (hR1 : R < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t y : ℂ, ‖t‖ ≤ R →
      bivariateEval (homogenizedPolynomial p) t y = 1 →
      ‖y‖ ≤ B ∧
      ‖(bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y)⁻¹‖ ≤ B := by
  let S : Set (ℂ × ℂ) := {x | ‖x.1‖ ≤ R ∧ bivariateEval (homogenizedPolynomial p) x.1 x.2 = 1}
  let C₀ : ℝ := ‖Polynomial.toFn p.natDegree p‖ + 2
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_eq (bivariateEval_continuous (homogenizedPolynomial p)) continuous_const)
  have hS : IsCompact S :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) C₀)).of_isClosed_subset
      hSclosed (by
        intro x hx
        exact ⟨by simpa only [mem_closedBall, dist_zero_right] using hx.1,
          by simpa only [mem_closedBall, dist_zero_right, C₀] using
            homogenized_root_norm_le p hp hn x.1 x.2 (hx.1.trans hR1.le) hx.2⟩)
  have hne (x : ℂ × ℂ) (hx : x ∈ S) :
      bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2 ≠ 0 :=
    homogenizedPolynomial_partial_ne_zero p hp hn hcv x.1 x.2 (hx.1.trans_lt hR1) hx.2
  have hc : ContinuousOn (fun x : ℂ × ℂ =>
      (bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) x.1 x.2)⁻¹) S :=
    (bivariateEval_continuous _).continuousOn.inv₀ hne
  obtain ⟨B, hB, hbound⟩ := (hS.image_of_continuousOn hc).isBounded.exists_pos_norm_le
  refine ⟨max C₀ B, hB.le.trans (le_max_right _ _), ?_⟩
  intro t y ht hy
  refine ⟨(homogenized_root_norm_le p hp hn t y (ht.trans hR1.le) hy).trans
    (le_max_left _ _), ?_⟩
  exact (hbound _ ⟨(t, y), ⟨ht, hy⟩, rfl⟩).trans (le_max_right _ _)

end EHP

end
section

open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/- Entire Picard iterates are obtained by integrating at each step.
Convergence is a separate assertion below. -/
theorem exists_entire_picard_iterates (V : E → E) (hV : Differentiable ℂ V) (a : E) :
    ∃ F : ℕ → ℂ → E,
      (∀ z, F 0 z = a) ∧
      (∀ k, F k 0 = a) ∧
      (∀ k, Differentiable ℂ (F k)) ∧
      (∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z) := by
  let A := {f : ℂ → E // Differentiable ℂ f}
  have hex (f : A) : ∃ g : ℂ → E, g 0 = a ∧ ∀ z, HasDerivAt g (V (f.val z)) z := by
    obtain ⟨g, hg0, hg⟩ := (hV.comp f.property).isExactOn_univ.with_val_at 0 a
    exact ⟨g, hg0, fun z => hg z (Set.mem_univ z)⟩
  choose g hg0 hg using hex
  let next (f : A) : A := ⟨g f, fun z => (hg f z).differentiableAt⟩
  let initial : A := ⟨fun _ => a, differentiable_const a⟩
  let F (k : ℕ) : A := next^[k] initial
  have hnext (k : ℕ) : F (k + 1) = next (F k) := Function.iterate_succ_apply' next k initial
  refine ⟨fun k => (F k).val, (fun z => rfl), ?_, (fun k => (F k).property), ?_⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (F (k + 1)).val 0 = a
      rw [hnext]
      exact hg0 (F k)
  · intro k z
    change HasDerivAt (F (k + 1)).val (V ((F k).val z)) z
    rw [hnext]
    exact hg (F k) z

theorem picard_iterates_range (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M) :
    ∀ k z, ‖z‖ ≤ r → ‖F k z - a‖ ≤ R := by
  intro k
  induction k with
  | zero => simp [hinit, hR]
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv k w).hasDerivWithinAt)
      (fun w hw => hbound (F k w) (ih w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    rw [hzero, sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hz hM).trans hsize)

theorem picard_iterates_difference (V : E → E) (a : E) (F : ℕ → ℂ → E)
    (hinit : ∀ z, F 0 z = a) (hzero : ∀ k, F k 0 = a)
    (hderiv : ∀ k z, HasDerivAt (F (k + 1)) (V (F k z)) z)
    (r R M L : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∀ k z, ‖z‖ ≤ r → ‖F (k + 1) z - F k z‖ ≤ (M * r) * (L * r) ^ k := by
  have hrange := picard_iterates_range V a F hinit hzero hderiv r R M hr hR hM hsize hbound
  intro k
  induction k with
  | zero =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) => (hderiv 0 w).hasDerivWithinAt)
      (fun w hw => hbound (F 0 w) (hrange 0 w (by simpa using hw)))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [hzero, sub_zero] at H
    simpa only [hinit, pow_zero, mul_one] using
      H.trans (mul_le_mul_of_nonneg_left hz hM)
  | succ k ih =>
    intro z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w (_ : w ∈ closedBall (0 : ℂ) r) =>
        ((hderiv (k + 1) w).sub (hderiv k w)).hasDerivWithinAt)
      (fun w hw => (hlip (F (k + 1) w) (F k w)
        (hrange (k + 1) w (by simpa using hw)) (hrange k w (by simpa using hw))).trans
        (mul_le_mul_of_nonneg_left (ih w (by simpa using hw)) hL))
      (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr)
      (show z ∈ closedBall (0 : ℂ) r by simpa using hz)
    simp only [Pi.sub_apply, hzero, sub_self, sub_zero] at H
    calc
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * ‖z‖ := H
      _ ≤ (L * ((M * r) * (L * r) ^ k)) * r :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = (M * r) * (L * r) ^ (k + 1) := by ring

end EHP

end
section

open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem uniform_limit_of_geometric_differences (F : ℕ → ℂ → E) (a : E)
    (hinit : ∀ z, F 0 z = a) (s : Set ℂ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ k z, z ∈ s → ‖F (k + 1) z - F k z‖ ≤ C * q ^ k) :
    ∃ f : ℂ → E, TendstoUniformlyOn F f atTop s := by
  have hsum : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have HU := tendstoUniformlyOn_tsum_nat hsum hbound
  have HC : TendstoUniformlyOn (fun _ : ℕ => fun _ : ℂ => a) (fun _ => a) atTop s :=
    tendsto_const_nhds.tendstoUniformlyOn_const s
  have H := HC.add HU
  refine ⟨fun z => a + ∑' k, (F (k + 1) z - F k z), ?_⟩
  convert H using 1
  · funext k z
    simp only [Pi.add_apply]
    rw [Finset.sum_range_sub (fun i => F i z), hinit]
    abel
  · rfl

/- Complex local existence is obtained from entire Picard iterates and
locally uniform convergence of both the functions and their derivatives. -/
theorem exists_holomorphic_ode_of_bounds (V : E → E) (hV : Differentiable ℂ V) (a : E)
    (r R M L : ℝ) (hr : 0 < r) (hR : 0 ≤ R) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hsize : M * r ≤ R) (hcontract : L * r < 1)
    (hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M)
    (hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R → ‖V x - V y‖ ≤ L * ‖x - y‖) :
    ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ R) := by
  obtain ⟨F, hinit, hzero, hhol, hderiv⟩ := exists_entire_picard_iterates V hV a
  have hdiff := picard_iterates_difference V a F hinit hzero hderiv r R M L
    hr.le hR hM hL hsize hbound hlip
  obtain ⟨f, HU⟩ := uniform_limit_of_geometric_differences F a hinit (closedBall (0 : ℂ) r)
    (M * r) (L * r) (mul_nonneg hL hr.le) hcontract
    (fun k z hz => hdiff k z (by simpa using hz))
  have HL := (HU.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hhol' : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball (0 : ℂ) r) :=
    Eventually.of_forall (fun k => (hhol k).differentiableOn)
  have hfhol := HL.differentiableOn hhol' isOpen_ball
  refine ⟨f, ?_, ?_, ?_⟩
  · have H := HU.tendsto_at (mem_closedBall_self hr.le)
    exact tendsto_nhds_unique H (by simpa only [hzero] using
      (tendsto_const_nhds (x := a) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a)))
  · intro z hz
    have HD := (HL.deriv hhol' isOpen_ball).tendsto_at hz
    have HD' := HD.comp (tendsto_add_atTop_nat 1)
    have HV := (hV.continuous.continuousAt.tendsto.comp (HL.tendsto_at hz))
    have he : (fun k : ℕ => deriv (F (k + 1)) z) = fun k => V (F k z) :=
      funext (fun k => (hderiv k z).deriv)
    change Tendsto (fun k : ℕ => deriv (F (k + 1)) z) atTop (𝓝 (deriv f z)) at HD'
    rw [he] at HD'
    have hvalue : deriv f z = V (f z) := tendsto_nhds_unique HD' HV
    rw [← hvalue]
    exact (hfhol.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  · intro z hz
    have H := (HU.tendsto_at hz).sub_const a |>.norm
    apply le_of_tendsto H
    exact Eventually.of_forall (fun k =>
      picard_iterates_range V a F hinit hzero hderiv r R M hr.le hR hM hsize hbound
        k z (by simpa using hz))

theorem exists_holomorphic_ode (V : E → E) (hV : AnalyticOnNhd ℂ V Set.univ) (a : E) :
    ∃ r > (0 : ℝ), ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨L, s, hs, hLs⟩ := (hV a (Set.mem_univ a)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨R₀, hR₀, hRs⟩ := Metric.mem_nhds_iff.mp hs
  let R := R₀ / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hsubset : closedBall a R ⊆ s := by
    apply Set.Subset.trans _ hRs
    exact closedBall_subset_ball (by dsimp [R]; linarith)
  have hlip : ∀ x y, ‖x - a‖ ≤ R → ‖y - a‖ ≤ R →
      ‖V x - V y‖ ≤ (L : ℝ) * ‖x - y‖ := by
    intro x y hx hy
    simpa only [dist_eq_norm] using hLs.dist_le_mul x
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hx)) y
      (hsubset (by simpa [mem_closedBall, dist_eq_norm] using hy))
  let M : ℝ := L * R + ‖V a‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound : ∀ x, ‖x - a‖ ≤ R → ‖V x‖ ≤ M := by
    intro x hx
    calc
      ‖V x‖ ≤ ‖V x - V a‖ + ‖V a‖ := norm_le_norm_sub_add _ _
      _ ≤ (L : ℝ) * ‖x - a‖ + ‖V a‖ :=
        add_le_add (hlip x a hx (by simpa using hR.le)) le_rfl
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx L.coe_nonneg) le_rfl
  let r : ℝ := min (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ R := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp (min_le_left
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (M + 1) ≤ R at H
    nlinarith
  have hcontract : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp (min_le_right
      (R / (M + 1)) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hd : Differentiable ℂ V := differentiableOn_univ.mp hV.differentiableOn
  obtain ⟨f, hf0, hf, _⟩ := exists_holomorphic_ode_of_bounds V hd a r R M L hr hR.le hM
    L.coe_nonneg hsize hcontract hbound hlip
  exact ⟨r, hr, f, hf0, hf⟩

end EHP

end
section

open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem holomorphic_ode_unique_on_closedBall (V : ℂ → E → E) (f g : ℂ → E)
    (r L : ℝ) (hr : 0 ≤ r) (hL : 0 ≤ L) (hsmall : L * r < 1)
    (hf : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt f (V z (f z)) z)
    (hg : ∀ z ∈ closedBall (0 : ℂ) r, HasDerivAt g (V z (g z)) z)
    (hfg : f 0 = g 0)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖V z (f z) - V z (g z)‖ ≤ L * ‖f z - g z‖) :
    Set.EqOn f g (closedBall (0 : ℂ) r) := by
  have hcontf : ContinuousOn f (closedBall (0 : ℂ) r) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hcontg : ContinuousOn g (closedBall (0 : ℂ) r) :=
    fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖f z - g z‖) (closedBall (0 : ℂ) r) :=
    (hcontf.sub hcontg).norm
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hcont
  have hnormc : ‖c‖ ≤ r := by simpa using hc
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hf z hz).sub (hg z hz)).hasDerivWithinAt)
    (fun z hz => (hbound z hz).trans (mul_le_mul_of_nonneg_left (hmax hz) hL))
    (convex_closedBall (0 : ℂ) r) (mem_closedBall_self hr) hc
  simp only [Pi.sub_apply, hfg, sub_self, sub_zero] at H
  have H' : ‖f c - g c‖ ≤ (L * r) * ‖f c - g c‖ := by
    calc
      _ ≤ (L * ‖f c - g c‖) * ‖c‖ := H
      _ ≤ (L * ‖f c - g c‖) * r := mul_le_mul_of_nonneg_left hnormc (by positivity)
      _ = _ := by ring
  have hz : ‖f c - g c‖ = 0 := by nlinarith [norm_nonneg (f c - g c)]
  intro z hzr
  have Hlast := hmax hzr
  change ‖f z - g z‖ ≤ ‖f c - g c‖ at Hlast
  rw [hz] at Hlast
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm Hlast (norm_nonneg _)))

theorem holomorphic_ode_eventually_unique (V : E → E) (a : E)
    (hV : AnalyticAt ℂ V a) (f g : ℂ → E)
    (hf : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt f (V (f z)) z)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : f =ᶠ[𝓝 (0 : ℂ)] g := by
  obtain ⟨L, U, hU, hLip⟩ := hV.hasStrictFDerivAt.exists_lipschitzOnWith
  have hfr : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ U :=
    hf.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (f 0)
      rw [hf0]
      exact hU)
  have hgr : ∀ᶠ z in 𝓝 (0 : ℂ), g z ∈ U :=
    hg.self_of_nhds.continuousAt.tendsto.eventually (by
      change U ∈ 𝓝 (g 0)
      rw [hg0]
      exact hU)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hf.and hg).and (hfr.and hgr))
  let r : ℝ := min (ε / 2) (1 / (2 * ((L : ℝ) + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hre : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hsmall : (L : ℝ) * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * ((L : ℝ) + 1))).mp
      (min_le_right (ε / 2) (1 / (2 * ((L : ℝ) + 1))))
    change r * (2 * ((L : ℝ) + 1)) ≤ 1 at H
    nlinarith
  have hb (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :=
    hball z (closedBall_subset_ball hre hz)
  have H := holomorphic_ode_unique_on_closedBall (fun _ => V) f g r L hr.le
    L.coe_nonneg hsmall (fun z hz => (hb z hz).1.1) (fun z hz => (hb z hz).1.2)
    (hf0.trans hg0.symm) (fun z hz => by
      simpa only [dist_eq_norm] using hLip.dist_le_mul (f z) (hb z hz).2.1
        (g z) (hb z hz).2.2)
  exact Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) hr) H

theorem holomorphic_ode_unique (V : E → E) (a : E) (hV : AnalyticAt ℂ V a)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hf0 : f 0 = a) (hg0 : g 0 = a) : Set.EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  apply hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc h0
  exact holomorphic_ode_eventually_unique V a hV f g
    (Filter.mem_of_superset (hU.mem_nhds h0) hf)
    (Filter.mem_of_superset (hU.mem_nhds h0) hg) hf0 hg0

end EHP

end
section

open Metric

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/- On a bounded set of initial states an entire vector field has a
uniform positive complex existence radius. -/
theorem exists_uniform_holomorphic_ode_radius_with_bounds (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, ‖f z - a‖ ≤ 1) ∧
      (∀ z ∈ ball (0 : ℂ) r, ‖f z - a‖ ≤ M * ‖z‖) := by
  have hK := isCompact_closedBall (0 : E) (B + 1)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (hV.continuousOn.mono (Set.subset_univ _))
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn
    (hV.fderiv.continuousOn.mono (Set.subset_univ _))
  let M : ℝ := max M₀ 0
  let L : ℝ := max L₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let r : ℝ := min (1 / (M + 1)) (1 / (2 * (L + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hsize : M * r ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (min_le_left (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (M + 1) ≤ 1 at H
    nlinarith
  have hcontract : L * r < 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 2 * (L + 1))).mp
      (min_le_right (1 / (M + 1)) (1 / (2 * (L + 1))))
    change r * (2 * (L + 1)) ≤ 1 at H
    nlinarith
  refine ⟨r, hr, M, hM, fun a ha => ?_⟩
  have hsub (x : E) (hx : ‖x - a‖ ≤ 1) : x ∈ closedBall (0 : E) (B + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    calc
      ‖x‖ ≤ ‖x - a‖ + ‖a‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add hx ha
      _ = B + 1 := by ring
  have hbound (x : E) (hx : ‖x - a‖ ≤ 1) : ‖V x‖ ≤ M :=
    (hM₀ x (hsub x hx)).trans (le_max_left _ _)
  have hlip (x y : E) (hx : ‖x - a‖ ≤ 1) (hy : ‖y - a‖ ≤ 1) :
      ‖V x - V y‖ ≤ L * ‖x - y‖ := by
    exact (convex_closedBall (0 : E) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hV z (Set.mem_univ _)).differentiableAt)
      (fun z hz => (hL₀ z hz).trans (le_max_left _ _)) (hsub y hy) (hsub x hx)
  obtain ⟨f, hf0, hf, hfb⟩ := exists_holomorphic_ode_of_bounds V
    (differentiableOn_univ.mp hV.differentiableOn) a r 1 M L hr zero_le_one hM hL
    hsize hcontract hbound hlip
  refine ⟨f, hf0, hf, hfb, ?_⟩
  intro z hz
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hf t ht).hasDerivWithinAt)
    (fun t ht => hbound (f t) (hfb t (ball_subset_closedBall ht)))
    (convex_ball (0 : ℂ) r) (mem_ball_self hr) hz
  simpa only [hf0, sub_zero] using H

theorem exists_uniform_holomorphic_ode_radius (V : E → E)
    (hV : AnalyticOnNhd ℂ V Set.univ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ a : E, ‖a‖ ≤ B → ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z := by
  obtain ⟨r, hr, _, _, H⟩ := exists_uniform_holomorphic_ode_radius_with_bounds V hV B hB
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨f, h0, hf, _, _⟩ := H a ha
  exact ⟨f, h0, hf⟩

end EHP

end
section

open Metric Filter Set
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem holomorphic_ode_unique_at (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f g : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (c : ℂ) (hc : c ∈ U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (hg : ∀ z ∈ U, HasDerivAt g (V (g z)) z)
    (hfg : f c = g c) : EqOn f g U := by
  have hfhol : AnalyticOnNhd ℂ f U :=
    (show DifferentiableOn ℂ f U from
      fun z hz => (hf z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hghol : AnalyticOnNhd ℂ g U :=
    (show DifferentiableOn ℂ g U from
      fun z hz => (hg z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), c + z ∈ U := by
    have ht : Tendsto (fun z : ℂ => c + z) (𝓝 0) (𝓝 c) := by
      have H : Continuous (fun z : ℂ => c + z) := by fun_prop
      simpa only [add_zero] using H.tendsto 0
    exact ht.eventually (hU.mem_nhds hc)
  have hf' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => f (c + t)) (V (f (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hf (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have hg' : ∀ᶠ z in 𝓝 (0 : ℂ), HasDerivAt (fun t => g (c + t)) (V (g (c + z))) z := by
    filter_upwards [hnear] with z hz
    simpa only [one_smul, Function.comp_apply] using!
      (hg (c + z) hz).scomp z ((hasDerivAt_id z).const_add c)
  have H := holomorphic_ode_eventually_unique V (f c) (hV (f c) (mem_univ _))
    (fun t => f (c + t)) (fun t => g (c + t)) hf' hg'
    (by simp) (by simpa using hfg.symm)
  have ht : Tendsto (fun z : ℂ => z - c) (𝓝 c) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => z - c) := by fun_prop
    simpa only [sub_self] using H.tendsto c
  have H' : f =ᶠ[𝓝 c] g := by
    filter_upwards [H.comp_tendsto ht] with z hz
    change f (c + (z - c)) = g (c + (z - c)) at hz
    have he : c + (z - c) = z := by ring
    simpa only [he] using hz
  exact hfhol.eqOn_of_preconnected_of_eventuallyEq hghol hUc hc H'

theorem glue_holomorphic_ode {ι : Type*} (V : E → E)
    (U : ι → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : ι → ℂ → E)
    (hf : ∀ i z, z ∈ U i → HasDerivAt (f i) (V (f i z)) z)
    (hcompat : ∀ i j z, z ∈ U i → z ∈ U j → f i z = f j z) :
    ∃ g : ℂ → E, (∀ i, EqOn g (f i) (U i)) ∧
      ∀ z ∈ ⋃ i, U i, HasDerivAt g (V (g z)) z := by
  classical
  let g : ℂ → E := fun z => if h : ∃ i, z ∈ U i then f h.choose z else 0
  have heq (i : ι) (z : ℂ) (hz : z ∈ U i) : g z = f i z := by
    have H : ∃ j, z ∈ U j := ⟨i, hz⟩
    dsimp [g]
    rw [dif_pos H]
    exact hcompat H.choose i z H.choose_spec hz
  refine ⟨g, heq, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have H : g =ᶠ[𝓝 z] f i := Filter.mem_of_superset ((hU i).mem_nhds hi) (heq i)
  rw [heq i z hi]
  exact (hf i z hi).congr_of_eventuallyEq H

/- Uniform local existence extends a bounded solution on a disk by a
fixed positive amount. Agreement on overlaps follows from uniqueness. -/
theorem extend_holomorphic_ode_ball (V : E → E) (hV : AnalyticOnNhd ℂ V univ)
    (f : ℂ → E) (r δ B : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hf : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z)
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B)
    (hex : ∀ a : E, ‖a‖ ≤ B → ∃ g : ℂ → E, g 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) δ, HasDerivAt g (V (g z)) z) :
    ∃ g : ℂ → E, EqOn g f (ball (0 : ℂ) r) ∧
      ∀ z ∈ ball (0 : ℂ) (r + δ), HasDerivAt g (V (g z)) z := by
  classical
  choose G hG0 hG using fun c : ball (0 : ℂ) r => hex (f c) (hbound c c.property)
  let H : ball (0 : ℂ) r → ℂ → E := fun c z => G c (z - c)
  have hH (c : ball (0 : ℂ) r) (z : ℂ) (hz : z ∈ ball (c : ℂ) δ) :
      HasDerivAt (H c) (V (H c z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa [dist_eq_norm] using hz
    simpa only [H, one_smul, Function.comp_apply] using!
      (hG c (z - c) hz').scomp z ((hasDerivAt_id z).sub_const (c : ℂ))
  have hcenter (c : ball (0 : ℂ) r) : H c c = f c := by simpa [H] using hG0 c
  have hlocal (c : ball (0 : ℂ) r) : EqOn (H c) f (ball (c : ℂ) δ ∩ ball 0 r) :=
    holomorphic_ode_unique_at V hV (H c) f _ (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball 0 r)).isPreconnected c
      ⟨mem_ball_self hδ, c.property⟩
      (fun z hz => hH c z hz.1) (fun z hz => hf z hz.2) (hcenter c)
  have hcompat (c d : ball (0 : ℂ) r) (z : ℂ)
      (hc : z ∈ ball (c : ℂ) δ) (hd : z ∈ ball (d : ℂ) δ) : H c z = H d z := by
    let m : ℂ := midpoint ℝ (c : ℂ) (d : ℂ)
    have hdist : dist (c : ℂ) (d : ℂ) < 2 * δ := by
      have := dist_triangle (c : ℂ) z (d : ℂ)
      rw [dist_comm (c : ℂ) z] at this
      simp only [mem_ball] at hc hd
      linarith
    have hmc : m ∈ ball (c : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmd : m ∈ ball (d : ℂ) δ := by
      simp only [mem_ball, m, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
      linarith
    have hmr : m ∈ ball (0 : ℂ) r := (convex_ball (0 : ℂ) r).midpoint_mem c.property d.property
    have he := holomorphic_ode_unique_at V hV (H c) (H d) _
      (isOpen_ball.inter isOpen_ball)
      ((convex_ball (c : ℂ) δ).inter (convex_ball (d : ℂ) δ)).isPreconnected m ⟨hmc, hmd⟩
      (fun w hw => hH c w hw.1) (fun w hw => hH d w hw.2)
      ((hlocal c ⟨hmc, hmr⟩).trans (hlocal d ⟨hmd, hmr⟩).symm)
    exact he ⟨hc, hd⟩
  obtain ⟨g, heq, hg⟩ := glue_holomorphic_ode V (fun c : ball (0 : ℂ) r => ball (c : ℂ) δ)
    (fun _ => isOpen_ball) H hH hcompat
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (heq ⟨z, hz⟩ (mem_ball_self hδ)).trans (hcenter ⟨z, hz⟩)
  · intro z hz
    apply hg z
    obtain ⟨c, hc, hcz⟩ := exists_dist_lt_lt (x := (0 : ℂ)) (z := z) hr hδ (by
      simpa only [mem_ball, dist_comm, add_comm] using hz)
    exact mem_iUnion.mpr ⟨⟨c, by simpa only [mem_ball, dist_comm] using hc⟩,
      by simpa only [mem_ball, dist_comm] using hcz⟩

end EHP

end
section

open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/- An a priori bound on all smaller disks gives complex existence on
the prescribed disk; no continuation theorem is assumed. -/
theorem exists_holomorphic_ode_on_ball_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E) (R B : ℝ) (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt f (V (f z)) z := by
  obtain ⟨r₀, hr₀, f₀, hf₀0, hf₀⟩ := exists_holomorphic_ode V hV a
  have hab : ‖a‖ ≤ B := by
    have H := hbound (min r₀ R) (lt_min hr₀ hR) (min_le_right _ _) f₀ hf₀0
      (fun z hz => hf₀ z (ball_subset_ball (min_le_left _ _) hz)) 0
      (mem_ball_self (lt_min hr₀ hR))
    simpa only [hf₀0] using H
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV B
    ((norm_nonneg a).trans hab)
  have H (k : ℕ) : ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) (min (((k : ℝ) + 1) * δ) R), HasDerivAt f (V (f z)) z := by
    induction k with
    | zero =>
      obtain ⟨f, hf0, hf⟩ := hex a hab
      refine ⟨f, hf0, fun z hz => hf z ?_⟩
      apply ball_subset_ball (min_le_left δ R)
      simpa only [Nat.cast_zero, zero_add, one_mul] using hz
    | succ k ih =>
      obtain ⟨f, hf0, hf⟩ := ih
      let r : ℝ := min (((k : ℝ) + 1) * δ) R
      have hr : 0 < r := lt_min (mul_pos (by positivity) hδ) hR
      obtain ⟨g, hgf, hg⟩ := extend_holomorphic_ode_ball V hV f r δ B hr hδ hf
        (hbound r hr (min_le_right _ _) f hf0 hf) hex
      refine ⟨g, (hgf (mem_ball_self hr)).trans hf0, fun z hz => hg z ?_⟩
      apply ball_subset_ball (show min (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R ≤ r + δ from ?_) hz
      dsimp [r]
      by_cases hk : ((k : ℝ) + 1) * δ ≤ R
      · rw [min_eq_left hk]
        have H := min_le_left (((((k + 1 : ℕ) : ℝ)) + 1) * δ) R
        push_cast at H ⊢
        nlinarith
      · rw [min_eq_right (le_of_not_ge hk)]
        exact (min_le_right _ _).trans (le_add_of_nonneg_right hδ.le)
  obtain ⟨k, hk⟩ := exists_nat_gt (R / δ)
  have hkR : R ≤ ((k : ℝ) + 1) * δ := by
    have H := (div_lt_iff₀ hδ).mp hk
    nlinarith
  simpa only [min_eq_right hkR] using H k

/- Boundedness on each compact parameter subdisk yields a solution on
the open unit disk. -/
theorem exists_holomorphic_ode_on_unitDisk_of_bound (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (a : E)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ,
      ∀ r : ℝ, 0 < r → r ≤ R → ∀ f : ℂ → E, f 0 = a →
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt f (V (f z)) z) →
      ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ B) :
    ∃ f : ℂ → E, f 0 = a ∧
      ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (V (f z)) z := by
  classical
  have hex (R : {r : ℝ // 0 < r ∧ r < 1}) :
      ∃ f : ℂ → E, f 0 = a ∧
        ∀ z ∈ ball (0 : ℂ) R.val, HasDerivAt f (V (f z)) z := by
    obtain ⟨B, hB⟩ := hbound R R.property.1 R.property.2
    exact exists_holomorphic_ode_on_ball_of_bound V hV a R B R.property.1 hB
  choose F hF0 hF using hex
  have hcompat (R S : {r : ℝ // 0 < r ∧ r < 1}) (z : ℂ)
      (hRz : z ∈ ball (0 : ℂ) R.val) (hSz : z ∈ ball (0 : ℂ) S.val) : F R z = F S z := by
    have hmin : 0 < min R.val S.val := lt_min R.property.1 S.property.1
    have heq := holomorphic_ode_unique V a (hV a (mem_univ _)) (F R) (F S)
      (ball (0 : ℂ) (min R.val S.val)) isOpen_ball (convex_ball _ _).isPreconnected
      (mem_ball_self hmin)
      (fun w hw => hF R w (ball_subset_ball (min_le_left _ _) hw))
      (fun w hw => hF S w (ball_subset_ball (min_le_right _ _) hw)) (hF0 R) (hF0 S)
    exact heq (by simpa only [mem_ball, lt_min_iff] using And.intro hRz hSz)
  obtain ⟨f, heq, hf⟩ := glue_holomorphic_ode V
    (fun R : {r : ℝ // 0 < r ∧ r < 1} => ball (0 : ℂ) R.val) (fun _ => isOpen_ball)
    F hF hcompat
  refine ⟨f, ?_, ?_⟩
  · let R : {r : ℝ // 0 < r ∧ r < 1} := ⟨1 / 2, by norm_num⟩
    exact (heq R (mem_ball_self R.property.1)).trans (hF0 R)
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    let R : {r : ℝ // 0 < r ∧ r < 1} :=
      ⟨(‖z‖ + 1) / 2, by constructor <;> linarith [norm_nonneg z]⟩
    exact hf z (mem_iUnion.mpr ⟨R, by simp only [mem_ball, dist_zero_right, R]; linarith⟩)

end EHP

end
section

namespace EHP

theorem holomorphic_linear_ode_zero (A f : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hA : AnalyticAt ℂ A 0)
    (hf : ∀ z ∈ U, HasDerivAt f (A z * f z) z) (hf0 : f 0 = 0) :
    ∀ z ∈ U, f z = 0 := by
  let V : ℂ × ℂ → ℂ × ℂ := fun x => (1, A x.1 * x.2)
  have hV : AnalyticAt ℂ V (0, 0) := by
    have hAfst : AnalyticAt ℂ (fun x : ℂ × ℂ => A x.1) (0, 0) :=
      hA.comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (0, 0)) rfl
    exact analyticAt_const.prod (hAfst.mul
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (0, 0)))
  have H := holomorphic_ode_unique V (0, 0) hV
    (fun z : ℂ => (z, f z)) (fun z : ℂ => (z, 0)) U hU hUc h0
    (fun z hz => (hasDerivAt_id z).prodMk (hf z hz))
    (fun z _ => by simpa only [V, mul_zero] using!
      (hasDerivAt_id z).prodMk (hasDerivAt_const z (0 : ℂ)))
    (by simp only [hf0]) rfl
  intro z hz
  exact congrArg Prod.snd (H hz)

end EHP

end
section

open MvPolynomial Metric Set
open scoped Topology

namespace EHP

/- Introducing the reciprocal of the partial derivative makes the
implicit-function differential equation an entire polynomial system. -/
def implicitPolynomialVectorField (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let A := bivariateEval (pderiv 0 P) (x 0) (x 1)
  let B₀ := bivariateEval (pderiv 0 (pderiv 1 P)) (x 0) (x 1)
  let B₁ := bivariateEval (pderiv 1 (pderiv 1 P)) (x 0) (x 1)
  ![1, -A * x 2, -(x 2)^2 * (B₀ + B₁ * (-A * x 2))]

theorem implicitPolynomialVectorField_analytic (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (implicitPolynomialVectorField P) univ := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  have ht := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hy := (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hq := (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hA := bivariateEval_analyticAt (pderiv 0 P) (fun x : Fin 3 → ℂ => x 0)
    (fun x => x 1) x ht hy
  have hB₀ := bivariateEval_analyticAt (pderiv 0 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  have hB₁ := bivariateEval_analyticAt (pderiv 1 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  fin_cases i
  · exact analyticAt_const
  · exact hA.neg.mul hq
  · exact (hq.pow 2).neg.mul (hB₀.add (hB₁.mul (hA.neg.mul hq)))

theorem implicitPolynomialFlow_invariants (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (f : ℂ → Fin 3 → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf0 : f 0 = ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹])
    (hf : ∀ z ∈ U, HasDerivAt f (implicitPolynomialVectorField P (f z)) z) :
    ∀ z ∈ U, f z 0 = z ∧ bivariateEval P z (f z 1) = bivariateEval P 0 a ∧
      f z 2 * bivariateEval (pderiv 1 P) z (f z 1) = 1 := by
  have hcoord (i : Fin 3) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun t => f t i) (implicitPolynomialVectorField P (f z) i) z :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z (hf z hz)
  have ht (z : ℂ) (hz : z ∈ U) : f z 0 = z := by
    have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt (fun t => f t 0 - t) 0 w := by
      simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, sub_self] using!
        (hcoord 0 w hw).sub (hasDerivAt_id w)
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, sub_zero, sub_eq_zero] using H
  let Q := pderiv 1 P
  let W : ℂ → ℂ := fun z => bivariateEval (pderiv 0 Q) (f z 0) (f z 1) +
    bivariateEval (pderiv 1 Q) (f z 0) (f z 1) *
      (-bivariateEval (pderiv 0 P) (f z 0) (f z 1) * f z 2)
  have hQ (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval Q (f z 0) (f z 1)) (W z) z := by
    simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, W, Q] using
      bivariateEval_hasDerivAt Q (fun z => f z 0) (fun z => f z 1) _ _ z
        (hcoord 0 z hz) (hcoord 1 z hz)
  have hprod (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
        ((-f z 2 * W z) * (f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)) z := by
    convert! ((hcoord 2 z hz).mul (hQ z hz)).sub_const 1 using 1
    simp [implicitPolynomialVectorField, W, Q]
    ring
  have ha (i : Fin 3) : AnalyticAt ℂ (fun z => f z i) 0 :=
    ((show DifferentiableOn ℂ (fun z => f z i) U from
      fun z hz => (hcoord i z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU) 0 h0
  have hWa : AnalyticAt ℂ W 0 :=
    (bivariateEval_analyticAt (pderiv 0 Q) _ _ _ (ha 0) (ha 1)).add
      ((bivariateEval_analyticAt (pderiv 1 Q) _ _ _ (ha 0) (ha 1)).mul
        ((bivariateEval_analyticAt (pderiv 0 P) _ _ _ (ha 0) (ha 1)).neg.mul (ha 2)))
  have hzero := holomorphic_linear_ode_zero (fun z => -f z 2 * W z)
    (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
    U hU hUc h0 ((ha 2).neg.mul hWa) hprod
    (by simp [hf0, Q, hpartial])
  have hmul (z : ℂ) (hz : z ∈ U) :
      f z 2 * bivariateEval Q (f z 0) (f z 1) = 1 := sub_eq_zero.mp (hzero z hz)
  have hPder (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval P (f z 0) (f z 1)) 0 z := by
    convert bivariateEval_hasDerivAt P (fun z => f z 0) (fun z => f z 1) _ _ z
      (hcoord 0 z hz) (hcoord 1 z hz) using 1
    simp only [implicitPolynomialVectorField, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    have H := hmul z hz
    dsimp only [Q] at H
    linear_combination bivariateEval (pderiv 0 P) (f z 0) (f z 1) * H
  intro z hz
  refine ⟨ht z hz, ?_, ?_⟩
  · have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hPder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hPder w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, Matrix.cons_val_one, ht z hz] using H
  · simpa only [Q, ht z hz] using hmul z hz

/- A bounded implicit root and reciprocal partial derivative extend
holomorphically throughout the disk. The bounds are hypotheses to be
verified from the particular polynomial, not added axioms. -/
theorem exists_polynomial_implicit_function_on_disk (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t y : ℂ, ‖t‖ ≤ R → bivariateEval P t y = bivariateEval P 0 a →
        ‖y‖ ≤ B ∧ ‖(bivariateEval (pderiv 1 P) t y)⁻¹‖ ≤ B) :
    ∃ g : ℂ → ℂ, g 0 = a ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval P t (g t) = bivariateEval P 0 a ∧
        bivariateEval (pderiv 1 P) t (g t) ≠ 0 := by
  let init : Fin 3 → ℂ := ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹]
  obtain ⟨f, hf0, hf⟩ := exists_holomorphic_ode_on_unitDisk_of_bound
    (implicitPolynomialVectorField P) (implicitPolynomialVectorField_analytic P) init (by
      intro R hR hR1
      obtain ⟨B, hB, hBbound⟩ := hbound R hR hR1
      refine ⟨max 1 B, ?_⟩
      intro r hr hrR f hf0 hf z hz
      have hinv := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) r)
        isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf0 hf z hz
      have hzR : ‖z‖ ≤ R := (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz).le.trans hrR
      obtain ⟨hy, hq⟩ := hBbound z (f z 1) hzR hinv.2.1
      have hqeq : f z 2 = (bivariateEval (pderiv 1 P) z (f z 1))⁻¹ := by
        have hne : bivariateEval (pderiv 1 P) z (f z 1) ≠ 0 := by
          intro he; rw [he, mul_zero] at hinv; exact zero_ne_one hinv.2.2
        apply (mul_eq_one_iff_eq_inv₀ hne).mp
        exact hinv.2.2
      apply (pi_norm_le_iff_of_nonneg (le_max_left 1 B |>.trans' zero_le_one)).mpr
      intro i
      fin_cases i
      · change ‖f z 0‖ ≤ max 1 B
        rw [hinv.1]
        exact (hzR.trans hR1.le).trans (le_max_left _ _)
      · exact hy.trans (le_max_right _ _)
      · change ‖f z 2‖ ≤ max 1 B
        rw [hqeq]
        exact hq.trans (le_max_right _ _))
  have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  refine ⟨fun t => f t 1, ?_, ?_, ?_⟩
  · simp [hf0, init]
  · exact (show DifferentiableOn ℂ (fun t => f t 1) (ball (0 : ℂ) 1) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  · intro t ht
    have H := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf0 hf t ht
    refine ⟨H.2.1, ?_⟩
    intro he
    have heq := H.2.2
    rw [he, mul_zero] at heq
    exact zero_ne_one heq

end EHP

end
section

open MvPolynomial Metric Set Filter
open scoped Topology

namespace EHP

end EHP

end
section

open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

end EHP

end
section

open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

theorem exists_exterior_multiplier_on_unitDisk (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial p) t (g t) = 1 ∧
        bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t (g t) ≠ 0 := by
  have hinit : bivariateEval (homogenizedPolynomial p) 0 1 = 1 := by
    rw [homogenizedPolynomial_eval_zero p hp, one_pow]
  have hpartial := homogenizedPolynomial_partial_ne_zero p hp hn hcv 0 1
    (by norm_num) hinit
  obtain ⟨g, hg0, hga, hg⟩ := exists_polynomial_implicit_function_on_disk
    (homogenizedPolynomial p) 1 hpartial (by
      intro R hR hR1
      simpa only [hinit] using homogenized_implicit_bounds p hp hn hcv R hR hR1)
  exact ⟨g, hg0, hga, by simpa only [hinit] using hg⟩

end EHP

end
section

open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

def inverseFromMultiplier (g : ℂ → ℂ) (w : ℂ) : ℂ := w * g w⁻¹

theorem inverseFromMultiplier_power (p : ℂ[X]) (g : ℂ → ℂ)
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (w : ℂ) (hw : 1 < ‖w‖) : p.eval (inverseFromMultiplier g w) = w ^ p.natDegree := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have H := hg w⁻¹ ht
  rw [homogenizedPolynomial_eval_nonzero p w⁻¹ (g w⁻¹) (inv_ne_zero hw0)] at H
  simp only [div_inv_eq_mul, inv_pow] at H
  have H' := ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hw0)).mp H).symm
  simpa only [inverseFromMultiplier, mul_comm] using H'

end EHP

end
section

open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem analytic_polynomial_lift_of_regular (P : ℂ[X]) (f g : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : AnalyticOnNhd ℂ g U) (hcomp : ∀ z ∈ U, P.eval (f z) = g z)
    (hregular : ∀ z ∈ U, P.derivative.eval (f z) ≠ 0) : AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hp := P.hasStrictDerivAt (f z)
  let inv := hp.localInverse P.eval (P.derivative.eval (f z)) (f z) (hregular z hz)
  have hinv : DifferentiableAt ℂ inv (g z) := by
    rw [← hcomp z hz]
    exact (hp.to_localInverse (hregular z hz)).hasDerivAt.differentiableAt
  have he : f =ᶠ[𝓝 z] fun w => inv (g w) := by
    have H := (hf.continuousAt (hU.mem_nhds hz)).tendsto.eventually
      (hp.eventually_left_inverse (hregular z hz))
    filter_upwards [H, hU.mem_nhds hz] with w hw hwU
    rw [hcomp w hwU] at hw
    exact hw.symm
  exact ((hinv.comp z (hg z hz).differentiableAt).congr_of_eventuallyEq he).differentiableWithinAt

/- A nonvanishing holomorphic function on a disk with value one at
the center has a holomorphic square root normalized to one there. -/
theorem exists_normalized_analytic_square_root (J : ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hne : ∀ β ∈ ball (0 : ℂ) R, J β ≠ 0) (hJ0 : J 0 = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β ∧ H β ≠ 0 ∧ ‖H β‖ ^ 2 = ‖J β‖ := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hsc : IsSimplyConnected (ball (0 : ℂ) R) := by
    have : ContractibleSpace (ball (0 : ℂ) R) := contractibleSpace_ball hR
    change SimplyConnectedSpace (ball (0 : ℂ) R)
    exact inferInstance
  obtain ⟨g, hgc, hgp⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball hJ.continuousOn
    (by rintro ⟨β, hβ, he⟩; exact hne β hβ he) (by norm_num : (2 : ℕ) ≠ 0)
  have hg0p : g 0 ^ 2 = 1 := by rw [hgp, hJ0]
  have hgn (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : g β ≠ 0 := by
    intro he
    have H := hgp β
    simp only [he, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at H
    exact hne β hβ H.symm
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := by
    apply analytic_polynomial_lift_of_regular (X ^ 2) g J _ isOpen_ball hgc hJ
    · intro β _
      simpa only [eval_pow, eval_X] using hgp β
    · intro β hβ
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (hgn β hβ)
  refine ⟨fun β => g β / g 0, div_self (hgn 0 h0), hga.div_const (c := g 0), ?_⟩
  intro β hβ
  have hp : (g β / g 0) ^ 2 = J β := by rw [div_pow, hgp, hg0p, div_one]
  refine ⟨hp, div_ne_zero (hgn β hβ) (hgn 0 h0), ?_⟩
  rw [← norm_pow, hp]

end EHP

end
section

open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

/- The derivative of the inverse map, expressed in the reciprocal
coordinate, extends holomorphically across the origin. -/
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t

theorem exteriorJacobian_analytic (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (exteriorJacobian g) (ball (0 : ℂ) 1) := by
  intro t ht
  exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)

theorem inverseFromMultiplier_hasDerivAt (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
    HasDerivAt (inverseFromMultiplier g) (exteriorJacobian g w⁻¹) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw0))
  convert! hd using 1
  simp only [exteriorJacobian, Function.comp_apply, one_mul, id_eq]
  field_simp
  ring

theorem exteriorJacobian_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : exteriorJacobian g t ≠ 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, exteriorJacobian, hg0]
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [Function.comp_def, inv_inv, mul_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (pow_ne_zero (p.natDegree - 1) (inv_ne_zero ht0))) hd.symm

theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp

/- The square root entering the exterior coefficient formula is an
actual analytic function on the disk. Its constant and linear terms
are fixed by normalization, and no branch is selected pointwise. -/
theorem exists_exterior_jacobian_square_root (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        H t ^ 2 = exteriorJacobian g t ∧ H t ≠ 0 ∧ ‖H t‖ ^ 2 = ‖exteriorJacobian g t‖ := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_normalized_analytic_square_root (exteriorJacobian g) 1
    zero_lt_one (exteriorJacobian_analytic g hga)
    (exteriorJacobian_ne_zero p hn g hg0 hga hg) (by simp [exteriorJacobian, hg0])
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : (fun t => H t ^ 2) =ᶠ[𝓝 0] exteriorJacobian g := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact (hH t ht).1
  have hd := ((hHa 0 h0).differentiableAt.hasDerivAt.pow 2).unique
    ((exteriorJacobian_hasDerivAt_zero g (hga 0 h0)).congr_of_eventuallyEq he)
  have hH1 : deriv H 0 = 0 := by
    simp only [hH0, Nat.cast_ofNat, pow_one, mul_one] at hd
    linear_combination (1 / 2 : ℂ) * hd
  exact ⟨H, hH0, hH1, hHa, hH⟩

end EHP

end

open Polynomial
theorem result : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro q hq hd hu
  have hn : 0 < q.natDegree := by omega
  obtain ⟨g,hg0,hga,hgp⟩ := EHP.exists_exterior_multiplier_on_unitDisk q hq hn
    (fun z hz => hu z hz)
  have hg := fun t ht => (hgp t ht).1
  obtain ⟨H,hH0,hH1,hHa,hHp⟩ := EHP.exists_exterior_jacobian_square_root q hn g hg0 hga hg
  refine ⟨g,H,hg0,hga,?_,hH0,hH1,hHa,fun t ht => (hHp t ht).1⟩
  intro t ht
  have hh := hg t ht
  simp only [EHP.homogenizedPolynomial, EHP.bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hh
  rw [← hh, ← hd]
  symm
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hk)))
  · intro k hk hnk
    rw [notMem_support_iff.mp hnk, zero_mul, zero_mul]

end
end Child1

namespace Child2

noncomputable section
section ParametricCircleIntegralBackport
open MeasureTheory Metric Set Filter
open scoped Real Topology Interval NNReal
variable {𝕜 E H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℂ E] [SMulCommClass 𝕜 ℂ E]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {c : ℂ} {R : ℝ} {s : Set H} {bound : ℂ → ℝ}
section Aux
end Aux
end ParametricCircleIntegralBackport

section
open MvPolynomial
open scoped BigOperators

namespace EHP

theorem mvPolynomial_curve_hasDerivAt {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (f : ℂ → σ → ℂ) (f' : σ → ℂ) (z : ℂ)
    (hf : ∀ i, HasDerivAt (fun t => f t i) (f' i) z) :
    HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
      using hasDerivAt_const z a
  | add P Q hP hQ =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    change HasDerivAt (fun t => MvPolynomial.eval (f t) Q)
      (∑ i, MvPolynomial.eval (f z) (pderiv i Q) * f' i) z at hQ
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using! HasDerivAt.add hP hQ
  | mul_X P j hP =>
    change HasDerivAt (fun t => MvPolynomial.eval (f t) P)
      (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) z at hP
    have hterm (i : σ) : MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i =
        MvPolynomial.eval (f z) (pderiv i P) * f' i * f z j +
          if i = j then MvPolynomial.eval (f z) P * f' j else 0 := by
      by_cases hij : i = j
      · subst i
        simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_self, map_one,
          mul_one, ite_true, eq_self]
        ring
      · simp only [pderiv_mul, map_add, map_mul, eval_X, pderiv_X_of_ne (Ne.symm hij),
          map_zero, mul_zero, add_zero, if_neg hij]
        ring
    have hsum : (∑ i, MvPolynomial.eval (f z) (pderiv i (P * X j)) * f' i) =
        (∑ i, MvPolynomial.eval (f z) (pderiv i P) * f' i) * f z j +
          MvPolynomial.eval (f z) P * f' j := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    simpa only [map_mul, eval_X, hsum] using! HasDerivAt.mul hP (hf j)

def bivariateEval (P : MvPolynomial (Fin 2) ℂ) (t y : ℂ) : ℂ :=
  MvPolynomial.eval ![t, y] P

theorem bivariateEval_hasDerivAt (P : MvPolynomial (Fin 2) ℂ)
    (t y : ℂ → ℂ) (t' y' z : ℂ)
    (ht : HasDerivAt t t' z) (hy : HasDerivAt y y' z) :
    HasDerivAt (fun w => bivariateEval P (t w) (y w))
      (bivariateEval (pderiv 0 P) (t z) (y z) * t' +
        bivariateEval (pderiv 1 P) (t z) (y z) * y') z := by
  have H := mvPolynomial_curve_hasDerivAt P (fun w => ![t w, y w]) ![t', y'] z
    (fun i => by fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, bivariateEval] using H

theorem bivariateEval_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : MvPolynomial (Fin 2) ℂ) (t y : E → ℂ) (z : E)
    (ht : AnalyticAt ℂ t z) (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w => bivariateEval P (t w) (y w)) z := by
  apply AnalyticAt.aeval_mvPolynomial
  intro i
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> assumption

end EHP
end

-- ==== EHP.BivariateDividedDifference
section
open MvPolynomial Complex
namespace EHP

/- Polynomial divided difference in the second variable, evaluated along
two analytic germs. This representation also covers points where they agree. -/
theorem bivariate_analytic_divided_difference (P : MvPolynomial (Fin 2) ℂ)
    (g h : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0) (h0 : g 0=h 0) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ D 0=bivariateEval (pderiv 1 P) 0 (g 0) ∧
      ∀ t, bivariateEval P t (g t)-bivariateEval P t (h t)=(g t-h t)*D t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨fun _=>0,analyticAt_const,by simp [bivariateEval],fun t=>by simp [bivariateEval]⟩
  | add P Q hP hQ =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    obtain ⟨E,hEa,hE0,hE⟩ := hQ
    refine ⟨fun t => D t+E t,hDa.add hEa,by simp [hD0,hE0,bivariateEval],?_⟩
    intro t
    have a := hD t
    have b := hE t
    simp only [bivariateEval,map_add] at *
    linear_combination a+b
  | mul_X P i hP =>
    obtain ⟨D,hDa,hD0,hD⟩ := hP
    fin_cases i
    · refine ⟨fun t => D t*t,hDa.mul analyticAt_id,?_,?_⟩
      · simp [bivariateEval,pderiv_mul]
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,eval_X]
        change bivariateEval P t (g t)*t - bivariateEval P t (h t)*t=(g t-h t)*(D t*t)
        linear_combination t*e
    · refine ⟨fun t => D t*g t + bivariateEval P t (h t),
        (hDa.mul hg).add (bivariateEval_analyticAt P id h 0 analyticAt_id hh),?_,?_⟩
      · simp [bivariateEval,hD0,pderiv_mul,h0]; ring
      · intro t
        have e := hD t
        simp only [bivariateEval,map_mul,eval_X]
        change bivariateEval P t (g t)*g t-bivariateEval P t (h t)*h t =
          (g t-h t)*(D t*g t+bivariateEval P t (h t))
        linear_combination (g t)*e

end EHP
end

-- ==== EHP.AnalyticCoefficientTools
section
open Complex Filter
open scoped Topology BigOperators

namespace EHP

end EHP
end

-- ==== EHP.AnalyticTaylorSeries
section
open Complex Filter
open scoped Topology BigOperators

namespace EHP

/- Formal coefficients obtained from the actual analytic derivatives
at zero. Algebraic operations below require analyticity where needed. -/
def analyticTaylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℂ)

@[simp] theorem analyticTaylorSeries_coeff (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (analyticTaylorSeries f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk n _

@[simp] theorem analyticTaylorSeries_coeff_zero (f : ℂ → ℂ) :
    PowerSeries.coeff 0 (analyticTaylorSeries f) = f 0 := by simp

theorem analyticTaylorSeries_congr (f g : ℂ → ℂ) (he : f =ᶠ[𝓝 (0 : ℂ)] g) :
    analyticTaylorSeries f = analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, he.iteratedDeriv_eq n]

@[simp] theorem analyticTaylorSeries_const (c : ℂ) :
    analyticTaylorSeries (fun _ => c) = PowerSeries.C c := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [analyticTaylorSeries_coeff, iteratedDeriv_const, hn, PowerSeries.coeff_C]

@[simp] theorem analyticTaylorSeries_id :
    analyticTaylorSeries (fun t : ℂ => t) = PowerSeries.X := by
  ext n
  simp only [analyticTaylorSeries_coeff, iteratedDeriv_fun_id_zero, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst n; norm_num
  · simp [hn]

theorem analyticTaylorSeries_sub (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t - g t) = analyticTaylorSeries f - analyticTaylorSeries g := by
  ext n
  simp only [analyticTaylorSeries_coeff, map_sub,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem analyticTaylorSeries_mul (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylorSeries (fun t => f t * g t) = analyticTaylorSeries f * analyticTaylorSeries g := by
  ext n
  rw [analyticTaylorSeries_coeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,
    Finset.sum_div, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [analyticTaylorSeries_coeff]
  rw [Nat.cast_choose ℂ (by have := Finset.mem_range.mp hi; omega)]
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

theorem analyticTaylorSeries_pow (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    analyticTaylorSeries (fun t => f t ^ k) = analyticTaylorSeries f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    have hk : AnalyticAt ℂ (fun t => f t ^ k) 0 := hf.pow k
    rw [analyticTaylorSeries_mul (fun t => f t ^ k) f hk hf, ih]

end EHP
end

-- ==== EHP.Definitions
section
/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/

open Polynomial
open scoped MeasureTheory ENNReal

namespace EHP

/- The polynomial lemniscate, as a set without traversal multiplicities. -/
def lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1}

/- Geometric length, including the possibility of infinity. -/
def length (p : ℂ[X]) : ℝ≥0∞ := μH[1] (lemniscate p)

/- The model of degree `n` appearing in the manuscript. -/
def model (n : ℕ) : ℂ[X] := X ^ n - 1

/- The proposed equality family, with its unit constant written explicitly. -/
def extremalPolynomial (n : ℕ) (z₀ v : ℂ) : ℂ[X] := (X - C z₀) ^ n - C v

/- Exact algebraic description of the equality family. -/
@[simp] theorem mem_lemniscate (p : ℂ[X]) (z : ℂ) :
    z ∈ lemniscate p ↔ ‖p.eval z‖ = 1 := Iff.rfl

@[simp] theorem model_eval (n : ℕ) (z : ℂ) :
    (model n).eval z = z ^ n - 1 := by simp [model]

@[simp] theorem extremalPolynomial_eval (n : ℕ) (z₀ v z : ℂ) :
    (extremalPolynomial n z₀ v).eval z = (z - z₀) ^ n - v := by
  simp [extremalPolynomial]

/- The unit-modulus formulation is exactly the exponential formulation
in the paper; it does not enlarge the proposed equality family. -/
end EHP
end

-- ==== EHP.CriticalValues
section
open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.Symmetries
section
open Polynomial
open scoped MeasureTheory

namespace EHP

end EHP
end

-- ==== EHP.Normalization
section
open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.AlgebraicReduction
section
open Polynomial

namespace EHP

/- A global maximizer, with the admissible degree and leading coefficient
included in its definition. This predicate does not assert existence. -/
end EHP
end

-- ==== EHP.RootContinuity
section
open Polynomial Filter
open scoped Topology

namespace EHP

/- Coefficient convergence in a fixed degree allows each root of the limit,
including a multiple root, to be approached by roots of the sequence.
No continuous labeling of all roots is assumed. -/
end EHP
end

-- ==== EHP.CoefficientSpace
section
open Polynomial Filter
open scoped Topology

namespace EHP

/- Coordinates for all monic degree-`n` polynomials; centering is the
vanishing of the final entry. -/
end EHP
end

-- ==== EHP.LemniscateUniformBound
section
open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

end EHP
end

-- ==== EHP.PolynomialSublevelBound
section
open Polynomial Filter Set
open scoped Topology NNReal

namespace EHP

end EHP
end

-- ==== EHP.HomogenizedPolynomial
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

/- In reciprocal exterior coordinates the equation p(f(w))=w^n is
the nonsingular polynomial equation H(t,y)=1, with t=1/w and y=t*f(w). -/
def homogenizedPolynomial (p : ℂ[X]) : MvPolynomial (Fin 2) ℂ :=
  ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
    MvPolynomial.X 0 ^ (p.natDegree - j) * MvPolynomial.X 1 ^ j

theorem homogenizedPolynomial_eval (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y = (p.scaleRoots t).eval y := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    scaleRoots, eval_finsetSum, eval_monomial]

theorem homogenizedPolynomial_eval_zero (p : ℂ[X]) (hp : p.Monic) (y : ℂ) :
    bivariateEval (homogenizedPolynomial p) 0 y = y ^ p.natDegree := by
  rw [homogenizedPolynomial_eval, scaleRoots_zero, hp.leadingCoeff, one_smul, eval_pow, eval_X]

theorem homogenizedPolynomial_partial_y (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) t y =
      (p.scaleRoots t).derivative.eval y := by
  have H := bivariateEval_hasDerivAt (homogenizedPolynomial p)
    (fun _ => t) (fun z => z) 0 1 y (hasDerivAt_const y t) (hasDerivAt_id y)
  simp only [homogenizedPolynomial_eval, mul_zero, mul_one, zero_add] at H
  exact H.unique ((p.scaleRoots t).hasDerivAt y)

theorem homogenizedPolynomial_eval_nonzero (p : ℂ[X]) (t y : ℂ) (ht : t ≠ 0) :
    bivariateEval (homogenizedPolynomial p) t y = t ^ p.natDegree * p.eval (y / t) := by
  rw [homogenizedPolynomial_eval]
  have he : t * (y / t) = y := by field_simp
  conv_lhs => rw [← he, scaleRoots_eval_mul]

end EHP
end

-- ==== EHP.HomogenizedRootBounds
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

end EHP
end

-- ==== EHP.Deformation.Picard
section
open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/- Entire Picard iterates are obtained by integrating at each step.
Convergence is a separate assertion below. -/
end EHP
end

-- ==== EHP.Deformation.HolomorphicODE
section
open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

end EHP
end

-- ==== EHP.Deformation.ODEUniqueness
section
open Metric Filter
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

end EHP
end

-- ==== EHP.Deformation.UniformExistence
section
open Metric

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/- On a bounded set of initial states an entire vector field has a
uniform positive complex existence radius. -/
end EHP
end

-- ==== EHP.Deformation.Continuation
section
open Metric Filter Set
open scoped Topology

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

end EHP
end

-- ==== EHP.Deformation.GlobalExistence
section
open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]

/- An a priori bound on all smaller disks gives complex existence on
the prescribed disk; no continuation theorem is assumed. -/
end EHP
end

-- ==== EHP.Deformation.LinearODE
section
namespace EHP

end EHP
end

-- ==== EHP.PolynomialImplicitFlow
section
open MvPolynomial Metric Set
open scoped Topology

namespace EHP

/- Introducing the reciprocal of the partial derivative makes the
implicit-function differential equation an entire polynomial system. -/
end EHP
end

-- ==== EHP.PolynomialImplicitUniqueness
section
open MvPolynomial Metric Set Filter
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.BasicGeometry
section
open Polynomial MeasureTheory
open scoped ENNReal

namespace EHP

end EHP
end

-- ==== EHP.RegularLength
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/- A local inverse with nonzero derivative carries a finite-length target
set to a finite-length source set near the base point. -/
end EHP
end

-- ==== EHP.LocalPower
section
open Polynomial

namespace EHP

/- A polynomial has the local normal form of a power map at every point.
The coordinate has nonzero derivative, even at a multiple critical point.
The power identity is global; the chosen coordinate is differentiable locally. -/
end EHP
end

-- ==== EHP.ExteriorCoordinate
section
open Polynomial Filter
open scoped Topology

namespace EHP

/- The reciprocal coordinate at infinity. Near zero its denominator is
the root of the reversed monic polynomial that is close to one. -/
end EHP
end

-- ==== EHP.ExteriorDiskMultiplier
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

end EHP
end

-- ==== EHP.ExteriorGerm
section
open Polynomial Filter Metric Asymptotics
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.RegularFibers
section
open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.PowerCurves
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/- Local differentiability gives a finite-length image of a compact,
finite-length set. No arc-integral identity is used here. -/
end EHP
end

-- ==== EHP.LengthFiniteness
section
open Polynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace EHP

/- Every nonconstant polynomial lemniscate has finite geometric length,
including levels through multiple critical points. -/
end EHP
end

-- ==== EHP.HausdorffDistortion
section
open Polynomial MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

/- A complex derivative controls the distortion of Hausdorff length on
every sufficiently small subset, rather than just on a chosen curve. -/
end EHP
end

-- ==== EHP.ImageLengthMeasure
section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace EHP

/- Pull geometric image length back to the original compact set. -/
end EHP
end

-- ==== EHP.ConformalLength
section
open Polynomial MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

end EHP
end

-- ==== EHP.CircleLength
section
open MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology

namespace EHP

/- Geometric Hausdorff length of a circular arc, with no repeated endpoint. -/
end EHP
end

-- ==== EHP.PowerLine
section
open Polynomial MeasureTheory Metric
open scoped ENNReal NNReal

namespace EHP

end EHP
end

-- ==== EHP.ExteriorSheets
section
open Polynomial Filter Metric
open scoped Topology

namespace EHP

/- A normalized inverse near infinity accounts for every point in each
large fiber. There is no omitted-sheet assumption. -/
end EHP
end

-- ==== EHP.ExteriorUnitDisk
section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

end EHP
end

-- ==== EHP.Deformation.MixedDerivatives
section
open Metric Set Filter MeasureTheory Complex
open scoped Topology Real

namespace EHP

/- Cauchy's formula permits differentiation of a spatial derivative
with respect to a complex parameter. The locally uniform bound is an
explicit hypothesis here, and is proved for the source flow separately. -/
end EHP
end

-- ==== EHP.Deformation.Algebra
section
/-!
# Polynomial division underlying the deformation

This module proves only the algebraic assertions. Existence and continuation
of the parameter-dependent polynomial and source flows are separate obligations.
-/

open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.Deformation.Coefficients
section
open Polynomial

namespace EHP

/- A single polynomial over the coefficient ring represents the whole
space of monic degree-n polynomials. -/
end EHP
end

-- ==== EHP.Deformation.PolynomialFlow
section
open Polynomial Metric

namespace EHP

end EHP
end

-- ==== EHP.Deformation.CoefficientTrajectory
section
open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.Deformation.Quotient
section
open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.Deformation.SourceFlow
section
open Polynomial Metric

namespace EHP

end EHP
end

-- ==== EHP.Deformation.Evaluation
section
open Polynomial Filter
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.Deformation.Mobius
section
namespace EHP

/- The target-plane deformation. Statements involving its pole always
include the necessary nonvanishing hypothesis. -/
end EHP
end

-- ==== EHP.Deformation.LocalLift
section
open Polynomial Metric Filter
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.Deformation.CriticalTrajectory
section
open Polynomial Filter
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.Deformation.JetAlgebra
section
open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.Deformation.JetTrajectory
section
open Polynomial Filter
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.Deformation.CriticalMultiplicity
section
open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.Deformation.CriticalValuesFlow
section
open Polynomial Metric Filter
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.Deformation.CriticalResultant
section
open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.Deformation.FlowUniqueness
section
open Polynomial

namespace EHP

end EHP
end

-- ==== EHP.Deformation.CriticalPropagation
section
open Polynomial Metric Filter
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.CriticalCompactness
section
open Polynomial Filter
open scoped Topology

namespace EHP

/- Scaling the source by `s` while preserving the monic leading term. -/
def scaledCoefficients (n : ℕ) (s : ℝ) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (s : ℂ) ^ (n - j.val) * a j

@[simp] theorem scaledCoefficients_zero (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 0 a = 0 := by
  funext j
  simp [scaledCoefficients, show n - j.val ≠ 0 by omega]

@[simp] theorem scaledCoefficients_one (n : ℕ) (a : Fin n → ℂ) :
    scaledCoefficients n 1 a = a := by
  funext j
  simp [scaledCoefficients]

end EHP
end

-- ==== EHP.Deformation.FlowBounds
section
open Polynomial Metric

namespace EHP

end EHP
end

-- ==== EHP.Deformation.GlobalPolynomialFlow
section
open Polynomial Metric Set

namespace EHP

/- The polynomial part of the Möbius deformation exists throughout the
open parameter disk, including repeated critical points. -/
end EHP
end

-- ==== EHP.Deformation.SourceBound
section
open Polynomial

namespace EHP

/- A source point stays bounded when the monic coefficients and its
polynomial value stay bounded. -/
end EHP
end

-- ==== EHP.Deformation.GlobalSourceFlow
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.Deformation.SourceInjectivity
section
open Polynomial Metric Set

namespace EHP

end EHP
end

-- ==== EHP.Deformation.SourceNeighborhood
section
open Polynomial Metric Set

namespace EHP

end EHP
end

-- ==== EHP.Deformation.Dependence
section
open Metric Set

namespace EHP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/- Complex trajectories satisfy the usual stability estimate along radial
segments. Only a Lipschitz bound along the two trajectories is required. -/
variable [CompleteSpace E] [ProperSpace E]

end EHP
end

-- ==== EHP.Deformation.SourceContinuity
section
open Polynomial Metric Set
open scoped NNReal

namespace EHP

end EHP
end

-- ==== EHP.Deformation.SourceBounds
section
open Polynomial Metric Set

namespace EHP

/- On a compactly contained parameter disk, both the polynomial
coefficients and every source trajectory in the common source
neighborhood lie in one bounded set. -/
end EHP
end

-- ==== EHP.Deformation.AnalyticLift
section
open Polynomial Metric Set Filter
open scoped Topology NNReal

namespace EHP

end EHP
end

-- ==== EHP.Deformation.UnivalentSource
section
open Polynomial Metric Set

namespace EHP

/- The simultaneous deformation admits holomorphic injective source maps
on a common open neighborhood of the original closed lemniscate domain.
Here `R < 1` is arbitrary; parameter boundary values are not asserted. -/
end EHP
end

-- ==== EHP.Deformation.FiberCoverage
section
open Polynomial Metric Set

namespace EHP

end EHP
end

-- ==== EHP.Deformation.SourceDerivative
section
open Polynomial Metric Set Filter
open scoped Topology NNReal

namespace EHP

end EHP
end

-- ==== EHP.Deformation.Jacobian
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/- The spatial derivative satisfies the variational equation, also at
critical points of the initial polynomial. -/
end EHP
end

-- ==== EHP.Deformation.SquareRoot
section
open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

end EHP
end

-- ==== EHP.ExteriorJacobian
section
open Polynomial Complex Filter Metric Set
open scoped Topology

namespace EHP

/- The derivative of the inverse map, expressed in the reciprocal
coordinate, extends holomorphically across the origin. -/
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t

end EHP
end

-- ==== EHP.ExteriorGermVariation
section
open Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem unit_disk_mul_mem {a t : ℂ} (ha : ‖a‖≤1) (ht : t∈ball (0:ℂ) 1) :
    a*t∈ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at ht ⊢
  rw [norm_mul]
  simpa only [one_mul] using mul_lt_mul' ha ht (norm_nonneg _) (by norm_num : (0:ℝ)<1)

theorem iteratedDeriv_unit_disk_dilation (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 1)) (a : ℂ) (ha : ‖a‖≤1) (j : ℕ) :
    iteratedDeriv j (fun t => f (a*t)) 0 = a^j * iteratedDeriv j f 0 := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hdiff : ContDiffOn ℂ j f (ball (0:ℂ) 1) :=
    fun t ht => (hf t ht).contDiffAt.contDiffWithinAt
  have hh := iteratedDerivWithin_comp_const_smul h0 isOpen_ball.uniqueDiffOn hdiff a
    (fun _ ht => unit_disk_mul_mem ha ht)
  rw [mul_zero, iteratedDerivWithin_of_isOpen isOpen_ball h0,
    iteratedDerivWithin_of_isOpen isOpen_ball h0] at hh
  exact hh

/- If two normalized inverse multipliers first differ by t^n K(t), this
determines the nth coefficient of their derivative square roots. -/
theorem exterior_sqrt_coefficient_of_contact (n : ℕ) (hn : 0<n)
    (g k H J K : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hk : AnalyticAt ℂ k 0)
    (hH : AnalyticAt ℂ H 0) (hJ : AnalyticAt ℂ J 0) (hK : AnalyticAt ℂ K 0)
    (hH0 : H 0=1) (hJ0 : J 0=1)
    (hsH : (fun t => H t^2) =ᶠ[𝓝 0] exteriorJacobian g)
    (hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k)
    (he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t)) :
    iteratedDeriv n H 0/(n.factorial:ℂ) - iteratedDeriv n J 0/(n.factorial:ℂ) =
      (1-(n:ℂ))*K 0/2 := by
  let L : ℂ → ℂ := fun t => ((1-(n:ℂ))*K t-t*deriv K t)/(H t+J t)
  have hden : H 0+J 0≠0 := by rw [hH0,hJ0]; norm_num
  have hL : AnalyticAt ℂ L 0 :=
    ((analyticAt_const.mul hK).sub (analyticAt_id.mul hK.deriv)).div (hH.add hJ) hden
  have hnear : ∀ᶠ t in 𝓝 0, H t+J t≠0 := (hH.add hJ).continuousAt.eventually_ne hden
  have hLid : (fun t => H t-J t) =ᶠ[𝓝 0] (fun t => t^n*L t) := by
    filter_upwards [he, he.deriv, hsH, hsJ, hnear, hg.eventually_analyticAt,
      hk.eventually_analyticAt, hK.eventually_analyticAt] with t hval hd hsq₁ hsq₂ hd₀ hgt hkt hKt
    have hd₁ := (hgt.differentiableAt.hasDerivAt.sub hkt.differentiableAt.hasDerivAt).deriv
    have hd₂ := (((hasDerivAt_id t).pow n).mul hKt.differentiableAt.hasDerivAt).deriv
    change deriv (fun w => g w-k w) t = deriv (fun w => w^n*K w) t at hd
    change deriv (fun w => g w-k w) t = deriv g t-deriv k t at hd₁
    rw [hd₁] at hd
    change deriv (fun w : ℂ => w^n*K w) t = _ at hd₂
    rw [hd₂] at hd
    simp only [Pi.pow_apply,id_eq, mul_one] at hd
    have hpower : t*t^(n-1)=t^n := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [pow_succ,mul_comm]
    dsimp only [exteriorJacobian] at hsq₁ hsq₂
    dsimp only [L]
    rw [← mul_div_assoc, eq_div_iff hd₀]
    calc
      (H t-J t)*(H t+J t) = H t^2-J t^2 := by ring
      _ = (g t-k t)-t*(deriv g t-deriv k t) := by rw [hsq₁,hsq₂]; ring
      _ = t^n*((1-(n:ℂ))*K t-t*deriv K t) := by
        rw [hval,hd]
        linear_combination -(n:ℂ)*K t*hpower
  have hc := congrArg (PowerSeries.coeff n) (analyticTaylorSeries_congr _ _ hLid)
  rw [analyticTaylorSeries_sub H J hH hJ, map_sub,
    analyticTaylorSeries_mul (fun t : ℂ => t^n) L (analyticAt_id.pow n) hL,
    analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id n, analyticTaylorSeries_id] at hc
  have hx := PowerSeries.coeff_X_pow_mul (analyticTaylorSeries L) n 0
  simp only [zero_add, analyticTaylorSeries_coeff_zero] at hx
  rw [hx] at hc
  simpa only [analyticTaylorSeries_coeff, L, zero_mul, sub_zero, hH0,hJ0,
    show (1:ℂ)+1=2 by norm_num] using hc

end EHP
end

-- ==== EHP.ExteriorMultiplierNormalization
section
open Polynomial Complex Filter Metric Set Asymptotics
open scoped Topology BigOperators

namespace EHP

theorem homogenizedPolynomial_partial_y_origin (p : ℂ[X]) (hp : p.Monic) :
    bivariateEval (MvPolynomial.pderiv 1 (homogenizedPolynomial p)) 0 1 = p.natDegree := by
  rw [homogenizedPolynomial_partial_y, scaleRoots_zero, hp.leadingCoeff, one_smul,
    derivative_X_pow]
  simp

end EHP
end

-- ==== EHP.AffineExteriorCoefficient
section
open Complex Polynomial Filter Metric Set
open scoped Topology

namespace EHP

/- The change in the nth inverse coefficient under target translation
and scaling. The square roots are normalized by their value at zero. -/
theorem affine_exterior_nth_coefficient (n : ℕ) (hn : 0<n)
    (p q : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=n) (hdq : q.natDegree=n)
    (a c : ℂ) (ha : a≠0) (has : ‖a‖≤1)
    (hq : ∀ z, q.eval z=(a^n)⁻¹*(p.eval (a*z)-c))
    (g H gq Hq : ℂ → ℂ)
    (hg0 : g 0=1) (hga : AnalyticOnNhd ℂ g (ball (0:ℂ) 1))
    (hg : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t)=1)
    (hH0 : H 0=1) (hHa : AnalyticOnNhd ℂ H (ball (0:ℂ) 1))
    (hH : ∀ t∈ball (0:ℂ) 1, H t^2=exteriorJacobian g t)
    (hgq0 : gq 0=1) (hgqa : AnalyticOnNhd ℂ gq (ball (0:ℂ) 1))
    (hgq : ∀ t∈ball (0:ℂ) 1, bivariateEval (homogenizedPolynomial q) t (gq t)=1)
    (hHq0 : Hq 0=1) (hHqa : AnalyticOnNhd ℂ Hq (ball (0:ℂ) 1))
    (hHq : ∀ t∈ball (0:ℂ) 1, Hq t^2=exteriorJacobian gq t) :
    iteratedDeriv n H 0/(n.factorial:ℂ) =
      ((1-(n:ℂ)⁻¹)/2)*c+a^n*(iteratedDeriv n Hq 0/(n.factorial:ℂ)) := by
  let k : ℂ → ℂ := fun t => gq (a*t)
  let J : ℂ → ℂ := fun t => Hq (a*t)
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hk0 : k 0=1 := by simp [k,hgq0]
  have hJ0 : J 0=1 := by simp [J,hHq0]
  have hka : AnalyticAt ℂ k 0 :=
    (hgqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hJa : AnalyticAt ℂ J 0 :=
    (hHqa _ (unit_disk_mul_mem has h0)).comp (analyticAt_const.mul analyticAt_id)
  have hkp (t : ℂ) (ht : t∈ball 0 1) :
      bivariateEval (homogenizedPolynomial p) t (k t)=1+c*t^n := by
    by_cases ht₀ : t=0
    · simp [ht₀,hk0,homogenizedPolynomial_eval_zero p hp,hn.ne']
    have e := hgq (a*t) (unit_disk_mul_mem has ht)
    rw [homogenizedPolynomial_eval_nonzero _ _ _ (mul_ne_zero ha ht₀),hdq,hq,mul_pow] at e
    have e' : a*(gq (a*t)/(a*t))=k t/t := by dsimp only [k]; field_simp
    rw [e'] at e
    have he : t^n*(p.eval (k t/t)-c)=1 := by
      calc
        _ = (a^n*t^n)*((a^n)⁻¹*(p.eval (k t/t)-c)) := by field_simp
        _ = 1 := e
    rw [homogenizedPolynomial_eval_nonzero _ _ _ ht₀,hdp]
    linear_combination he
  have hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    have hqt := hHq (a*t) (unit_disk_mul_mem has ht)
    have hder : deriv k t=deriv gq (a*t)*a := by
      simpa only [k,Function.comp_def,id_eq,mul_one] using
        ((hgqa _ (unit_disk_mul_mem has ht)).differentiableAt.hasDerivAt.comp t
          ((hasDerivAt_id t).const_mul a)).deriv
    change Hq (a*t)^2=k t-t*deriv k t
    rw [hqt,exteriorJacobian,hder]
    dsimp only [k]
    ring
  obtain ⟨D,hDa,hD0,hD⟩ := bivariate_analytic_divided_difference (homogenizedPolynomial p)
    g k (hga 0 h0) hka (hg0.trans hk0.symm)
  rw [hg0,homogenizedPolynomial_partial_y_origin p hp,hdp] at hD0
  have hn₀ : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  have hD₀ : D 0≠0 := hD0 ▸ hn₀
  let K : ℂ → ℂ := fun t => -c/D t
  have hKa : AnalyticAt ℂ K 0 := analyticAt_const.div hDa hD₀
  have he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t) := by
    filter_upwards [isOpen_ball.mem_nhds h0,hDa.continuousAt.eventually_ne hD₀] with t ht hdt
    have hsub := hD t
    rw [hg t ht,hkp t ht] at hsub
    dsimp only [K]
    rw [←mul_div_assoc,eq_div_iff hdt]
    linear_combination -hsub
  have hc := exterior_sqrt_coefficient_of_contact n hn g k H J K
    (hga 0 h0) hka (hHa 0 h0) hJa hKa hH0 hJ0
    (Filter.mem_of_superset (isOpen_ball.mem_nhds h0) hH) hsJ he
  dsimp only [J,K] at hc
  rw [iteratedDeriv_unit_disk_dilation Hq hHqa a has n,hD0] at hc
  have hfac : (1-(n:ℂ))*(-c/(n:ℂ))/2=((1-(n:ℂ)⁻¹)/2)*c := by field_simp; ring
  rw [hfac] at hc
  linear_combination hc

end EHP
end

end

namespace EHP
open Polynomial

theorem bivariateEval_homogenized_sum8 (p : ℂ[X]) (hd : p.natDegree = 8) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y =
      ∑ k ∈ Finset.range (8+1), p.coeff k * t^(8-k) * y^k := by
  simp only [homogenizedPolynomial, bivariateEval, map_sum, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hd]
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero (mem_support_iff.mp hk)))
  · intro k hk hnk
    rw [notMem_support_iff.mp hnk, zero_mul, zero_mul]

end EHP

open Polynomial
theorem result : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro p q hp hd hdq a c ha has hq g H gq Hq hg0 hga hg hH0 hHa hH hgq0 hgqa hgq hHq0 hHqa hHq
  have h := EHP.affine_exterior_nth_coefficient 8 (by decide) p q hp hd hdq a c ha has hq
    g H gq Hq hg0 hga
    (fun t ht => by rw [EHP.bivariateEval_homogenized_sum8 p hd]; exact hg t ht)
    hH0 hHa hH hgq0 hgqa
    (fun t ht => by rw [EHP.bivariateEval_homogenized_sum8 q hdq]; exact hgq t ht)
    hHq0 hHqa hHq
  simpa only [Nat.cast_ofNat] using h

end Child2

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.main Child0.result Child1.result Child2.result
