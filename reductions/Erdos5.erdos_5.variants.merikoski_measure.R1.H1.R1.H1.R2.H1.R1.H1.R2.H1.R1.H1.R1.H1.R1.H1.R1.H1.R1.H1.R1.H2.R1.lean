import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Landau bound with the term of one zero, from the zero-free Landau lemma.
H1, H2, H3 are the same three statements as in the sibling reduction of the
zero-free bound: H1 is Landau's lemma (Jensen + Borel-Caratheodory) for any
holomorphic function on a closed disc, H2 is the growth bound
|L(w, χ)| ≤ B d (|Im w| + 2) for 1/2 ≤ Re w ≤ 4, and H3 is the lower bound
|L(2 + i t, χ)| ≥ c. The main theorem divides out the zero: it applies H1 to
g = dslope L ρ = L(w) / (w - ρ), with the maximum modulus principle on the
disc of radius 1/4 around ρ. Then -Re L'/L = -Re 1/(z - ρ) - Re g'/g.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Filter Real Complex
open scoped Topology BigOperators

-- Landau's lemma on a fixed configuration of discs.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M →
      DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
      (∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖) →
      ∀ z ∈ Metric.closedBall s₀ 1,
        (∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re) →
        -(logDeriv f z).re ≤ A * Real.log M + A

-- Polynomial growth of nonprincipal L-functions in 1/2 ≤ Re w ≤ 4.
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 4 →
        ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|w.im| + 2))

-- Uniform lower bound on the line Re s = 2.
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
      c ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

lemma re_im_of_mem {t r : ℝ} {w : ℂ}
    (hw : w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) r) :
    |w.re - 2| ≤ r ∧ |w.im - t| ≤ r := by
  rw [Metric.mem_closedBall, Complex.dist_eq] at hw
  have h1 := Complex.abs_re_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  have h2 := Complex.abs_im_le_norm (w - ((2 : ℂ) + (t : ℂ) * Complex.I))
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A, hA, hL⟩ ⟨B, hB, hG⟩ ⟨c, hc, hlow⟩
  set K : ℝ := 2 * B / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * B / c := by positivity
    linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨A * (Real.log 5 + Real.log K + 2), by positivity, ?_⟩
  intro d _ hd χ hχ ρ hβ1 hβ2 hρ σ hσ1 hσ2
  have hρeq : ρ = (ρ.re : ℂ) + (ρ.im : ℂ) * Complex.I := (Complex.re_add_im ρ).symm
  set t : ℝ := ρ.im with ht
  set s₀ : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I with hs₀
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hz
  set Lg : ℝ := Real.log ((d : ℝ) * (|t| + 2)) with hLg
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN4 : (4 : ℝ) ≤ (d : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set M : ℝ := K * ((d : ℝ) * (|t| + 2)) with hM
  have hM1 : 1 ≤ M := by nlinarith
  have hfdiff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hc0 : c ≤ ‖χ.LFunction s₀‖ := hlow d χ t
  have hs₀ne : χ.LFunction s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    linarith
  -- growth of L on the disc of radius 3/2 (as in the zero-free case)
  have hbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖χ.LFunction w‖ ≤ M * ‖χ.LFunction s₀‖ := by
    intro w hw
    obtain ⟨hre, him⟩ := re_im_of_mem hw
    rw [abs_le] at hre him
    have hwre1 : 1 / 2 ≤ w.re := by linarith
    have hwre2 : w.re ≤ 4 := by linarith
    have hg := hG d hd χ hχ w hwre1 hwre2
    have hwim : |w.im| + 2 ≤ 2 * (|t| + 2) := by
      have : |w.im| ≤ |t| + 3 / 2 := by
        rw [abs_le]
        constructor <;> cases abs_cases t <;> linarith
      linarith [abs_nonneg t]
    have hstep : B * ((d : ℝ) * (|w.im| + 2)) ≤ 2 * B * ((d : ℝ) * (|t| + 2)) := by
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hwim (mul_nonneg hB.le hd0)
      linarith [h]
    have hKc : 2 * B ≤ K * c := by
      rw [hKdef, add_mul, div_mul_cancel₀ _ hc.ne']
      linarith
    have hN0 : 0 ≤ (d : ℝ) * (|t| + 2) := by linarith
    have hM' : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ M * ‖χ.LFunction s₀‖ := by
      rw [hM]
      have h1 : 2 * B * ((d : ℝ) * (|t| + 2)) ≤ K * c * ((d : ℝ) * (|t| + 2)) :=
        mul_le_mul_of_nonneg_right hKc hN0
      have h2 : K * c * ((d : ℝ) * (|t| + 2)) ≤ K * ((d : ℝ) * (|t| + 2)) * ‖χ.LFunction s₀‖ := by
        have hKN : 0 ≤ K * ((d : ℝ) * (|t| + 2)) := by positivity
        nlinarith
      linarith
    linarith
  -- divide out the zero ρ
  set g : ℂ → ℂ := dslope χ.LFunction ρ with hgdef
  have hgdiff : Differentiable ℂ g := by
    have h := (differentiableOn_dslope (c := ρ) (f := χ.LFunction) Filter.univ_mem).2
      hfdiff.differentiableOn
    exact differentiableOn_univ.1 h
  have hfg : ∀ w, χ.LFunction w = (w - ρ) * g w := by
    intro w
    have h := sub_smul_dslope χ.LFunction ρ w
    rw [smul_eq_mul, hρ, sub_zero] at h
    exact h.symm
  have hs0r : s₀ - ρ = ((2 - ρ.re : ℝ) : ℂ) := by
    rw [hs₀]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hzr : z - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hz]
    conv_lhs => rw [hρeq]
    push_cast
    ring
  have hzre : z.re = σ := by rw [hz]; simp
  have hns0 : ‖s₀ - ρ‖ = 2 - ρ.re := by
    rw [hs0r, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hfs0 : ‖χ.LFunction s₀‖ = (2 - ρ.re) * ‖g s₀‖ := by
    rw [hfg s₀, norm_mul, hns0]
  have hgs0ne : g s₀ ≠ 0 := by
    intro h
    apply hs₀ne
    rw [hfg s₀, h, mul_zero]
  have hgs0pos : 0 < ‖g s₀‖ := norm_pos_iff.2 hgs0ne
  have hfar : ∀ w ∈ Metric.closedBall s₀ (3 / 2), 1 / 4 ≤ ‖w - ρ‖ →
      ‖g w‖ ≤ (5 * M) * ‖g s₀‖ := by
    intro w hw hwρ
    have h1 := hbound w hw
    rw [hfg w, norm_mul, hfs0] at h1
    have hgw0 : 0 ≤ ‖g w‖ := norm_nonneg _
    have h2 : (1 / 4) * ‖g w‖ ≤ M * ((2 - ρ.re) * ‖g s₀‖) := by
      have := mul_le_mul_of_nonneg_right hwρ hgw0
      linarith
    have h3 : M * ((2 - ρ.re) * ‖g s₀‖) ≤ M * ((9 / 8) * ‖g s₀‖) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply mul_le_mul_of_nonneg_right _ hgs0pos.le
      linarith
    nlinarith
  have hgbound : ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖g w‖ ≤ (5 * M) * ‖g s₀‖ := by
    intro w hw
    by_cases hwρ : 1 / 4 ≤ ‖w - ρ‖
    · exact hfar w hw hwρ
    · push Not at hwρ
      have hwb : w ∈ closure (Metric.ball ρ (1 / 4)) := by
        apply subset_closure
        rw [Metric.mem_ball, dist_eq_norm]
        exact hwρ
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        hgdiff.diffContOnCl ?_ hwb
      intro x hx
      rw [frontier_ball ρ (by norm_num : (1 / 4 : ℝ) ≠ 0), mem_sphere_iff_norm] at hx
      apply hfar x _ hx.ge
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖x - s₀‖ = ‖(x - ρ) - (s₀ - ρ)‖ := by ring_nf
        _ ≤ ‖x - ρ‖ + ‖s₀ - ρ‖ := norm_sub_le _ _
        _ ≤ 3 / 2 := by rw [hx, hns0]; linarith
  have h5M1 : 1 ≤ 5 * M := by linarith
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzeros : ∀ w ∈ Metric.closedBall s₀ (5 / 4), g w = 0 → w.re < z.re := by
    intro w _ hw
    rw [hzre]
    by_cases hwρ : w = ρ
    · rw [hwρ]; linarith
    · have hfw : χ.LFunction w = 0 := by rw [hfg w, hw, mul_zero]
      by_contra hge
      push Not at hge
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
        (by linarith) hfw
  have key := hL g s₀ (5 * M) h5M1 hgdiff.differentiableOn hgs0ne hgbound z hzmem hzeros
  -- logarithmic derivative of L = (w - ρ) * g
  have hzρ : z - ρ ≠ 0 := by
    rw [hzr]
    exact_mod_cast (by linarith : σ - ρ.re ≠ 0)
  have hfz : χ.LFunction z ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [hzre]; linarith)
  have hgz : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg z, h, mul_zero]
  have hfeq : χ.LFunction = fun w => (w - ρ) * g w := funext hfg
  have hld : logDeriv χ.LFunction z = 1 / (z - ρ) + logDeriv g z := by
    rw [hfeq, logDeriv_mul (f := fun w => w - ρ) z hzρ hgz
      ((differentiableAt_id).sub_const ρ) (hgdiff z)]
    congr 1
    rw [logDeriv_apply]
    simp
  have hre1 : (1 / (z - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hzr, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hlogM : Real.log (5 * M) = Real.log 5 + Real.log K + Lg := by
    rw [hM, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by linarith) (by linarith)]
    ring
  rw [hld, Complex.add_re, hre1]
  have hfin : A * Real.log (5 * M) + A ≤ A * (Real.log 5 + Real.log K + 2) * Lg := by
    rw [hlogM]
    have : 0 ≤ A * (Real.log 5 + Real.log K + 1) := by positivity
    nlinarith
  linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
