import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The Landau lemma with one zero term follows from the Landau lemma without zero
terms. Divide out the zero: g = dslope f ρ equals f w / (w - ρ) away from ρ and
is holomorphic on the disc (removable singularity). On the circle of radius 3/2
we have |w - ρ| ≥ 1/4, and |s₀ - ρ| ≤ 5/4, so the maximum modulus principle
gives |g| ≤ 5 M |g s₀| on the disc. The zeros of g are zeros of f or ρ itself.
Finally g'/g (z) = f'/f (z) - 1/(z - ρ).
H1: Landau's lemma without zero terms, on the same configuration of discs.
H2: the maximum modulus bound for g = dslope f ρ (elementary).
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Filter Real Complex Metric
open scoped Topology

-- Landau's lemma (no zero term) on a fixed configuration of discs.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ), 1 ≤ M →
      DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
      (∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖) →
      ∀ z ∈ Metric.closedBall s₀ 1,
        (∀ ρ ∈ Metric.closedBall s₀ (5 / 4), f ρ = 0 → ρ.re < z.re) →
        -(logDeriv f z).re ≤ A * Real.log M + A

-- Dividing out a zero: the maximum modulus bound for g = dslope f ρ.
def H2 : Prop :=
  ∀ (f : ℂ → ℂ) (s₀ ρ : ℂ) (M : ℝ), 1 ≤ M →
    DifferentiableOn ℂ f (Metric.closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖) →
    ρ ∈ Metric.closedBall s₀ (5 / 4) → f ρ = 0 →
    ∀ w ∈ Metric.closedBall s₀ (3 / 2), ‖dslope f ρ w‖ ≤ (5 * M) * ‖dslope f ρ s₀‖

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A, hA, hL⟩ hdivb
  have hlog5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  refine ⟨A * (Real.log 5 + 1), by positivity, ?_⟩
  intro f s₀ M hM hdiff hf0 hbd z hz hzeros ρ hρ hfρ
  set g : ℂ → ℂ := dslope f ρ with hgdef
  have hρd : dist ρ s₀ ≤ 5 / 4 := Metric.mem_closedBall.mp hρ
  have hρball : ρ ∈ ball s₀ (3 / 2) := by
    rw [Metric.mem_ball]; linarith
  have hnhds : closedBall s₀ (3 / 2) ∈ 𝓝 ρ :=
    mem_nhds_iff.2 ⟨ball s₀ (3 / 2), ball_subset_closedBall, isOpen_ball, hρball⟩
  have hgdiff : DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) :=
    (differentiableOn_dslope hnhds).2 hdiff
  have hs₀ρ : s₀ ≠ ρ := fun h => hf0 (h ▸ hfρ)
  have hg_of_ne : ∀ w, w ≠ ρ → g w = f w / (w - ρ) := by
    intro w hw
    rw [hgdef, dslope_of_ne _ hw, slope_def_field, hfρ, sub_zero]
  have hdist : ‖s₀ - ρ‖ ≤ 5 / 4 := by
    rw [← dist_eq_norm, dist_comm]; exact hρd
  have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.2 (sub_ne_zero.2 hs₀ρ)
  have hgs₀ : g s₀ = f s₀ / (s₀ - ρ) := hg_of_ne s₀ hs₀ρ
  have hgs₀ne : g s₀ ≠ 0 := by
    rw [hgs₀]; exact div_ne_zero hf0 (sub_ne_zero.2 hs₀ρ)
  have hbd_g : ∀ w ∈ closedBall s₀ (3 / 2), ‖g w‖ ≤ (5 * M) * ‖g s₀‖ :=
    hdivb f s₀ ρ M hM hdiff hf0 hbd hρ hfρ
  have hzeros_g : ∀ ρ' ∈ closedBall s₀ (5 / 4), g ρ' = 0 → ρ'.re < z.re := by
    intro ρ' hρ' hg0
    by_cases h : ρ' = ρ
    · rw [h]; exact hzeros ρ hρ hfρ
    · rw [hg_of_ne ρ' h] at hg0
      have hf' : f ρ' = 0 := by
        rcases div_eq_zero_iff.mp hg0 with h1 | h1
        · exact h1
        · exact absurd (sub_eq_zero.mp h1) h
      exact hzeros ρ' hρ' hf'
  have key := hL g s₀ (5 * M) (by linarith) hgdiff hgs₀ne hbd_g z hz hzeros_g
  -- relate the log derivatives at z
  have hρz : ρ.re < z.re := hzeros ρ hρ hfρ
  have hzne : z ≠ ρ := by
    intro h; rw [h] at hρz; exact lt_irrefl _ hρz
  have hzd : dist z s₀ ≤ 1 := Metric.mem_closedBall.mp hz
  have hz54 : z ∈ closedBall s₀ (5 / 4) := by
    rw [Metric.mem_closedBall]; linarith
  have hfz : f z ≠ 0 := by
    intro h
    have := hzeros z hz54 h
    exact lt_irrefl _ this
  have hzball : z ∈ ball s₀ (3 / 2) := by
    rw [Metric.mem_ball]; linarith
  have hdfz : DifferentiableAt ℂ f z :=
    hdiff.differentiableAt
      (mem_nhds_iff.2 ⟨ball s₀ (3 / 2), ball_subset_closedBall, isOpen_ball, hzball⟩)
  have heq : g =ᶠ[𝓝 z] fun w => f w / (w - ρ) :=
    (eventually_ne_nhds hzne).mono fun w hw => hg_of_ne w hw
  have hlog : logDeriv g z = logDeriv (fun w => f w / (w - ρ)) z := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  have hlin : logDeriv (fun w => w - ρ) z = 1 / (z - ρ) := by
    rw [logDeriv_apply]; simp
  have hdiv : logDeriv (fun w => f w / (w - ρ)) z = logDeriv f z - 1 / (z - ρ) := by
    rw [logDeriv_div (f := f) (g := fun w => w - ρ) z hfz (sub_ne_zero.2 hzne) hdfz
      (by fun_prop), hlin]
  rw [hlog, hdiv, Complex.sub_re] at key
  have hlogM : Real.log (5 * M) = Real.log 5 + Real.log M := by
    rw [Real.log_mul (by norm_num) (by linarith)]
  rw [hlogM] at key
  have hlM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hprod : 0 ≤ A * Real.log 5 * Real.log M := mul_nonneg (mul_nonneg hA.le hlog5) hlM
  nlinarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
