import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

section
namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RA
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ σ t : ℝ, 1 < σ → σ ≤ 2 →
        -(logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re ≤
          C * Real.log ((d : ℝ) * (|t| + 2))

-- Landau bound with the term of one zero ρ = β + i γ, 7/8 < β < 1, at s = σ + i γ.
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 1 < d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ∀ ρ : ℂ, 7 / 8 < ρ.re → ρ.re < 1 → χ.LFunction ρ = 0 →
        ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
          -(logDeriv χ.LFunction ((σ : ℂ) + (ρ.im : ℂ) * Complex.I)).re ≤
            C * Real.log ((d : ℝ) * (|ρ.im| + 2)) - 1 / (σ - ρ.re)

-- Pole bound: -ζ'/ζ (σ) ≤ 1 / (σ - 1) + C for 1 < σ ≤ 2.
def H3 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C

-- 3-4-1 positivity: 3 + 4 cos θ + cos 2θ ≥ 0 applied to the von Mangoldt series.
def H4 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (σ t : ℝ), 1 < σ →
    0 ≤ -3 * (logDeriv riemannZeta (σ : ℂ)).re
      - 4 * (logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * Complex.I)).re
      - (logDeriv (χ ^ 2).LFunction ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)).re
end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RA
end

section
-- Credit: @bigdegenenergy

/-!
Landau bound for -Re L'/L without the Hadamard product.
H1: Landau's lemma (Jensen + Borel-Caratheodory), a statement about any
holomorphic function on a closed disc: if |f| ≤ M |f s₀| on the disc of radius
3/2 and every zero in the disc of radius 5/4 lies to the left of z, then
-Re f'/f (z) ≤ A log M + A for |z - s₀| ≤ 1.
H2: convexity-free growth bound |L(w, χ)| ≤ B d (|Im w| + 2) for 1/2 ≤ Re w ≤ 4
(Abel summation with the trivial character-sum bound).
H3: the lower bound |L(2 + i t, χ)| ≥ c (Möbius inverse series).
The main theorem applies H1 with s₀ = 2 + i t, z = σ + i t, using the Mathlib
nonvanishing of L on Re s ≥ 1 to place all zeros to the left of z.
-/

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RB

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
    OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RA.H1 := by
  rintro ⟨A, hA, hL⟩ ⟨B, hB, hG⟩ ⟨c, hc, hlow⟩
  set K : ℝ := 2 * B / c + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * B / c := by positivity
    linarith
  refine ⟨A * (Real.log K + 2), by
    have := Real.log_nonneg hK1
    positivity, ?_⟩
  intro d _ hd χ hχ σ t hσ1 hσ2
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
  have hdiff : DifferentiableOn ℂ χ.LFunction (Metric.closedBall s₀ (3 / 2)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hc0 : c ≤ ‖χ.LFunction s₀‖ := hlow d χ t
  have hs₀ne : χ.LFunction s₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc0
    linarith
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
  have hzmem : z ∈ Metric.closedBall s₀ 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have : z - s₀ = ((σ - 2 : ℝ) : ℂ) := by
      rw [hz, hs₀]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hzeros : ∀ ρ ∈ Metric.closedBall s₀ (5 / 4), χ.LFunction ρ = 0 → ρ.re < z.re := by
    intro ρ _ hρ
    have hzre : z.re = σ := by rw [hz]; simp
    rw [hzre]
    by_contra hge
    push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by linarith) hρ
  have key := hL χ.LFunction s₀ M hM1 hdiff hs₀ne hbound z hzmem hzeros
  have hlogM : Real.log M = Real.log K + Lg := by
    rw [hM, Real.log_mul (by linarith) (by linarith)]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  calc -(logDeriv χ.LFunction z).re ≤ A * Real.log M + A := key
    _ = A * (Real.log K + 1) + A * Lg := by rw [hlogM]; ring
    _ ≤ A * (Real.log K + 1) * Lg + A * Lg := by
        have : 0 ≤ A * (Real.log K + 1) := by positivity
        nlinarith
    _ = A * (Real.log K + 2) * Lg := by ring

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RB
end

section
-- Credit: @bigdegenenergy

/-!
Landau's lemma on the discs 3/2, 5/4, 1, proved directly (no Hadamard product).
1. Jensen (Mathlib `AnalyticOnNhd.sum_divisor_le`, radii 5/4 and 7/5) bounds the number n of
   zeros of f in the closed disc of radius 5/4 by log M / log (28/25).
2. Local factorization: the zeros in that disc are finite (identity theorem). Strong induction on
   the total analytic order divides them out with dslope. On the circle of radius 3/2 each linear
   factor has size at least 1/4, so each step costs a factor 5 in the growth bound.
3. Zero-free case: a primitive F of g'/g on the disc of radius 5/4 has Re F <= K. Borel-Caratheodory
   gives |F| <= 18 K on radius 9/8, and the Cauchy estimate on radius 1/8 gives |g'/g| <= 144 K.
4. f'/f = sum 1/(z - rho) + g'/g, and Re 1/(z - rho) >= 0 because rho.re < z.re.
-/

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B1

open Complex Metric

lemma cb_sub {s₀ : ℂ} {a b : ℝ} (h : a < b) : closedBall s₀ a ⊆ ball s₀ b :=
  closedBall_subset_ball h

lemma mem_cb {s₀ z : ℂ} {r : ℝ} : z ∈ closedBall s₀ r ↔ ‖z - s₀‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm]

lemma an_of (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) :
    AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
  (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball

theorem landau_zero_free : ∀ (g : ℂ → ℂ) (s₀ : ℂ) (K : ℝ), 0 < K →
    DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) →
    (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) →
    (∀ z ∈ closedBall s₀ (5 / 4), ‖g z‖ ≤ Real.exp K * ‖g s₀‖) →
    ∀ s ∈ closedBall s₀ 1, (-(deriv g s / g s)).re ≤ 144 * K := by
  intro g s₀ M hM0 hgd hne hbd s hs
  rw [mem_cb] at hs
  have hmemU : ∀ z ∈ ball s₀ (5 / 4), ‖z - s₀‖ < 5 / 4 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have hgU : ∀ z ∈ ball s₀ (5 / 4), g z ≠ 0 := fun z hz => hne z (mem_cb.mpr (hmemU z hz).le)
  have han := an_of g s₀ hgd
  have hsub : ball s₀ (5 / 4) ⊆ ball s₀ (3 / 2) := ball_subset_ball (by norm_num)
  have hgdA : ∀ z ∈ ball s₀ (5 / 4), DifferentiableAt ℂ g z := fun z hz =>
    (han z (hsub hz)).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (5 / 4)) := fun z hz =>
    (((han z (hsub hz)).deriv).differentiableAt.div (hgdA z hz) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ (5 / 4), HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h1 := (hgdA z hz).hasDerivAt
    have h2 := ((hF z hz).neg).cexp
    have h3 := h1.mul h2
    have h4 : HasDerivAt (fun w => g w * Complex.exp (-F w))
        (deriv g z * Complex.exp (-F z) +
          g z * (Complex.exp (-F z) * -(deriv g z / g z))) z :=
      h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => rfl))
    have hv : deriv g z * Complex.exp (-F z) +
        g z * (Complex.exp (-F z) * -(deriv g z / g z)) = 0 := by
      field_simp
      ring
    rw [hv] at h4
    exact h4
  have hs0U : s₀ ∈ ball s₀ (5 / 4) := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ (5 / 4), g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (5 / 4)).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hre : ∀ z ∈ ball s₀ (5 / 4), (F z).re ≤ M := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (mem_cb.mpr (hmemU z hz).le)
    have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_closedBall_self (by norm_num)))
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    have hexp : Real.exp (F z).re ≤ Real.exp M := by nlinarith
    exact Real.exp_le_exp.mp hexp
  have hBC : ∀ z, ‖z - s₀‖ ≤ 9 / 8 → ‖F z‖ ≤ 18 * M := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) (5 / 4), s₀ + w ∈ ball s₀ (5 / 4) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw
      exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 (5 / 4)) := by
      intro w hw
      exact ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 (5 / 4)) {z | z.re ≤ M} := by
      intro w hw
      exact hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball, dist_zero_right]
      linarith
    have h0 : (fun w => F (s₀ + w)) 0 = 0 := by simp [hF0]
    have key := Complex.borelCaratheodory_zero hM0 hhd hmaps (by norm_num) hw h0
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    have ht := norm_nonneg (z - s₀)
    calc ‖F z‖ ≤ 2 * M * ‖z - s₀‖ / (5 / 4 - ‖z - s₀‖) := key
      _ ≤ 18 * M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hM0.le]
  have hsU : closedBall s (1 / 8) ⊆ ball s₀ (5 / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ (5 / 4)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1 / 8)
    (hFd.diffContOnCl_ball hsU) (C := 18 * M) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 9 / 8 := by linarith))
  have hsU' : s ∈ ball s₀ (5 / 4) := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 18 * M / (1 / 8) = 144 * M := by ring
  rw [e6] at hcauchy
  rw [Complex.neg_re]
  linarith [neg_abs_le ((deriv g s / g s).re), Complex.abs_re_le_norm (deriv g s / g s)]

lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma diff_dslope' (f : ℂ → ℂ) (s₀ ρ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hρ : ‖ρ - s₀‖ ≤ 5 / 4) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s₀ (3 / 2)) := by
  have hn : closedBall s₀ (3 / 2) ∈ nhds ρ :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)
  exact (Complex.differentiableOn_dslope hn).mpr hf

lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 5 / 4) :
    ∀ z ∈ closedBall s₀ (3 / 2), ‖dslope f ρ z‖ ≤ (E * 5) * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f s₀ ρ hf hρ2
  have hs₀f := hfg s₀
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hs₀f, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 5 / 4 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 5 / 4 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (3 / 2))
    Metric.isBounded_ball (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    have hw' : w ∈ closedBall s₀ (3 / 2) := sphere_subset_closedBall hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 1 / 4 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ E * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw'
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE, norm_nonneg (dslope f ρ s₀)]
  · rw [closure_ball s₀ (by norm_num)]
    exact hz

lemma ord_ne_top (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) (x : ℂ) (hx : ‖x - s₀‖ ≤ 5 / 4) :
    analyticOrderAt f x ≠ ⊤ := by
  have han := an_of f s₀ hf
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball s₀ (3 / 2)).isPreconnected
    (mem_ball_self (by norm_num)) (by rw [mem_ball, dist_eq_norm]; linarith) h0

lemma zeros_finite (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ (5 / 4)) := isCompact_closedBall s₀ _
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0} ⊆ Metric.closedBall s₀ (5 / 4) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz.1
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han := an_of f s₀ hf
  have hxU : x ∈ ball s₀ (3 / 2) := cb_sub (by norm_num) hxK
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ (3 / 2)).isPreconnected
    hxU hfr
  exact hf0 (this (mem_ball_self (by norm_num)))

lemma main_ind (s₀ : ℂ) (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) : ∀ n : ℕ, ∀ f : ℂ → ℂ,
    ∀ E : ℝ, 0 ≤ E →
    DifferentiableOn ℂ f (closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 5 / 4 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 5 / 4) ∧
      (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall s₀ (3 / 2), ‖g z‖ ≤ (E * 5 ^ n) * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f E hE hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 5 / 4 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f s₀ ρ hf hρ2
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ E hE hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 5 / 4 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := by
      intro x
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hanG := an_of (dslope f ρ) s₀ hgd
    have hord : ∀ x ∈ Z, analyticOrderNatAt f x =
        analyticOrderNatAt (fun z => z - ρ) x + analyticOrderNatAt (dslope f ρ) x := by
      intro x hx
      have hxs := hZs x hx
      have h := analyticOrderNatAt_mul (by fun_prop)
        (hanG x (by rw [mem_ball, dist_eq_norm]; linarith)) (hlin_top x)
        (ord_ne_top _ s₀ hgd hg0 x hxs)
      rw [← hfun] at h
      exact h
    have hlin : ∀ x, analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
      intro x
      split_ifs with h
      · subst h; simp [analyticOrderNatAt]
      · simp [analyticOrderNatAt, h]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl hord, Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun x _ => hlin x), Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hL, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) (E * 5) (by positivity) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, hne', ?_⟩
    · intro z
      rw [hfg z, hfg' z]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; exact hρ2
      · exact hL r h
    · have hn' : n = 1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by rw [← hn, hsum]
      intro z hz
      have := hb' z hz
      calc ‖g' z‖ ≤ E * 5 * 5 ^ (∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x) * ‖g' s₀‖ := this
        _ = E * 5 ^ n * ‖g' s₀‖ := by rw [hn', pow_add]; ring
  · simp only [not_exists, not_and] at hex
    refine ⟨[], f, hf, fun z => by simp, fun r hr => by simp at hr,
      fun z hz => hex z (mem_cb.mp hz), ?_⟩
    have : n = 0 := by
      rw [← hn]
      apply Finset.sum_eq_zero
      intro x hx
      have hxs := hZs x hx
      have hfx : f x ≠ 0 := hex x hxs
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hfx)]
    subst this
    simpa using hbd

lemma jensen (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hfs : f s₀ ≠ 0)
    (hb : ∀ w ∈ closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖)
    (Z : Finset ℂ) (hZ : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ Real.log M / Real.log ((7 / 5 : ℝ) / (5 / 4)) := by
  set a : ℂ := (f s₀)⁻¹ with ha
  set g : ℂ → ℂ := fun z => a * f z with hg
  have hfa := an_of f s₀ hf
  have hab : |(7 / 5 : ℝ)| = 7 / 5 := abs_of_pos (by norm_num)
  have hrb : |(5 / 4 : ℝ)| = 5 / 4 := abs_of_pos (by norm_num)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall s₀ |(7 / 5 : ℝ)|) := by
    intro z hz
    rw [hab, Metric.mem_closedBall] at hz
    exact analyticAt_const.mul (hfa z (by rw [Metric.mem_ball]; linarith))
  have hg1 : g s₀ = 1 := inv_mul_cancel₀ hfs
  have hgc : g s₀ ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hgb : ∀ z ∈ Metric.sphere s₀ |(7 / 5 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [hab, mem_sphere_iff_norm] at hz
    have hz3 : z ∈ Metric.closedBall s₀ (3 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]; norm_num
    have h := hb z hz3
    have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs
    simp only [hg, ha, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hpos]
    linarith [mul_comm M ‖f s₀‖]
  have J := hga.sum_divisor_le (r := 5 / 4) (by rw [hrb]; norm_num) (by rw [hrb, hab]; norm_num)
    hM hgc hgb
  rw [hg1, norm_one, div_one, hrb] at J
  set D := MeromorphicOn.divisor g (Metric.closedBall s₀ (5 / 4)) with hD
  have hgaU : AnalyticOnNhd ℂ g (Metric.closedBall s₀ (5 / 4)) :=
    hga.mono (Metric.closedBall_subset_closedBall (by rw [hab]; norm_num))
  have hcount : ∀ u ∈ Z, ((analyticOrderNatAt f u : ℕ) : ℤ) ≤ D u := by
    intro u hu
    have huU : u ∈ Metric.closedBall s₀ (5 / 4) := mem_cb.mpr (hZ u hu)
    have hfu : AnalyticAt ℂ f u := hfa u (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at huU; linarith)
    have hord : analyticOrderAt g u = analyticOrderAt f u := by
      change analyticOrderAt ((fun _ : ℂ => a) • f) u = _
      rw [analyticOrderAt_smul analyticAt_const hfu]
      rw [(analyticAt_const (v := a)).analyticOrderAt_eq_zero.mpr (by simp [ha, hfs]), zero_add]
    have hne : analyticOrderAt g u ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hgaU (convex_closedBall _ _).isPreconnected
        (Metric.mem_closedBall_self (by norm_num)) huU
        (by rw [(hgaU s₀ (Metric.mem_closedBall_self (by norm_num))).analyticOrderAt_eq_zero.mpr hgc];
            exact ENat.zero_ne_top)
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hgaU huU]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hnat : analyticOrderNatAt f u = n := by
      simp only [analyticOrderNatAt]
      rw [← hord, ← hn, ENat.toNat_natCast]
    rw [hnat, ← hn]
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact le_rfl
  have hfin := D.finiteSupport (isCompact_closedBall s₀ (5 / 4))
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgaU u
  have hsum : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℤ) ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum_of_support_subset (s := Z ∪ hfin.toFinset)]
    · push_cast
      refine le_trans (Finset.sum_le_sum hcount) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hnn u)
    · intro u hu
      simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
      exact Or.inr hu
  have hR : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    exact_mod_cast hsum
  exact le_trans hR J

lemma one_div_re_pos {s ρ : ℂ} (h : ρ.re < s.re) : 0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg
  · rw [Complex.sub_re]; linarith
  · exact Complex.normSq_nonneg _

lemma key (g : ℂ → ℂ) (s : ℂ) (hg : DifferentiableAt ℂ g s) (hgs : g s ≠ 0) :
    ∀ L : List ℂ, (∀ ρ ∈ L, ρ.re < s.re) →
      DifferentiableAt ℂ (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s ∧
      (L.map (fun ρ => s - ρ)).prod * g s ≠ 0 ∧
      (-(deriv (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s /
          ((L.map (fun ρ => s - ρ)).prod * g s))).re ≤ (-(deriv g s / g s)).re := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact ⟨hg, hgs, le_rfl⟩
  | cons ρ L ih =>
    intro h
    have hρ : ρ.re < s.re := h ρ List.mem_cons_self
    obtain ⟨hd, hne, hle⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    set F : ℂ → ℂ := fun z => (L.map (fun ρ => z - ρ)).prod * g z with hF
    have hfun : (fun z => ((ρ :: L).map (fun ρ => z - ρ)).prod * g z) =
        fun z => (z - ρ) * F z := by
      funext z
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    have hval : ((ρ :: L).map (fun ρ => s - ρ)).prod * g s = (s - ρ) * F s := by
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    rw [hfun, hval]
    have hsρ : s - ρ ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.zero_re] at this
      linarith
    have hFs : F s ≠ 0 := hne
    have hD : HasDerivAt (fun z => (z - ρ) * F z) (1 * F s + (s - ρ) * deriv F s) s := by
      have := ((hasDerivAt_id s).sub_const ρ).mul hd.hasDerivAt
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by
        simp only [Pi.mul_apply, id]))
    refine ⟨hD.differentiableAt, mul_ne_zero hsρ hFs, ?_⟩
    rw [hD.deriv]
    have hsplit : (1 * F s + (s - ρ) * deriv F s) / ((s - ρ) * F s) =
        1 / (s - ρ) + deriv F s / F s := by
      field_simp
    rw [hsplit]
    have h1 := one_div_re_pos hρ
    have hle' : (-(deriv F s / F s)).re ≤ (-(deriv g s / g s)).re := hle
    simp only [neg_add, Complex.add_re, Complex.neg_re] at hle' ⊢
    linarith

theorem landau : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RB.H1 := by
  have hc0 : 0 < Real.log ((7 / 5 : ℝ) / (5 / 4)) := Real.log_pos (by norm_num)
  set c0 := Real.log ((7 / 5 : ℝ) / (5 / 4)) with hc0def
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨144 * (1 + Real.log 5 / c0) + 144, by positivity, ?_⟩
  intro f s₀ M hM hf hf0 hbd z hz hleft
  have hlM := Real.log_nonneg hM
  have hz54 : ‖z - s₀‖ ≤ 5 / 4 := by have := mem_cb.mp hz; linarith
  have hfz : f z ≠ 0 := by
    intro h0
    have := hleft z (mem_cb.mpr hz54) h0
    exact lt_irrefl _ this
  have hfin := zeros_finite f s₀ hf hf0
  have hZs : ∀ x ∈ hfin.toFinset, ‖x - s₀‖ ≤ 5 / 4 := fun x hx =>
    (hfin.mem_toFinset.mp hx).1
  obtain ⟨L, g, hg, hfg, hL2, hgne, hgb⟩ := main_ind s₀ hfin.toFinset hZs _ f M (by linarith) hf hf0
    hbd (fun z hz h0 => hfin.mem_toFinset.mpr ⟨hz, h0⟩) rfl
  set n := ∑ x ∈ hfin.toFinset, analyticOrderNatAt f x with hn
  have hJ := jensen f s₀ M hM hf hf0 hbd hfin.toFinset hZs
  rw [← hn] at hJ
  have hfeq : f = fun z => (L.map (fun ρ => z - ρ)).prod * g z := funext hfg
  have hzero : ∀ ρ ∈ L, f ρ = 0 := by
    intro ρ hρ
    rw [hfg]
    apply mul_eq_zero_of_left
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨ρ, hρ, sub_self ρ⟩
  have hre : ∀ ρ ∈ L, ρ.re < z.re := fun ρ hρ => hleft ρ (mem_cb.mpr (hL2 ρ hρ)) (hzero ρ hρ)
  have hgs : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg, h, mul_zero]
  have hgz : DifferentiableAt ℂ g z :=
    hg.differentiableAt (closedBall_mem_nhds_of_mem (cb_sub (by norm_num) (mem_cb.mpr hz54)))
  obtain ⟨-, -, hle⟩ := key g z hgz hgs L hre
  set K := Real.log M + n * Real.log 5 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hEK : M * 5 ^ n ≤ Real.exp K := by
    rw [hK, Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
    have h5 : Real.exp (n * Real.log 5) = 5 ^ n := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [h5]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hp : 0 ≤ M * 5 ^ n := by positivity
    nlinarith
  have hgb' : ∀ w ∈ closedBall s₀ (5 / 4), ‖g w‖ ≤ Real.exp K * ‖g s₀‖ := by
    intro w hw
    have := hgb w (closedBall_subset_closedBall (by norm_num) hw)
    exact le_trans this (mul_le_mul_of_nonneg_right hEK (norm_nonneg _))
  have hg' := landau_zero_free g s₀ K hK0 hg hgne hgb' z hz
  have hfin2 : -(logDeriv f z).re ≤ 144 * K := by
    rw [logDeriv_apply, ← Complex.neg_re]
    rw [hfeq]
    exact le_trans hle hg'
  have hn' : (n : ℝ) * Real.log 5 ≤ Real.log M / c0 * Real.log 5 :=
    mul_le_mul_of_nonneg_right hJ hl5.le
  have hdiv : Real.log M / c0 * Real.log 5 = Real.log M * (Real.log 5 / c0) := by ring
  calc -(logDeriv f z).re ≤ 144 * K := hfin2
    _ = 144 * (Real.log M + n * Real.log 5) + 144 := by rw [hK]; ring
    _ ≤ 144 * (Real.log M + Real.log M * (Real.log 5 / c0)) + 144 := by nlinarith
    _ = (144 * (1 + Real.log 5 / c0) + 144) * Real.log M + 144 -
          144 * Real.log M := by ring
    _ ≤ (144 * (1 + Real.log 5 / c0) + 144) * Real.log M + (144 * (1 + Real.log 5 / c0) + 144) := by
        have : 0 ≤ Real.log 5 / c0 := by positivity
        nlinarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B1

theorem OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.b1sol : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RB.H1 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B1.landau
end

section
-- Credit: @bigdegenenergy
-- The Abel-summation continuation of Dirichlet L-functions below is reused from
-- the merged proof proofs/Erdos997.erdos_997.variants.irrational.lean (@Kay0k1),
-- adapted from OpenAI OAI.NumberTheory.PrimeGaps under Apache 2.0.

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B2
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF, mem_range → mem_rangeF, mem_erase → mem_eraseF, mem_image → mem_imageF, card_le_card → card_le_cardF, mem_Ico → mem_IcoF, mem_insert → mem_insertF, disjoint_left → disjoint_leftF, Ico → IcoF, mem_union → mem_unionF, mem_insert_self → mem_insert_selfF, nonempty_iff_ne_empty → nonempty_iff_ne_emptyF, mem_product → mem_productF, mem_insert_of_mem → mem_insert_of_memF, mem_singleton → mem_singletonF, Icc → IccF, Ioc → IocF, range → rangeF, univ → univF, mem_Icc → memIccF, mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR, log_nonneg → log_nonnegR, log_pos → log_posR, log_pow → log_powR, log → realLog, sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt, zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN, pos_of_ne_zero → pos_of_ne_zeroN, zero_le → zero_leN, le_of_dvd → le_of_dvdN, add_le_add_right → add_le_add_rightN, div_le_self → div_le_selfN, le_succ → le_succN, mul_pos → mul_posN, cast_sub → cast_subN, mod_lt → mod_ltN, div_mul_cancel → div_mul_cancelN, one_le_iff_ne_zero → one_le_iff_ne_zeroN, sub_le → sub_leN, le_div_iff_mul_le → le_div_iff_mul_leN, add_sub_cancel → add_sub_cancelN, div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT, sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulLeft_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulRight_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev DCh (q : ℕ) := DirichletCharacter ℂ q
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped ComplexConjugate
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrTail (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma discrTail_integrable {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma discrTail_norm_le {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
   (_hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖discrTail A u s‖ ≤ D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u, D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _ = _:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma discrTail_eq_mellin {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
   discrTail A u s = mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:= Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold discrTail
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma discrTail_diffAt {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (discrTail A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t, ‖B t‖ ≤ D:= by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re < 0) hbot (by simp:-s.re-1 < (-s).re)
 have he:discrTail A u = fun z => mellin B (-z):= funext (discrTail_eq_mellin hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma periodic_sum_norm_le {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n, f (q+n) = f n) (hz:∑ n ∈ range q, f n = 0)
   (hb:∀ n, ‖f n‖ ≤ 1) (N:ℕ):‖∑ n ∈ range N, f n‖ ≤ q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _ ≤ ∑ n ∈ range N, ‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n ∈ range N, (1:ℝ):= sum_le_sum (fun n _ => hb n)
       _ = N:= by simp
       _ ≤ q:= by exact_mod_cast hN.le
   · have he:q+(N-q) = N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he, sum_range_add, hz, zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma char_sum_range_zero {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1):∑ n ∈ range q, χ (n:ZMod q) = 0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1), χ i) = 0 at hz
   calc
     _ = ∑ i:Fin (q+1), χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:= hz
lemma char_sum_Icc_norm_le {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
 have hr:= periodic_sum_norm_le (NeZero.pos q)
   (f:= fun n => χ (n:ZMod q)) (by intro n; simp)
   (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n ∈ range (N+1), χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _ ≤ q+1:= add_le_add hr (χ.norm_le_one _)
noncomputable def discr (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n ∈ Icc 1 ⌊t⌋₊, f n)-c*t
lemma measurable_seriesDiscr (f:ℕ → ℂ) (c:ℂ) :
   Measurable (discr f c):= by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N, f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
noncomputable def regSeries (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*discrTail (discr f c) 1 s
lemma regularSeries_diffAt {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (regSeries f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (discrTail_diffAt zero_lt_one hD (measurable_seriesDiscr f c) hb hs))
lemma regularSeries_eq_LSeries_sub {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   regSeries f c s = LSeries f s-c/(s-1):= by
 have hO:(fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= discrTail_integrable zero_lt_one hD (measurable_seriesDiscr f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     discr f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [discr]
   rw [sub_mul, mul_assoc c, ht1]
   ring
 have hs0:s-1 ≠ 0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one, one_cpow]
   have he:-s+1 = -(s-1):= by ring
   rw [he, neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c), integral_const_mul, hv]
 dsimp [regSeries,discrTail]
 field_simp [hs0]
 ring
noncomputable def posCoeffs (f:ℕ → ℂ) (n:ℕ):ℂ:= if n = 0 then 0 else f n
lemma positiveCoeffs_zero (f:ℕ → ℂ):posCoeffs f 0 = 0:= by simp [posCoeffs]
lemma positiveCoeffs_norm_le {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) (n:ℕ) :
   ‖posCoeffs f n‖ ≤ 1:= by
 by_cases hn:n=0 <;> simp [posCoeffs,hn,hf]
lemma sum_positiveCoeffs (f:ℕ → ℂ) (N:ℕ) :
   ∑ n ∈ Icc 1 N, posCoeffs f n = ∑ n ∈ Icc 1 N, f n:= by
 apply sum_congr rfl
 intro n hn
 simp [posCoeffs,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma LSeries_positiveCoeffs (f:ℕ → ℂ) (s:ℂ) :
   LSeries (posCoeffs f) s = LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [posCoeffs,hn]
lemma discr_char_bound {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) (t:ℝ) :
   ‖discr (posCoeffs (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [discr,sum_positiveCoeffs] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma discr_const_bound {t:ℝ} (ht:1 ≤ t) :
   ‖discr (posCoeffs (fun _ => 1)) 1 t‖ ≤ 1:= by
 simp only [discr,sum_positiveCoeffs,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith
lemma regularSeries_char_eq {q:ℕ} [NeZero q] {χ:DCh q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   regSeries (posCoeffs (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= posCoeffs (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (regSeries f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (regularSeries_diffAt (by positivity:(0:ℝ) ≤ q+1)
     (fun t _ => discr_char_bound hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:regSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [regularSeries_eq_LSeries_sub (positiveCoeffs_norm_le (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (fun t _ => discr_char_bound hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [LSeries_positiveCoeffs,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma regularSeries_norm_simple {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖discr f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖regSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= discrTail_norm_le zero_lt_one hD (measurable_seriesDiscr f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _ ≤ ‖c‖+‖s*discrTail (discr f c) 1 s‖:= norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B2

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B2 in
theorem OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.b2sol : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RB.H2 := by
  refine ⟨8, by norm_num, ?_⟩
  intro d _ hd χ hχ w hw1 hw2
  have hp : 0 < w.re := by linarith
  have hb := regularSeries_norm_simple (f := posCoeffs (fun n => χ (n : ZMod d))) (c := 0)
    (D := (d : ℝ) + 1) (by positivity) (fun t _ => discr_char_bound hχ t) hp
  rw [regularSeries_char_eq hχ hp] at hb
  simp only [norm_zero, zero_add] at hb
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos hp] at hn
  have hi : 0 ≤ |w.im| := abs_nonneg _
  refine hb.trans ?_
  rw [div_le_iff₀ hp]
  have h1 : ‖w‖ * ((d : ℝ) + 1) ≤ (4 + |w.im|) * ((d : ℝ) + 1) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have h2 : (4 + |w.im|) * ((d : ℝ) + 1) ≤ 4 * ((d : ℝ) * (|w.im| + 2)) := by
    nlinarith
  have h3 : 4 * ((d : ℝ) * (|w.im| + 2)) ≤ 8 * ((d : ℝ) * (|w.im| + 2)) * w.re := by
    have : 0 ≤ (d : ℝ) * (|w.im| + 2) := by positivity
    nlinarith
  linarith
end

section
-- Credit: @bigdegenenergy

-- Lower bound |L(2 + i t, χ)| ≥ 1/2 from L(s, χ) · L(s, χ μ) = 1 and
-- |L(s, χ μ)| ≤ ζ(2) = π² / 6 < 2.

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B3

open Complex LSeries

lemma norm_LSeries_le_zeta_two (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (s : ℂ) (hs : s.re = 2) :
    ‖LSeries f s‖ ≤ Real.pi ^ 2 / 6 := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have hsum : Summable (fun n => ‖LSeries.term f s n‖) :=
    (LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => hf n) hs1).norm
  have hterm : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
    intro n
    rw [LSeries.norm_term_eq, hs]
    split_ifs with hn
    · subst hn; simp
    · have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by
        have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        positivity
      rw [show (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 by exact_mod_cast Real.rpow_natCast (n : ℝ) 2] at hpos ⊢
      exact div_le_div_of_nonneg_right (hf n) hpos.le
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := hsum.tsum_le_tsum hterm hasSum_zeta_two.summable
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

lemma half_le_of_mul_eq_one {a b : ℂ} (h : a * b = 1) (hb : ‖b‖ ≤ Real.pi ^ 2 / 6) :
    1 / 2 ≤ ‖a‖ := by
  have hn := congrArg norm h
  rw [norm_mul, norm_one] at hn
  have hpi : Real.pi ^ 2 / 6 < 2 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  by_contra hlt
  push Not at hlt
  have : ‖a‖ * ‖b‖ < 1 := by
    calc ‖a‖ * ‖b‖ ≤ ‖a‖ * 2 := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < 1 := by linarith
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B3

open Complex LSeries

theorem OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.b3sol : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RB.H3 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro d _ χ t
  have hre : ((2 : ℂ) + (t : ℂ) * Complex.I).re = 2 := by simp
  have hs : 1 < ((2 : ℂ) + (t : ℂ) * Complex.I).re := by rw [hre]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  refine OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B3.half_le_of_mul_eq_one
    (DirichletCharacter.LSeries.mul_mu_eq_one χ hs)
    (OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.B3.norm_LSeries_le_zeta_two _ (fun n => ?_) _ hre)
  simp only [Pi.mul_apply, norm_mul]
  refine mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
end

section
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

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RC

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
    OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RA.H2 := by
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

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RC
end

section
-- Credit: @bigdegenenergy

/-!
Landau's lemma on the discs 3/2, 5/4, 1, proved directly (no Hadamard product).
1. Jensen (Mathlib `AnalyticOnNhd.sum_divisor_le`, radii 5/4 and 7/5) bounds the number n of
   zeros of f in the closed disc of radius 5/4 by log M / log (28/25).
2. Local factorization: the zeros in that disc are finite (identity theorem). Strong induction on
   the total analytic order divides them out with dslope. On the circle of radius 3/2 each linear
   factor has size at least 1/4, so each step costs a factor 5 in the growth bound.
3. Zero-free case: a primitive F of g'/g on the disc of radius 5/4 has Re F <= K. Borel-Caratheodory
   gives |F| <= 18 K on radius 9/8, and the Cauchy estimate on radius 1/8 gives |g'/g| <= 144 K.
4. f'/f = sum 1/(z - rho) + g'/g, and Re 1/(z - rho) >= 0 because rho.re < z.re.
-/

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.C1

open Complex Metric

lemma cb_sub {s₀ : ℂ} {a b : ℝ} (h : a < b) : closedBall s₀ a ⊆ ball s₀ b :=
  closedBall_subset_ball h

lemma mem_cb {s₀ z : ℂ} {r : ℝ} : z ∈ closedBall s₀ r ↔ ‖z - s₀‖ ≤ r := by
  rw [mem_closedBall, dist_eq_norm]

lemma an_of (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) :
    AnalyticOnNhd ℂ f (ball s₀ (3 / 2)) :=
  (hf.mono ball_subset_closedBall).analyticOnNhd isOpen_ball

theorem landau_zero_free : ∀ (g : ℂ → ℂ) (s₀ : ℂ) (K : ℝ), 0 < K →
    DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) →
    (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) →
    (∀ z ∈ closedBall s₀ (5 / 4), ‖g z‖ ≤ Real.exp K * ‖g s₀‖) →
    ∀ s ∈ closedBall s₀ 1, (-(deriv g s / g s)).re ≤ 144 * K := by
  intro g s₀ M hM0 hgd hne hbd s hs
  rw [mem_cb] at hs
  have hmemU : ∀ z ∈ ball s₀ (5 / 4), ‖z - s₀‖ < 5 / 4 := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    exact hz
  have hgU : ∀ z ∈ ball s₀ (5 / 4), g z ≠ 0 := fun z hz => hne z (mem_cb.mpr (hmemU z hz).le)
  have han := an_of g s₀ hgd
  have hsub : ball s₀ (5 / 4) ⊆ ball s₀ (3 / 2) := ball_subset_ball (by norm_num)
  have hgdA : ∀ z ∈ ball s₀ (5 / 4), DifferentiableAt ℂ g z := fun z hz =>
    (han z (hsub hz)).differentiableAt
  have hqd : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball s₀ (5 / 4)) := fun z hz =>
    (((han z (hsub hz)).deriv).differentiableAt.div (hgdA z hz) (hgU z hz)).differentiableWithinAt
  obtain ⟨F, hF0, hF⟩ := (hqd.isExactOn_ball).with_val_at s₀ 0
  have hu : ∀ z ∈ ball s₀ (5 / 4), HasDerivAt (fun w => g w * Complex.exp (-F w)) 0 z := by
    intro z hz
    have hgz := hgU z hz
    have h1 := (hgdA z hz).hasDerivAt
    have h2 := ((hF z hz).neg).cexp
    have h3 := h1.mul h2
    have h4 : HasDerivAt (fun w => g w * Complex.exp (-F w))
        (deriv g z * Complex.exp (-F z) +
          g z * (Complex.exp (-F z) * -(deriv g z / g z))) z :=
      h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => rfl))
    have hv : deriv g z * Complex.exp (-F z) +
        g z * (Complex.exp (-F z) * -(deriv g z / g z)) = 0 := by
      field_simp
      ring
    rw [hv] at h4
    exact h4
  have hs0U : s₀ ∈ ball s₀ (5 / 4) := mem_ball_self (by norm_num)
  have hconst : ∀ z ∈ ball s₀ (5 / 4), g z * Complex.exp (-F z) = g s₀ := by
    intro z hz
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ (5 / 4)).isPreconnected
      (fun w hw => (hu w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by simpa using (hu w hw).deriv) hz hs0U
    simpa [hF0] using this
  have hre : ∀ z ∈ ball s₀ (5 / 4), (F z).re ≤ M := by
    intro z hz
    have hgz : g z = g s₀ * Complex.exp (F z) := by
      rw [← hconst z hz, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hb := hbd z (mem_cb.mpr (hmemU z hz).le)
    have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_closedBall_self (by norm_num)))
    rw [hgz, norm_mul, Complex.norm_exp] at hb
    have hexp : Real.exp (F z).re ≤ Real.exp M := by nlinarith
    exact Real.exp_le_exp.mp hexp
  have hBC : ∀ z, ‖z - s₀‖ ≤ 9 / 8 → ‖F z‖ ≤ 18 * M := by
    intro z hz
    have hin : ∀ w ∈ ball (0 : ℂ) (5 / 4), s₀ + w ∈ ball s₀ (5 / 4) := by
      intro w hw
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [mem_ball, dist_zero_right] at hw
      exact hw
    have hhd : DifferentiableOn ℂ (fun w => F (s₀ + w)) (ball 0 (5 / 4)) := by
      intro w hw
      exact ((hF _ (hin w hw)).differentiableAt.comp w
        (differentiableAt_id.const_add s₀)).differentiableWithinAt
    have hmaps : Set.MapsTo (fun w => F (s₀ + w)) (ball 0 (5 / 4)) {z | z.re ≤ M} := by
      intro w hw
      exact hre _ (hin w hw)
    have hw : z - s₀ ∈ ball (0 : ℂ) (5 / 4) := by
      rw [mem_ball, dist_zero_right]
      linarith
    have h0 : (fun w => F (s₀ + w)) 0 = 0 := by simp [hF0]
    have key := Complex.borelCaratheodory_zero hM0 hhd hmaps (by norm_num) hw h0
    have e : s₀ + (z - s₀) = z := by ring
    simp only [e] at key
    have ht := norm_nonneg (z - s₀)
    calc ‖F z‖ ≤ 2 * M * ‖z - s₀‖ / (5 / 4 - ‖z - s₀‖) := key
      _ ≤ 18 * M := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_left hz hM0.le]
  have hsU : closedBall s (1 / 8) ⊆ ball s₀ (5 / 4) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm, ← sub_add_sub_cancel z s s₀]
    calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
      _ < 5 / 4 := by linarith
  have hFd : DifferentiableOn ℂ F (ball s₀ (5 / 4)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1 / 8)
    (hFd.diffContOnCl_ball hsU) (C := 18 * M) (fun z hz => hBC z (by
      rw [mem_sphere, dist_eq_norm] at hz
      rw [← sub_add_sub_cancel z s s₀]
      calc ‖(z - s) + (s - s₀)‖ ≤ ‖z - s‖ + ‖s - s₀‖ := norm_add_le _ _
        _ ≤ 9 / 8 := by linarith))
  have hsU' : s ∈ ball s₀ (5 / 4) := hsU (mem_closedBall_self (by norm_num))
  rw [(hF s hsU').deriv] at hcauchy
  have e6 : 18 * M / (1 / 8) = 144 * M := by ring
  rw [e6] at hcauchy
  rw [Complex.neg_re]
  linarith [neg_abs_le ((deriv g s / g s).re), Complex.abs_re_le_norm (deriv g s / g s)]

lemma factor' (f : ℂ → ℂ) (ρ : ℂ) (h : f ρ = 0) (z : ℂ) : f z = (z - ρ) * dslope f ρ z := by
  have := sub_smul_dslope f ρ z
  rw [h, sub_zero, smul_eq_mul] at this
  exact this.symm

lemma diff_dslope' (f : ℂ → ℂ) (s₀ ρ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hρ : ‖ρ - s₀‖ ≤ 5 / 4) :
    DifferentiableOn ℂ (dslope f ρ) (closedBall s₀ (3 / 2)) := by
  have hn : closedBall s₀ (3 / 2) ∈ nhds ρ :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm]; linarith)
  exact (Complex.differentiableOn_dslope hn).mpr hf

lemma maxmod (f : ℂ → ℂ) (s₀ ρ : ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hbd : ∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖)
    (hρ0 : f ρ = 0) (hρ2 : ‖ρ - s₀‖ ≤ 5 / 4) :
    ∀ z ∈ closedBall s₀ (3 / 2), ‖dslope f ρ z‖ ≤ (E * 5) * ‖dslope f ρ s₀‖ := by
  intro z hz
  have hfg := factor' f ρ hρ0
  have hgd := diff_dslope' f s₀ ρ hf hρ2
  have hs₀f := hfg s₀
  have hn0 : ‖f s₀‖ = ‖s₀ - ρ‖ * ‖dslope f ρ s₀‖ := by rw [hs₀f, norm_mul]
  have hsr : ‖s₀ - ρ‖ ≤ 5 / 4 := by rw [norm_sub_rev]; exact hρ2
  have h3 : ‖f s₀‖ ≤ 5 / 4 * ‖dslope f ρ s₀‖ := by
    rw [hn0]; exact mul_le_mul_of_nonneg_right hsr (norm_nonneg _)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball s₀ (3 / 2))
    Metric.isBounded_ball (hgd.diffContOnCl_ball subset_rfl) ?_ ?_
  · rw [frontier_ball s₀ (by norm_num)]
    intro w hw
    have hw' : w ∈ closedBall s₀ (3 / 2) := sphere_subset_closedBall hw
    rw [mem_sphere_iff_norm] at hw
    have htri := norm_sub_le_norm_sub_add_norm_sub w ρ s₀
    have h2 : 1 / 4 ≤ ‖w - ρ‖ := by linarith
    have h1 : ‖w - ρ‖ * ‖dslope f ρ w‖ ≤ E * ‖f s₀‖ := by
      rw [← norm_mul, ← hfg w]; exact hbd w hw'
    nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (dslope f ρ w)),
      mul_le_mul_of_nonneg_left h3 hE, norm_nonneg (dslope f ρ s₀)]
  · rw [closure_ball s₀ (by norm_num)]
    exact hz

lemma ord_ne_top (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) (x : ℂ) (hx : ‖x - s₀‖ ≤ 5 / 4) :
    analyticOrderAt f x ≠ ⊤ := by
  have han := an_of f s₀ hf
  have h0 : analyticOrderAt f s₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hf0)]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected (convex_ball s₀ (3 / 2)).isPreconnected
    (mem_ball_self (by norm_num)) (by rw [mem_ball, dist_eq_norm]; linarith) h0

lemma zeros_finite (f : ℂ → ℂ) (s₀ : ℂ) (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2)))
    (hf0 : f s₀ ≠ 0) :
    {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0}.Finite := by
  by_contra hinf
  have hK : IsCompact (Metric.closedBall s₀ (5 / 4)) := isCompact_closedBall s₀ _
  have hsub : {z : ℂ | ‖z - s₀‖ ≤ 5 / 4 ∧ f z = 0} ⊆ Metric.closedBall s₀ (5 / 4) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hz.1
  obtain ⟨x, hxK, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
  have hfr : ∃ᶠ z in nhdsWithin x {x}ᶜ, f z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hx
    exact hx.mono fun z hz => hz.2
  have han := an_of f s₀ hf
  have hxU : x ∈ ball s₀ (3 / 2) := cb_sub (by norm_num) hxK
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball s₀ (3 / 2)).isPreconnected
    hxU hfr
  exact hf0 (this (mem_ball_self (by norm_num)))

lemma main_ind (s₀ : ℂ) (Z : Finset ℂ) (hZs : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) : ∀ n : ℕ, ∀ f : ℂ → ℂ,
    ∀ E : ℝ, 0 ≤ E →
    DifferentiableOn ℂ f (closedBall s₀ (3 / 2)) → f s₀ ≠ 0 →
    (∀ z ∈ closedBall s₀ (3 / 2), ‖f z‖ ≤ E * ‖f s₀‖) →
    (∀ z : ℂ, ‖z - s₀‖ ≤ 5 / 4 → f z = 0 → z ∈ Z) →
    ∑ x ∈ Z, analyticOrderNatAt f x = n →
    ∃ (L : List ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (closedBall s₀ (3 / 2)) ∧
      (∀ z : ℂ, f z = (L.map (fun ρ => z - ρ)).prod * g z) ∧
      (∀ ρ ∈ L, ‖ρ - s₀‖ ≤ 5 / 4) ∧
      (∀ z ∈ closedBall s₀ (5 / 4), g z ≠ 0) ∧
      (∀ z ∈ closedBall s₀ (3 / 2), ‖g z‖ ≤ (E * 5 ^ n) * ‖g s₀‖) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f E hE hf hf0 hbd hZ hn
  by_cases hex : ∃ ρ, ‖ρ - s₀‖ ≤ 5 / 4 ∧ f ρ = 0
  · obtain ⟨ρ, hρ2, hρ0⟩ := hex
    have hfg := factor' f ρ hρ0
    have hgd := diff_dslope' f s₀ ρ hf hρ2
    have hg0 : dslope f ρ s₀ ≠ 0 := by
      intro h; apply hf0; rw [hfg, h, mul_zero]
    have hgb := maxmod f s₀ ρ E hE hf hbd hρ0 hρ2
    have hgZ : ∀ z, ‖z - s₀‖ ≤ 5 / 4 → dslope f ρ z = 0 → z ∈ Z := fun z hz h0 =>
      hZ z hz (by rw [hfg, h0, mul_zero])
    have hρZ : ρ ∈ Z := hZ ρ hρ2 hρ0
    have hfun : f = (fun z => z - ρ) * dslope f ρ := funext fun z => hfg z
    have hlin_top : ∀ x, analyticOrderAt (fun z => z - ρ) x ≠ ⊤ := by
      intro x
      by_cases h : x = ρ
      · subst h; simp
      · simp [h]
    have hanG := an_of (dslope f ρ) s₀ hgd
    have hord : ∀ x ∈ Z, analyticOrderNatAt f x =
        analyticOrderNatAt (fun z => z - ρ) x + analyticOrderNatAt (dslope f ρ) x := by
      intro x hx
      have hxs := hZs x hx
      have h := analyticOrderNatAt_mul (by fun_prop)
        (hanG x (by rw [mem_ball, dist_eq_norm]; linarith)) (hlin_top x)
        (ord_ne_top _ s₀ hgd hg0 x hxs)
      rw [← hfun] at h
      exact h
    have hlin : ∀ x, analyticOrderNatAt (fun z => z - ρ) x = if x = ρ then 1 else 0 := by
      intro x
      split_ifs with h
      · subst h; simp [analyticOrderNatAt]
      · simp [analyticOrderNatAt, h]
    have hsum : ∑ x ∈ Z, analyticOrderNatAt f x =
        1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by
      rw [Finset.sum_congr rfl hord, Finset.sum_add_distrib,
        Finset.sum_congr rfl (fun x _ => hlin x), Finset.sum_ite_eq' Z ρ (fun _ => 1)]
      simp [hρZ]
    obtain ⟨L, g', hg'd, hfg', hL, hne', hb'⟩ :=
      ih _ (by omega) (dslope f ρ) (E * 5) (by positivity) hgd hg0 hgb hgZ rfl
    refine ⟨ρ :: L, g', hg'd, ?_, ?_, hne', ?_⟩
    · intro z
      rw [hfg z, hfg' z]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
    · intro r hr
      rcases List.mem_cons.mp hr with h | h
      · rw [h]; exact hρ2
      · exact hL r h
    · have hn' : n = 1 + ∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x := by rw [← hn, hsum]
      intro z hz
      have := hb' z hz
      calc ‖g' z‖ ≤ E * 5 * 5 ^ (∑ x ∈ Z, analyticOrderNatAt (dslope f ρ) x) * ‖g' s₀‖ := this
        _ = E * 5 ^ n * ‖g' s₀‖ := by rw [hn', pow_add]; ring
  · simp only [not_exists, not_and] at hex
    refine ⟨[], f, hf, fun z => by simp, fun r hr => by simp at hr,
      fun z hz => hex z (mem_cb.mp hz), ?_⟩
    have : n = 0 := by
      rw [← hn]
      apply Finset.sum_eq_zero
      intro x hx
      have hxs := hZs x hx
      have hfx : f x ≠ 0 := hex x hxs
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hfx)]
    subst this
    simpa using hbd

lemma jensen (f : ℂ → ℂ) (s₀ : ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall s₀ (3 / 2))) (hfs : f s₀ ≠ 0)
    (hb : ∀ w ∈ closedBall s₀ (3 / 2), ‖f w‖ ≤ M * ‖f s₀‖)
    (Z : Finset ℂ) (hZ : ∀ x ∈ Z, ‖x - s₀‖ ≤ 5 / 4) :
    ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ Real.log M / Real.log ((7 / 5 : ℝ) / (5 / 4)) := by
  set a : ℂ := (f s₀)⁻¹ with ha
  set g : ℂ → ℂ := fun z => a * f z with hg
  have hfa := an_of f s₀ hf
  have hab : |(7 / 5 : ℝ)| = 7 / 5 := abs_of_pos (by norm_num)
  have hrb : |(5 / 4 : ℝ)| = 5 / 4 := abs_of_pos (by norm_num)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall s₀ |(7 / 5 : ℝ)|) := by
    intro z hz
    rw [hab, Metric.mem_closedBall] at hz
    exact analyticAt_const.mul (hfa z (by rw [Metric.mem_ball]; linarith))
  have hg1 : g s₀ = 1 := inv_mul_cancel₀ hfs
  have hgc : g s₀ ≠ 0 := by rw [hg1]; exact one_ne_zero
  have hgb : ∀ z ∈ Metric.sphere s₀ |(7 / 5 : ℝ)|, ‖g z‖ ≤ M := by
    intro z hz
    rw [hab, mem_sphere_iff_norm] at hz
    have hz3 : z ∈ Metric.closedBall s₀ (3 / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]; norm_num
    have h := hb z hz3
    have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr hfs
    simp only [hg, ha, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ hpos]
    linarith [mul_comm M ‖f s₀‖]
  have J := hga.sum_divisor_le (r := 5 / 4) (by rw [hrb]; norm_num) (by rw [hrb, hab]; norm_num)
    hM hgc hgb
  rw [hg1, norm_one, div_one, hrb] at J
  set D := MeromorphicOn.divisor g (Metric.closedBall s₀ (5 / 4)) with hD
  have hgaU : AnalyticOnNhd ℂ g (Metric.closedBall s₀ (5 / 4)) :=
    hga.mono (Metric.closedBall_subset_closedBall (by rw [hab]; norm_num))
  have hcount : ∀ u ∈ Z, ((analyticOrderNatAt f u : ℕ) : ℤ) ≤ D u := by
    intro u hu
    have huU : u ∈ Metric.closedBall s₀ (5 / 4) := mem_cb.mpr (hZ u hu)
    have hfu : AnalyticAt ℂ f u := hfa u (by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at huU; linarith)
    have hord : analyticOrderAt g u = analyticOrderAt f u := by
      change analyticOrderAt ((fun _ : ℂ => a) • f) u = _
      rw [analyticOrderAt_smul analyticAt_const hfu]
      rw [(analyticAt_const (v := a)).analyticOrderAt_eq_zero.mpr (by simp [ha, hfs]), zero_add]
    have hne : analyticOrderAt g u ≠ ⊤ :=
      AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hgaU (convex_closedBall _ _).isPreconnected
        (Metric.mem_closedBall_self (by norm_num)) huU
        (by rw [(hgaU s₀ (Metric.mem_closedBall_self (by norm_num))).analyticOrderAt_eq_zero.mpr hgc];
            exact ENat.zero_ne_top)
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hgaU huU]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hnat : analyticOrderNatAt f u = n := by
      simp only [analyticOrderNatAt]
      rw [← hord, ← hn, ENat.toNat_natCast]
    rw [hnat, ← hn]
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact le_rfl
  have hfin := D.finiteSupport (isCompact_closedBall s₀ (5 / 4))
  have hnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgaU u
  have hsum : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℤ) ≤ ∑ᶠ u, D u := by
    rw [finsum_eq_sum_of_support_subset (s := Z ∪ hfin.toFinset)]
    · push_cast
      refine le_trans (Finset.sum_le_sum hcount) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun u _ _ => hnn u)
    · intro u hu
      simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
      exact Or.inr hu
  have hR : ((∑ x ∈ Z, analyticOrderNatAt f x : ℕ) : ℝ) ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by
    exact_mod_cast hsum
  exact le_trans hR J

lemma one_div_re_pos {s ρ : ℂ} (h : ρ.re < s.re) : 0 ≤ (1 / (s - ρ)).re := by
  rw [one_div, Complex.inv_re]
  apply div_nonneg
  · rw [Complex.sub_re]; linarith
  · exact Complex.normSq_nonneg _

lemma key (g : ℂ → ℂ) (s : ℂ) (hg : DifferentiableAt ℂ g s) (hgs : g s ≠ 0) :
    ∀ L : List ℂ, (∀ ρ ∈ L, ρ.re < s.re) →
      DifferentiableAt ℂ (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s ∧
      (L.map (fun ρ => s - ρ)).prod * g s ≠ 0 ∧
      (-(deriv (fun z => (L.map (fun ρ => z - ρ)).prod * g z) s /
          ((L.map (fun ρ => s - ρ)).prod * g s))).re ≤ (-(deriv g s / g s)).re := by
  intro L
  induction L with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, one_mul]
    exact ⟨hg, hgs, le_rfl⟩
  | cons ρ L ih =>
    intro h
    have hρ : ρ.re < s.re := h ρ List.mem_cons_self
    obtain ⟨hd, hne, hle⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    set F : ℂ → ℂ := fun z => (L.map (fun ρ => z - ρ)).prod * g z with hF
    have hfun : (fun z => ((ρ :: L).map (fun ρ => z - ρ)).prod * g z) =
        fun z => (z - ρ) * F z := by
      funext z
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    have hval : ((ρ :: L).map (fun ρ => s - ρ)).prod * g s = (s - ρ) * F s := by
      simp only [List.map_cons, List.prod_cons, hF, mul_assoc]
    rw [hfun, hval]
    have hsρ : s - ρ ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.zero_re] at this
      linarith
    have hFs : F s ≠ 0 := hne
    have hD : HasDerivAt (fun z => (z - ρ) * F z) (1 * F s + (s - ρ) * deriv F s) s := by
      have := ((hasDerivAt_id s).sub_const ρ).mul hd.hasDerivAt
      exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by
        simp only [Pi.mul_apply, id]))
    refine ⟨hD.differentiableAt, mul_ne_zero hsρ hFs, ?_⟩
    rw [hD.deriv]
    have hsplit : (1 * F s + (s - ρ) * deriv F s) / ((s - ρ) * F s) =
        1 / (s - ρ) + deriv F s / F s := by
      field_simp
    rw [hsplit]
    have h1 := one_div_re_pos hρ
    have hle' : (-(deriv F s / F s)).re ≤ (-(deriv g s / g s)).re := hle
    simp only [neg_add, Complex.add_re, Complex.neg_re] at hle' ⊢
    linarith

theorem landau : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RC.H1 := by
  have hc0 : 0 < Real.log ((7 / 5 : ℝ) / (5 / 4)) := Real.log_pos (by norm_num)
  set c0 := Real.log ((7 / 5 : ℝ) / (5 / 4)) with hc0def
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  refine ⟨144 * (1 + Real.log 5 / c0) + 144, by positivity, ?_⟩
  intro f s₀ M hM hf hf0 hbd z hz hleft
  have hlM := Real.log_nonneg hM
  have hz54 : ‖z - s₀‖ ≤ 5 / 4 := by have := mem_cb.mp hz; linarith
  have hfz : f z ≠ 0 := by
    intro h0
    have := hleft z (mem_cb.mpr hz54) h0
    exact lt_irrefl _ this
  have hfin := zeros_finite f s₀ hf hf0
  have hZs : ∀ x ∈ hfin.toFinset, ‖x - s₀‖ ≤ 5 / 4 := fun x hx =>
    (hfin.mem_toFinset.mp hx).1
  obtain ⟨L, g, hg, hfg, hL2, hgne, hgb⟩ := main_ind s₀ hfin.toFinset hZs _ f M (by linarith) hf hf0
    hbd (fun z hz h0 => hfin.mem_toFinset.mpr ⟨hz, h0⟩) rfl
  set n := ∑ x ∈ hfin.toFinset, analyticOrderNatAt f x with hn
  have hJ := jensen f s₀ M hM hf hf0 hbd hfin.toFinset hZs
  rw [← hn] at hJ
  have hfeq : f = fun z => (L.map (fun ρ => z - ρ)).prod * g z := funext hfg
  have hzero : ∀ ρ ∈ L, f ρ = 0 := by
    intro ρ hρ
    rw [hfg]
    apply mul_eq_zero_of_left
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨ρ, hρ, sub_self ρ⟩
  have hre : ∀ ρ ∈ L, ρ.re < z.re := fun ρ hρ => hleft ρ (mem_cb.mpr (hL2 ρ hρ)) (hzero ρ hρ)
  have hgs : g z ≠ 0 := by
    intro h
    apply hfz
    rw [hfg, h, mul_zero]
  have hgz : DifferentiableAt ℂ g z :=
    hg.differentiableAt (closedBall_mem_nhds_of_mem (cb_sub (by norm_num) (mem_cb.mpr hz54)))
  obtain ⟨-, -, hle⟩ := key g z hgz hgs L hre
  set K := Real.log M + n * Real.log 5 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hEK : M * 5 ^ n ≤ Real.exp K := by
    rw [hK, Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
    have h5 : Real.exp (n * Real.log 5) = 5 ^ n := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [h5]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hp : 0 ≤ M * 5 ^ n := by positivity
    nlinarith
  have hgb' : ∀ w ∈ closedBall s₀ (5 / 4), ‖g w‖ ≤ Real.exp K * ‖g s₀‖ := by
    intro w hw
    have := hgb w (closedBall_subset_closedBall (by norm_num) hw)
    exact le_trans this (mul_le_mul_of_nonneg_right hEK (norm_nonneg _))
  have hg' := landau_zero_free g s₀ K hK0 hg hgne hgb' z hz
  have hfin2 : -(logDeriv f z).re ≤ 144 * K := by
    rw [logDeriv_apply, ← Complex.neg_re]
    rw [hfeq]
    exact le_trans hle hg'
  have hn' : (n : ℝ) * Real.log 5 ≤ Real.log M / c0 * Real.log 5 :=
    mul_le_mul_of_nonneg_right hJ hl5.le
  have hdiv : Real.log M / c0 * Real.log 5 = Real.log M * (Real.log 5 / c0) := by ring
  calc -(logDeriv f z).re ≤ 144 * K := hfin2
    _ = 144 * (Real.log M + n * Real.log 5) + 144 := by rw [hK]; ring
    _ ≤ 144 * (Real.log M + Real.log M * (Real.log 5 / c0)) + 144 := by nlinarith
    _ = (144 * (1 + Real.log 5 / c0) + 144) * Real.log M + 144 -
          144 * Real.log M := by ring
    _ ≤ (144 * (1 + Real.log 5 / c0) + 144) * Real.log M + (144 * (1 + Real.log 5 / c0) + 144) := by
        have : 0 ≤ Real.log 5 / c0 := by positivity
        nlinarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.C1

theorem OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.c1sol : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RC.H1 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.C1.landau
end

section
-- Credit: @bigdegenenergy

-- Pole bound for the log derivative of zeta via the entire function (s - 1) zeta (s).

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.Z

open Complex Filter Set
open scoped Topology

lemma zetaReg_eq {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp [DirichletCharacter.LFunctionTrivChar₁, hs, DirichletCharacter.LFunction_modOne_eq]

lemma logDeriv_zetaReg {s : ℂ} (hs : 1 < s.re) :
    logDeriv (DirichletCharacter.LFunctionTrivChar₁ 1) s = (s - 1)⁻¹ + logDeriv riemannZeta s := by
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  have he : (DirichletCharacter.LFunctionTrivChar₁ 1) =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z :=
    (eventually_ne_nhds hne).mono fun _ hz => zetaReg_eq hz
  rw [logDeriv_apply, he.deriv_eq, he.eq_of_nhds, ← logDeriv_apply, logDeriv_mul]
  · simp [logDeriv_apply, one_div]
  · exact sub_ne_zero.mpr hne
  · exact riemannZeta_ne_zero_of_one_lt_re hs
  · fun_prop
  · exact differentiableAt_riemannZeta hne

lemma zetaReg_ne_zero (x : ℝ) (hx : 1 ≤ x) :
    DirichletCharacter.LFunctionTrivChar₁ 1 (x : ℂ) ≠ 0 := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; simp
  · have hne : (x : ℂ) ≠ 1 := by
      intro h'; have := congrArg Complex.re h'; simp at this; linarith
    rw [zetaReg_eq hne]
    refine mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_lt_re ?_)
    simpa using h

theorem h3_proof : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RA.H3 := by
  set g := DirichletCharacter.LFunctionTrivChar₁ 1 with hg
  have hgd : Differentiable ℂ g := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1
  have hga : AnalyticOnNhd ℂ g univ := hgd.differentiableOn.analyticOnNhd isOpen_univ
  have hgd' : Continuous (deriv g) := by
    have := hga.deriv
    exact continuous_iff_continuousAt.mpr fun z => (this z (mem_univ z)).continuousAt
  have hcont : ContinuousOn (fun x : ℝ => (logDeriv g (x : ℂ)).re) (Icc 1 2) := by
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    apply ContinuousAt.continuousWithinAt
    apply Complex.continuous_re.continuousAt.comp
    simp only [logDeriv_apply]
    apply ContinuousAt.div
    · exact (hgd'.comp Complex.continuous_ofReal).continuousAt
    · exact (hgd.continuous.comp Complex.continuous_ofReal).continuousAt
    · exact zetaReg_ne_zero x hx1
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro σ hσ1 hσ2
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ1
  have hL := logDeriv_zetaReg hs
  have hb := hC σ ⟨hσ1.le, hσ2⟩
  rw [Real.norm_eq_abs] at hb
  have hz : logDeriv riemannZeta (σ : ℂ) = logDeriv g (σ : ℂ) - ((σ : ℂ) - 1)⁻¹ := by
    rw [hL]; ring
  rw [hz, Complex.sub_re]
  have hinv : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  rw [hinv]
  have := neg_abs_le ((logDeriv g (σ : ℂ)).re)
  have := le_max_left C 0
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.Z

theorem OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.zsol : OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RA.H3 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.Z.h3_proof
end

section
namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.G

open Complex LSeries

lemma neg_logDeriv_L {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv χ.LFunction s) = LSeries (fun n => χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have heq : χ.LFunction =ᶠ[nhds s] LSeries (fun n => χ n) := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds, ← neg_div, ← h]
  rfl

lemma neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv riemannZeta s) = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  rw [logDeriv_apply, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

-- values of a quadratic character at a unit
lemma sq_val {d : ℕ} (χ : DirichletCharacter ℂ d) (hsq : χ ^ 2 = 1) {a : ZMod d} (ha : IsUnit a) :
    χ a = 1 ∨ χ a = -1 := by
  have h1 : χ a ^ 2 = 1 := by
    rw [← MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0), hsq, MulChar.one_apply ha]
  have h2 : (χ a - 1) * (χ a + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · left; linear_combination h
  · right; linear_combination h

lemma re_le_one_abs {d : ℕ} (χ : DirichletCharacter ℂ d) (a : ZMod d) : -1 ≤ (χ a).re := by
  have h1 := DirichletCharacter.norm_le_one χ a
  have h2 := Complex.abs_re_le_norm (χ a)
  have := neg_abs_le (χ a).re
  linarith

lemma coef_nonneg {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ₁ : DirichletCharacter ℂ d₁)
    (χ₂ : DirichletCharacter ℂ d₂) (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (n : ℕ) :
    0 ≤ (1 + χ₁ n + χ₂ n +
      (χ₁.changeLevel (dvd_mul_right d₁ d₂) * χ₂.changeLevel (dvd_mul_left d₂ d₁)) n).re := by
  rw [MulChar.mul_apply]
  by_cases hc : n.Coprime (d₁ * d₂)
  · have hc1 : n.Coprime d₁ := Nat.Coprime.coprime_dvd_right (dvd_mul_right d₁ d₂) hc
    have hc2 : n.Coprime d₂ := Nat.Coprime.coprime_dvd_right (dvd_mul_left d₂ d₁) hc
    have hi : IsCoprime (n : ℤ) ((d₁ * d₂ : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (dvd_mul_right d₁ d₂) hi
    have e2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₂ (dvd_mul_left d₂ d₁) hi
    simp only [Int.cast_natCast] at e1 e2
    rw [e1, e2]
    rcases sq_val χ₁ h₁ ((ZMod.isUnit_iff_coprime n d₁).mpr hc1) with a | a <;>
    rcases sq_val χ₂ h₂ ((ZMod.isUnit_iff_coprime n d₂).mpr hc2) with b | b <;>
    · rw [a, b]; norm_num
  · have hz : (χ₁.changeLevel (dvd_mul_right d₁ d₂)) n = 0 := by
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime]; exact hc
    rw [hz, zero_mul, add_zero]
    have : ¬ n.Coprime d₁ ∨ ¬ n.Coprime d₂ := by
      by_contra hh
      push Not at hh
      exact hc (Nat.Coprime.mul_right hh.1 hh.2)
    rcases this with h | h
    · have : χ₁ n = 0 := MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; exact h)
      rw [this]
      have := re_le_one_abs χ₂ n
      simp; linarith
    · have : χ₂ n = 0 := MulChar.map_nonunit _ (by rw [ZMod.isUnit_iff_coprime]; exact h)
      rw [this]
      have := re_le_one_abs χ₁ n
      simp; linarith

lemma four_pos {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ₁ : DirichletCharacter ℂ d₁)
    (χ₂ : DirichletCharacter ℂ d₂) (h₁ : χ₁ ^ 2 = 1) (h₂ : χ₂ ^ 2 = 1) (σ : ℝ) (hσ : 1 < σ) :
    0 ≤ -(logDeriv riemannZeta (σ : ℂ)).re - (logDeriv χ₁.LFunction (σ : ℂ)).re
      - (logDeriv χ₂.LFunction (σ : ℂ)).re
      - (logDeriv (χ₁.changeLevel (dvd_mul_right d₁ d₂) *
          χ₂.changeLevel (dvd_mul_left d₂ d₁)).LFunction (σ : ℂ)).re := by
  set ψ := χ₁.changeLevel (dvd_mul_right d₁ d₂) * χ₂.changeLevel (dvd_mul_left d₂ d₁) with hψ
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have sZ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have s1 : LSeriesSummable (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hs
  have s2 : LSeriesSummable (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hs
  have s3 : LSeriesSummable (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs
  have rZ : -(logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n, (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_zeta hs, LSeries, Complex.re_tsum sZ]
  have r1 : -(logDeriv χ₁.LFunction (σ : ℂ)).re =
      ∑' n, (term (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L χ₁ hs, LSeries, Complex.re_tsum s1]
  have r2 : -(logDeriv χ₂.LFunction (σ : ℂ)).re =
      ∑' n, (term (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L χ₂ hs, LSeries, Complex.re_tsum s2]
  have r3 : -(logDeriv ψ.LFunction (σ : ℂ)).re =
      ∑' n, (term (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    rw [← Complex.neg_re, neg_logDeriv_L ψ hs, LSeries, Complex.re_tsum s3]
  have sZr := (Complex.reCLM.summable sZ)
  have s1r := (Complex.reCLM.summable s1)
  have s2r := (Complex.reCLM.summable s2)
  have s3r := (Complex.reCLM.summable s3)
  simp only [Complex.reCLM_apply] at sZr s1r s2r s3r
  have hterm : ∀ n : ℕ, 0 ≤ (term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [term_zero]
    have hn0 : n ≠ 0 := hn.ne'
    rw [term_of_ne_zero hn0, term_of_ne_zero hn0, term_of_ne_zero hn0, term_of_ne_zero hn0]
    set lam : ℝ := ArithmeticFunction.vonMangoldt n with hlam
    have hlam0 : 0 ≤ lam := ArithmeticFunction.vonMangoldt_nonneg
    set p : ℝ := (n : ℝ) ^ σ with hp
    have hppos : 0 < p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) σ
    have hP : (n : ℂ) ^ (σ : ℂ) = (p : ℂ) := by
      rw [hp, Complex.ofReal_cpow (Nat.cast_nonneg n)]; simp
    rw [hP]
    have hk : ∀ z : ℂ, z * (lam : ℂ) / (p : ℂ) = ((lam / p : ℝ) : ℂ) * z := by
      intro z; push_cast; ring
    have hk1 : (lam : ℂ) / (p : ℂ) = ((lam / p : ℝ) : ℂ) * 1 := by push_cast; ring
    rw [hk1, hk, hk, hk, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    have hc := coef_nonneg χ₁ χ₂ h₁ h₂ n
    simp only [Complex.add_re] at hc
    have hlp : 0 ≤ lam / p := div_nonneg hlam0 hppos.le
    have : 0 ≤ lam / p * ((1 : ℂ).re + (χ₁ n).re + (χ₂ n).re + (ψ n).re) := mul_nonneg hlp hc
    linarith
  have hsum : 0 ≤ ∑' n, ((term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₁ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => χ₂ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re
      + (term (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re) :=
    tsum_nonneg hterm
  rw [Summable.tsum_add ((sZr.add s1r).add s2r) s3r, Summable.tsum_add (sZr.add s1r) s2r,
    Summable.tsum_add sZr s1r, ← rZ, ← r1, ← r2, ← r3] at hsum
  linarith

lemma psi_ne_one {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (χ₁ : DirichletCharacter ℂ d₁)
    (χ₂ : DirichletCharacter ℂ d₂) (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive)
    (h₂ : χ₂ ^ 2 = 1) (hne : d₁ ≠ d₂) :
    χ₁.changeLevel (dvd_mul_right d₁ d₂) * χ₂.changeLevel (dvd_mul_left d₂ d₁) ≠ 1 := by
  intro h
  have hsq : (χ₂.changeLevel (dvd_mul_left d₂ d₁)) ^ 2 = 1 := by
    rw [← map_pow, h₂, map_one]
  have heq : χ₁.changeLevel (dvd_mul_right d₁ d₂) = χ₂.changeLevel (dvd_mul_left d₂ d₁) := by
    have h' := congrArg (· * χ₂.changeLevel (dvd_mul_left d₂ d₁)) h
    simp only [one_mul] at h'
    rw [mul_assoc, ← pow_two, hsq, mul_one] at h'
    exact h'
  have c := congrArg DirichletCharacter.conductor heq
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at c
  exact hne ((DirichletCharacter.isPrimitive_def χ₁).mp hp₁ ▸
    (DirichletCharacter.isPrimitive_def χ₂).mp hp₂ ▸ c)

lemma prim_ne_one {d : ℕ} [NeZero d] (hd : 1 < d) (χ : DirichletCharacter ℂ d)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h
  have h2 : χ.conductor = d := hχ
  omega

-- the final inequality
lemma key {K L u v₁ v₂ : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L) (hu : u = 1 / (2 * (K + 1)) / L)
    (hv₁ : u < v₁) (hv₁' : v₁ < 5 / 4 * u) (hv₂ : u < v₂) (hv₂' : v₂ < 5 / 4 * u)
    (h : 0 ≤ 1 / u + K * L - 1 / v₁ - 1 / v₂) : False := by
  have hLp : 0 < L := by linarith
  have hup : 0 < u := by rw [hu]; positivity
  have hv1p : 0 < v₁ := by linarith
  have hv2p : 0 < v₂ := by linarith
  have f1 : 4 / 5 * (1 / u) < 1 / v₁ := by
    rw [show 4 / 5 * (1 / u) = 1 / (5 / 4 * u) by field_simp]
    exact one_div_lt_one_div_of_lt hv1p hv₁'
  have f2 : 4 / 5 * (1 / u) < 1 / v₂ := by
    rw [show 4 / 5 * (1 / u) = 1 / (5 / 4 * u) by field_simp]
    exact one_div_lt_one_div_of_lt hv2p hv₂'
  have h1u : 1 / u = 2 * (K + 1) * L := by rw [hu]; field_simp
  nlinarith

theorem glue : RA.H1 → RA.H2 → RA.H3 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C1, hC1, hNZ⟩ ⟨C2, hC2, hOZ⟩ ⟨C3, hC3, hZP⟩
  set K : ℝ := C3 + 2 * C2 + 2 * C1 with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  set δ : ℝ := 1 / (2 * (K + 1)) with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨δ / 4, by positivity, ?_⟩
  intro Q hQ d₁ _ d₂ _ hd₁ hd₂ hdQ₁ hdQ₂ χ₁ χ₂ hp₁ hp₂ hs₁ hs₂ β₁ β₂ hb₁ hb₁' hb₂ hb₂' hz₁ hz₂
  by_contra hne
  set L : ℝ := Real.log (2 * Q) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLp : 0 < L := by linarith
  set u : ℝ := δ / L with hudef
  have hup : 0 < u := by positivity
  have hule : u ≤ 1 / 2 := by
    rw [hudef, div_le_iff₀ hLp]; nlinarith
  set σ : ℝ := 1 + u with hσdef
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 2 := by linarith
  have hcL : δ / 4 / L = u / 4 := by rw [hudef]; ring
  rw [hcL] at hb₁ hb₂
  have hb78₁ : 7 / 8 < β₁ := by linarith
  have hb78₂ : 7 / 8 < β₂ := by linarith
  have hd1R : (1 : ℝ) < d₁ := by exact_mod_cast hd₁
  have hd2R : (1 : ℝ) < d₂ := by exact_mod_cast hd₂
  have hZ := hZP σ hσ1 hσ2
  have hA₁ := hOZ d₁ hd₁ χ₁ (prim_ne_one hd₁ χ₁ hp₁) (β₁ : ℂ) (by simpa using hb78₁)
    (by simpa using hb₁') hz₁ σ hσ1 hσ2
  have hA₂ := hOZ d₂ hd₂ χ₂ (prim_ne_one hd₂ χ₂ hp₂) (β₂ : ℂ) (by simpa using hb78₂)
    (by simpa using hb₂') hz₂ σ hσ1 hσ2
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_zero, zero_mul, add_zero,
    abs_zero, zero_add] at hA₁ hA₂
  have hm : 1 < d₁ * d₂ := by nlinarith
  have hB := hNZ (d₁ * d₂) hm _ (psi_ne_one χ₁ χ₂ hp₁ hp₂ hs₂ hne) σ 0 hσ1 hσ2
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, zero_add] at hB
  have hP := four_pos χ₁ χ₂ hs₁ hs₂ σ hσ1
  have hl₁ : Real.log ((d₁ : ℝ) * 2) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hl₂ : Real.log ((d₂ : ℝ) * 2) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hl₃ : Real.log (((d₁ * d₂ : ℕ) : ℝ) * 2) ≤ 2 * L := by
    have h4 : ((d₁ * d₂ : ℕ) : ℝ) * 2 ≤ (2 * Q) ^ 2 := by
      push_cast
      have := mul_le_mul hdQ₁ hdQ₂ (by linarith) (by linarith)
      nlinarith
    calc Real.log (((d₁ * d₂ : ℕ) : ℝ) * 2) ≤ Real.log ((2 * Q) ^ 2) :=
          Real.log_le_log (by positivity) h4
      _ = 2 * L := by rw [Real.log_pow, hLdef]; push_cast; ring
  have hσu : σ - 1 = u := by rw [hσdef]; ring
  rw [hσu] at hZ
  have e1 : 0 ≤ 1 / u + K * L - 1 / (σ - β₁) - 1 / (σ - β₂) := by
    have t1 := mul_le_mul_of_nonneg_left hl₁ hC2.le
    have t2 := mul_le_mul_of_nonneg_left hl₂ hC2.le
    have t3 := mul_le_mul_of_nonneg_left hl₃ hC1.le
    have t4 : C3 ≤ C3 * L := by nlinarith
    have hKL : K * L = C3 * L + 2 * C2 * L + 2 * C1 * L := by rw [hKdef]; ring
    linarith
  exact key hK0 hL1 (by rw [hudef, hδdef]) (by rw [hσdef]; linarith) (by rw [hσdef]; linarith)
    (by rw [hσdef]; linarith) (by rw [hσdef]; linarith) e1

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.G
end

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.G.glue
    (OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RB.main OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.b1sol OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.b2sol OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.b3sol)
    (OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.RC.main OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.c1sol OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.b2sol OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.b3sol)
    OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2.zsol
