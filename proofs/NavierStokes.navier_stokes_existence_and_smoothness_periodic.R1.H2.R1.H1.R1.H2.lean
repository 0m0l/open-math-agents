import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

-- Step NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H1.R1
-- Credit: @bdolan02
-- Attribution: Defining reduction `reductions/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.H1.R1.lean` (PR #282112); elementary 2D polar circle-average identity for divergence-free fields.

/-!
# Static 2D Biot–Savart / Sobolev torus estimate (`H2`)

We prove `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1.H2`
with explicit constant `C = 3`, using an elementary 2D polar circle-average identity:
for any smooth, `1`-periodic, `z`-invariant, divergence-free vector field `w : ℝ³ → ℝ³` with
vertical vorticity `|∂₀ w₁ - ∂₁ w₀| ≤ Ω`, integrating the radial derivative of `w (y + r e_θ)`
around circles of radius `r ∈ [0, 1/2]` expresses the circle average via the vorticity integral,
and averaging with polar area weight `r dr` followed by Cauchy–Schwarz and `1`-periodicity gives
`(w y 0)^2 + (w y 1)^2 ≤ (8 / π) ∫_{[0,1]³} ‖w‖² + (4 / 9) Ω² ≤ 3 (∫_{[0,1]³} ‖w‖² + Ω²)`.
-/

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry MeasureTheory Real
open scoped Laplacian ENNReal

namespace OMA.NavierStokes_R1_H2_R1_H1_R1_H2_Proof

private noncomputable abbrev e₀ : ℝ³ := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private noncomputable abbrev e₁ : ℝ³ := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
private noncomputable abbrev e₂ : ℝ³ := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private noncomputable def pt (y : ℝ³) (r t : ℝ) : ℝ³ :=
  y + (r * cos t) • e₀ + (r * sin t) • e₁

private noncomputable def vort (w : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  (fderiv ℝ w x e₀) 1 - (fderiv ℝ w x e₁) 0

private def cube3 : Set ℝ³ :=
  {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}

private lemma pt_zero (y : ℝ³) (t : ℝ) : pt y 0 t = y := by
  simp [pt]

private lemma pt_pi_eq_neg_pi (y : ℝ³) (r : ℝ) : pt y r π = pt y r (-π) := by
  simp [pt, cos_neg, sin_neg, sin_pi]

private lemma continuous_pt (y : ℝ³) : Continuous (fun p : ℝ × ℝ => pt y p.1 p.2) := by
  unfold pt
  fun_prop

private lemma div2_eq_zero {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    (hinv : ∀ x : ℝ³, ∀ s : ℝ, w (x + s • e₂) = w x)
    (hdiv : ∀ x : ℝ³, ∇⬝ w x = 0) (x : ℝ³) :
    (fderiv ℝ w x e₀) 0 + (fderiv ℝ w x e₁) 1 = 0 := by
  have hw1 : DifferentiableAt ℝ w x := (hw.differentiable (by simp)) x
  have hz : fderiv ℝ w x e₂ = 0 := by
    have hline : HasDerivAt (fun s : ℝ => x + s • e₂) e₂ (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add x
    have h1 : HasDerivAt (fun s : ℝ => w (x + s • e₂)) (fderiv ℝ w x e₂) (0 : ℝ) := by
      have hf : HasFDerivAt w (fderiv ℝ w x) (x + (0 : ℝ) • e₂) := by
        simpa using hw1.hasFDerivAt
      exact hf.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun s : ℝ => w (x + s • e₂)) 0 (0 : ℝ) := by
      have : (fun s : ℝ => w (x + s • e₂)) = fun _ => w x := funext (hinv x)
      rw [this]
      exact hasDerivAt_const (0 : ℝ) (w x)
    exact h1.unique h2
  have htr : (fderiv ℝ w x).trace ℝ ℝ³ =
      (fderiv ℝ w x e₀) 0 + (fderiv ℝ w x e₁) 1 + (fderiv ℝ w x e₂) 2 := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have h := LinearMap.trace_eq_matrix_trace ℝ b (fderiv ℝ w x).toLinearMap
    change LinearMap.trace ℝ ℝ³ (fderiv ℝ w x).toLinearMap = _
    rw [h, Matrix.trace, Fin.sum_univ_three]
    simp [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, e₀, e₁, e₂]
  have hd : (fderiv ℝ w x).trace ℝ ℝ³ = 0 := hdiv x
  rw [htr, hz] at hd
  simpa using hd

private lemma hasDerivAt_comp_pt_r {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (y : ℝ³)
    (t : ℝ) (j : Fin 3) (r : ℝ) :
    HasDerivAt (fun r' => w (pt y r' t) j)
      (cos t * (fderiv ℝ w (pt y r t) e₀) j + sin t * (fderiv ℝ w (pt y r t) e₁) j) r := by
  have hpt : HasDerivAt (fun r' => pt y r' t) ((cos t) • e₀ + (sin t) • e₁) r := by
    unfold pt
    have h1 : HasDerivAt (fun r' : ℝ => r' * cos t) (cos t) r := by
      simpa using (hasDerivAt_id r).mul_const (cos t)
    have h2 : HasDerivAt (fun r' : ℝ => r' * sin t) (sin t) r := by
      simpa using (hasDerivAt_id r).mul_const (sin t)
    exact ((h1.smul_const e₀).const_add y).add (h2.smul_const e₁)
  have hw_at : HasFDerivAt w (fderiv ℝ w (pt y r t)) (pt y r t) :=
    ((hw.differentiable (by simp)) (pt y r t)).hasFDerivAt
  have hproj : HasFDerivAt (fun v : ℝ³ => v j) (EuclideanSpace.proj (𝕜 := ℝ) j) (w (pt y r t)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hcomp := (hproj.comp (pt y r t) hw_at).comp_hasDerivAt r hpt
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul]
  rfl

private lemma hasDerivAt_comp_pt_t {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (y : ℝ³)
    (r : ℝ) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun t' => w (pt y r t') j)
      ((-r * sin t) * (fderiv ℝ w (pt y r t) e₀) j +
        (r * cos t) * (fderiv ℝ w (pt y r t) e₁) j) t := by
  have hpt : HasDerivAt (fun t' => pt y r t') ((-r * sin t) • e₀ + (r * cos t) • e₁) t := by
    unfold pt
    have h1 : HasDerivAt (fun t' : ℝ => r * cos t') (-r * sin t) t := by
      simpa [mul_neg, neg_mul] using (hasDerivAt_cos t).const_mul r
    have h2 : HasDerivAt (fun t' : ℝ => r * sin t') (r * cos t) t := by
      exact (hasDerivAt_sin t).const_mul r
    exact ((h1.smul_const e₀).const_add y).add (h2.smul_const e₁)
  have hw_at : HasFDerivAt w (fderiv ℝ w (pt y r t)) (pt y r t) :=
    ((hw.differentiable (by simp)) (pt y r t)).hasFDerivAt
  have hproj : HasFDerivAt (fun v : ℝ³ => v j) (EuclideanSpace.proj (𝕜 := ℝ) j) (w (pt y r t)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hcomp := (hproj.comp (pt y r t) hw_at).comp_hasDerivAt t hpt
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul]
  rfl

private lemma continuous_fderiv_dir {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) (v : ℝ³) (j : Fin 3) :
    Continuous (fun x : ℝ³ => (fderiv ℝ w x v) j) := by
  have hfd : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
    ((ContinuousLinearMap.apply ℝ ℝ³ v).continuous.comp hfd)

private lemma continuous_vort {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w) :
    Continuous (vort w) :=
  (continuous_fderiv_dir hw e₀ 1).sub (continuous_fderiv_dir hw e₁ 0)

private lemma circle_deriv_eq_zero_comp {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    (hinv : ∀ x : ℝ³, ∀ s : ℝ, w (x + s • e₂) = w x)
    (hdiv : ∀ x : ℝ³, ∇⬝ w x = 0) (y : ℝ³) (r : ℝ) :
    (∫ t in (-π)..π,
        (cos t * (fderiv ℝ w (pt y r t) e₀) 0 + sin t * (fderiv ℝ w (pt y r t) e₁) 0)) =
      - ∫ t in (-π)..π, sin t * vort w (pt y r t) := by
  by_cases hr : r = 0
  · subst hr
    simp only [pt_zero]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [intervalIntegral.integral_mul_const, integral_cos, integral_sin, sin_neg, cos_neg, sin_pi]
  · have hcont_l : Continuous (fun t =>
        cos t * (fderiv ℝ w (pt y r t) e₀) 0 + sin t * (fderiv ℝ w (pt y r t) e₁) 0) :=
      (continuous_cos.mul ((continuous_fderiv_dir hw e₀ 0).comp
        ((continuous_pt y).comp (continuous_const.prodMk continuous_id)))).add
      (continuous_sin.mul ((continuous_fderiv_dir hw e₁ 0).comp
        ((continuous_pt y).comp (continuous_const.prodMk continuous_id))))
    have hcont_r : Continuous (fun t => sin t * vort w (pt y r t)) :=
      continuous_sin.mul ((continuous_vort hw).comp
        ((continuous_pt y).comp (continuous_const.prodMk continuous_id)))
    have hftc : (∫ t in (-π)..π,
        ((-r * sin t) * (fderiv ℝ w (pt y r t) e₀) 1 +
          (r * cos t) * (fderiv ℝ w (pt y r t) e₁) 1)) = 0 := by
      have hcont_t : Continuous (fun t =>
          (-r * sin t) * (fderiv ℝ w (pt y r t) e₀) 1 +
            (r * cos t) * (fderiv ℝ w (pt y r t) e₁) 1) :=
        ((continuous_const.mul continuous_sin).mul ((continuous_fderiv_dir hw e₀ 1).comp
          ((continuous_pt y).comp (continuous_const.prodMk continuous_id)))).add
        ((continuous_const.mul continuous_cos).mul ((continuous_fderiv_dir hw e₁ 1).comp
          ((continuous_pt y).comp (continuous_const.prodMk continuous_id))))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_comp_pt_t hw y r 1 t) (hcont_t.intervalIntegrable _ _),
        pt_pi_eq_neg_pi, sub_self]
    have hptwise : ∀ t : ℝ,
        r * ((cos t * (fderiv ℝ w (pt y r t) e₀) 0 + sin t * (fderiv ℝ w (pt y r t) e₁) 0) +
          sin t * vort w (pt y r t)) =
        -((-r * sin t) * (fderiv ℝ w (pt y r t) e₀) 1 +
          (r * cos t) * (fderiv ℝ w (pt y r t) e₁) 1) := by
      intro t
      have hd := div2_eq_zero hw hinv hdiv (pt y r t)
      unfold vort
      linear_combination r * cos t * hd
    have hsum : r * ((∫ t in (-π)..π,
        (cos t * (fderiv ℝ w (pt y r t) e₀) 0 + sin t * (fderiv ℝ w (pt y r t) e₁) 0)) +
        ∫ t in (-π)..π, sin t * vort w (pt y r t)) = 0 := by
      rw [← intervalIntegral.integral_add (hcont_l.intervalIntegrable _ _)
        (hcont_r.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
      simp_rw [hptwise, intervalIntegral.integral_neg, hftc, neg_zero]
    rcases mul_eq_zero.mp hsum with h | h
    · exact absurd h hr
    · linarith

private lemma circle_deriv_eq_one_comp {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    (hinv : ∀ x : ℝ³, ∀ s : ℝ, w (x + s • e₂) = w x)
    (hdiv : ∀ x : ℝ³, ∇⬝ w x = 0) (y : ℝ³) (r : ℝ) :
    (∫ t in (-π)..π,
        (cos t * (fderiv ℝ w (pt y r t) e₀) 1 + sin t * (fderiv ℝ w (pt y r t) e₁) 1)) =
      ∫ t in (-π)..π, cos t * vort w (pt y r t) := by
  by_cases hr : r = 0
  · subst hr
    simp only [pt_zero]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [intervalIntegral.integral_mul_const, integral_cos, integral_sin, sin_neg, cos_neg, sin_pi]
  · have hcont_l : Continuous (fun t =>
        cos t * (fderiv ℝ w (pt y r t) e₀) 1 + sin t * (fderiv ℝ w (pt y r t) e₁) 1) :=
      (continuous_cos.mul ((continuous_fderiv_dir hw e₀ 1).comp
        ((continuous_pt y).comp (continuous_const.prodMk continuous_id)))).add
      (continuous_sin.mul ((continuous_fderiv_dir hw e₁ 1).comp
        ((continuous_pt y).comp (continuous_const.prodMk continuous_id))))
    have hcont_r : Continuous (fun t => cos t * vort w (pt y r t)) :=
      continuous_cos.mul ((continuous_vort hw).comp
        ((continuous_pt y).comp (continuous_const.prodMk continuous_id)))
    have hftc : (∫ t in (-π)..π,
        ((-r * sin t) * (fderiv ℝ w (pt y r t) e₀) 0 +
          (r * cos t) * (fderiv ℝ w (pt y r t) e₁) 0)) = 0 := by
      have hcont_t : Continuous (fun t =>
          (-r * sin t) * (fderiv ℝ w (pt y r t) e₀) 0 +
            (r * cos t) * (fderiv ℝ w (pt y r t) e₁) 0) :=
        ((continuous_const.mul continuous_sin).mul ((continuous_fderiv_dir hw e₀ 0).comp
          ((continuous_pt y).comp (continuous_const.prodMk continuous_id)))).add
        ((continuous_const.mul continuous_cos).mul ((continuous_fderiv_dir hw e₁ 0).comp
          ((continuous_pt y).comp (continuous_const.prodMk continuous_id))))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_comp_pt_t hw y r 0 t) (hcont_t.intervalIntegrable _ _),
        pt_pi_eq_neg_pi, sub_self]
    have hptwise : ∀ t : ℝ,
        r * ((cos t * (fderiv ℝ w (pt y r t) e₀) 1 + sin t * (fderiv ℝ w (pt y r t) e₁) 1) -
          cos t * vort w (pt y r t)) =
        (-r * sin t) * (fderiv ℝ w (pt y r t) e₀) 0 +
          (r * cos t) * (fderiv ℝ w (pt y r t) e₁) 0 := by
      intro t
      have hd := div2_eq_zero hw hinv hdiv (pt y r t)
      unfold vort
      linear_combination r * sin t * hd
    have hdiff : r * ((∫ t in (-π)..π,
        (cos t * (fderiv ℝ w (pt y r t) e₀) 1 + sin t * (fderiv ℝ w (pt y r t) e₁) 1)) -
        ∫ t in (-π)..π, cos t * vort w (pt y r t)) = 0 := by
      rw [← intervalIntegral.integral_sub (hcont_l.intervalIntegrable _ _)
        (hcont_r.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
      simp_rw [hptwise, hftc]
    rcases mul_eq_zero.mp hdiff with h | h
    · exact absurd h hr
    · linarith

private lemma double_int_trig_vort_bound {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    {Ω : ℝ} (hΩ : ∀ x : ℝ³, |vort w x| ≤ Ω)
    {trig : ℝ → ℝ} (htrig_cont : Continuous trig) (htrig_bd : ∀ t, |trig t| ≤ 1)
    (y : ℝ³) {R : ℝ} (hR : 0 ≤ R) :
    |∫ r in (0 : ℝ)..R, ∫ t in (-π)..π, trig t * vort w (pt y r t)| ≤ 2 * π * R * Ω := by
  have hpi : -π ≤ π := by linarith [pi_pos]
  have hcont : Continuous (fun p : ℝ × ℝ => trig p.2 * vort w (pt y p.1 p.2)) :=
    (htrig_cont.comp continuous_snd).mul ((continuous_vort hw).comp (continuous_pt y))
  have hinner_bd : ∀ r : ℝ, |∫ t in (-π)..π, trig t * vort w (pt y r t)| ≤ 2 * π * Ω := by
    intro r
    have hc : Continuous (fun t => trig t * vort w (pt y r t)) :=
      hcont.comp (continuous_const.prodMk continuous_id)
    calc
      |∫ t in (-π)..π, trig t * vort w (pt y r t)|
          ≤ ∫ t in (-π)..π, |trig t * vort w (pt y r t)| :=
        intervalIntegral.abs_integral_le_integral_abs hpi
      _ ≤ ∫ _t in (-π)..π, Ω := by
        apply intervalIntegral.integral_mono_on hpi (hc.abs.intervalIntegrable _ _)
          intervalIntegrable_const
        intro t _
        rw [abs_mul]
        calc
          |trig t| * |vort w (pt y r t)| ≤ 1 * Ω :=
            mul_le_mul (htrig_bd t) (hΩ _) (abs_nonneg _) zero_le_one
          _ = Ω := one_mul Ω
      _ = 2 * π * Ω := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have houter_cont : Continuous (fun r => ∫ t in (-π)..π, trig t * vort w (pt y r t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r t => trig t * vort w (pt y r t)) (hcont.congr (fun ⟨_, _⟩ => rfl)) (-π) π
  calc
    |∫ r in (0 : ℝ)..R, ∫ t in (-π)..π, trig t * vort w (pt y r t)|
        ≤ ∫ r in (0 : ℝ)..R, |∫ t in (-π)..π, trig t * vort w (pt y r t)| :=
      intervalIntegral.abs_integral_le_integral_abs hR
    _ ≤ ∫ _r in (0 : ℝ)..R, (2 * π * Ω) := by
      apply intervalIntegral.integral_mono_on hR (houter_cont.abs.intervalIntegrable _ _)
        intervalIntegrable_const
      intro r _
      exact hinner_bd r
    _ = 2 * π * R * Ω := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma circle_avg_bound_zero {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    (hinv : ∀ x : ℝ³, ∀ s : ℝ, w (x + s • e₂) = w x)
    (hdiv : ∀ x : ℝ³, ∇⬝ w x = 0)
    {Ω : ℝ} (hΩ : ∀ x : ℝ³, |vort w x| ≤ Ω)
    (y : ℝ³) {R : ℝ} (hR : 0 ≤ R) :
    2 * π * |w y 0| ≤ (∫ t in (-π)..π, |w (pt y R t) 0|) + 2 * π * R * Ω := by
  have hpi : -π ≤ π := by linarith [pi_pos]
  let dr : ℝ → ℝ → ℝ := fun t r =>
    cos t * (fderiv ℝ w (pt y r t) e₀) 0 + sin t * (fderiv ℝ w (pt y r t) e₁) 0
  have hdr_cont : Continuous (Function.uncurry dr) := by
    have h1 : Continuous (fun p : ℝ × ℝ => pt y p.2 p.1) :=
      (continuous_pt y).comp (continuous_snd.prodMk continuous_fst)
    have h2 : Continuous (fun p : ℝ × ℝ =>
        cos p.1 * (fderiv ℝ w (pt y p.2 p.1) e₀) 0 +
          sin p.1 * (fderiv ℝ w (pt y p.2 p.1) e₁) 0) :=
      ((continuous_cos.comp continuous_fst).mul ((continuous_fderiv_dir hw e₀ 0).comp h1)).add
        ((continuous_sin.comp continuous_fst).mul ((continuous_fderiv_dir hw e₁ 0).comp h1))
    exact h2.congr (fun ⟨_, _⟩ => rfl)
  have hftc_r : ∀ t : ℝ, w (pt y R t) 0 - w y 0 = ∫ r in (0 : ℝ)..R, dr t r := by
    intro t
    have hc : Continuous (fun r => dr t r) :=
      hdr_cont.comp (continuous_const.prodMk continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_comp_pt_r hw y t 0 r) (hc.intervalIntegrable (0 : ℝ) R)
    rw [pt_zero] at h
    exact h.symm
  have hwR_cont : Continuous (fun t => w (pt y R t) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      ((hw.continuous).comp ((continuous_pt y).comp (continuous_const.prodMk continuous_id)))
  have hint_sub : (∫ t in (-π)..π, w (pt y R t) 0) - 2 * π * w y 0 =
      ∫ t in (-π)..π, ∫ r in (0 : ℝ)..R, dr t r := by
    have h1 : (∫ t in (-π)..π, (w (pt y R t) 0 - w y 0)) =
        (∫ t in (-π)..π, w (pt y R t) 0) - 2 * π * w y 0 := by
      rw [intervalIntegral.integral_sub (hwR_cont.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← h1]
    exact intervalIntegral.integral_congr (fun t _ => hftc_r t)
  have hswap : (∫ t in (-π)..π, ∫ r in (0 : ℝ)..R, dr t r) =
      ∫ r in (0 : ℝ)..R, ∫ t in (-π)..π, dr t r := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    exact (hdr_cont.locallyIntegrable.integrableOn_isCompact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hrep : 2 * π * w y 0 =
      (∫ t in (-π)..π, w (pt y R t) 0) +
        ∫ r in (0 : ℝ)..R, ∫ t in (-π)..π, sin t * vort w (pt y r t) := by
    have hinner : ∀ r : ℝ, (∫ t in (-π)..π, dr t r) =
        - ∫ t in (-π)..π, sin t * vort w (pt y r t) :=
      fun r => circle_deriv_eq_zero_comp hw hinv hdiv y r
    rw [hswap] at hint_sub
    simp_rw [hinner, intervalIntegral.integral_neg] at hint_sub
    linarith
  have h1 : |∫ t in (-π)..π, w (pt y R t) 0| ≤ ∫ t in (-π)..π, |w (pt y R t) 0| :=
    intervalIntegral.abs_integral_le_integral_abs hpi
  have h2 := double_int_trig_vort_bound hw hΩ continuous_sin abs_sin_le_one y hR
  have h3 : |2 * π * w y 0| = 2 * π * |w y 0| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  rw [← h3, hrep]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma circle_avg_bound_one {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    (hinv : ∀ x : ℝ³, ∀ s : ℝ, w (x + s • e₂) = w x)
    (hdiv : ∀ x : ℝ³, ∇⬝ w x = 0)
    {Ω : ℝ} (hΩ : ∀ x : ℝ³, |vort w x| ≤ Ω)
    (y : ℝ³) {R : ℝ} (hR : 0 ≤ R) :
    2 * π * |w y 1| ≤ (∫ t in (-π)..π, |w (pt y R t) 1|) + 2 * π * R * Ω := by
  have hpi : -π ≤ π := by linarith [pi_pos]
  let dr : ℝ → ℝ → ℝ := fun t r =>
    cos t * (fderiv ℝ w (pt y r t) e₀) 1 + sin t * (fderiv ℝ w (pt y r t) e₁) 1
  have hdr_cont : Continuous (Function.uncurry dr) := by
    have h1 : Continuous (fun p : ℝ × ℝ => pt y p.2 p.1) :=
      (continuous_pt y).comp (continuous_snd.prodMk continuous_fst)
    have h2 : Continuous (fun p : ℝ × ℝ =>
        cos p.1 * (fderiv ℝ w (pt y p.2 p.1) e₀) 1 +
          sin p.1 * (fderiv ℝ w (pt y p.2 p.1) e₁) 1) :=
      ((continuous_cos.comp continuous_fst).mul ((continuous_fderiv_dir hw e₀ 1).comp h1)).add
        ((continuous_sin.comp continuous_fst).mul ((continuous_fderiv_dir hw e₁ 1).comp h1))
    exact h2.congr (fun ⟨_, _⟩ => rfl)
  have hftc_r : ∀ t : ℝ, w (pt y R t) 1 - w y 1 = ∫ r in (0 : ℝ)..R, dr t r := by
    intro t
    have hc : Continuous (fun r => dr t r) :=
      hdr_cont.comp (continuous_const.prodMk continuous_id)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hasDerivAt_comp_pt_r hw y t 1 r) (hc.intervalIntegrable (0 : ℝ) R)
    rw [pt_zero] at h
    exact h.symm
  have hwR_cont : Continuous (fun t => w (pt y R t) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp
      ((hw.continuous).comp ((continuous_pt y).comp (continuous_const.prodMk continuous_id)))
  have hint_sub : (∫ t in (-π)..π, w (pt y R t) 1) - 2 * π * w y 1 =
      ∫ t in (-π)..π, ∫ r in (0 : ℝ)..R, dr t r := by
    have h1 : (∫ t in (-π)..π, (w (pt y R t) 1 - w y 1)) =
        (∫ t in (-π)..π, w (pt y R t) 1) - 2 * π * w y 1 := by
      rw [intervalIntegral.integral_sub (hwR_cont.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← h1]
    exact intervalIntegral.integral_congr (fun t _ => hftc_r t)
  have hswap : (∫ t in (-π)..π, ∫ r in (0 : ℝ)..R, dr t r) =
      ∫ r in (0 : ℝ)..R, ∫ t in (-π)..π, dr t r := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    exact (hdr_cont.locallyIntegrable.integrableOn_isCompact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hrep : 2 * π * w y 1 =
      (∫ t in (-π)..π, w (pt y R t) 1) -
        ∫ r in (0 : ℝ)..R, ∫ t in (-π)..π, cos t * vort w (pt y r t) := by
    have hinner : ∀ r : ℝ, (∫ t in (-π)..π, dr t r) =
        ∫ t in (-π)..π, cos t * vort w (pt y r t) :=
      fun r => circle_deriv_eq_one_comp hw hinv hdiv y r
    rw [hswap] at hint_sub
    simp_rw [hinner] at hint_sub
    linarith
  have h1 : |∫ t in (-π)..π, w (pt y R t) 1| ≤ ∫ t in (-π)..π, |w (pt y R t) 1| :=
    intervalIntegral.abs_integral_le_integral_abs hpi
  have h2 := double_int_trig_vort_bound hw hΩ continuous_cos abs_cos_le_one y hR
  have h3 : |2 * π * w y 1| = 2 * π * |w y 1| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  rw [← h3, hrep]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma polar_sq_bound_of_circle_bound {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {val Ω : ℝ}
    (hbd : ∀ R : ℝ, 0 ≤ R → 2 * π * |val| ≤ (∫ t in (-π)..π, |f R t|) + 2 * π * R * Ω) :
    val ^ 2 ≤ (8 / π) * (∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * (f R t) ^ 2) +
      (2 / 9 : ℝ) * Ω ^ 2 := by
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hpi : -π ≤ π := by linarith [pi_pos]
  let I : ℝ := ∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * |f R t|
  let J : ℝ := ∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * (f R t) ^ 2
  have hI_cont : Continuous (fun R => ∫ t in (-π)..π, |f R t|) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf.abs (-π) π
  have hR_int : (∫ R in (0 : ℝ)..(1 / 2 : ℝ), R) = 1 / 8 := by
    rw [integral_id]
    norm_num
  have hR2_int : (∫ R in (0 : ℝ)..(1 / 2 : ℝ), R ^ 2) = 1 / 24 := by
    rw [integral_pow]
    norm_num
  have havg : (π / 4) * |val| ≤ I + (π / 12) * Ω := by
    have hmono : (∫ R in (0 : ℝ)..(1 / 2 : ℝ), R * (2 * π * |val|)) ≤
        ∫ R in (0 : ℝ)..(1 / 2 : ℝ), R * ((∫ t in (-π)..π, |f R t|) + 2 * π * R * Ω) := by
      apply intervalIntegral.integral_mono_on hhalf
      · exact (continuous_id.mul continuous_const).intervalIntegrable _ _
      · exact (continuous_id.mul (hI_cont.add ((continuous_const.mul continuous_id).mul
          continuous_const))).intervalIntegrable _ _
      · intro R hR
        exact mul_le_mul_of_nonneg_left (hbd R hR.1) hR.1
    have hlhs : (∫ R in (0 : ℝ)..(1 / 2 : ℝ), R * (2 * π * |val|)) = (π / 4) * |val| := by
      rw [intervalIntegral.integral_mul_const, hR_int]; ring
    have hrhs : (∫ R in (0 : ℝ)..(1 / 2 : ℝ), R * ((∫ t in (-π)..π, |f R t|) + 2 * π * R * Ω)) =
        I + (π / 12) * Ω := by
      have hsplit : (fun R : ℝ => R * ((∫ t in (-π)..π, |f R t|) + 2 * π * R * Ω)) =
          (fun R : ℝ => (∫ t in (-π)..π, R * |f R t|) + R ^ 2 * (2 * π * Ω)) := by
        ext R
        rw [mul_add, intervalIntegral.integral_const_mul]
        ring
      have hint1 : IntervalIntegrable (fun R => ∫ t in (-π)..π, R * |f R t|) volume 0 (1 / 2) := by
        have hc : Continuous (fun R => ∫ t in (-π)..π, R * |f R t|) := by
          have h1 : Continuous (fun R => R * ∫ t in (-π)..π, |f R t|) :=
            continuous_id.mul hI_cont
          exact h1.congr (fun R => (intervalIntegral.integral_const_mul R _).symm)
        exact hc.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun R : ℝ => R ^ 2 * (2 * π * Ω)) volume 0 (1 / 2) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [hsplit, intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_mul_const, hR2_int]
      ring
    linarith
  have hCS : I ^ 2 ≤ (π / 4) * J := by
    set c : ℝ := (4 / π) * I
    have hnonneg : 0 ≤ ∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * (|f R t| - c) ^ 2 := by
      apply intervalIntegral.integral_nonneg hhalf
      intro R hR
      apply intervalIntegral.integral_nonneg hpi
      intro t _
      exact mul_nonneg hR.1 (sq_nonneg _)
    have hexpand : (∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * (|f R t| - c) ^ 2) =
        J - 2 * c * I + c ^ 2 * (π / 4) := by
      have hinner : ∀ R : ℝ, (∫ t in (-π)..π, R * (|f R t| - c) ^ 2) =
          (∫ t in (-π)..π, R * (f R t) ^ 2) - 2 * c * (∫ t in (-π)..π, R * |f R t|) +
            R * (2 * π * c ^ 2) := by
        intro R
        have hc1 : Continuous (fun t => R * (f R t) ^ 2) :=
          continuous_const.mul ((hf.comp (continuous_const.prodMk continuous_id)).pow 2)
        have hc2 : Continuous (fun t => 2 * c * (R * |f R t|)) :=
          continuous_const.mul (continuous_const.mul
            (hf.comp (continuous_const.prodMk continuous_id)).abs)
        have hc12 : Continuous (fun t => R * (f R t) ^ 2 - 2 * c * (R * |f R t|)) := hc1.sub hc2
        have heq : (fun t => R * (|f R t| - c) ^ 2) =
            (fun t => (R * (f R t) ^ 2 - 2 * c * (R * |f R t|)) + R * c ^ 2) := by
          ext t
          have hsq : |f R t| ^ 2 = (f R t) ^ 2 := sq_abs (f R t)
          linear_combination R * hsq
        rw [heq, intervalIntegral.integral_add
          (hc12.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          intervalIntegral.integral_const_mul (2 * c), intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hJ_cont : Continuous (fun R => ∫ t in (-π)..π, R * (f R t) ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun R t => R * (f R t) ^ 2)
          (show Continuous (fun p : ℝ × ℝ => p.1 * (f p.1 p.2) ^ 2) from
            continuous_fst.mul (hf.pow 2)) (-π) π
      have hI'_cont : Continuous (fun R => ∫ t in (-π)..π, R * |f R t|) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun R t => R * |f R t|)
          (show Continuous (fun p : ℝ × ℝ => p.1 * |f p.1 p.2|) from
            continuous_fst.mul hf.abs) (-π) π
      have hmul_cont : Continuous (fun R => 2 * c * (∫ t in (-π)..π, R * |f R t|)) :=
        continuous_const.mul hI'_cont
      have hsub_cont : Continuous (fun R =>
          (∫ t in (-π)..π, R * (f R t) ^ 2) - 2 * c * (∫ t in (-π)..π, R * |f R t|)) :=
        hJ_cont.sub hmul_cont
      have hlin_cont : Continuous (fun R : ℝ => R * (2 * π * c ^ 2)) := by fun_prop
      simp_rw [hinner]
      rw [intervalIntegral.integral_add (hsub_cont.intervalIntegrable _ _)
        (hlin_cont.intervalIntegrable _ _),
        intervalIntegral.integral_sub (hJ_cont.intervalIntegrable _ _)
          (hmul_cont.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hR_int]
      ring
    rw [hexpand] at hnonneg
    have hpi_ne : π ≠ 0 := pi_pos.ne'
    have hcalc : J - 2 * c * I + c ^ 2 * (π / 4) = J - (4 / π) * I ^ 2 := by
      dsimp only [c]
      field_simp [hpi_ne]
      ring
    rw [hcalc] at hnonneg
    have h4 : (4 / π) * I ^ 2 ≤ J := by linarith
    have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ π / 4)
    have hsimp : (π / 4) * ((4 / π) * I ^ 2) = I ^ 2 := by
      field_simp [hpi_ne]
    linarith
  have hsq : ((π / 4) * |val|) ^ 2 ≤ (I + (π / 12) * Ω) ^ 2 :=
    pow_le_pow_left₀ (by positivity) havg 2
  have h2ab : (I + (π / 12) * Ω) ^ 2 ≤ 2 * I ^ 2 + 2 * ((π / 12) * Ω) ^ 2 := by
    nlinarith [sq_nonneg (I - (π / 12) * Ω)]
  have hcomb : (π ^ 2 / 16) * val ^ 2 ≤ (π / 2) * J + (π ^ 2 / 72) * Ω ^ 2 := by
    have hsq_val : ((π / 4) * |val|) ^ 2 = (π ^ 2 / 16) * val ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    nlinarith [pi_pos]
  have hpi2_pos : 0 < π ^ 2 / 16 := by positivity
  have hdiv_le := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hpi2_pos.le)
  have hpi_ne : π ≠ 0 := pi_pos.ne'
  have hlhs_eq : (π ^ 2 / 16)⁻¹ * ((π ^ 2 / 16) * val ^ 2) = val ^ 2 := by
    field_simp [hpi_ne]
  have hrhs_eq : (π ^ 2 / 16)⁻¹ * ((π / 2) * J + (π ^ 2 / 72) * Ω ^ 2) =
      (8 / π) * J + (2 / 9 : ℝ) * Ω ^ 2 := by
    field_simp [hpi_ne]
    ring
  linarith

private lemma polar_integral_le_square {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ p, 0 ≤ g p) :
    (∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * g (polarCoord.symm (R, t))) ≤
      ∫ u0 in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ u1 in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (u0, u1) := by
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hpi : -π ≤ π := by linarith [pi_pos]
  have hmh : (-1 / 2 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  let S : Set (ℝ × ℝ) := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  let T : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (-π) π
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hT_sub : T ⊆ polarCoord.target := by
    rintro ⟨r, t⟩ ⟨hr, ht⟩
    exact ⟨hr.1, ht⟩
  have hT_maps : ∀ p ∈ T, polarCoord.symm p ∈ S := by
    rintro ⟨r, t⟩ ⟨hr, _⟩
    have hcos : |r * cos t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hr.1]
      calc r * |cos t| ≤ r * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one t) hr.1.le
        _ ≤ 1 / 2 := by linarith [hr.2]
    have hsin : |r * sin t| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hr.1]
      calc r * |sin t| ≤ r * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one t) hr.1.le
        _ ≤ 1 / 2 := by linarith [hr.2]
    simp only [polarCoord_symm_apply]
    exact ⟨⟨by linarith [(abs_le.mp hcos).1], (abs_le.mp hcos).2⟩,
      ⟨by linarith [(abs_le.mp hsin).1], (abs_le.mp hsin).2⟩⟩
  have hT_ae : T =ᵐ[volume] Ioc (0 : ℝ) (1 / 2) ×ˢ Ioc (-π) π := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc
  have hS_ae : S =ᵐ[volume] Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (-1 / 2 : ℝ) (1 / 2) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc.symm Ioc_ae_eq_Icc.symm
  have hpol_cont : Continuous (fun p : ℝ × ℝ => p.1 * g (polarCoord.symm p)) :=
    continuous_fst.mul (hg.comp continuous_polarCoord_symm)
  have hpol_int : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (polarCoord.symm p)) T volume :=
    (hpol_cont.locallyIntegrable.integrableOn_isCompact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hS_int : IntegrableOn g S volume :=
    hg.locallyIntegrable.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)
  have hlhs_eq : (∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * g (polarCoord.symm (R, t))) =
      ∫ p in T, p.1 * g (polarCoord.symm p) := by
    have hpol_int' : IntegrableOn (fun p : ℝ × ℝ => p.1 * g (polarCoord.symm p))
        (Ioc (0 : ℝ) (1 / 2) ×ˢ Ioc (-π) π) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hpol_int.congr_set_ae hT_ae.symm
    rw [intervalIntegral.integral_of_le hhalf]
    simp_rw [intervalIntegral.integral_of_le hpi]
    rw [← MeasureTheory.setIntegral_prod _ hpol_int', ← Measure.volume_eq_prod,
      MeasureTheory.setIntegral_congr_set hT_ae.symm]
  have hrhs_eq : (∫ u0 in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ u1 in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (u0, u1)) =
      ∫ p in S, g p := by
    have hS_int' : IntegrableOn g
        (Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Ioc (-1 / 2 : ℝ) (1 / 2)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hS_int.congr_set_ae hS_ae.symm
    rw [intervalIntegral.integral_of_le hmh]
    simp_rw [intervalIntegral.integral_of_le hmh]
    rw [← MeasureTheory.setIntegral_prod _ hS_int', ← Measure.volume_eq_prod,
      MeasureTheory.setIntegral_congr_set hS_ae.symm]
  rw [hlhs_eq, hrhs_eq]
  have hlint : (∫⁻ p in T, ENNReal.ofReal (p.1 * g (polarCoord.symm p))) ≤
      ∫⁻ p in S, ENNReal.ofReal (g p) := by
    calc
      ∫⁻ p in T, ENNReal.ofReal (p.1 * g (polarCoord.symm p))
          = ∫⁻ p in T, ENNReal.ofReal p.1 • ENNReal.ofReal (S.indicator g (polarCoord.symm p)) := by
        apply setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        intro p hp
        dsimp only
        rw [Set.indicator_of_mem (hT_maps p hp), smul_eq_mul,
          ENNReal.ofReal_mul hp.1.1.le]
      _ ≤ ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ENNReal.ofReal (S.indicator g (polarCoord.symm p)) :=
        lintegral_mono_set hT_sub
      _ = ∫⁻ p, ENNReal.ofReal (S.indicator g p) :=
        lintegral_comp_polarCoord_symm (fun p => ENNReal.ofReal (S.indicator g p))
      _ = ∫⁻ p in S, ENNReal.ofReal (g p) := by
        rw [← lintegral_indicator hS_meas]
        congr 1; ext p
        by_cases hp : p ∈ S <;> simp [hp]
  have hL_ofReal : ENNReal.ofReal (∫ p in T, p.1 * g (polarCoord.symm p)) =
      ∫⁻ p in T, ENNReal.ofReal (p.1 * g (polarCoord.symm p)) := by
    apply MeasureTheory.ofReal_integral_eq_lintegral_ofReal hpol_int
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact mul_nonneg hp.1.1.le (hg0 _)
  have hR_ofReal : ENNReal.ofReal (∫ p in S, g p) =
      ∫⁻ p in S, ENNReal.ofReal (g p) := by
    apply MeasureTheory.ofReal_integral_eq_lintegral_ofReal hS_int
    exact ae_of_all _ (fun p => hg0 p)
  rw [← hL_ofReal, ← hR_ofReal] at hlint
  have hR_nn : 0 ≤ ∫ p in S, g p := setIntegral_nonneg hS_meas (fun p _ => hg0 p)
  exact (ENNReal.ofReal_le_ofReal_iff hR_nn).mp hlint

private noncomputable def e3 : ℝ × (ℝ × ℝ) ≃ᵐ ℝ³ :=
  (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

private lemma e3_mp : MeasurePreserving e3 volume volume :=
  ((PiLp.volume_preserving_toLp (Fin 3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).comp
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)

private lemma e3_apply (a b c : ℝ) : e3 (a, (b, c)) = a • e₀ + b • e₁ + c • e₂ := by
  ext i
  fin_cases i <;> simp [e₀, e₁, e₂] <;> rfl

private lemma e3_preimage_cube3 :
    e3 ⁻¹' cube3 = Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  ext ⟨a, b, c⟩
  simp only [mem_preimage, cube3, mem_ofPred_eq, mem_prod, e3_apply]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [e₀, e₁, e₂] using h 0
    · simpa [e₀, e₁, e₂] using h 1
    · simpa [e₀, e₁, e₂] using h 2
  · rintro ⟨ha, hb, hc⟩ i
    fin_cases i
    · simpa [e₀, e₁, e₂] using ha
    · simpa [e₀, e₁, e₂] using hb
    · simpa [e₀, e₁, e₂] using hc

private lemma square_shift_eq_cube_integral {w : ℝ³ → ℝ³} (hw : ContDiff ℝ ∞ w)
    (hper : IsOnePeriodic w)
    (hinv : ∀ x : ℝ³, ∀ s : ℝ, w (x + s • e₂) = w x) (y : ℝ³) :
    (∫ u0 in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ u1 in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        ‖w (y + u0 • e₀ + u1 • e₁)‖ ^ 2) =
      ∫ x in cube3, ‖w x‖ ^ 2 := by
  have hxy : ∀ u0 u1 : ℝ,
      w (y + u0 • e₀ + u1 • e₁) = w ((y 0 + u0) • e₀ + (y 1 + u1) • e₁) := by
    intro u0 u1
    have heq : y + u0 • e₀ + u1 • e₁ =
        ((y 0 + u0) • e₀ + (y 1 + u1) • e₁) + (y 2) • e₂ := by
      ext i
      fin_cases i <;> simp [e₀, e₁, e₂]
    rw [heq, hinv]
  have hper1 : ∀ a : ℝ, Function.Periodic (fun b : ℝ => ‖w (a • e₀ + b • e₁)‖ ^ 2) 1 := by
    intro a b
    dsimp only
    have heq : a • e₀ + (b + 1) • e₁ = (a • e₀ + b • e₁) + e₁ := by
      rw [add_smul, one_smul, add_assoc]
    rw [heq, hper _ 1]
  have hper0 : Function.Periodic
      (fun a : ℝ => ∫ b in (0 : ℝ)..1, ‖w (a • e₀ + b • e₁)‖ ^ 2) 1 := by
    intro a
    dsimp only
    refine intervalIntegral.integral_congr (fun b _ => ?_)
    have heq : (a + 1) • e₀ + b • e₁ = (a • e₀ + b • e₁) + e₀ := by
      rw [add_smul, one_smul]
      abel
    rw [heq, hper _ 0]
  have hshift_inner : ∀ u0 : ℝ,
      (∫ u1 in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖w (y + u0 • e₀ + u1 • e₁)‖ ^ 2) =
        ∫ b in (0 : ℝ)..1, ‖w ((y 0 + u0) • e₀ + b • e₁)‖ ^ 2 := by
    intro u0
    simp_rw [hxy u0]
    rw [intervalIntegral.integral_comp_add_left (fun b => ‖w ((y 0 + u0) • e₀ + b • e₁)‖ ^ 2) (y 1)]
    have hpeq := (hper1 (y 0 + u0)).intervalIntegral_add_eq (y 1 + (-1 / 2 : ℝ)) 0
    convert hpeq using 2 <;> ring
  have hshift_both :
      (∫ u0 in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ u1 in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          ‖w (y + u0 • e₀ + u1 • e₁)‖ ^ 2) =
        ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ‖w (a • e₀ + b • e₁)‖ ^ 2 := by
    simp_rw [hshift_inner]
    rw [intervalIntegral.integral_comp_add_left
      (fun a => ∫ b in (0 : ℝ)..1, ‖w (a • e₀ + b • e₁)‖ ^ 2) (y 0)]
    have hpeq := hper0.intervalIntegral_add_eq (y 0 + (-1 / 2 : ℝ)) 0
    convert hpeq using 2 <;> ring
  rw [hshift_both]
  symm
  have hpull : (∫ x in cube3, ‖w x‖ ^ 2) =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ‖w (e3 p)‖ ^ 2 := by
    rw [← e3_preimage_cube3]
    exact (e3_mp.setIntegral_preimage_emb e3.measurableEmbedding (fun x => ‖w x‖ ^ 2) cube3).symm
  rw [hpull]
  have hcont3 : Continuous (fun p : ℝ × (ℝ × ℝ) => ‖w (e3 p)‖ ^ 2) := by
    have he3_cont : Continuous (fun p : ℝ × (ℝ × ℝ) => e3 p) := by
      have : (fun p : ℝ × (ℝ × ℝ) => e3 p) = fun p => p.1 • e₀ + p.2.1 • e₁ + p.2.2 • e₂ := by
        funext ⟨a, b, c⟩; exact e3_apply a b c
      rw [this]; fun_prop
    exact ((hw.continuous.comp he3_cont).norm).pow 2
  have hcube_int : IntegrableOn (fun p : ℝ × (ℝ × ℝ) => ‖w (e3 p)‖ ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hcont3.locallyIntegrable.integrableOn_isCompact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hcube_int]
  have hinner_prod : ∀ a : ℝ,
      (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖w (e3 (a, q))‖ ^ 2) =
        ∫ b in (0 : ℝ)..1, ‖w (a • e₀ + b • e₁)‖ ^ 2 := by
    intro a
    have hq_cont : Continuous (fun q : ℝ × ℝ => ‖w (e3 (a, q))‖ ^ 2) :=
      hcont3.comp (continuous_const.prodMk continuous_id)
    have hq_int : IntegrableOn (fun q : ℝ × ℝ => ‖w (e3 (a, q))‖ ^ 2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hq_cont.locallyIntegrable.integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hq_int]
    simp_rw [MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr (fun b _ => ?_)
    have heq : ∀ c : ℝ, ‖w (e3 (a, (b, c)))‖ ^ 2 = ‖w (a • e₀ + b • e₁)‖ ^ 2 := by
      intro c
      rw [e3_apply, hinv]
    simp_rw [heq]
    simp [intervalIntegral.integral_const]
  simp_rw [hinner_prod, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]

end OMA.NavierStokes_R1_H2_R1_H1_R1_H2_Proof

open OMA.NavierStokes_R1_H2_R1_H1_R1_H2_Proof

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R1_H1_R1.H2 := by
  refine ⟨3, by norm_num, ?_⟩
  intro w hw hper hinv hdiv Ω hΩ y
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) := by norm_num
  have hpi : -π ≤ π := by linarith [pi_pos]
  have h0 := polar_sq_bound_of_circle_bound
    (f := fun R t => w (pt y R t) 0)
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp (hw.continuous.comp (continuous_pt y)))
    (fun R hR => circle_avg_bound_zero hw hinv hdiv hΩ y hR)
  have h1 := polar_sq_bound_of_circle_bound
    (f := fun R t => w (pt y R t) 1)
    ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp (hw.continuous.comp (continuous_pt y)))
    (fun R hR => circle_avg_bound_one hw hinv hdiv hΩ y hR)
  have hJ_sum :
      (∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * (w (pt y R t) 0) ^ 2) +
      (∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * (w (pt y R t) 1) ^ 2) ≤
        ∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * ‖w (pt y R t)‖ ^ 2 := by
    have hc0 : Continuous (fun p : ℝ × ℝ => p.1 * (w (pt y p.1 p.2) 0) ^ 2) :=
      continuous_fst.mul (((EuclideanSpace.proj 0).continuous.comp
        (hw.continuous.comp (continuous_pt y))).pow 2)
    have hc1 : Continuous (fun p : ℝ × ℝ => p.1 * (w (pt y p.1 p.2) 1) ^ 2) :=
      continuous_fst.mul (((EuclideanSpace.proj 1).continuous.comp
        (hw.continuous.comp (continuous_pt y))).pow 2)
    have hcn : Continuous (fun p : ℝ × ℝ => p.1 * ‖w (pt y p.1 p.2)‖ ^ 2) :=
      continuous_fst.mul ((hw.continuous.comp (continuous_pt y)).norm.pow 2)
    have hI0_c : Continuous (fun R => ∫ t in (-π)..π, R * (w (pt y R t) 0) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc0 (-π) π
    have hI1_c : Continuous (fun R => ∫ t in (-π)..π, R * (w (pt y R t) 1) ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1 (-π) π
    have hIn_c : Continuous (fun R => ∫ t in (-π)..π, R * ‖w (pt y R t)‖ ^ 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcn (-π) π
    rw [← intervalIntegral.integral_add (hI0_c.intervalIntegrable _ _) (hI1_c.intervalIntegrable _ _)]
    apply intervalIntegral.integral_mono_on hhalf ((hI0_c.add hI1_c).intervalIntegrable _ _)
      (hIn_c.intervalIntegrable _ _)
    intro R hR
    have ht0 : Continuous (fun t => R * (w (pt y R t) 0) ^ 2) :=
      hc0.comp (continuous_const.prodMk continuous_id)
    have ht1 : Continuous (fun t => R * (w (pt y R t) 1) ^ 2) :=
      hc1.comp (continuous_const.prodMk continuous_id)
    have htn : Continuous (fun t => R * ‖w (pt y R t)‖ ^ 2) :=
      hcn.comp (continuous_const.prodMk continuous_id)
    dsimp only [Pi.add_apply]
    rw [← intervalIntegral.integral_add (ht0.intervalIntegrable _ _) (ht1.intervalIntegrable _ _)]
    apply intervalIntegral.integral_mono_on hpi ((ht0.add ht1).intervalIntegrable _ _)
      (htn.intervalIntegrable _ _)
    intro t _
    dsimp only [Pi.add_apply]
    have hnorm : (w (pt y R t) 0) ^ 2 + (w (pt y R t) 1) ^ 2 ≤ ‖w (pt y R t)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (w (pt y R t) 2)]
    nlinarith [hR.1]
  have hpol_le :
      (∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * ‖w (pt y R t)‖ ^ 2) ≤
        ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖w x‖ ^ 2 := by
    let g : ℝ × ℝ → ℝ := fun u => ‖w (y + u.1 • e₀ + u.2 • e₁)‖ ^ 2
    have hg : Continuous g := by
      have hlin : Continuous (fun u : ℝ × ℝ => y + u.1 • e₀ + u.2 • e₁) := by fun_prop
      exact ((hw.continuous.comp hlin).norm).pow 2
    have hle1 := polar_integral_le_square hg (fun _ => sq_nonneg _)
    have heq2 := square_shift_eq_cube_integral hw hper hinv y
    exact hle1.trans_eq heq2
  have hcube_nn : 0 ≤ ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖w x‖ ^ 2 :=
    setIntegral_nonneg (by
      have : ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) =
          ⋂ i : Fin 3, (fun z : ℝ³ => z i) ⁻¹' Icc (0 : ℝ) 1 := by
        ext z; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (EuclideanSpace.proj i).continuous.measurable)
      (fun _ _ => sq_nonneg _)
  have h8pi : (8 / π : ℝ) ≤ 3 := by
    rw [div_le_iff₀ pi_pos]
    linarith [pi_gt_three]
  have h8pi_pos : (0 : ℝ) ≤ 8 / π := by positivity
  calc
    (w y 0) ^ 2 + (w y 1) ^ 2
        ≤ (8 / π) * ((∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * (w (pt y R t) 0) ^ 2) +
            (∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * (w (pt y R t) 1) ^ 2)) +
          (4 / 9 : ℝ) * Ω ^ 2 := by linarith
    _ ≤ (8 / π) * (∫ R in (0 : ℝ)..(1 / 2 : ℝ), ∫ t in (-π)..π, R * ‖w (pt y R t)‖ ^ 2) +
          (4 / 9 : ℝ) * Ω ^ 2 := by
        nlinarith [hJ_sum, h8pi_pos]
    _ ≤ (8 / π) * (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖w x‖ ^ 2) +
          (4 / 9 : ℝ) * Ω ^ 2 := by
        nlinarith [hpol_le, h8pi_pos]
    _ ≤ 3 * ((∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖w x‖ ^ 2) + Ω ^ 2) := by
        nlinarith [h8pi, hcube_nn, sq_nonneg Ω]
