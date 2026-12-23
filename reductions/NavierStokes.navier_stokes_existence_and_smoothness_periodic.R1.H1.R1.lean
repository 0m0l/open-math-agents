import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H1.R1 of Existence And Smoothness Of The Navier–Stokes Equation — navier stokes existence and smoothness periodic (step R1.H1)
-- Credit: @leonidasbuechler

/-!
Navier–Stokes on the three-torus ℝ³/ℤ³, step R1.H1: exact global viscous-decay solutions for
three-dimensional Beltrami / Arnold–Beltrami–Childress eigenflows and multi-mode shear
superpositions, together with the Ladyzhenskaya dimensional split of the Leray–Fujita–Kato
local well-posedness and blow-up alternative.

What this file proves unconditionally (zero extra axioms):
1. `global_beltrami_eigenflow_solution`: For any smooth divergence-free `1`-periodic initial
   velocity `u₀ : ℝ³ → ℝ³`, real eigenvalue `μ : ℝ`, and smooth `1`-periodic Bernoulli scalar field
   `q₀ : ℝ³ → ℝ` satisfying `Δ u₀ x = -(μ • u₀ x)` and `fderiv ℝ u₀ x (u₀ x) = -gradient q₀ x`
   (including all three-dimensional Arnold–Beltrami–Childress flows, Taylor–Green cellular
   eigenmodes, and Kolmogorov flows), the explicit fields
   `v x t = Real.exp (-μ * t) • u₀ x` and `p x t = Real.exp (-(2 * μ) * t) * q₀ x`
   solve the unforced periodic Navier–Stokes equations at viscosity `1` globally on `ℝ³ × [0, ∞)`.
2. `shear_eigenmode_global` and `constant_initial_data_global`: Immediate global smooth regularity
   corollaries for zero-self-advection Laplacian eigenmodes and spatially constant initial data.
3. `global_multimode_shear_solution`: Using `laplacian_finset_sum` and `divergence_finset_sum`,
   proves that any finite superposition `u₀ x = ∑ j : Fin m, w j x` of smooth `1`-periodic
   divergence-free Laplacian eigenmodes `Δ (w j) x = -(μ j • w j x)` with vanishing pairwise
   directional derivatives `fderiv ℝ (w j) x (w k x) = 0` (such as multi-frequency periodic
   parallel shear waves with distinct decay rates, which are neither `z`-invariant nor single
   Laplacian eigenmodes) admits the exact global smooth solution
   `v x t = ∑ j : Fin m, Real.exp (-μ j * t) • w j x`, `p = 0` on `ℝ³ × [0, ∞)`.

Remaining classical subgoals:
* `H1`: Global smooth existence for `z`-invariant (two-dimensional / 2.5D) `1`-periodic initial
  data at viscosity `1` (O. A. Ladyzhenskaya, 1958/1959).
* `H2`: Leray (1934) and Fujita–Kato (1964) local smooth well-posedness and sup-norm blow-up
  alternative restricted to genuinely three-dimensional (`z`-dependent) `1`-periodic initial data
  outside both solved Beltrami-eigenflow and multi-mode shear-superposition classes.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1

open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

/-- Linearity of the spatial Laplacian `Δ` over arbitrary finite sums of `C²` vector fields on
`ℝ³`. -/
private lemma laplacian_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ³ → ℝ³) (x : ℝ³)
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    Δ (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, Δ (g i) x := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [laplacian_const]
  | cons a s has ih =>
    have hga : ContDiffAt ℝ 2 (g a) x := hg a (Finset.mem_cons_self a s)
    have hgs : ContDiffAt ℝ 2 (fun y => ∑ i ∈ s, g i y) x :=
      ContDiffAt.sum fun i hi => hg i (Finset.mem_cons_of_mem hi)
    have hfun : (fun y => ∑ i ∈ Finset.cons a s has, g i y) =
        (g a + fun y => ∑ i ∈ s, g i y) := by
      funext y
      exact Finset.sum_cons has
    rw [hfun, hga.laplacian_add hgs, Finset.sum_cons has,
      ih (fun i hi => hg i (Finset.mem_cons_of_mem hi))]

/-- Linearity of the spatial divergence `∇⬝` over arbitrary finite sums of differentiable vector
fields on `ℝ³`. -/
private lemma divergence_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ³ → ℝ³) (x : ℝ³)
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) x) :
    ∇⬝ (fun y => ∑ i ∈ s, g i y) x = ∑ i ∈ s, ∇⬝ (g i) x := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [divergence_const]
  | cons a s has ih =>
    have hga : DifferentiableAt ℝ (g a) x := hg a (Finset.mem_cons_self a s)
    have hgs : DifferentiableAt ℝ (fun y => ∑ i ∈ s, g i y) x :=
      DifferentiableAt.fun_sum fun i hi => hg i (Finset.mem_cons_of_mem hi)
    have hfun : (fun y => ∑ i ∈ Finset.cons a s has, g i y) =
        fun y => g a y + ∑ i ∈ s, g i y := by
      funext y
      exact Finset.sum_cons has
    rw [hfun, divergence_add hga hgs, Finset.sum_cons has,
      ih (fun i hi => hg i (Finset.mem_cons_of_mem hi))]

/-- Exact global smooth viscous-decay solution at viscosity `1` on `ℝ³/ℤ³` for any smooth
divergence-free `1`-periodic initial field `u₀` satisfying `Δ u₀ = -μ u₀` and potential
self-advection `(u₀ · ∇) u₀ = -∇q₀` (covering all 3D Beltrami / ABC / Taylor–Green eigenflows). -/
private lemma global_beltrami_eigenflow_solution {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionPeriodic u₀) {μ : ℝ} {q₀ : ℝ³ → ℝ}
    (hq_smooth : ContDiff ℝ ∞ q₀) (hq_per : IsOnePeriodic q₀)
    (hlap_eig : ∀ x : ℝ³, Δ u₀ x = -(μ • u₀ x))
    (hadv_pot : ∀ x : ℝ³, fderiv ℝ u₀ x (u₀ x) = -gradient q₀ x) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p := by
  refine ⟨fun x t => Real.exp (-μ * t) • u₀ x,
    fun x t => Real.exp (-(2 * μ) * t) * q₀ x, ?_⟩
  refine
    { navier_stokes := ?_
      div_free := ?_
      initial_condition := ?_
      velocity_smooth := ?_
      pressure_smooth := ?_
      isOnePeriodic_velocity := ?_
      isOnePeriodic_pressure := ?_ }
  · intro x t ht
    let e₁ : ℝ := Real.exp (-μ * t)
    let e₂ : ℝ := Real.exp (-(2 * μ) * t)
    have hlin : HasDerivAt (fun s : ℝ => -μ * s) (-μ) t := by
      simpa using (hasDerivAt_id t).const_mul (-μ)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-μ * s)) (e₁ * (-μ)) t :=
      (Real.hasDerivAt_exp (-μ * t)).comp t hlin
    have hdt : HasDerivWithinAt (fun s : ℝ => Real.exp (-μ * s) • u₀ x)
        ((e₁ * (-μ)) • u₀ x) (Ici 0) t :=
      (hexp.smul_const (u₀ x)).hasDerivWithinAt
    have hu_diff : DifferentiableAt ℝ u₀ x :=
      (hu₀.smooth.differentiable (by simp)).differentiableAt
    have hfd : fderiv ℝ (fun y => e₁ • u₀ y) x = e₁ • fderiv ℝ u₀ x :=
      fderiv_const_smul hu_diff e₁
    have hu_cd2 : ContDiffAt ℝ 2 u₀ x := (contDiff_infty.1 hu₀.smooth 2).contDiffAt
    have hlap : Δ (fun y => e₁ • u₀ y) x = e₁ • Δ u₀ x :=
      laplacian_smul e₁ hu_cd2
    have hq_diff : DifferentiableAt ℝ q₀ x :=
      (hq_smooth.differentiable (by simp)).differentiableAt
    have hgrad : gradient (fun y => e₂ * q₀ y) x = e₂ • gradient q₀ x := by
      simp only [gradient]
      rw [fderiv_const_mul hq_diff]
      simp
    have he₂ : e₁ * e₁ = e₂ := by
      dsimp only [e₁, e₂]
      rw [← Real.exp_add]
      ring_nf
    show derivWithin (fun s => Real.exp (-μ * s) • u₀ x) (Ici 0) t +
        fderiv ℝ (fun y => e₁ • u₀ y) x (e₁ • u₀ x) =
      (1 : ℝ) • Δ (fun y => e₁ • u₀ y) x - gradient (fun y => e₂ * q₀ y) x +
        (0 : ℝ³ → ℝ → ℝ³) x t
    rw [hdt.derivWithin (uniqueDiffOn_Ici 0 t ht), hfd, hlap, hgrad, hlap_eig x]
    simp only [Pi.zero_apply, add_zero, smul_apply, map_smul, smul_neg, smul_smul,
      hadv_pot x, he₂]
    module
  · intro x t _
    have hu_diff : DifferentiableAt ℝ u₀ x :=
      (hu₀.smooth.differentiable (by simp)).differentiableAt
    show ∇⬝ (fun y => Real.exp (-μ * t) • u₀ y) x = 0
    rw [divergence_smul (Real.exp (-μ * t)) hu_diff, hu₀.div_free x, mul_zero]
  · intro x
    show Real.exp (-μ * 0) • u₀ x = u₀ x
    rw [mul_zero, Real.exp_zero, one_smul]
  · exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).smul
      (hu₀.smooth.comp contDiff_fst)).contDiffOn
  · exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
      (hq_smooth.comp contDiff_fst)).contDiffOn
  · intro t _ x i
    show Real.exp (-μ * t) • u₀ (x + EuclideanSpace.single i 1) = Real.exp (-μ * t) • u₀ x
    rw [hu₀.isOnePeriodic x i]
  · intro t _ x i
    show Real.exp (-(2 * μ) * t) * q₀ (x + EuclideanSpace.single i 1) =
      Real.exp (-(2 * μ) * t) * q₀ x
    rw [hq_per x i]

/-- Zero-self-advection Laplacian eigenmodes admit global smooth solutions at viscosity `1`. -/
private lemma shear_eigenmode_global {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionPeriodic u₀) {μ : ℝ}
    (hlap_eig : ∀ x : ℝ³, Δ u₀ x = -(μ • u₀ x))
    (hadv_zero : ∀ x : ℝ³, fderiv ℝ u₀ x (u₀ x) = 0) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p := by
  refine global_beltrami_eigenflow_solution (q₀ := fun _ => 0) hu₀
    contDiff_const (fun _ _ => rfl) hlap_eig ?_
  intro x
  rw [hadv_zero x]
  simp [gradient]

/-- Spatially constant `1`-periodic initial data admit stationary global smooth solutions. -/
private lemma constant_initial_data_global {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionPeriodic u₀) (hconst : ∀ x : ℝ³, u₀ x = u₀ 0) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p := by
  have hfun : u₀ = fun _ : ℝ³ => u₀ 0 := funext hconst
  refine shear_eigenmode_global hu₀ (μ := 0) (fun x => ?_) (fun x => ?_)
  · rw [hfun]
    simp [laplacian_const]
  · rw [hfun]
    simp

/-- Exact global smooth multi-rate viscous-decay solution for any finite superposition of
non-interacting periodic Laplacian eigenmodes `u₀ x = ∑ j : Fin m, w j x` with distinct decay
rates `μ j`. -/
private lemma global_multimode_shear_solution {u₀ : ℝ³ → ℝ³} {m : ℕ}
    {μ : Fin m → ℝ} {w : Fin m → ℝ³ → ℝ³}
    (hw_per : ∀ j, InitialVelocityConditionPeriodic (w j))
    (hsum_init : ∀ x : ℝ³, (∑ j : Fin m, w j x) = u₀ x)
    (hlap_eig : ∀ j (x : ℝ³), Δ (w j) x = -(μ j • w j x))
    (hadv_zero : ∀ j k (x : ℝ³), fderiv ℝ (w j) x (w k x) = 0) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p := by
  refine ⟨fun x t => ∑ j : Fin m, Real.exp (-μ j * t) • w j x, fun _ _ => 0, ?_⟩
  refine
    { navier_stokes := ?_
      div_free := ?_
      initial_condition := ?_
      velocity_smooth := ?_
      pressure_smooth := ?_
      isOnePeriodic_velocity := ?_
      isOnePeriodic_pressure := ?_ }
  · intro x t ht
    have hdt_j : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun s : ℝ => Real.exp (-μ j * s) • w j x)
          ((Real.exp (-μ j * t) * (-μ j)) • w j x) t := by
      intro j _
      have hlin : HasDerivAt (fun s : ℝ => -μ j * s) (-μ j) t := by
        simpa using (hasDerivAt_id t).const_mul (-μ j)
      exact ((Real.hasDerivAt_exp (-μ j * t)).comp t hlin).smul_const (w j x)
    have hdt : HasDerivWithinAt (fun s : ℝ => ∑ j : Fin m, Real.exp (-μ j * s) • w j x)
        (∑ j : Fin m, (Real.exp (-μ j * t) * (-μ j)) • w j x) (Ici 0) t :=
      (HasDerivAt.fun_sum hdt_j).hasDerivWithinAt
    have hw_diff : ∀ j : Fin m, DifferentiableAt ℝ (w j) x :=
      fun j => ((hw_per j).smooth.differentiable (by simp)).differentiableAt
    have hmode_diff : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        DifferentiableAt ℝ (fun y => Real.exp (-μ j * t) • w j y) x :=
      fun j _ => (hw_diff j).const_smul (Real.exp (-μ j * t))
    have hadv_vanish :
        fderiv ℝ (fun y => ∑ j : Fin m, Real.exp (-μ j * t) • w j y) x
          (∑ k : Fin m, Real.exp (-μ k * t) • w k x) = 0 := by
      have hsum_fd : fderiv ℝ (fun y => ∑ j : Fin m, Real.exp (-μ j * t) • w j y) x =
          ∑ j : Fin m, Real.exp (-μ j * t) • fderiv ℝ (w j) x := by
        rw [fderiv_fun_sum hmode_diff]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact fderiv_fun_const_smul (hw_diff j) (Real.exp (-μ j * t))
      rw [hsum_fd]
      simp [hadv_zero]
    have hmode_cd2 : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        ContDiffAt ℝ 2 (fun y => Real.exp (-μ j * t) • w j y) x :=
      fun j _ => ((contDiff_infty.1 (hw_per j).smooth 2).contDiffAt).const_smul
        (Real.exp (-μ j * t))
    have hlap :
        Δ (fun y => ∑ j : Fin m, Real.exp (-μ j * t) • w j y) x =
          ∑ j : Fin m, (Real.exp (-μ j * t) * (-μ j)) • w j x := by
      rw [laplacian_finset_sum Finset.univ _ x hmode_cd2]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcdj : ContDiffAt ℝ 2 (w j) x := (contDiff_infty.1 (hw_per j).smooth 2).contDiffAt
      have hsmul_lap : Δ (fun y => Real.exp (-μ j * t) • w j y) x =
          Real.exp (-μ j * t) • Δ (w j) x :=
        laplacian_smul (Real.exp (-μ j * t)) hcdj
      rw [hsmul_lap, hlap_eig j x, smul_neg, smul_smul, ← neg_smul]
      congr 1
      ring
    have hgrad_zero : gradient (fun _ : ℝ³ => (0 : ℝ)) x = 0 := by
      simp [gradient]
    show derivWithin (fun s => ∑ j : Fin m, Real.exp (-μ j * s) • w j x) (Ici 0) t +
        fderiv ℝ (fun y => ∑ j : Fin m, Real.exp (-μ j * t) • w j y) x
          (∑ k : Fin m, Real.exp (-μ k * t) • w k x) =
      (1 : ℝ) • Δ (fun y => ∑ j : Fin m, Real.exp (-μ j * t) • w j y) x -
        gradient (fun _ : ℝ³ => (0 : ℝ)) x + (0 : ℝ³ → ℝ → ℝ³) x t
    rw [hdt.derivWithin (uniqueDiffOn_Ici 0 t ht), hadv_vanish, hlap, hgrad_zero]
    simp
  · intro x t _
    have hw_diff : ∀ j : Fin m, DifferentiableAt ℝ (w j) x :=
      fun j => ((hw_per j).smooth.differentiable (by simp)).differentiableAt
    have hmode_diff : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        DifferentiableAt ℝ (fun y => Real.exp (-μ j * t) • w j y) x :=
      fun j _ => (hw_diff j).const_smul (Real.exp (-μ j * t))
    show ∇⬝ (fun y => ∑ j : Fin m, Real.exp (-μ j * t) • w j y) x = 0
    rw [divergence_finset_sum Finset.univ _ x hmode_diff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [divergence_smul (Real.exp (-μ j * t)) (hw_diff j), (hw_per j).div_free x, mul_zero]
  · intro x
    show (∑ j : Fin m, Real.exp (-μ j * 0) • w j x) = u₀ x
    simp only [mul_zero, Real.exp_zero, one_smul]
    exact hsum_init x
  · show ContDiffOn ℝ ∞
      (fun z : ℝ³ × ℝ => ∑ j ∈ (Finset.univ : Finset (Fin m)), Real.exp (-μ j * z.2) • w j z.1)
      (univ ×ˢ Ici 0)
    refine (ContDiff.sum fun j _ => ?_).contDiffOn
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).smul
      ((hw_per j).smooth.comp contDiff_fst)
  · exact contDiff_const.contDiffOn
  · intro t _ x i
    show (∑ j : Fin m, Real.exp (-μ j * t) • w j (x + EuclideanSpace.single i 1)) =
      ∑ j : Fin m, Real.exp (-μ j * t) • w j x
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hw_per j).isOnePeriodic x i]
  · intro _ _ _ _
    rfl

/-- Global smooth existence at viscosity `1` on `ℝ³/ℤ³` for `z`-invariant (two-dimensional / 2.5D)
`1`-periodic divergence-free initial data (Ladyzhenskaya, 1958/1959). -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    (∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) = u₀ x) →
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p

/-- Local smooth well-posedness and Leray–Fujita–Kato sup-norm blow-up alternative at viscosity `1`
on `ℝ³/ℤ³` (Leray 1934; Fujita–Kato 1964) for genuinely three-dimensional (`z`-dependent)
`1`-periodic initial data outside the solved Beltrami-eigenflow and multi-mode shear-superposition
classes. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ¬ (∀ x : ℝ³, ∀ s : ℝ, u₀ (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) = u₀ x) →
    ¬ (∃ (μ : ℝ) (q₀ : ℝ³ → ℝ), ContDiff ℝ ∞ q₀ ∧ IsOnePeriodic q₀ ∧
        (∀ x, Δ u₀ x = -(μ • u₀ x)) ∧ (∀ x, fderiv ℝ u₀ x (u₀ x) = -gradient q₀ x)) →
    ¬ (∃ (m : ℕ) (μ : Fin m → ℝ) (w : Fin m → ℝ³ → ℝ³),
        (∀ j, InitialVelocityConditionPeriodic (w j)) ∧ (∀ x, (∑ j, w j x) = u₀ x) ∧
        (∀ j x, Δ (w j) x = -(μ j • w j x)) ∧ (∀ j k x, fderiv ℝ (w j) x (w k x) = 0)) →
    (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) ∧
      ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖v x t‖

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1.H1 := by
  intro h1 h2 u₀ hu₀
  by_cases hz : ∀ x : ℝ³, ∀ s : ℝ,
      u₀ (x + s • EuclideanSpace.single ⟨2, by decide⟩ 1) = u₀ x
  · exact Or.inl (h1 u₀ hu₀ hz)
  · by_cases hbel : ∃ (μ : ℝ) (q₀ : ℝ³ → ℝ), ContDiff ℝ ∞ q₀ ∧ IsOnePeriodic q₀ ∧
        (∀ x, Δ u₀ x = -(μ • u₀ x)) ∧ (∀ x, fderiv ℝ u₀ x (u₀ x) = -gradient q₀ x)
    · rcases hbel with ⟨μ, q₀, hqs, hqp, hlap, hadv⟩
      exact Or.inl (global_beltrami_eigenflow_solution hu₀ hqs hqp hlap hadv)
    · by_cases hmul : ∃ (m : ℕ) (μ : Fin m → ℝ) (w : Fin m → ℝ³ → ℝ³),
          (∀ j, InitialVelocityConditionPeriodic (w j)) ∧ (∀ x, (∑ j, w j x) = u₀ x) ∧
          (∀ j x, Δ (w j) x = -(μ j • w j x)) ∧ (∀ j k x, fderiv ℝ (w j) x (w k x) = 0)
      · rcases hmul with ⟨m, μ, w, hwp, hsum, hlap, hadv⟩
        exact Or.inl (global_multimode_shear_solution hwp hsum hlap hadv)
      · exact h2 u₀ hu₀ hz hbel hmul

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H1_R1
