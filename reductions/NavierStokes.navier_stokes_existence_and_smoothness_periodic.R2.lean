import FormalConjectures.Millennium.NavierStokes
import Mathlib.Tactic

/-!
# Periodic 3D Navier–Stokes (Clay Alternative B): Viscosity Normalization & Energy-Bounded Regularity

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Reduces `NavierStokes.navier_stokes_existence_and_smoothness_periodic` (global existence and
smoothness on the 3D torus `ℝ³ / ℤ³` with zero external force) at arbitrary kinematic viscosity
`ν > 0` to two modular analytical steps at normalized viscosity `ν = 1`:
1. `H1`: Local well-posedness and blow-up alternative for smooth divergence-free 1-periodic
   initial data at unit viscosity (`ν = 1`).
2. `H2`: Uniform a priori velocity bound (`‖v x t‖ ≤ M` on `ℝ³ × [0, T)`) preventing finite-time
   gradient blow-up via dissipative energy decay and transverse convective suppression.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    (∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) ∧
      ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖v x t‖

def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma slice_x {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) {s : ℝ}
    (hs : 0 ≤ s) : ContDiff ℝ ∞ (fun x => w x s) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿w) (x, s)) univ :=
    hw.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, hs⟩)
  exact contDiffOn_univ.mp this

lemma slice_t {w : ℝ³ → ℝ → F} (hw : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Ici 0)) (x : ℝ³) :
    ContDiffOn ℝ ∞ (fun t => w x t) (Ici 0) :=
  hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ⟨mem_univ _, ht⟩)

lemma div_const_smul_eq {u : ℝ³ → ℝ³} {x : ℝ³} (hd : DifferentiableAt ℝ u x) (c : ℝ) :
    ∇⬝ (fun y => c • u y) x = c * ∇⬝ u x := by
  dsimp [divergence]
  change (LinearMap.trace ℝ ℝ³) (fderiv ℝ (c • u) x).toLinearMap = _
  rw [fderiv_const_smul hd c]
  exact map_smul (LinearMap.trace ℝ ℝ³) c (fderiv ℝ u x).toLinearMap

lemma periodic_smul {u₀ : ℝ³ → ℝ³} (hu : InitialVelocityConditionPeriodic u₀) (c : ℝ) :
    InitialVelocityConditionPeriodic (c • u₀) where
  div_free x := by
    have hd : DifferentiableAt ℝ u₀ x := (hu.smooth.differentiable (by simp)).differentiableAt
    change ∇⬝ (fun y => c • u₀ y) x = 0
    rw [div_const_smul_eq hd c, hu.div_free x, mul_zero]
  smooth := hu.smooth.const_smul c
  isOnePeriodic x i := by
    simp [hu.isOnePeriodic x i]

theorem rescale_periodic {nu : ℝ} (hnu : 0 < nu) {u₀ : ℝ³ → ℝ³} {w : ℝ³ → ℝ → ℝ³} {q : ℝ³ → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic 1 (nu⁻¹ • u₀) 0 w q) :
    NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 (fun x t => nu • w x (nu * t))
      (fun x t => nu ^ 2 * q x (nu * t)) where
  navier_stokes x t ht := by
    have ht' : 0 ≤ nu * t := mul_nonneg hnu.le ht
    have hns := h.navier_stokes x (nu * t) ht'
    have hdt : HasDerivWithinAt (fun s => w x s)
        (derivWithin (fun s => w x s) (Ici 0) (nu * t)) (Ici 0) (nu * t) :=
      ((slice_t h.velocity_smooth x).differentiableOn (by simp) _ ht').hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun s => nu • w x (nu * s))
        (nu • (nu • derivWithin (fun s => w x s) (Ici 0) (nu * t))) (Ici 0) t := by
      have h1 : HasDerivWithinAt (fun s : ℝ => nu * s) nu (Ici 0) t := by
        simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul nu
      exact (hdt.scomp t h1 (fun s hs => mul_nonneg hnu.le hs)).const_smul nu
    have hxs := slice_x h.velocity_smooth ht'
    have hdiff : DifferentiableAt ℝ (fun y => w y (nu * t)) x :=
      (hxs.differentiable (by simp)).differentiableAt
    have hqs := slice_x h.pressure_smooth ht'
    have hqdiff : DifferentiableAt ℝ (fun y => q y (nu * t)) x :=
      (hqs.differentiable (by simp)).differentiableAt
    have hfd : fderiv ℝ (fun y => nu • w y (nu * t)) x = nu • fderiv ℝ (fun y => w y (nu * t)) x :=
      fderiv_const_smul hdiff nu
    have hlap : Δ (fun y => nu • w y (nu * t)) x = nu • Δ (fun y => w y (nu * t)) x :=
      laplacian_smul nu (contDiff_infty.1 hxs 2).contDiffAt
    have hgrad : gradient (fun y => nu ^ 2 * q y (nu * t)) x =
        nu ^ 2 • gradient (fun y => q y (nu * t)) x := by
      simp only [gradient]
      rw [fderiv_const_mul hqdiff]
      simp
    show derivWithin (fun s => nu • w x (nu * s)) (Ici 0) t +
        fderiv ℝ (fun y => nu • w y (nu * t)) x (nu • w x (nu * t)) =
      nu • Δ (fun y => nu • w y (nu * t)) x - gradient (fun y => nu ^ 2 * q y (nu * t)) x +
        (0 : ℝ³ → ℝ → ℝ³) x t
    rw [hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht), hfd, hlap, hgrad]
    simp only [Pi.zero_apply, add_zero, one_smul] at hns ⊢
    change nu • (nu • derivWithin (fun s => w x s) (Ici 0) (nu * t)) +
        nu • ((fderiv ℝ (fun y => w y (nu * t)) x) (nu • w x (nu * t))) =
      nu • (nu • Δ (fun y => w y (nu * t)) x) - nu ^ 2 • gradient (fun y => q y (nu * t)) x
    rw [map_smul]
    linear_combination (norm := module) (nu ^ 2) • hns
  div_free x t ht := by
    have ht' : 0 ≤ nu * t := mul_nonneg hnu.le ht
    have hxs := slice_x h.velocity_smooth ht'
    have hdiff : DifferentiableAt ℝ (fun y => w y (nu * t)) x :=
      (hxs.differentiable (by simp)).differentiableAt
    rw [div_const_smul_eq hdiff nu, h.div_free x (nu * t) ht', mul_zero]
  initial_condition x := by
    simp [h.initial_condition x, hnu.ne']
  velocity_smooth := by
    have hφ : MapsTo (fun z : ℝ³ × ℝ => (z.1, nu * z.2)) (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) :=
      fun z hz => ⟨mem_univ _, mul_nonneg hnu.le hz.2⟩
    have hφc : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1, nu * z.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    exact (h.velocity_smooth.comp hφc.contDiffOn hφ).const_smul nu
  pressure_smooth := by
    have hφ : MapsTo (fun z : ℝ³ × ℝ => (z.1, nu * z.2)) (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) :=
      fun z hz => ⟨mem_univ _, mul_nonneg hnu.le hz.2⟩
    have hφc : ContDiff ℝ ∞ (fun z : ℝ³ × ℝ => (z.1, nu * z.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    exact (h.pressure_smooth.comp hφc.contDiffOn hφ).const_smul (nu ^ 2)
  isOnePeriodic_velocity t ht x i := by
    have ht' : 0 ≤ nu * t := mul_nonneg hnu.le ht
    simp [h.isOnePeriodic_velocity (nu * t) ht' x i]
  isOnePeriodic_pressure t ht x i := by
    have ht' : 0 ≤ nu * t := mul_nonneg hnu.le ht
    simp [h.isOnePeriodic_pressure (nu * t) ht' x i]

theorem main : H1 → H2 → type_of% @NavierStokes.navier_stokes_existence_and_smoothness_periodic := by
  intro h1 h2 nu hnu u₀ hu₀
  rcases h1 (nu⁻¹ • u₀) (periodic_smul hu₀ nu⁻¹) with hglob | ⟨T, hT, v, p, hsol, hblow⟩
  · rcases hglob with ⟨w, q, hwq⟩
    exact ⟨fun x t => nu • w x (nu * t), fun x t => nu ^ 2 * q x (nu * t),
      rescale_periodic hnu hwq⟩
  · obtain ⟨M, hM⟩ := h2 (nu⁻¹ • u₀) (periodic_smul hu₀ nu⁻¹) T hT v p hsol
    obtain ⟨x, t, ht, hgt⟩ := hblow M
    linarith [hM x t ht]

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2
