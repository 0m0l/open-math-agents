import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1
import Mathlib.Tactic

/-!
# Energy Dissipation & Higher-Order Sobolev Energy Bound on [0, 1]³ × [0, T)

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Reduces `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1.H2`
(uniform `H²` energy bound on the fundamental period cube `[0, 1]³` over `[0, T)`) to:
1. `H1`: Uniform `L²` kinetic energy conservation/dissipation on `[0, 1]³` (`‖v(·, t)‖_{L²}² ≤ E₀`).
2. `H2`: Uniform `H²` seminorm bound (`‖∇v(·, t)‖_{L²}² + ‖∇²v(·, t)‖_{L²}² ≤ E_high`)
   via dissipative cancellation of nonlinear vortex stretching on `[0, 1]³`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

def H1 : Prop :=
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
      ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖v x t‖ ^ 2) ≤ E₀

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
      ∃ E_high : ℝ, 0 ≤ E_high ∧ ∀ t ∈ Ico 0 T,
        (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
          (‖fderiv ℝ (v · t) x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2)) ≤ E_high

lemma slice_x_Ico_high {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (v · t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿v) (x, t)) univ :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

lemma integrable_cube_cont {f : ℝ³ → ℝ} (hf : Continuous f) :
    IntegrableOn f ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := by
  have hcomp : IsCompact ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := by
    have himg : ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) := by
      ext z
      simp only [mem_ofPred_eq, mem_image, mem_pi, mem_univ, forall_true_left]
      constructor
      · intro hz
        exact ⟨fun i => z i, hz, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact hg
    rw [himg]
    refine (isCompact_univ_pi fun _ => isCompact_Icc).image ?_
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
  exact hf.continuousOn.integrableOn_compact hcomp

theorem main :
    H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  obtain ⟨E₀, hE0, hL2⟩ := h1 u₀ hu₀ T hT v p hsol
  obtain ⟨E_high, hEh, hSob⟩ := h2 u₀ hu₀ T hT v p hsol
  refine ⟨E₀ + E_high, add_nonneg hE0 hEh, fun t ht => ?_⟩
  have hsmooth : ContDiff ℝ ∞ (v · t) := slice_x_Ico_high hsol.2.2.2.1 ht
  have hint1 : IntegrableOn (fun x => ‖v x t‖ ^ 2)
      ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) :=
    integrable_cube_cont (hsmooth.continuous.norm.pow 2)
  have hint2 : IntegrableOn (fun x => ‖fderiv ℝ (v · t) x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2)
      ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³) := by
    refine Integrable.add ?_ ?_
    · exact integrable_cube_cont ((hsmooth.continuous_fderiv (by simp)).norm.pow 2)
    · have hcont2 : Continuous (iteratedFDeriv ℝ 2 (v · t)) :=
        hsmooth.continuous_iteratedFDeriv (m := 2) (by decide)
      exact integrable_cube_cont (hcont2.norm.pow 2)
  have hsplit : (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
      (‖v x t‖ ^ 2 + ‖fderiv ℝ (v · t) x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2)) =
      (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖v x t‖ ^ 2) +
      (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
        (‖fderiv ℝ (v · t) x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2)) := by
    simp only [add_assoc]
    exact integral_add hint1 hint2
  rw [hsplit]
  exact add_le_add (hL2 t ht) (hSob t ht)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1
