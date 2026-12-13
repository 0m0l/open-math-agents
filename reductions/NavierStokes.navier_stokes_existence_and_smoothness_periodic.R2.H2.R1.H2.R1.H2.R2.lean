import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1
import Mathlib.Tactic

/-!
# Monotone Energy Decay & A Priori High-Order Sobolev Bound on [0, 1]³ × [0, T)

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Reduces `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1.H2`
(uniform `H²` seminorm bound on `[0, 1]³ × [0, T)`) to two modular analytical conditions:
1. `H1`: Initial higher-order Sobolev energy bound at `t = 0` (`∫_{[0,1]³} (‖∇u₀‖² + ‖∇²u₀‖²) ≤ E_init`).
2. `H2`: Dissipative monotonicity of the higher-order energy functional on `[0, T)`
   (`AntitoneOn (fun t => ∫ x in [0,1]³, (‖∇v(x,t)‖² + ‖∇²v(x,t)‖²)) (Ico 0 T)`),
   expressing viscous cancellation of nonlinear vortex stretching.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R2

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∃ E_init : ℝ, 0 ≤ E_init ∧
      (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
        (‖fderiv ℝ u₀ x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 u₀ x‖ ^ 2)) ≤ E_init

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
      AntitoneOn (fun t => ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³),
        (‖fderiv ℝ (v · t) x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2)) (Ico 0 T)

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  obtain ⟨E_init, hE0, hinit⟩ := h1 u₀ hu₀
  have hanti := h2 u₀ hu₀ T hT v p hsol
  refine ⟨E_init, hE0, fun t ht => ?_⟩
  have h0_mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_refl 0, hT⟩
  have hle0 := hanti h0_mem ht ht.1
  dsimp only at hle0
  have hv0 : (fun x => v x 0) = u₀ := by
    funext x
    exact hsol.2.2.1 x
  rw [hv0] at hle0
  exact hle0.trans hinit

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R2
