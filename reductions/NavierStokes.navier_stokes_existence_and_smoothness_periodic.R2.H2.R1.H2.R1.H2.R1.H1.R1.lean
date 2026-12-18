import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
# Beale-Kato-Majda / Grönwall Reduction for Uniform Enstrophy Bound on [0, 1]³ × [0, T)

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Reduces `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1.H1`
(uniform `H¹` enstrophy bound `∫ x in [0, 1]³, ‖fderiv ℝ (v · t) x‖² ≤ E₁` on `[0, T)`) to:
1. `H1`: Existence of a critical BKM-type integrable stretching rate `K(t) ≥ 0` with
   `∫₀ᵗ K(s) ds ≤ M_K` and integral inequality `Z(t) ≤ Z₀ + ∫₀ᵗ K(s) Z(s) ds` for enstrophy `Z(t)`.
2. `H2`: Exponential Grönwall closure lemma for continuous non-negative functions on `[0, T)`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry intervalIntegral Real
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
      ∃ (K : ℝ → ℝ) (Z₀ M_K : ℝ),
        ContinuousOn (fun t => ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖fderiv ℝ (v · t) x‖ ^ 2) (Ico 0 T) ∧
        ContinuousOn K (Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, 0 ≤ ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖fderiv ℝ (v · t) x‖ ^ 2) ∧
        (∀ t ∈ Ico 0 T, 0 ≤ K t) ∧
        0 ≤ Z₀ ∧
        0 ≤ M_K ∧
        (∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t, K s) ≤ M_K) ∧
        (∀ t ∈ Ico 0 T,
          (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖fderiv ℝ (v · t) x‖ ^ 2) ≤
            Z₀ + ∫ s in (0 : ℝ)..t, K s * (∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖fderiv ℝ (v · s) x‖ ^ 2))

def H2 : Prop :=
  ∀ T > (0 : ℝ), ∀ (Z K : ℝ → ℝ) (Z₀ M_K : ℝ),
    ContinuousOn Z (Ico 0 T) →
    ContinuousOn K (Ico 0 T) →
    (∀ t ∈ Ico 0 T, 0 ≤ Z t) →
    (∀ t ∈ Ico 0 T, 0 ≤ K t) →
    0 ≤ Z₀ →
    0 ≤ M_K →
    (∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t, K s) ≤ M_K) →
    (∀ t ∈ Ico 0 T, Z t ≤ Z₀ + ∫ s in (0 : ℝ)..t, K s * Z s) →
    ∃ E₁ : ℝ, 0 ≤ E₁ ∧ ∀ t ∈ Ico 0 T, Z t ≤ E₁

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  obtain ⟨K, Z₀, M_K, hZ_cont, hK_cont, hZ_nn, hK_nn, hZ₀, hMK, hK_int, hZ_ineq⟩ :=
    h1 u₀ hu₀ T hT v p hsol
  exact h2 T hT
    (fun t => ∫ x in ({z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set ℝ³), ‖fderiv ℝ (v · t) x‖ ^ 2)
    K Z₀ M_K hZ_cont hK_cont hZ_nn hK_nn hZ₀ hMK hK_int hZ_ineq

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1


