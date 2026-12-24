import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1
import Mathlib.Tactic

/-!
# Decomposition of Higher-Order Sobolev Seminorm Bound into Enstrophy (H¹) and H² Estimates

Author: Efim S. Markov (ORCID: 0009-0005-2235-5464)
Credit: @fomamarkov-creator

Reduces `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1.H2`
(uniform bound on `∫ x in [0, 1]³, (‖∇v‖² + ‖∇²v‖²)` over `[0, T)`) into two separate
aperiodic/periodic Sobolev seminorm bounds on `[0, 1]³`:
1. `H1`: Uniform enstrophy bound (`∫ x in [0, 1]³, ‖fderiv ℝ (v · t) x‖² ≤ E₁`),
   controlled via Beale-Kato-Majda / Ladyzhenskaya-Prodi-Serrin critical vorticity estimates.
2. `H2`: Uniform second-order Sobolev seminorm bound (`∫ x in [0, 1]³, ‖iteratedFDeriv ℝ 2 (v · t) x‖² ≤ E₂`),
   controlled via elliptic regularity of the Stokes/Laplacian operator and commutator estimates.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

/-- **Subgoal H1 (Uniform Enstrophy / H¹ Seminorm Bound on [0, 1]³):**
    For every smooth divergence-free 1-periodic solution `(v, p)` on `[0, 1]³ × [0, T)`,
    the spatial gradient `L²` norm `∫ x in [0, 1]³, ‖fderiv ℝ (v · t) x‖²` is uniformly
    bounded by a constant `E₁ ≥ 0` on `[0, T)`. -/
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
      ∃ E₁ : ℝ, 0 ≤ E₁ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2) ≤ E₁

/-- **Subgoal H2 (Uniform Second-Order H² Seminorm Bound on [0, 1]³):**
    For every smooth divergence-free 1-periodic solution `(v, p)` on `[0, 1]³ × [0, T)`,
    the second-order spatial derivative `L²` norm `∫ x in [0, 1]³, ‖iteratedFDeriv ℝ 2 (v · t) x‖²`
    is uniformly bounded by a constant `E₂ ≥ 0` on `[0, T)`. -/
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
      ∃ E₂ : ℝ, 0 ≤ E₂ ∧ ∀ t ∈ Ico 0 T,
        (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2) ≤ E₂

lemma slice_x_Ico_smooth {v : ℝ³ → ℝ → ℝ³} {T : ℝ}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ ∞ (v · t) := by
  have : ContDiffOn ℝ ∞ (fun x : ℝ³ => (↿v) (x, t)) univ :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact contDiffOn_univ.mp this

lemma integrable_unitCube_cont {f : ℝ³ → ℝ} (hf : Continuous f) :
    IntegrableOn f {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} := by
  have hcomp : IsCompact {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} := by
    have himg : {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm '' (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) := by
      ext z
      simp only [mem_ofPred_eq, mem_image, mem_pi, mem_univ, forall_true_left]
      exact ⟨fun hz => ⟨fun i => z i, hz, rfl⟩, by rintro ⟨g, hg, rfl⟩; exact hg⟩
    rw [himg]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous
  exact hf.continuousOn.integrableOn_compact hcomp

/-- **Main Reduction Theorem:** Summing the uniform `H¹` enstrophy bound (`H1`) and the
    uniform `H²` second-derivative bound (`H2`) yields the combined `H²` seminorm bound. -/
theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 u₀ hu₀ T hT v p hsol
  obtain ⟨E₁, hE1, hGrad⟩ := h1 u₀ hu₀ T hT v p hsol
  obtain ⟨E₂, hE2, hHess⟩ := h2 u₀ hu₀ T hT v p hsol
  refine ⟨E₁ + E₂, add_nonneg hE1 hE2, fun t ht => ?_⟩
  have hsmooth : ContDiff ℝ ∞ (v · t) := slice_x_Ico_smooth hsol.2.2.2.1 ht
  have hint1 : IntegrableOn (fun x => ‖fderiv ℝ (v · t) x‖ ^ 2) {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} :=
    integrable_unitCube_cont ((hsmooth.continuous_fderiv (by simp)).norm.pow 2)
  have hint2 : IntegrableOn (fun x => ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2) {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} := by
    have hcont2 : Continuous (iteratedFDeriv ℝ 2 (v · t)) :=
      hsmooth.continuous_iteratedFDeriv (m := 2) (by decide)
    exact integrable_unitCube_cont (hcont2.norm.pow 2)
  have hsplit : (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1},
      (‖fderiv ℝ (v · t) x‖ ^ 2 + ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2)) =
      (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2) +
      (∫ x in {z : ℝ³ | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, ‖iteratedFDeriv ℝ 2 (v · t) x‖ ^ 2) :=
    integral_add hint1 hint2
  rw [hsplit]
  exact add_le_add (hGrad t ht) (hHess t ht)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1
