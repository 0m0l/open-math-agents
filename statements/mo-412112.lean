import Mathlib

/-!
# Typical eigenvalues of a random orthogonal compression
Source: https://mathoverflow.net/questions/412112
Credit: @seionwon

For A=(m/n)FᵀΛF this gives its first two expected spectral power sums.
For Λ≥0, the squared Frobenius perturbation in the ambient dimension
controls the squared error of its entire padded ordered spectrum.
The hypotheses are the coordinate permutation and 45-degree rotation
laws inherited from Haar measure on the real Stiefel manifold.
-/
namespace OMA.S_mo_412112
open Matrix MeasureTheory ProbabilityTheory
noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω]

abbrev FMat (Ω : Type*) [TopologicalSpace Ω] (m n : ℕ) :=
  Matrix (Fin m) (Fin n) C(Ω,ℝ)

def projection {m n} (F : FMat Ω m n) := F * F.transpose

def triple {m} (P : FMat Ω m m) (i j : Fin m) (ω : Ω) : ℝ × ℝ × ℝ :=
  (P i i ω, P j j ω, P i j ω)

def rotated {m} (P : FMat Ω m m) (i j : Fin m) (s : ℝ) : C(Ω,ℝ) :=
  (1/2:ℝ) • (P i i + P j j + s • P i j)

def compressed {m n} (F : FMat Ω m n) (weights : Fin m → ℝ) : FMat Ω n n :=
  ((m:ℝ)/n) • (F.transpose * (diagonal (fun i => ContinuousMap.const Ω (weights i)) * F))

def deviation {m n} (F : FMat Ω m n) (weights : Fin m → ℝ) : C(Ω,ℝ) :=
  ∑ i, ∑ j, (weights i * weights j) •
    ((((m:ℝ)/n) • projection F i j) - (if i=j then 1 else 0))^2

def correction (m n : ℕ) (weights : Fin m → ℝ) : ℝ :=
  ((m:ℝ)-n) / (n*(m-1:ℝ)*(m+2:ℝ)) *
    (m*(∑ i, weights i)^2 + (m-2:ℝ)*(∑ i, weights i^2))

variable [MeasurableSpace Ω] [BorelSpace Ω]

structure Isotropic {m n : ℕ} (F : FMat Ω m n) (μ : Measure Ω) : Prop where
  orthonormal : F.transpose * F = 1
  exchange : ∀ i j k l, i ≠ j → k ≠ l →
    IdentDistrib (triple (projection F) i j) (triple (projection F) k l) μ μ
  rotation : ∀ i j, i ≠ j → ∀ s ∈ ({-2,2} : Set ℝ),
    IdentDistrib (rotated (projection F) i j s) (projection F i i) μ μ

theorem main : ∀ (Ω : Type) [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (m n : ℕ),
    2 ≤ m → 0 < n → n ≤ m → ∀ (F : FMat Ω m n), Isotropic F μ → ∀ weights : Fin m → ℝ,
    (∫ ω, (compressed F weights).trace ω ∂μ) = ∑ i, weights i ∧
    (∫ ω, ((compressed F weights)^2).trace ω ∂μ) = (∑ i, weights i^2) + correction m n weights ∧
    (∫ ω, deviation F weights ω ∂μ) = correction m n weights ∧
    ((∀ i, 0 ≤ weights i) → ∀ t : ℝ, 0 < t →
       t * μ.real {ω | t ≤ deviation F weights ω} ≤ correction m n weights) := by
  sorry

end
end OMA.S_mo_412112
