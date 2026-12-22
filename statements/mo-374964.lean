import Mathlib

/- Source: https://mathoverflow.net/questions/374964
   A reproducing kernel for L exists only for evaluations that vanish
   on the null space. The scalar flat torus already gives an obstruction
   when L has no zeroth-order term. Locally, a smooth first-order drift
   can turn the logarithmic singularity into a nonconstant smooth
   multiple of log|x|. The remaining correction after subtracting only
   the leading constant multiple need not even be differentiable. -/

namespace OMA.S_mo_374964

open MeasureTheory
abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def axis (i : Fin 2) : Plane := WithLp.toLp 2 (Pi.single i 1)

noncomputable def coordinateDeriv (f : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ f x (axis i)

noncomputable def driftLaplacian (b : Plane → Fin 2 → ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i, (coordinateDeriv (coordinateDeriv f i) i x + b x i * coordinateDeriv f i x)

def disk : Set Plane := Metric.ball 0 (1/2)

def torusSquare : Set Plane := {x | ∀ i : Fin 2, x i ∈ Set.Icc 0 1}

noncomputable def localDrift (x : Plane) (i : Fin 2) : ℝ :=
  if i = 0 then 2/(1 + x 0) else 0

noncomputable def fundamental (x : Plane) : ℝ :=
  (1 + x 0) * Real.log ‖x‖ / (2 * Real.pi)

def isLocalKernel (G : Plane → ℝ) : Prop :=
  IntegrableOn G disk volume ∧
  ∀ f : Plane → ℝ, ContDiff ℝ ⊤ f → HasCompactSupport f → tsupport f ⊆ disk →
    (∫ x in disk, driftLaplacian localDrift f x * G x) = f 0

theorem main :
    (∀ (p : Plane) (b : Plane → Fin 2 → ℝ),
      ¬∃ G : Plane → ℝ, ∀ f : Plane → ℝ, ContDiff ℝ ⊤ f →
        (∀ i, Function.Periodic f (axis i)) →
        (∫ x in torusSquare, driftLaplacian b f x * G x) = f p) ∧
    isLocalKernel fundamental ∧
    (∀ G, isLocalKernel G →
      ∃ H : Plane → ℝ, ContDiffOn ℝ ⊤ H disk ∧
        G =ᵐ[volume.restrict disk] (fun x => fundamental x + H x)) ∧
    (∀ c : ℝ, ¬∃ (r : ℝ) (H : Plane → ℝ), 0 < r ∧ DifferentiableAt ℝ H 0 ∧
      ∀ x ∈ Metric.ball (0 : Plane) r, x ≠ 0 →
        fundamental x = c * Real.log ‖x‖ + H x) := by
  sorry

end OMA.S_mo_374964
