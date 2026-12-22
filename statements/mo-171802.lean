import Mathlib

/-!
# Strong sequential density of finite-rank operators
Source: https://mathoverflow.net/questions/171802

The question asks when every bounded operator between Banach spaces is the
strong limit of a norm-bounded sequence of finite-rank operators, and
whether compact-uniform convergence demands more. With a target having
the bounded approximation property, an operator admits the sequence
exactly when its range is separable. In particular, every operator from
the nonseparable real space ℓ¹(ℝ) into ℓ¹(ℕ) admits it. For a fixed domain
and all targets, or a fixed target and all domains, the exact condition
on the fixed space is separability and bounded approximation. Strong
convergence of a sequence already gives both uniform boundedness and
uniform convergence on every compact set. The source post had no answer.
-/

namespace OMA.S_mo_171802

open Filter TopologicalSpace
open scoped Topology ENNReal

universe u v w

def BoundedApproximation (𝕜 : Type u) (Y : Type w) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set Y, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ A : Y →L[𝕜] Y, FiniteDimensional 𝕜 A.toLinearMap.range ∧ ‖A‖ ≤ C ∧
      ∀ y ∈ K, ‖A y - y‖ ≤ ε

/-- Strong sequential finite-rank approximation of a bounded operator. -/
def Approximable {𝕜 : Type u} {X : Type v} {Y : Type w} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) : Prop :=
  ∃ (C : ℝ) (A : ℕ → X →L[𝕜] Y),
    (∀ n, FiniteDimensional 𝕜 (A n).toLinearMap.range) ∧
    (∀ n, ‖A n‖ ≤ C) ∧ ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x))

theorem main :
    (∀ (𝕜 : Type u) [NontriviallyNormedField 𝕜] [SeparableSpace 𝕜]
      (X : Type v) (Y : Type w) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      (∀ (A : ℕ → X →L[𝕜] Y) (T : X →L[𝕜] Y),
        (∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (T x))) ↔
          (∃ C : ℝ, ∀ n, ‖A n‖ ≤ C) ∧
            ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun n x ↦ A n x) T atTop K) ∧
      (BoundedApproximation 𝕜 Y →
        ∀ T : X →L[𝕜] Y, Approximable T ↔ IsSeparable (Set.range T))) ∧
    (∀ (𝕜 : Type u) [NontriviallyNormedField 𝕜] [SeparableSpace 𝕜]
      (E : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E],
      ((∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
        ∀ T : E →L[𝕜] F, Approximable T) ↔ SeparableSpace E ∧ BoundedApproximation 𝕜 E) ∧
      ((∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
        ∀ T : F →L[𝕜] E, Approximable T) ↔ SeparableSpace E ∧ BoundedApproximation 𝕜 E)) ∧
    (¬ SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 1) ∧
      ∀ T : lp (fun _ : ℝ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1, Approximable T) := by
  sorry

end OMA.S_mo_171802
