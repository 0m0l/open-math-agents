import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.MetricSpace.Basic

/-!
# Nonnegatively curved polyhedral approximations of Fubini–Study CP²

Source: https://mathoverflow.net/questions/495435/polyhedral-approximation-of-fubini-study-metric
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The approximation is in the Lipschitz sense used in the author's
*Polyhedral approximations of Riemannian manifolds*,
https://anton-petrunin.github.io/papers/poly.pdf, introduction and §1.A.
The fixed space is the set of rank-one Hermitian projections on ℂ³.
A finite triangulation carries compatible Euclidean metrics on its
simplices, glued by the induced length distance. Nonnegative Alexandrov
curvature is the four-point comparison for that metric.
-/

namespace OMA.S_mo_495435

open Filter Geometry Set
open scoped BigOperators ENNReal Topology

noncomputable section

abbrev CVector := EuclideanSpace ℂ (Fin 3)
abbrev CMatrix := Matrix (Fin 3) (Fin 3) ℂ
abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)

def projection (v : CVector) : CMatrix :=
  fun i j => v i * star (v j)

abbrev ProjectivePlane := {P : CMatrix // ∃ v : CVector, ‖v‖ = 1 ∧ P = projection v}

def fubiniStudyDist (P Q : ProjectivePlane) : ℝ :=
  Real.arccos (Real.sqrt (Matrix.trace (P.val * Q.val)).re)

def chainLengths {m : ℕ} (K : SimplicialComplex ℝ (E m))
    (A : Finset (E m) → E m →L[ℝ] E m) (x y : E m) : Set ℝ≥0∞ :=
  {r | ∃ (k : ℕ) (p : Fin (k + 1) → E m) (s : Fin k → Finset (E m)),
    p 0 = x ∧ p (Fin.last k) = y ∧
    (∀ j : Fin k, s j ∈ K.faces ∧
      p j.castSucc ∈ convexHull ℝ (s j : Set (E m)) ∧
      p j.succ ∈ convexHull ℝ (s j : Set (E m))) ∧
    r = ∑ j : Fin k, ENNReal.ofReal ‖A (s j) (p j.succ - p j.castSucc)‖}

def IsPolyhedral (d : MetricSpace ProjectivePlane) : Prop :=
  ∃ (m : ℕ) (K : SimplicialComplex ℝ (E m)) (h : K.space ≃ₜ ProjectivePlane)
    (A : Finset (E m) → E m →L[ℝ] E m),
    K.faces.Finite ∧
    (∀ s ∈ K.faces, AffineIndependent ℝ (fun v : s => A s v.val)) ∧
    (∀ s ∈ K.faces, ∀ t ∈ K.faces, ∀ x y : E m,
      x ∈ convexHull ℝ (s : Set (E m)) ∩ convexHull ℝ (t : Set (E m)) →
      y ∈ convexHull ℝ (s : Set (E m)) ∩ convexHull ℝ (t : Set (E m)) →
      ‖A s (x - y)‖ = ‖A t (x - y)‖) ∧
    ∀ x y : K.space,
      ENNReal.ofReal (d.dist (h x) (h y)) = sInf (chainLengths K A x.val y.val)

def comparisonAngle (d : MetricSpace ProjectivePlane) (p x y : ProjectivePlane) : ℝ :=
  Real.arccos ((d.dist p x ^ 2 + d.dist p y ^ 2 - d.dist x y ^ 2) /
    (2 * d.dist p x * d.dist p y))

def HasNonnegativeCurvature (d : MetricSpace ProjectivePlane) : Prop :=
  ∀ p x y z : ProjectivePlane, x ≠ p → y ≠ p → z ≠ p →
    comparisonAngle d p x y + comparisonAngle d p y z + comparisonAngle d p z x ≤
      2 * Real.pi

theorem main :
    ∃ d : ℕ → MetricSpace ProjectivePlane,
      (∀ n, (d n).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ProjectivePlane) ∧
        IsPolyhedral (d n) ∧ HasNonnegativeCurvature (d n)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y : ProjectivePlane,
        (d n).dist x y ≤ (1 + ε) * fubiniStudyDist x y ∧
          fubiniStudyDist x y ≤ (1 + ε) * (d n).dist x y := by
  sorry

end

end OMA.S_mo_495435
