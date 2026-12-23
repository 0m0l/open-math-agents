import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Isoperimetric inequalities for curves and projected sphere volumes

Source: https://mathoverflow.net/questions/321556
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

An alternating form of operator norm at most one gives the curve
inequality in any ambient dimension. For a smooth sphere map of any
higher codimension, an orthogonal projection onto an oriented
space of dimension one greater than the sphere gives a signed volume.
The same classical Euclidean constant bounds that volume by the
parametric area of the original map.
-/

namespace OMA.S_mo_321556

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def curveLength {d : ℕ} (γ : ℝ → E d) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖deriv γ t‖

def skewArea {d : ℕ} (J : E d →L[ℝ] E d) (γ : ℝ → E d) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, ⟪J (γ t), deriv γ t⟫_ℝ

def tangentImage {m n : ℕ} (f : E m → E n) (x : E m) (i : Fin m) : E n :=
  fderiv ℝ f x (WithLp.toLp 2 (Pi.single i (1 : ℝ)) - x i • x)

def areaDensity {m n : ℕ} (f : E m → E n) (x : E m) : ℝ :=
  Real.sqrt (Matrix.det (fun i j : Fin m =>
    ⟪tangentImage f x i, tangentImage f x j⟫_ℝ + x i * x j))

def coneJacobian {m n : ℕ} (p : E n →L[ℝ] E m) (f : E m → E n) (x : E m) : ℝ :=
  Matrix.det (fun i j : Fin m => (p (tangentImage f x j + x j • f x)) i)

def sphereArea {m n : ℕ} (f : E m → E n) : ℝ :=
  ∫ x : Metric.sphere (0 : E m) 1, areaDensity f x
    ∂((volume : Measure (E m)).toSphere)

def projectedVolume {m n : ℕ} (p : E n →L[ℝ] E m) (f : E m → E n) : ℝ :=
  (∫ x : Metric.sphere (0 : E m) 1, coneJacobian p f x
    ∂((volume : Measure (E m)).toSphere)) / (m : ℝ)

def unitBallVolume (m : ℕ) : ℝ := (volume (Metric.ball (0 : E m) 1)).toReal

theorem main :
    (∀ (d : ℕ) (J : E d →L[ℝ] E d) (γ : ℝ → E d) (K : NNReal),
      J.adjoint = -J → ‖J‖ ≤ 1 →
      LipschitzOnWith K γ (Icc 0 1) → γ 0 = γ 1 →
      4 * Real.pi * |skewArea J γ| ≤ (curveLength γ) ^ 2) ∧
    (∀ (k n : ℕ) (f : E (k + 2) → E n) (p : E n →L[ℝ] E (k + 2)),
      k + 2 < n → ContDiff ℝ ∞ f → ‖p‖ ≤ 1 →
      |projectedVolume p f| ≤ unitBallVolume (k + 2) *
        (sphereArea f / (((k + 2 : ℕ) : ℝ) * unitBallVolume (k + 2))) ^
          (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
  sorry

end

end OMA.S_mo_321556
