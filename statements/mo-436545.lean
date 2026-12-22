import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Interior Sobolev regularity for a divergence form parabolic equation

Source: https://mathoverflow.net/questions/436545
Reference: Evans, Partial Differential Equations, §7.1.3, Theorem 5 (localized).
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

A weak energy solution with square-integrable forcing has second
spatial derivatives and a first time derivative in L² on a strictly
interior cylinder. The estimate uses only the outer L² norms of
the forcing and the solution.
-/

namespace OMA.S_mo_436545

open MeasureTheory
open scoped ContDiff

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev SpaceTime (n : ℕ) := ℝ × Space n

def cylinder {n : ℕ} (a b : ℝ) (Ω : Set (Space n)) : Set (SpaceTime n) :=
  Set.Ioo a b ×ˢ Ω

def spatialDirection {n : ℕ} (i : Fin n) : SpaceTime n :=
  (0, EuclideanSpace.single i 1)

def timeDirection (n : ℕ) : SpaceTime n := (1, 0)

def IsTest {n : ℕ} (Q : Set (SpaceTime n)) (φ : SpaceTime n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Q

def WeakDerivative {n : ℕ} (Q : Set (SpaceTime n)) (v : SpaceTime n)
    (u g : SpaceTime n → ℝ) : Prop :=
  ∀ φ : SpaceTime n → ℝ, IsTest Q φ →
    (∫ z in Q, g z * φ z) = -(∫ z in Q, u z * fderiv ℝ φ z v)

def IsSolution {n : ℕ} (Q : Set (SpaceTime n))
    (A : Space n → Fin n → Fin n → ℝ) (u f : SpaceTime n → ℝ)
    (g : Fin n → SpaceTime n → ℝ) : Prop :=
  ∀ φ : SpaceTime n → ℝ, IsTest Q φ →
    (∫ z in Q, -u z * fderiv ℝ φ z (timeDirection n) +
      ∑ i, ∑ j, A z.2 i j * g j z * fderiv ℝ φ z (spatialDirection i)) =
        ∫ z in Q, f z * φ z

def squareIntegral {n : ℕ} (Q : Set (SpaceTime n)) (u : SpaceTime n → ℝ) : ℝ :=
  ∫ z in Q, (u z)^2

theorem main :
    ∀ (n : ℕ) (Ω inner : Set (Space n)) (a b T : ℝ)
      (A : Space n → Fin n → Fin n → ℝ) (ell : ℝ),
      0 < n → IsOpen Ω → Bornology.IsBounded Ω → IsOpen inner →
      IsCompact (closure inner) → closure inner ⊆ Ω →
      0 < a → a < b → b < T → 0 < ell →
      (∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω) →
      (∀ x ∈ Ω, ∀ i j, A x i j = A x j i) →
      (∀ x ∈ Ω, ∀ ξ : Space n,
        ell * (∑ i, (ξ i)^2) ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ∀ ξ : Space n,
        (∑ i, ∑ j, A x i j * ξ i * ξ j) ≤ ell⁻¹ * (∑ i, (ξ i)^2)) →
      ∃ C : ℝ, 0 < C ∧
        ∀ (u f : SpaceTime n → ℝ) (g : Fin n → SpaceTime n → ℝ),
          let Q := cylinder 0 T Ω
          let Q' := cylinder a b inner
          MemLp u 2 (volume.restrict Q) → MemLp f 2 (volume.restrict Q) →
          (∀ i, MemLp (g i) 2 (volume.restrict Q) ∧
            WeakDerivative Q (spatialDirection i) u (g i)) →
          IsSolution Q A u f g →
          ∃ (v : SpaceTime n → ℝ) (h : Fin n → Fin n → SpaceTime n → ℝ),
            MemLp v 2 (volume.restrict Q') ∧ WeakDerivative Q' (timeDirection n) u v ∧
            (∀ i j, MemLp (h i j) 2 (volume.restrict Q') ∧
              WeakDerivative Q' (spatialDirection i) (g j) (h i j)) ∧
            squareIntegral Q' u + (∑ i, squareIntegral Q' (g i)) +
              (∑ i, ∑ j, squareIntegral Q' (h i j)) + squareIntegral Q' v ≤
                C * (squareIntegral Q u + squareIntegral Q f) := by
  sorry

end

end OMA.S_mo_436545
