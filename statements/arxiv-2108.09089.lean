import Mathlib

/-!
# Is the Dini condition necessary for uniqueness of large solutions?

Source: https://arxiv.org/abs/2108.09089 (conjecture after Theorem 1.1).
Credit: @marcusbuffett

The Dini condition asks for an admissible lower envelope of the absorption potential whose
quotient by the boundary distance is integrable at zero.
-/

open Set Filter MeasureTheory
open scoped BigOperators NNReal Topology

noncomputable section

namespace OMA.S_arxiv_2108_09089

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Coefficients (n : ℕ) := Fin n → Fin n → Space n → ℝ

def axis {n : ℕ} (i : Fin n) : Space n := EuclideanSpace.single i 1

/-- Classical partial derivative in the specified coordinate. -/
def coordinateDeriv {n : ℕ} (i : Fin n) (v : Space n → ℝ) (x : Space n) : ℝ :=
  deriv (fun t : ℝ => v (x + t • axis i)) 0

def divergenceOperator {n : ℕ} (a : Coefficients n) (u : Space n → ℝ)
    (x : Space n) : ℝ :=
  ∑ i, ∑ j, coordinateDeriv j (fun y => a i j y * coordinateDeriv i u y) x

/-- A smooth oriented local defining function at each boundary point. -/
def SmoothBoundary {n : ℕ} (D : Set (Space n)) : Prop :=
  ∀ x ∈ frontier D, ∃ r : ℝ, 0 < r ∧ ∃ g : Space n → ℝ,
    ContDiffOn ℝ 2 g (Metric.ball x r) ∧
    g x = 0 ∧ fderiv ℝ g x ≠ 0 ∧
    ∀ y ∈ Metric.ball x r, y ∈ D ↔ g y < 0

def Elliptic {n : ℕ} (D : Set (Space n)) (a : Coefficients n) : Prop :=
  ∃ l L : ℝ, 0 < l ∧ ∀ x ∈ D, ∀ ξ : Space n,
    l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j ∧
    ∑ i, ∑ j, a i j x * ξ i * ξ j ≤ L * ‖ξ‖ ^ 2

def CoefficientsRegular {n : ℕ} (D : Set (Space n)) (a : Coefficients n) : Prop :=
  ∃ (α : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ i j,
    ContDiffOn ℝ 1 (a i j) D ∧
    ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ (a i j)) D

def distanceToBoundary {n : ℕ} (D : Set (Space n)) (x : Space n) : ℝ :=
  Metric.infDist x (frontier D)

/-- Conditions (1.6) and (1.7), with radius `r` for the boundary collar. -/
def AdmissibleEnvelope {n : ℕ} (D : Set (Space n)) (H : Space n → ℝ)
    (ω : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ContinuousOn ω (Ioo 0 r) ∧ MonotoneOn ω (Ioo 0 r) ∧
  (∃ γ K : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ s ∈ Ioo 0 r, s ^ γ ≤ ω s ∧ ω s < K) ∧
  ∀ x ∈ D, distanceToBoundary D x < r →
    Real.exp (-ω (distanceToBoundary D x) / distanceToBoundary D x) ≤ H x

def Dini (ω : ℝ → ℝ) (r : ℝ) : Prop :=
  ∃ c ∈ Ioo 0 r, IntegrableOn (fun s => ω s / s) (Ioo 0 c)

def LargeSolution {n : ℕ} (D : Set (Space n)) (a : Coefficients n)
    (H : Space n → ℝ) (p : ℝ) (u : Space n → ℝ) : Prop :=
  ContDiffOn ℝ 2 u D ∧
  (∀ x ∈ D, 0 < u x ∧ divergenceOperator a u x = H x * (u x) ^ p) ∧
  ∀ M : ℝ, ∃ ε > 0, ∀ x ∈ D, distanceToBoundary D x < ε → M ≤ u x

def UniqueLargeSolution {n : ℕ} (D : Set (Space n)) (a : Coefficients n)
    (H : Space n → ℝ) (p : ℝ) : Prop :=
  ∃ u, LargeSolution D a H p u ∧ ∀ v, LargeSolution D a H p v → EqOn v u D

theorem main : ∀ {n : ℕ} (hn : 2 ≤ n) (D : Set (Space n)) (a : Coefficients n)
    (H : Space n → ℝ) (p : ℝ) (hp : 1 < p) (hOpen : IsOpen D)
    (hConnected : IsConnected D) (hBounded : Bornology.IsBounded D)
    (hBoundary : SmoothBoundary D) (hElliptic : Elliptic D a)
    (hRegular : CoefficientsRegular D a)
    (hPos : ∀ x ∈ D, 0 < H x) (hZero : ∀ x ∈ frontier D, H x = 0)
    (hEnvelope : ∃ ω r, AdmissibleEnvelope D H ω r)
    (hUnique : UniqueLargeSolution D a H p),
    ∃ ω r, AdmissibleEnvelope D H ω r ∧ Dini ω r := by sorry

end OMA.S_arxiv_2108_09089
