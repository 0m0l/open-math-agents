import Mathlib

/- Mean curvature of cooriented hypersurfaces, a local question.
Use a Gaussian collar chart (t,y) of arbitrary dimension, with the
hypersurface t = 0. The chart domain U is arbitrary. The first coordinate
increases along the chosen unit normal geodesics. No global product,
completeness, reversibility or flatness is required. Sign convention:
the outward normal of a Euclidean sphere gives positive curvature. -/
noncomputable section
namespace OMA.S_mo_249151
open scoped ContDiff
namespace Collar
abbrev V (n : ℕ) := ℝ × (Fin n → ℝ)
variable {n : ℕ}
abbrev Field (n : ℕ) := V n → V n → V n → ℝ
def N : V n := (1, 0)
def E (i : Fin n) : V n := (0, Pi.single i 1)

/-- Vertical Hessian of half the squared norm, at reference vector v. -/
def fundamental (F : V n → V n → ℝ) (x v u w : V n) : ℝ :=
  deriv (fun s : ℝ => deriv (fun r : ℝ =>
    F x ((v + s • u) + r • w) ^ 2 / 2) 0) 0

def Finsler (U : Set (V n)) (F : V n → V n → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : V n × V n => F p.1 p.2)
    (U ×ˢ {v | v ≠ 0}) ∧
  ∀ x ∈ U, F x 0 = 0 ∧
    (∀ a : ℝ, 0 < a → ∀ v, F x (a • v) = a * F x v) ∧
    ∀ v, v ≠ 0 → 0 < F x v ∧ ∀ w, w ≠ 0 → 0 < fundamental F x v w w

def Riemannian (U : Set (V n)) (g : V n → V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ) : Prop :=
  (∀ u w, ContDiffOn ℝ ∞ (fun x => g x u w) U) ∧
  ∀ x ∈ U, (∀ u w, g x u w = g x w u) ∧ ∀ u, u ≠ 0 → 0 < g x u u

def gaussian (U : Set (V n)) (b : Field n) : Prop :=
  ∀ x ∈ U, b x N N = 1 ∧ ∀ i, b x (E i) N = 0

def osc (F : V n → V n → ℝ) : Field n := fun x => fundamental F x N

def D (f : V n → ℝ) (x v : V n) : ℝ :=
  deriv (fun t : ℝ => f (x + t • v)) 0

def gram (b : Field n) (x : V n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => b x (E i) (E j)

def meanTrace (b : Field n) (x : V n) (A : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, (gram b x)⁻¹ i j * A j i) / n

/-- Normal rate of the induced tensor, contracted with its inverse.
This is the infinitesimal relative area change divided by n. -/
def rate (b : Field n) (x : V n) : ℝ :=
  meanTrace b x fun i j => D (fun y => b y (E i) (E j)) x N / 2

/-- Riemannian mean curvature via the second fundamental form
-⟨∇_{E_i} E_j, N⟩, expanded by the Koszul formula in commuting coordinates. -/
def mean (b : Field n) (x : V n) : ℝ :=
  meanTrace b x fun i j =>
    (D (fun y => b y (E i) (E j)) x N -
     D (fun y => b y (E j) N) x (E i) -
     D (fun y => b y (E i) N) x (E j)) / 2
end Collar
open Collar

theorem main : ∀ n : ℕ, 0 < n →
    ∃ H : (V n → V n → ℝ) → V n → ℝ,
    ∀ U : Set (V n), IsOpen U → ∀ F : V n → V n → ℝ,
    (Finsler U F → gaussian U (osc F) → ∀ x ∈ U,
      H F x = rate (osc F) x ∧ H F x = mean (osc F) x) ∧
    (∀ g : V n → V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ, Riemannian U g →
      (∀ x ∈ U, ∀ v, F x v = Real.sqrt (g x v v)) →
      let b : Field n := fun x u w => g x u w
      (∀ x ∈ U, ∀ v u w, fundamental F x v u w = b x u w) ∧
      (gaussian U (osc F) ↔ gaussian U b) ∧
      (gaussian U b → ∀ x ∈ U, H F x = mean b x)) := by sorry

end OMA.S_mo_249151
