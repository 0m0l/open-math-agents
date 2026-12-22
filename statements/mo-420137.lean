import Mathlib

/-! # Interpolation between Hölder and Lipschitz classes on a Lipschitz domain
https://mathoverflow.net/questions/420137

We use the interior corkscrew and polygonal quasiconvexity properties of bounded weak Lipschitz domains. The corkscrew radius is domain dependent. Estimates on the open domain extend to its closure by continuity. -/
namespace OMA.S_mo_420137
open Set
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Cork {n} (U : Set (E n)) (c R : ℝ) := ∀ x ∈ U, ∀ r : ℝ, 0 < r → r ≤ R → ∃ z, dist x z ≤ c*r ∧ Metric.closedBall z r ⊆ U

inductive Chain {n} (U : Set (E n)) (x : E n) : E n → ℝ → Prop
| start : Chain U x x 0
| step {y l} (p : Chain U x y l) (z : E n) (seg : segment ℝ y z ⊆ U) : Chain U x z (l + dist z y)

def Quasi {n} (U : Set (E n)) (c : ℝ) := ∀ x ∈ U, ∀ y ∈ U, ∃ l ≤ c * dist y x, Chain U x y l

def Low {n} (U : Set (E n)) (α : ℝ) (g : E n → ℝ) (A : ℝ) :=
 (∀ x ∈ U, |g x| ≤ A) ∧ ∀ x ∈ U, ∀ y ∈ U, |g x - g y| ≤ A * dist x y ^ α

def High {n} (U : Set (E n)) (γ : ℝ) (h : E n → ℝ) (B : ℝ) :=
 (∀ x ∈ U, DifferentiableAt ℝ h x ∧ |h x| ≤ B ∧ ‖fderiv ℝ h x‖ ≤ B) ∧ ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ h x - fderiv ℝ h y‖ ≤ B * dist x y ^ γ

def KBound {n} (U : Set (E n)) (α γ θ : ℝ) (f : E n → ℝ) (M : ℝ) := ∀ t : ℝ, 0 < t → ∃ h, Low U α (f-h) (M*t^θ) ∧ High U γ h (M*t^(θ-1))

theorem main : ∀ n : ℕ, 0 < n → ∀ U : Set (E n), IsOpen U → Bornology.IsBounded U → U.Nonempty → ∀ c R : ℝ, 1 ≤ c → 0 < R → Cork U c R → Quasi U c → ∀ α γ : ℝ, 0 < γ → γ ≤ α → α < 1 → ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∀ f M, 0 ≤ M → KBound U α γ θ f M → ∀ x ∈ U, ∀ y ∈ U, |f y - f x| ≤ C*M*dist y x := by sorry
end OMA.S_mo_420137
