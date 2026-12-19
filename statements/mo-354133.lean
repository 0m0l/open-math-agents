import Mathlib
/-! # Generating H∞(X)
https://mathoverflow.net/questions/354133

A sufficient condition: two coordinates of the test map admit a holomorphic
left inverse defined on the entire bidisk, taking values in the domain.
-/
namespace OMA.S_mo_354133
abbrev E (d : ℕ) := Fin d → ℂ
abbrev D := Metric.ball (0 : ℂ) 1
abbrev B := D ×ˢ D
inductive Generated {d n : ℕ} (X : Set (E d)) (f : Fin n → E d → ℂ) : (X → ℂ) → Prop
| base (i : Fin n) : Generated X f (fun x => f i x)
| combine {u v : X → ℂ} (hu : Generated X f u) (hv : Generated X f v)
    (p : ℂ × ℂ → ℂ) (hp : DifferentiableOn ℂ p B) (hm : Set.MapsTo p B D) :
    Generated X f (fun x => p (u x, v x))
theorem main : ∀ (d n : ℕ), 0 < d → 0 < n → ∀ (X : Set (E d)), IsOpen X → IsConnected X →
    ∀ (f : Fin n → E d → ℂ), (∀ k, DifferentiableOn ℂ (f k) X) →
    (∀ k, Set.MapsTo (f k) X D) → (∀ k, ∃ x ∈ X, ∃ y ∈ X, f k x ≠ f k y) →
    (∃ (i j : Fin n) (r : ℂ × ℂ → E d), DifferentiableOn ℂ r B ∧ Set.MapsTo r B X ∧
      ∀ x ∈ X, r (f i x, f j x) = x) →
    ∀ h : E d → ℂ, DifferentiableOn ℂ h X → (∀ x ∈ X, ‖h x‖ ≤ 1) →
    ∀ ε : ℝ, 0 < ε → ∃ g, Generated X f g ∧ ∃ δ : ℝ, δ < ε ∧ ∀ x : X, ‖g x - h x‖ ≤ δ := by sorry
end OMA.S_mo_354133
