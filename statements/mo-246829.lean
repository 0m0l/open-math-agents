import Mathlib
/-! # Smoothly compactifying equilateral hyperbolic polygons
https://mathoverflow.net/questions/246829

Side `i` runs from vertex `i` to `i+1`. Equal lengths permit either isometric
endpoint matching. Corners glued together contribute sectors to the same
cone, so its angle is their angle sum. There are no singularities away from
the vertices. We use this intrinsic polygon angle criterion for smoothness.
-/
namespace OMA.S_mo_246829

def Vertex {n : ℕ} (p : ZMod n → ZMod n) (r : ZMod n → Bool) :=
  Relation.EqvGen (fun i j => ∃ k, (i = k ∧ j = if r k then p k + 1 else p k) ∨
    (i = k + 1 ∧ j = if r k then p k else p k + 1))

noncomputable def ConeAngle {n : ℕ} [NeZero n] (p : ZMod n → ZMod n)
    (r : ZMod n → Bool) (θ : ZMod n → ℝ) (i : ZMod n) : ℝ := by
  classical
  exact ∑ j ∈ Finset.univ.filter (Vertex p r i), θ j

theorem main : ∀ (g : ℕ) [NeZero g] (θ : ZMod (4*g) → ℝ),
    (∀ i, 0 < θ i) → (∑ i, θ i) = 2 * Real.pi →
    (∀ (p : ZMod (4*g) → ZMod (4*g)) (r : ZMod (4*g) → Bool),
      Function.Involutive p → (∀ i, p i ≠ i) → (∀ i, r (p i) = r i) →
      ((∀ i, ConeAngle p r θ i = 2 * Real.pi) ↔ ∀ i j, Vertex p r i j)) ∧
    (∃ p : ZMod (4*g) → ZMod (4*g), Function.Involutive p ∧
      (∀ i, p i ≠ i) ∧ (∀ i, (p i - i).val = 2*g) ∧
      ∀ i, ConeAngle p (fun _ => true) θ i = 2 * Real.pi) := by sorry
end OMA.S_mo_246829
