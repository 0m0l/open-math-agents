import Mathlib
/-! # A question related to the Markus conjecture for special affine manifolds
https://mathoverflow.net/questions/214740

In affine coordinates centered at the base point normalize the parallel volume to standard volume and the distinguished vector at the point to the first basis vector. A compatible parallel metric has squared norm `v ↦ (A v) · (A v)` for a determinant-one frame change A fixing the length of that vector. The exponential at the origin is translation along the straight segment, hence is automatically injective wherever defined. A positive uniform lower bound at the base point requires a common open tangent ball on which all these segments exist in the coordinate neighborhood.
-/
namespace OMA.S_mo_214740
open Matrix
abbrev E (n : ℕ) := Fin n → ℝ
noncomputable def sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : E n) : ℝ := (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
theorem main : ∀ (n : ℕ) (hn : 2 ≤ n) (U : Set (E n)), IsOpen U → IsConnected U → 0 ∈ U → ∃ r : ℝ, 0 < r ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det = 1 → sq A (Pi.single ⟨0, by omega⟩ 1) = 1 → ∀ v : E n, sq A v < r^2 → ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ U := by sorry
end OMA.S_mo_214740
