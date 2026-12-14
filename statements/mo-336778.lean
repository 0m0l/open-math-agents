import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Tactic

/-! The Laplacian's nullspace records the connected components, and its
quadratic form measures the squared variation along edges. Replacing a
normalized affinity A by I - A reverses the eigenvalue ordering without
changing the eigenvectors.

Source: https://mathoverflow.net/questions/336778
-/

namespace OMA.S_mo_336778

open Matrix

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    let L := G.lapMatrix ℝ
    let energy : (V → ℝ) → ℝ := fun v =>
      (∑ i : V, ∑ j : V, if G.Adj i j then (v i - v j) ^ 2 else 0) / 2
    (Module.finrank ℝ L.toLin'.ker = Nat.card G.ConnectedComponent) ∧
    (∀ v : V → ℝ, L *ᵥ v = 0 ↔ ∀ i j, G.Reachable i j → v i = v j) ∧
    (∀ (v : V → ℝ) (e : ℝ), L *ᵥ v = e • v → energy v = e * (v ⬝ᵥ v)) ∧
    (∀ (A : Matrix V V ℝ) (v : V → ℝ) (e : ℝ),
      A *ᵥ v = e • v ↔ (1 - A) *ᵥ v = (1 - e) • v) ∧
    (∀ (W : Matrix V V ℝ), W.IsSymm → (∀ i j, 0 ≤ W i j) →
      let Lw := diagonal (fun i => ∑ j, W i j) - W
      ∀ v : V → ℝ,
        (v ⬝ᵥ Lw *ᵥ v) = (∑ i : V, ∑ j : V, W i j * (v i - v j) ^ 2) / 2 ∧
        (Lw *ᵥ v = 0 ↔ ∀ i j, 0 < W i j → v i = v j)) := by sorry

end OMA.S_mo_336778
