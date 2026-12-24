import Mathlib

namespace OMA.S_mo_153567

/-- The standard Euclidean inner product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/--
In reconstructing a 3D space curve from prescribed curvature `κ(s)` and torsion `τ(s)`
via the Frenet-Serret differential equations
`T' = κ N`, `N' = -κ T + τ B`, `B' = -τ N`,
any solution `(T, N, B)` that is orthonormal at `s = 0` remains orthonormal for all `s ∈ ℝ`.
-/
theorem main :
    ∀ (κ τ : ℝ → ℝ) (T N B : ℝ → Fin 3 → ℝ),
      (∀ s, HasDerivAt T (κ s • N s) s) →
      (∀ s, HasDerivAt N (-(κ s) • T s + τ s • B s) s) →
      (∀ s, HasDerivAt B (-(τ s) • N s) s) →
      dot3 (T 0) (T 0) = 1 →
      dot3 (N 0) (N 0) = 1 →
      dot3 (B 0) (B 0) = 1 →
      dot3 (T 0) (N 0) = 0 →
      dot3 (T 0) (B 0) = 0 →
      dot3 (N 0) (B 0) = 0 →
      ∀ s,
        dot3 (T s) (T s) = 1 ∧
        dot3 (N s) (N s) = 1 ∧
        dot3 (B s) (B s) = 1 ∧
        dot3 (T s) (N s) = 0 ∧
        dot3 (T s) (B s) = 0 ∧
        dot3 (N s) (B s) = 0 := by
  sorry

end OMA.S_mo_153567
