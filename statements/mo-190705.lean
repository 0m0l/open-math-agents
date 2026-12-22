import Mathlib

/-! # Approximating Lie groups by finite groups
Source: https://mathoverflow.net/questions/190705

A positive result for every split extension of a real torus by a finite
group, including nonabelian extensions. Equip it with the torus product
metric and discrete metric on the finite factor. The last clause implies
Hausdorff convergence: the approximating element has the same finite
coordinate and its torus coordinate is uniformly close.
-/
namespace OMA.S_mo_190705
abbrev Torus (d : ℕ) := Multiplicative (Fin d → AddCircle (1 : ℝ))
theorem main : ∀ (d : ℕ) (F : Type) [Group F] [Finite F]
    (φ : F →* MulAut (Torus d)),
    ∃ H : ℕ → Subgroup (SemidirectProduct (Torus d) F φ),
      Monotone H ∧ (∀ n, Finite (H n)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        ∀ g : SemidirectProduct (Torus d) F φ,
          ∃ h : H n, h.val.right = g.right ∧
            dist (Multiplicative.toAdd h.val.left) (Multiplicative.toAdd g.left) < ε := by sorry
end OMA.S_mo_190705
