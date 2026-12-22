import Mathlib

/-!
# The irreducible representation in the wonderful compactification of PGL_3
Source: https://mathoverflow.net/questions/424880

The wonderful compactification of `PGL_3` over an algebraically closed field `k` of positive
characteristic `p` is the closure of the orbit of `[id]` in `P(End V)`, where `V` is an irreducible
`SL_3`-module whose highest weight is regular dominant (and lies in the root lattice, so that the
action factors through `PGL_3`). The asker asks whether such an irreducible representation can be
described explicitly. The smallest choice is `V = L(ρ)` with `ρ = ω₁ + ω₂ = α₁ + α₂`, and the
explicit answer, which depends on the characteristic, is:

* if `p ≠ 3`, `L(ρ)` is the adjoint representation of `SL_3(k)` on the trace-zero matrices
  `sl_3(k)` (dimension 8);
* if `p = 3`, the scalar matrices lie inside `sl_3(k)`, so the adjoint representation is
  reducible, and `L(ρ)` is the 7-dimensional quotient `sl_3(k) / k·1`.

The theorem proves: `sl_3(k)` is stable under conjugation by `SL_3(k)`; the matrix unit `E₁₃` is
fixed by the upper unitriangular matrices and is acted on by a diagonal matrix
`diag(t₁, t₂, t₃)` through `t₁ t₃⁻¹`, the character `ε₁ - ε₃ = α₁ + α₂ = ρ` (so it is a highest
weight vector of weight `ρ`); if `3 ≠ 0` in `k`, every conjugation-stable subspace of `sl_3(k)` is
`0` or `sl_3(k)` (irreducibility); if `3 = 0` in `k`, the identity matrix lies in `sl_3(k)`, the
line `k·1` is stable, and every stable subspace between `k·1` and `sl_3(k)` is one of the two
(irreducibility of the quotient). By the classification of irreducible modules by highest weight,
these modules are therefore `L(ρ)`.
-/

namespace OMA.S_mo_424880

open Matrix

/-- The trace-zero `3 × 3` matrices `sl_3(k)`. -/
def sl3 (k : Type) [Field k] : Submodule k (Matrix (Fin 3) (Fin 3) k) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin 3) k k)

/-- A subspace of `3 × 3` matrices stable under the conjugation action of `SL_3(k)`. -/
def Stable (k : Type) [Field k] (W : Submodule k (Matrix (Fin 3) (Fin 3) k)) : Prop :=
  ∀ g : Matrix.SpecialLinearGroup (Fin 3) k, ∀ X ∈ W,
    (g : Matrix (Fin 3) (Fin 3) k) * X *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) ∈ W

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k],
    Stable k (sl3 k) ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin 3) k,
      (∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) k) i j = 0) →
      (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) k) i i = 1) →
      (g : Matrix (Fin 3) (Fin 3) k) * single 0 2 1 *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) =
          single 0 2 1) ∧
    (∀ g : Matrix.SpecialLinearGroup (Fin 3) k,
      (∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) k) i j = 0) →
      (g : Matrix (Fin 3) (Fin 3) k) * single 0 2 1 *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 3) k) : Matrix (Fin 3) (Fin 3) k) =
          ((g : Matrix (Fin 3) (Fin 3) k) 0 0 * ((g : Matrix (Fin 3) (Fin 3) k) 2 2)⁻¹) •
            single 0 2 1) ∧
    ((3 : k) ≠ 0 → ∀ W : Submodule k (Matrix (Fin 3) (Fin 3) k),
      W ≤ sl3 k → Stable k W → W = ⊥ ∨ W = sl3 k) ∧
    ((3 : k) = 0 → (1 : Matrix (Fin 3) (Fin 3) k) ∈ sl3 k ∧
      Stable k (Submodule.span k {1}) ∧
      ∀ W : Submodule k (Matrix (Fin 3) (Fin 3) k),
        Submodule.span k {1} ≤ W → W ≤ sl3 k → Stable k W →
          W = Submodule.span k {1} ∨ W = sl3 k) := by
  sorry

end OMA.S_mo_424880
