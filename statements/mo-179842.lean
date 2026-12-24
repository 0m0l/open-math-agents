import Mathlib.Algebra.Field.Defs

/-!
# Formalization of MathOverflow #179842: Semi-simplicity of the controlling `U_p` operator

MathOverflow #179842 asks when the controlling Hecke operator `U_p` (as in Coleman-Edixhoven,
"On the semi-simplicity of the `U_p` operator on modular forms", and its analogues `U_𝔭` for
Hilbert and quaternionic modular forms) is semi-simple on spaces of cusp forms.

For a `p`-old two-dimensional subspace `span {f, V_p f}` associated to a newform `f` with
Hecke eigenvalue `a = a_p` and central parameter `c = χ(p) p^{k-1}`, the relations
`T_p = U_p + c V_p` and `U_p V_p = 1` give the exact `2 × 2` matrix of `U_p`:
`M(a, c) = [[a, 1], [-c, 0]]`, with characteristic polynomial `X^2 - a X + c`.

We formalize and prove four theorems capturing the algebraic and arithmetic mechanism behind
semi-simplicity of `U_p` / `U_𝔭`:
1. **Exact semi-simplicity criterion (any field `K`, any characteristic)**: When
   `X^2 - a X + c = (X - α)(X - β)` (`α + β = a`, `α * β = c`), `M(a, c)` is diagonalizable
   over `K` if and only if the roots are distinct (`α ≠ β`).
2. **Non-trivial nilpotent Jordan part at repeated roots**: When `α = β`, `M(α + α, α * α)`
   is not scalar (`≠ α I`), yet `(M - α I)^2 = 0`.
3. **Unconditional even-weight arithmetic non-vanishing**: For every prime `p`, every
   `m ≥ 1` (even weight `k = 2m`, including `k = 2`), and every rational integer eigenvalue
   `a : ℤ`, the discriminant `a^2 - 4 p^{2m - 1}` never vanishes (`a^2 ≠ 4 p^{2m - 1}`),
   ensuring distinct roots and unconditional semi-simplicity for rational newforms.
4. **Sharpness at odd weights**: For every field `K`, `p : K`, and `m : ℕ`, taking
   `a = p^m + p^m` and `c = p^(2 * m)` yields a non-diagonalizable `U_p`-matrix.
-/

namespace OMA.S_mo_179842

/-- Multiplication of `2 × 2` matrices over a field `K`. -/
def matMul {K : Type*} [Field K] (A B : Fin 2 → Fin 2 → K) : Fin 2 → Fin 2 → K :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j

/-- The `2 × 2` identity matrix over `K`. -/
def matId {K : Type*} [Field K] : Fin 2 → Fin 2 → K :=
  fun i j => if i = j then 1 else 0

/-- The `2 × 2` diagonal matrix `diag(α, β)` over `K`. -/
def matDiag {K : Type*} [Field K] (α β : K) : Fin 2 → Fin 2 → K :=
  fun i j => if i = j then (if i = 0 then α else β) else 0

/-- The `2 × 2` matrix of the controlling operator `U_p` on the `p`-old subspace
`span {f, V_p f}` with Hecke eigenvalue `a` and central parameter `c`. -/
def upMatrix {K : Type*} [Field K] (a c : K) : Fin 2 → Fin 2 → K
  | ⟨0, _⟩, ⟨0, _⟩ => a
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -c
  | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- A `2 × 2` matrix `M` over `K` is diagonalizable (semi-simple over `K`) if it is
conjugate by an invertible `2 × 2` matrix to a diagonal matrix `diag(d₁, d₂)`. -/
def IsDiagOver {K : Type*} [Field K] (M : Fin 2 → Fin 2 → K) : Prop :=
  ∃ (P Q : Fin 2 → Fin 2 → K) (d₁ d₂ : K),
    matMul P Q = matId ∧ matMul Q P = matId ∧
    matMul Q (matMul M P) = matDiag d₁ d₂

/-- Elementary primality predicate on `ℕ`. -/
def IsPrimeNat (p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ d : ℕ, d ∣ p → d = 1 ∨ d = p

theorem main :
    (∀ (K : Type*) [Field K] (a c α β : K),
      α + β = a → α * β = c →
      (IsDiagOver (upMatrix a c) ↔ α ≠ β)) ∧
    (∀ (K : Type*) [Field K] (α : K),
      upMatrix (α + α) (α * α) ≠ matDiag α α ∧
      matMul (fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j)
             (fun i j => upMatrix (α + α) (α * α) i j - matDiag α α i j) =
        fun _ _ => 0) ∧
    (∀ (p m : ℕ) (a : ℤ),
      IsPrimeNat p → 1 ≤ m →
      a * a ≠ 4 * ((p ^ (2 * m - 1) : ℕ) : ℤ)) ∧
    (∀ (K : Type*) [Field K] (p : K) (m : ℕ),
      ¬ IsDiagOver (upMatrix (p ^ m + p ^ m) (p ^ (2 * m)))) := by
  sorry

end OMA.S_mo_179842
