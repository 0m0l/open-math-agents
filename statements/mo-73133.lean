import Mathlib

/-!
# Orthogonal separability of real positive semidefinite bipartite matrices

Source: https://mathoverflow.net/questions/73133

A real `n² × n²` matrix `M` (indexed by `Fin n × Fin n`) is called *orthogonally separable* if it
admits a decomposition
`M = ∑ i : Fin k, λ i • (E i ⊗ F i)`
where `λ i > 0`, each `E i = u i (u i)ᵀ` and `F i = v i (v i)ᵀ` is a real symmetric rank-one
positive semidefinite `n × n` matrix, and the families `{E i}` and `{F i}` are orthonormal under
the Frobenius inner product `Tr(A Bᵀ)`.

We establish:
1. Every orthogonally separable matrix `M` is symmetric (`Mᵀ = M`), positive semidefinite
   (`∀ w, 0 ≤ ∑ x, ∑ y, w x * M x y * w y`), and invariant under partial transposition
   (`partialTranspose M = M`), hence satisfies the Peres–Horodecki PPT criterion.
2. For any orthogonal separable decomposition `M = ∑ i, λ i • (E i ⊗ F i)`, the trace and squared
   Frobenius norm satisfy `Tr(M) = ∑ i, λ i` and `Tr(M Mᵀ) = ∑ i, (λ i)²`.
3. For `n = 2`, the unnormalized Bell projector `bellMatrix((a, b), (c, d)) = δ_{a, b} δ_{c, d}` is
   symmetric and positive semidefinite, yet fails the PPT criterion and is therefore not
   orthogonally separable.
-/

namespace OMA.S_mo_73133

/-- Real rank-one symmetric matrix `u uᵀ`. -/
def rankOne {n : ℕ} (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => u a * u b

/-- Frobenius inner product `Tr(A Bᵀ) = ∑ a, ∑ b, A a b * B a b`. -/
def frobInner {α : Type*} [Fintype α] (A B : Matrix α α ℝ) : ℝ :=
  ∑ a : α, ∑ b : α, A a b * B a b

/-- Kronecker (tensor) product of two `n × n` matrices, indexed by `Fin n × Fin n`. -/
def kron {n : ℕ} (E F : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun x y => E x.1 y.1 * F x.2 y.2

/-- Partial transpose on the second tensor factor: `M^Γ((a, b), (c, d)) = M((a, d), (c, b))`. -/
def partialTranspose {n : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun x y => M (x.1, y.2) (y.1, x.2)

/-- An orthogonal separable decomposition of `M` into `k` positive-weighted rank-one tensor products
with Frobenius-orthonormal factors. -/
structure OrthSepDecomp {n : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (k : ℕ) where
  lam : Fin k → ℝ
  u : Fin k → Fin n → ℝ
  v : Fin k → Fin n → ℝ
  lam_pos : ∀ i, 0 < lam i
  orth_E : ∀ i j, frobInner (rankOne (u i)) (rankOne (u j)) = if i = j then 1 else 0
  orth_F : ∀ i j, frobInner (rankOne (v i)) (rankOne (v j)) = if i = j then 1 else 0
  eq_sum : M = ∑ i : Fin k, lam i • kron (rankOne (u i)) (rankOne (v i))

/-- `M` is orthogonally separable if it admits an `OrthSepDecomp` of some length `k`. -/
def IsOrthSeparable {n : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) : Prop :=
  ∃ k : ℕ, Nonempty (OrthSepDecomp M k)

/-- Unnormalized `2 × 2` Bell projector `|Φ⁺⟩⟨Φ⁺|`. -/
def bellMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun x y => (if x.1 = x.2 then (1 : ℝ) else 0) * (if y.1 = y.2 then (1 : ℝ) else 0)

theorem main :
    (∀ {n : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ), IsOrthSeparable M →
      M.transpose = M ∧
      partialTranspose M = M ∧
      (∀ w : Fin n × Fin n → ℝ, 0 ≤ ∑ x, ∑ y, w x * M x y * w y) ∧
      (∀ w : Fin n × Fin n → ℝ, 0 ≤ ∑ x, ∑ y, w x * partialTranspose M x y * w y)) ∧
    (∀ {n k : ℕ} (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) (D : OrthSepDecomp M k),
      Matrix.trace M = (∑ i : Fin k, D.lam i) ∧
      frobInner M M = ∑ i : Fin k, (D.lam i) ^ 2) ∧
    (bellMatrix.transpose = bellMatrix ∧
      (∀ w : Fin 2 × Fin 2 → ℝ, 0 ≤ ∑ x, ∑ y, w x * bellMatrix x y * w y) ∧
      ¬ IsOrthSeparable bellMatrix) := by
  sorry

end OMA.S_mo_73133
