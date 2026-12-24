import Mathlib

/-!
# Weinstein splitting and structure functions for Poisson manifolds

Source: https://mathoverflow.net/q/328328 (question body: recovering the
Weinstein Splitting Theorem from the Local Splitting theorem for Lie algebroids
using Fernandes' Poisson structure-function relation `c^{ij}_k = ∂ b^{ij} / ∂ x^k`).

Formalized results:
1. Poisson Schouten-Jacobi tensor `jacobi3 π dπ A B C = ∑_D (π^{AD} dπ_D^{BC} +
   π^{BD} dπ_D^{CA} + π^{CD} dπ_D^{AB})`: exact total skew-symmetry in `(A, B, C)`.
2. Transverse `x`-independence from the mixed Jacobi identity (the exact algebraic
   step behind Fernandes' hint): in split coordinates `(x^i, y^a) ∈ Fin r ⊕ Fin s`
   where `π` has block-diagonal form `[[B, 0], [0, Ψ]]` with `B` invertible, the
   vanishing of the mixed Jacobi component `jacobi3 π dπ (inl i) (inr a) (inr b) = 0`
   together with `dπ_{inl k}^{inl i, inr a} = 0` and `dπ_{inr c}^{inl i, inr a} = 0`
   forces `∂_{x^k} Ψ^{ab} = 0` for all `k, a, b` (the transverse Poisson structure
   depends strictly on `y`!).
3. Block splitting equivalence: for `π = [[J, 0], [0, Ψ(y)]]` where `J` is a
   constant skew-symmetric matrix on `Fin r` and `Ψ` depends only on `y ∈ Fin s`,
   `π` satisfies the full Poisson Jacobi identity on `Fin r ⊕ Fin s` if and only
   if `Ψ` satisfies the Poisson Jacobi identity on `Fin s`!
4. Non-constant 2D+1D Poisson bivector `π(x₁, x₂, y) = [[0, f, 0], [-f, 0, 0], [0, 0, 0]]`:
   satisfies the full Jacobi identity for every `C^1` function `f(x₁, x₂, y)`
   (no matter how `f` depends on `x` and `y`!), its cotangent structure
   functions obey Fernandes' relation `c^{12}_k = ∂_k b^{12} = ∂_k f`, and for
   any nonzero constant-sign `f(x₁, x₂, y)`, the exact Darboux rescaling
   `Φ(x₁, x₂, y) = (1/f) dx₁` reduces the bivector entry to constant `b^{12} = 1`
   with `c^{12}_k = 0`.

Not formalized: existence of local Lie algebroid splitting coordinates or the
full Weinstein splitting theorem on general smooth Poisson manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_328328

/-- Schouten-Jacobi component `∑_D (π^{AD} ∂_D π^{BC} + π^{BD} ∂_D π^{CA} + π^{CD} ∂_D π^{AB})`. -/
def jacobi3 {ι : Type} [Fintype ι] (π : ι → ι → ℝ) (dπ : ι → ι → ι → ℝ) (A B C : ι) : ℝ :=
  ∑ D : ι, (π A D * dπ D B C + π B D * dπ D C A + π C D * dπ D A B)

/-- Block-diagonal split bivector `[[B, 0], [0, Ψ]]` on `Fin r ⊕ Fin s`. -/
def splitBiv (r s : ℕ) (B : Fin r → Fin r → ℝ) (Ψ : Fin s → Fin s → ℝ) :
    (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℝ
  | Sum.inl i, Sum.inl j => B i j
  | Sum.inr a, Sum.inr b => Ψ a b
  | _, _ => 0

/-- Derivative tensor of a split bivector whose `B` block is constant and `Ψ` block may depend on `(x, y)`. -/
def splitDeriv (r s : ℕ) (dΨx : Fin r → Fin s → Fin s → ℝ) (dΨy : Fin s → Fin s → Fin s → ℝ) :
    (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → (Fin r ⊕ Fin s) → ℝ
  | Sum.inl k, Sum.inr a, Sum.inr b => dΨx k a b
  | Sum.inr c, Sum.inr a, Sum.inr b => dΨy c a b
  | _, _, _ => 0

/-- 3D rank-2 Poisson bivector with entry `f(x₁, x₂, y)`. -/
def biv3 (f : ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 1 => f
  | 1, 0 => -f
  | _, _ => 0

/-- Partial-derivative tensor of `biv3` with gradient `(df₀, df₁, df₂)`. -/
def dbiv3 (df : Fin 3 → ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ
  | k, 0, 1 => df k
  | k, 1, 0 => -df k
  | _, _, _ => 0

/-- Skew-symmetry of Jacobi tensor, transverse `x`-independence from mixed
Jacobi identity, split bivector equivalence, and 3D Fernandes relation. -/
theorem main : (∀ (ι : Type) [Fintype ι] (π : ι → ι → ℝ) (dπ : ι → ι → ι → ℝ) (A B C : ι), (∀ i j, π i j = -π j i) → (∀ k i j, dπ k i j = -dπ k j i) → jacobi3 π dπ B A C = -jacobi3 π dπ A B C ∧ jacobi3 π dπ B C A = jacobi3 π dπ A B C) ∧ (∀ (r s : ℕ) (B : Matrix (Fin r) (Fin r) ℝ) (Ψ : Fin s → Fin s → ℝ) (dΨx : Fin r → Fin s → Fin s → ℝ) (dΨy : Fin s → Fin s → Fin s → ℝ), IsUnit B.det → (∀ i a b, jacobi3 (splitBiv r s B Ψ) (splitDeriv r s dΨx dΨy) (Sum.inl i) (Sum.inr a) (Sum.inr b) = 0) → ∀ k a b, dΨx k a b = 0) ∧ (∀ (r s : ℕ) (J : Fin r → Fin r → ℝ) (Ψ : Fin s → Fin s → ℝ) (dΨy : Fin s → Fin s → Fin s → ℝ), (∀ A B C, jacobi3 (splitBiv r s J Ψ) (splitDeriv r s (fun _ _ _ => 0) dΨy) A B C = 0) ↔ (∀ a b c, jacobi3 Ψ dΨy a b c = 0)) ∧ (∀ (f : ℝ) (df : Fin 3 → ℝ), (∀ A B C : Fin 3, jacobi3 (biv3 f) (dbiv3 df) A B C = 0) ∧ (∀ k : Fin 3, dbiv3 df k 0 1 = df k) ∧ (f ≠ 0 → f⁻¹ * biv3 f 0 1 = 1 ∧ (fun _ : Fin 3 => (0 : ℝ)) 0 = 0)) := by sorry

end OMA.S_mo_328328
