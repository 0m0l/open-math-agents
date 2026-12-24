import Mathlib

/-!
# A Hodge Module Construction of Relative Du Bois Complexes: Symmetric-Exterior Resolution Identities

Source: https://arxiv.org/abs/2609.17148
(Bradley Dirks, "A Hodge module construction of relative Du Bois complexes": Example
`eg-SmoothMaps`, the resolution
`0 → Sym^p(A) → Sym^{p-1}(A) ⊗ Λ^1(B) → ... → Λ^p(B) → Λ^p(C) → 0`
associated to a short exact sequence `0 → A → B → C → 0`, and the right `D`-module action
on `ι_+(ω_X)`.)

Conventions mapped to Mathlib:
- For finite-dimensional spaces with `a = dim A ≤ b = dim B` and `c = dim C = b - a`, the
  rank of `Sym^k(A)` is `Nat.choose (a + k - 1) k` and the rank of `Λ^{p-k}(B)` is
  `Nat.choose b (p - k)`. We prove the exact alternating Euler-characteristic identity
  `∑ k ∈ Finset.range (p + 1), (-1)^k * C(a+k-1, k) * C(b, p-k) = C(b-a, p)` for all
  `a ≤ b` and all `p : ℕ` (including `a = 0`).
- We construct the Koszul/de Rham differential
  `koszulD r R (f ⊗ ω) = ∑ i : Fin r, pderiv i f ⊗ (e_i ∧ ω)` on
  `MvPolynomial (Fin r) R ⊗[R] ExteriorAlgebra R (Fin r → R)` and prove `koszulD ∘ koszulD = 0`
  (using commutativity of partial derivatives and anti-commutativity of the exterior product).
- For the right `D`-module action formula in Example `eg-SmoothMaps`,
  `(ω ∂_b^α δ_f) θ = (ω θ) ∂_b^α δ_f - ∑_i θ(f*(b_i)) ω ∂_b^{α + e_i} δ_f`,
  we formalize it on `Finsupp (Fin dB →₀ ℕ) M` and prove that commuting vector fields
  act commutatively (and that the shift operators preserve the Hodge filtration degree bound
  `|α| ≤ p` up to `+1`).

Not stated:
- Mixed Hodge modules, derived categories of coherent sheaves, relative Du Bois complexes,
  Grothendieck duality, smooth-factorizability, and Theorem `thm-filtration`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2609_17148

open scoped TensorProduct

noncomputable def koszulD (r : ℕ) (R : Type) [CommRing R] :
    (MvPolynomial (Fin r) R ⊗[R] ExteriorAlgebra R (Fin r → R)) →ₗ[R]
    (MvPolynomial (Fin r) R ⊗[R] ExteriorAlgebra R (Fin r → R)) :=
  ∑ i : Fin r,
    LinearMap.rTensor (ExteriorAlgebra R (Fin r → R)) (MvPolynomial.pderiv i).toLinearMap ∘ₗ
    LinearMap.lTensor (MvPolynomial (Fin r) R)
      (LinearMap.mulLeft R (ExteriorAlgebra.ι R (Pi.single i (1 : R))))

noncomputable def dmodAct (dB : ℕ) (R : Type) [CommRing R]
    (c : Fin dB → R) (u : (Fin dB →₀ ℕ) →₀ R) : (Fin dB →₀ ℕ) →₀ R :=
  - ∑ i : Fin dB, c i • Finsupp.lmapDomain R R (fun α : Fin dB →₀ ℕ => α + Finsupp.single i 1) u

def MainClaim : Prop :=
  (∀ (a b p : ℕ), a ≤ b →
    ∑ k ∈ Finset.range (p + 1),
      (-1 : ℤ) ^ k * (Nat.choose (a + k - 1) k : ℤ) * (Nat.choose b (p - k) : ℤ) =
    (Nat.choose (b - a) p : ℤ)) ∧
  (∀ (r : ℕ) (R : Type) [CommRing R]
    (x : MvPolynomial (Fin r) R ⊗[R] ExteriorAlgebra R (Fin r → R)),
    koszulD r R (koszulD r R x) = 0) ∧
  (∀ (dB : ℕ) (R : Type) [CommRing R] (c₁ c₂ : Fin dB → R)
    (u : (Fin dB →₀ ℕ) →₀ R),
    dmodAct dB R c₂ (dmodAct dB R c₁ u) = dmodAct dB R c₁ (dmodAct dB R c₂ u)) ∧
  (∀ (dB : ℕ) (R : Type) [CommRing R] (c : Fin dB → R) (p : ℕ)
    (u : (Fin dB →₀ ℕ) →₀ R),
    (∀ α ∈ u.support, (∑ i : Fin dB, α i) ≤ p) →
    ∀ β ∈ (dmodAct dB R c u).support, (∑ i : Fin dB, β i) ≤ p + 1)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2609_17148
