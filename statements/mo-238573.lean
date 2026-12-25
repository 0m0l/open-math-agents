import Mathlib

/-!
# Beauville-Donagi primitive cohomology lattices for cubic fourfolds and their Fano schemes

Source: https://mathoverflow.net/questions/238573
- Question body: Studies a smooth cubic fourfold `X₀ ⊂ ℙ⁵_k` over a field of characteristic `p > 0`
  and its Fano scheme of lines `F(X₀)`, asking whether the incidence correspondence induces an
  isomorphism on primitive crystalline cohomology `H⁴_cris(X₀/W)_prim → H²_cris(F(X₀)/W)_prim`,
  recalling Beauville-Donagi's theorem over `ℂ` and the `ℓ`-adic comparison for `ℓ ≠ p`.

Formalized as exact self-contained lattice-theoretic and geometric theorems underlying the
Beauville-Donagi isomorphism:
1. Primitive lattice of the cubic fourfold `H⁴(X, ℤ)` inside the `⟨1⟩³` summand:
   with `h₂ = (1, 1, 1)` (`⟨h₂, h₂⟩ = 3`), the orthogonal complement `h₂^⊥ ⊂ ℤ³` has basis
   `f₁ = (1, -1, 0), f₂ = (0, 1, -1)` with Gram matrix `A₂ = ![![2, -1], ![-1, 2]]` (`det = 3`),
   and `h₂^⊥ ⊕ ℤ·h₂` has sublattice index `3` in `ℤ³` (`det = 9 = 3² * 1`).
2. Primitive lattice of the Fano fourfold `H²(F(X), ℤ) ≅ U³ ⊕ E₈(-1)² ⊕ ⟨-2⟩` inside the
   `U ⊕ ⟨-2⟩` summand (`bU(a, b) = a₁ b₂ + a₂ b₁ - 2 a₃ b₃`, `det = 2`):
   with polarization vector `g = (2, 2, 1)` (`bU(g, g) = 6`, divisibility `2` in `U ⊕ ⟨-2⟩`),
   the orthogonal complement `g^⊥ ⊂ ℤ³` has basis `e₁ = (1, 0, 1), e₂ = (0, -1, -1)` with Gram
   matrix `A₂(-1) = ![![-2, 1], ![1, -2]]` (`det = 3`), and `g^⊥ ⊕ ℤ·g` has index `3` in
   `U ⊕ ⟨-2⟩` (`det = 18 = 3² * 2`).
3. Exact sign-reversing Beauville-Donagi lattice isometry: there is an explicit `ℤ`-linear
   equivalence `φ : h₂^⊥ ≃ₗ[ℤ] g^⊥` satisfying `bU(φ x, φ y) = -bX(x, y)` for all `x, y ∈ h₂^⊥`,
   mapping `f₁ ↦ e₁` and `f₂ ↦ e₂`.
4. Over any commutative ring `R` in which `3` is invertible (modeling `ℤ_ℓ` for `ℓ ≠ 3` and the
   Witt ring `W(k)` for `char k = p ≠ 3`), the `A₂` Gram matrix is invertible (`IsUnit A₂.det`)
   and `ℤ³` splits orthogonally as `h₂^⊥ ⊕ R·h₂` (and likewise `g^⊥ ⊕ R·g`).
5. Betti numbers, signatures, and the Fermat cubic fourfold: `b₄(X) = b₂(F(X)) = 23`,
   `b₄_prim(X) = b₂_prim(F(X)) = 22`, signature reversal `(20, 2)` vs `(2, 20)`,
   `dim Gr(2, 6) - rk Sym³(S^∨) = 4`, and for any field `k` with `(3 : k) ≠ 0` the Fermat
   cubic `∑_{i=0}^5 x_i^3 = 0` is smooth (all partial derivatives vanish only at `0`) and
   contains the explicit plane `{[s : -s : t : -t : u : -u]}` (hence lines).

Not formalized: crystalline cohomology, Witt vectors `W(k)`, or smooth proper base change.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_238573

/-- Standard positive-definite bilinear form on the `⟨1⟩³` summand of `H⁴(X, ℤ)`. -/
def bX (x y : Fin 3 → ℤ) : ℤ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Bilinear form on the `U ⊕ ⟨-2⟩` summand of `H²(F(X), ℤ)`. -/
def bF (x y : Fin 3 → ℤ) : ℤ := x 0 * y 1 + x 1 * y 0 - 2 * x 2 * y 2

/-- The hyperplane-square class `h² = (1, 1, 1)` in `⟨1⟩³`. -/
def h2Vec : Fin 3 → ℤ := ![1, 1, 1]

/-- The Plücker polarization `g = (2, 2, 1)` in `U ⊕ ⟨-2⟩`. -/
def gVec : Fin 3 → ℤ := ![2, 2, 1]

/-- Primitive sublattice `h₂^⊥ ⊂ ℤ³` for `H⁴(X, ℤ)`. -/
def primX : Submodule ℤ (Fin 3 → ℤ) where
  carrier := {v | bX h2Vec v = 0}
  zero_mem' := by simp [bX, h2Vec]
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, bX, h2Vec, Pi.add_apply] at ha hb ⊢; linarith
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq, bX, h2Vec, Pi.smul_apply, smul_eq_mul] at hv ⊢
    linear_combination c * hv

/-- Primitive sublattice `g^⊥ ⊂ ℤ³` for `H²(F(X), ℤ)`. -/
def primF : Submodule ℤ (Fin 3 → ℤ) where
  carrier := {v | bF gVec v = 0}
  zero_mem' := by simp [bF, gVec]
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, bF, gVec, Pi.add_apply] at ha hb ⊢; linarith
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq, bF, gVec, Pi.smul_apply, smul_eq_mul] at hv ⊢
    linear_combination c * hv

/-- `A₂` Cartan / Gram matrix. -/
def gramA2 : Matrix (Fin 2) (Fin 2) ℤ := ![![2, -1], ![-1, 2]]

/-- `A₂(-1)` Gram matrix. -/
def gramA2Neg : Matrix (Fin 2) (Fin 2) ℤ := ![![-2, 1], ![1, -2]]

/-- `U ⊕ ⟨-2⟩` Gram matrix. -/
def gramU2 : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, -2]]

/-- Fermat cubic fourfold polynomial `∑_{i=0}^5 x_i^3`. -/
def fermatCubic {k : Type u} [CommRing k] (x : Fin 6 → k) : k := ∑ i : Fin 6, x i ^ 3

theorem main : (bX h2Vec h2Vec = 3 ∧ bF gVec gVec = 6 ∧ (∀ v : Fin 3 → ℤ, 2 ∣ bF gVec v) ∧ bF gVec ![0, 1, 0] = 2) ∧ (let f1 : Fin 3 → ℤ := ![1, -1, 0]; let f2 : Fin 3 → ℤ := ![0, 1, -1]; let e1 : Fin 3 → ℤ := ![1, 0, 1]; let e2 : Fin 3 → ℤ := ![0, -1, -1]; f1 ∈ primX ∧ f2 ∈ primX ∧ e1 ∈ primF ∧ e2 ∈ primF ∧ Matrix.of (fun i j : Fin 2 => bX (![f1, f2] i) (![f1, f2] j)) = gramA2 ∧ Matrix.of (fun i j : Fin 2 => bF (![e1, e2] i) (![e1, e2] j)) = gramA2Neg ∧ gramA2.det = 3 ∧ gramA2Neg.det = 3 ∧ gramU2.det = 2 ∧ (Matrix.of (fun i j : Fin 3 => bX (![f1, f2, h2Vec] i) (![f1, f2, h2Vec] j))).det = 9 ∧ (Matrix.of (fun i j : Fin 3 => bF (![e1, e2, gVec] i) (![e1, e2, gVec] j))).det = 18) ∧ (∃ φ : primX ≃ₗ[ℤ] primF, (∀ x y : primX, bF (φ x).1 (φ y).1 = -bX x.1 y.1) ∧ φ ⟨![1, -1, 0], by simp [primX, bX, h2Vec]⟩ = ⟨![1, 0, 1], by simp [primF, bF, gVec]⟩ ∧ φ ⟨![0, 1, -1], by simp [primX, bX, h2Vec]⟩ = ⟨![0, -1, -1], by simp [primF, bF, gVec]⟩) ∧ (∀ (R : Type u) [CommRing R], IsUnit (3 : R) → IsUnit (gramA2.map (Int.castRingHom R)).det ∧ ∀ v : Fin 3 → R, ∃ (p : Fin 3 → R) (c : R), p 0 + p 1 + p 2 = 0 ∧ v = p + c • ![1, 1, 1]) ∧ (∀ (k : Type u) [Field k], (3 : k) ≠ 0 → (∀ x : Fin 6 → k, (∀ i : Fin 6, 3 * x i ^ 2 = 0) → x = 0) ∧ (∀ s t u : k, fermatCubic ![s, -s, t, -t, u, -u] = 0)) ∧ ((1 + 21 + 1 : ℕ) = 23 ∧ 23 - 1 = 22 ∧ 2 * (6 - 2) - (3 + 1) = 4) := by sorry

end OMA.S_mo_238573
