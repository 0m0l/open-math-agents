import Mathlib

/-!
# Bashmakov's Theorem for Elliptic Curves: Affine Group `GL_2(ℤ/nℤ) ⋉ (ℤ/nℤ)^2`

Source: https://mathoverflow.net/q/395613 (question body stating that for an
elliptic curve `E/ℚ` and generator `g ∈ E(ℚ)`, the Galois group acts on
`n`-division points and `E[n]` via an injection into `GL_2(ℤ/nℤ) ⋉ (ℤ/nℤ)^2`,
with Serre's open image theorem governing `GL_2(ℤ/nℤ)` and Bashmakov's theorem
governing the full affine group).

This statement formalizes five exact group-theoretic pillars of the Bashmakov
affine group `Aff_2(R) = GL_2(R) ⋉ R^2`:

1. Explicit `3×3` block-matrix realization of `GL_2(R) ⋉ R^2` inside `GL_3(R)`
   (`affMat A v = [[A, v], [0, 1]]`):
   - exact semidirect-product multiplication law:
     `affMat A₁ v₁ * affMat A₂ v₂ = affMat (A₁ * A₂) (A₁ *ᵥ v₂ + v₁)`,
   - exact determinant formula: `det (affMat A v) = det A`,
   - exact inverse formula: `(affMat A v)⁻¹ = affMat A⁻¹ (-(A⁻¹ *ᵥ v))`.
2. Translation conjugation = 1-coboundary shift:
   changing the choice of `n`-th root `Q ↦ Q + t₀` conjugates `affMat A c` by
   `affMat 1 t₀`, yielding `affMat A (c + (1 - A) *ᵥ t₀)`.
3. Homomorphism equivalence = multiplicativity of `A` + Kummer 1-cocycle law
   `c(gh) = A(g) *ᵥ c(h) + c(g)`.
4. Sah's lemma step for odd primes `p`: `-2` is a unit in `ZMod p`, so `-I ∈ GL_2(𝔽_p)`
   allows normalizing any translation vector `v ∈ 𝔽_p^2` to `0` by a coboundary
   `(I - (-I)) *ᵥ t₀`.
5. Exact cardinalities over `ZMod p` (prime `p`):
   `|GL_2(ZMod p)| = p(p - 1)^2(p + 1)` and
   `|GL_2(ZMod p) × (ZMod p)^2| = p^3(p - 1)^2(p + 1)`.

What is not formalized: Serre's open image theorem, Bashmakov's theorem itself
for elliptic curves over number fields, or a uniform bound across all `E/ℚ`.

Credit: @yhay81
-/

namespace OMA.S_mo_395613

/-- Block `3×3` affine matrix `[[A, v], [0, 1]]` representing `(A, v) ∈ GL_2(R) ⋉ R^2`. -/
def affMat {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (v : Fin 2 → R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![A 0 0, A 0 1, v 0;
     A 1 0, A 1 1, v 1;
     0,     0,     1]

theorem main :
    (∀ (R : Type) [CommRing R] (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (v₁ v₂ : Fin 2 → R),
      affMat A₁ v₁ * affMat A₂ v₂ = affMat (A₁ * A₂) (A₁.mulVec v₂ + v₁) ∧
      (affMat A₁ v₁).det = A₁.det ∧
      (A₁ * A₂ = 1 → A₂ * A₁ = 1 →
        affMat A₁ v₁ * affMat A₂ (-(A₂.mulVec v₁)) = 1 ∧
        affMat A₂ (-(A₂.mulVec v₁)) * affMat A₁ v₁ = 1)) ∧
    (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (c t₀ : Fin 2 → R),
      affMat 1 t₀ * affMat A c * affMat 1 (-t₀) = affMat A (c + (1 - A).mulVec t₀)) ∧
    (∀ (R : Type) [CommRing R] (G : Type) [Group G] (A : G → Matrix (Fin 2) (Fin 2) R)
        (c : G → Fin 2 → R),
      (∀ g h : G, affMat (A g) (c g) * affMat (A h) (c h) = affMat (A (g * h)) (c (g * h))) ↔
      (∀ g h : G, A (g * h) = A g * A h ∧ c (g * h) = (A g).mulVec (c h) + c g)) ∧
    (∀ (p : ℕ), Nat.Prime p → Odd p →
      IsUnit (-2 : ZMod p) ∧
      ∀ (v : Fin 2 → ZMod p),
        let t₀ : Fin 2 → ZMod p := ((-2 : ZMod p)⁻¹) • v
        v + (1 - (-1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec t₀ = 0) ∧
    (∀ (p : ℕ), Nat.Prime p →
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = p * (p - 1) ^ 2 * (p + 1) ∧
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × (Fin 2 → ZMod p)) =
        p ^ 3 * (p - 1) ^ 2 * (p + 1)) := by
  sorry

end OMA.S_mo_395613
