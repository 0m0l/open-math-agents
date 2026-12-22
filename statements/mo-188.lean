import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Rat.Cast.Order

/-!
# Determinant of a Bilinear Pairing (Finite- and Infinite-Dimensional)

First-principles formalization of the canonical determinant of a bilinear pairing `A : V × V → R`,
its equivalence with the operator determinant via an identification `V ≅ V*` (reference pairing),
the obstruction to a `GL`-invariant scalar determinant of a single pairing, and the relative
Fredholm determinant of a pair of bilinear pairings `(A, B_0)` on an arbitrary (including
infinite-dimensional) module `V`:

1. **Finite-dimensional pairing determinant**:
   Under basis change `P`, the Gram matrix transforms by congruence `P · G · Pᵀ`, scaling its
   determinant by `(det P)²` (contrast with operator conjugation `P · T · P⁻¹`, which leaves
   `det T` invariant). Given a reference invertible pairing `G_0`, the induced operator
   `T = G · G_0⁻¹` satisfies `det(G · G_0⁻¹) = det(G) · det(G_0)⁻¹`, is invariant under
   simultaneous congruence `(G, G_0) ↦ (P G Pᵀ, P G_0 Pᵀ)`, and satisfies the multiplicative
   cocycle law across reference pairings. Over `ℚ` in any dimension `n ≥ 1`, no nonzero function
   obeying congruence scaling `D(P G Pᵀ) = (det P)² D(G)` can be `GL_n`-invariant.
2. **Sylvester / Weinstein-Aronszajn determinant identity**:
   For all `m, r : ℕ`, any commutative ring `R`, and any matrices `P : M_{m×r}(R)`, `Q : M_{r×m}(R)`,
   `det(I_m + P Q) = det(I_r + Q P)`.
3. **Infinite-dimensional relative Fredholm determinant of bilinear pairings**:
   For an arbitrary `R`-module `V` (including infinite-dimensional spaces such as `ℕ → ℚ`), a
   finite-rank perturbation `K = ∑_{i=1}^m φ_i(·) u_i` of the identity operator on `V` has
   Fredholm determinant `det_Fred(I + K) := det(I_m + (φ_i(u_j)))`. This coincides with the
   ordinary matrix determinant when `V = Fin n → R`, is strictly `GL(V)`-invariant under
   simultaneous automorphism action on `(A, B_0)`, satisfies block-triangular multiplicativity
   `det_Fred(I + K_1 + K_2) = det_Fred(I + K_1) · det_Fred(I + K_2)` whenever
   `∀ i j, φ_{1,i}(u_{2,j}) = 0`, and realizes every value `1 + c` (`c ∈ ℚ`) via an explicit
   rank-1 perturbation of a pairing on the infinite-dimensional space `ℕ → ℚ`.
-/

namespace OMA.S_mo_188

/-- Explicit finite-rank operator presentation `K(v) = ∑ i, φ i v • u i` on an arbitrary
`R`-module `V`. -/
structure FiniteRankData (V : Type) (R : Type) [CommRing R] [AddCommGroup V] [Module R V]
    (m : ℕ) where
  u : Fin m → V
  φ : Fin m → (V →ₗ[R] R)

/-- The finite-rank endomorphism `v ↦ ∑ i, φ i v • u i` on `V`. -/
def FiniteRankData.op {V R : Type} [CommRing R] [AddCommGroup V] [Module R V] {m : ℕ}
    (d : FiniteRankData V R m) : V →ₗ[R] V :=
  ∑ i : Fin m, (d.φ i).smulRight (d.u i)

/-- The `m × m` Gram/interaction matrix `(φ_i(u_j))` of a finite-rank presentation. -/
def FiniteRankData.gramMatrix {V R : Type} [CommRing R] [AddCommGroup V] [Module R V] {m : ℕ}
    (d : FiniteRankData V R m) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => d.φ i (d.u j)

/-- The Fredholm determinant `det(I_m + (φ_i(u_j)))` of `I + K` on an arbitrary (possibly
infinite-dimensional) module `V`. -/
def fredholmDet {V R : Type} [CommRing R] [AddCommGroup V] [Module R V] {m : ℕ}
    (d : FiniteRankData V R m) : R :=
  Matrix.det (1 + d.gramMatrix)

/-- Conjugation of a finite-rank presentation by a linear automorphism `g : V ≃ₗ[R] V`,
corresponding to transforming both pairings `(A, B_0)` by `g`. -/
def FiniteRankData.conj {V R : Type} [CommRing R] [AddCommGroup V] [Module R V] {m : ℕ}
    (g : V ≃ₗ[R] V) (d : FiniteRankData V R m) : FiniteRankData V R m where
  u i := g.symm (d.u i)
  φ i := (d.φ i).comp g.toLinearMap

/-- Direct sum (concatenation) of two finite-rank presentations, representing `K_1 + K_2`. -/
def FiniteRankData.append {V R : Type} [CommRing R] [AddCommGroup V] [Module R V] {m₁ m₂ : ℕ}
    (d₁ : FiniteRankData V R m₁) (d₂ : FiniteRankData V R m₂) :
    FiniteRankData V R (m₁ + m₂) where
  u i := Fin.addCases d₁.u d₂.u i
  φ i := Fin.addCases d₁.φ d₂.φ i

/-- Matrix representation of `d.op` on `Fin n → R`. -/
def FiniteRankData.toMatrix {n m : ℕ} {R : Type} [CommRing R]
    (d : FiniteRankData (Fin n → R) R m) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b => ∑ i : Fin m, d.u i a * d.φ i (Pi.single b 1)

theorem main :
    -- Part 1: Finite-dimensional pairing determinant, congruence scaling, and reference-pairing ratio
    (∀ (n : ℕ) (R : Type) [CommRing R] (P G : Matrix (Fin n) (Fin n) R),
      Matrix.det (P * G * P.transpose) = Matrix.det P ^ 2 * Matrix.det G) ∧
    (∀ (n : ℕ) (R : Type) [CommRing R] (P PInv T : Matrix (Fin n) (Fin n) R),
      P * PInv = 1 → Matrix.det (P * T * PInv) = Matrix.det T) ∧
    (∀ (n : ℕ) (R : Type) [CommRing R] (P PInv G G₀ G₀Inv : Matrix (Fin n) (Fin n) R),
      P * PInv = 1 → PInv * P = 1 → G₀ * G₀Inv = 1 →
      Matrix.det ((P * G * P.transpose) * (PInv.transpose * G₀Inv * PInv)) =
        Matrix.det (G * G₀Inv) ∧
      Matrix.det (G * G₀Inv) * Matrix.det G₀ = Matrix.det G) ∧
    (∀ (n : ℕ) (R : Type) [CommRing R] (G₀ G₀Inv G₁ G₁Inv G₂ : Matrix (Fin n) (Fin n) R),
      G₁ * G₁Inv = 1 →
      Matrix.det (G₂ * G₀Inv) = Matrix.det (G₂ * G₁Inv) * Matrix.det (G₁ * G₀Inv)) ∧
    (∀ (n : ℕ), 1 ≤ n →
      ∀ D : Matrix (Fin n) (Fin n) ℚ → ℚ,
        (∀ P G : Matrix (Fin n) (Fin n) ℚ, D (P * G * P.transpose) = Matrix.det P ^ 2 * D G) →
        (∀ P PInv G : Matrix (Fin n) (Fin n) ℚ,
          P * PInv = 1 → PInv * P = 1 → D (P * G * P.transpose) = D G) →
        ∀ G : Matrix (Fin n) (Fin n) ℚ, D G = 0) ∧
    -- Part 2: Sylvester / Weinstein-Aronszajn determinant identity over any commutative ring
    (∀ (m r : ℕ) (R : Type) [CommRing R]
      (P : Matrix (Fin m) (Fin r) R) (Q : Matrix (Fin r) (Fin m) R),
      Matrix.det (1 + P * Q) = Matrix.det (1 + Q * P)) ∧
    -- Part 3: Infinite-dimensional relative Fredholm determinant
    (∀ (n m : ℕ) (R : Type) [CommRing R] (d : FiniteRankData (Fin n → R) R m),
      fredholmDet d = Matrix.det (1 + d.toMatrix)) ∧
    (∀ (V R : Type) [CommRing R] [AddCommGroup V] [Module R V] (m : ℕ)
      (g : V ≃ₗ[R] V) (d : FiniteRankData V R m),
      (∀ v : V, (d.conj g).op v = g.symm (d.op (g v))) ∧
      fredholmDet (d.conj g) = fredholmDet d) ∧
    (∀ (V R : Type) [CommRing R] [AddCommGroup V] [Module R V] (m₁ m₂ : ℕ)
      (d₁ : FiniteRankData V R m₁) (d₂ : FiniteRankData V R m₂),
      (∀ (i : Fin m₁) (j : Fin m₂), d₁.φ i (d₂.u j) = 0) →
      (∀ v : V, (d₁.append d₂).op v = d₁.op v + d₂.op v) ∧
      fredholmDet (d₁.append d₂) = fredholmDet d₁ * fredholmDet d₂) ∧
    (∀ c : ℚ, ∃ d : FiniteRankData (ℕ → ℚ) ℚ 1, fredholmDet d = 1 + c) := by
  sorry

end OMA.S_mo_188
