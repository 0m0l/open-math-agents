import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Finite Subgroups of `GL₂(ℂ)` and Their Invariant Rings in `ℂ[X, Y]` (MO 55995)

We formalize the foundational structure of finite subgroups `G ≤ GL₂(ℂ) = (Matrix (Fin 2) (Fin 2) ℂ)ˣ`
and their invariant subalgebras `ℂ[X₀, X₁]^G` under the canonical linear action on
`MvPolynomial (Fin 2) ℂ`:

1. **Canonical Action, Invariant Subalgebra & Reynolds Operator**: There is a canonical group
   homomorphism `ρ : GL₂(ℂ) →* (ℂ[X₀, X₁] ≃ₐ[ℂ] ℂ[X₀, X₁])` given on generators by
   `ρ g (X j) = ∑ i, (g : Matrix (Fin 2) (Fin 2) ℂ) i j • X i`. For every finite subgroup
   `G ≤ GL₂(ℂ)`, the invariants `{f | ∀ g ∈ G, ρ g f = f}` form a `Subalgebra ℂ ℂ[X₀, X₁]`, and
   the Reynolds averaging operator `R_G(f) = |G|⁻¹ ∑_{g ∈ G} ρ g f` is a `ℂ`-linear idempotent
   projection onto `ℂ[X₀, X₁]^G` satisfying the Reynolds module identity
   `R_G(p * q) = p * R_G(q)` for all `p ∈ ℂ[X₀, X₁]^G`.
2. **Kleinian `A_{n-1}` Cyclic Family & Exact Invariant Ring Theorem**: For every `n ≥ 1`, there
   exists a finite cyclic subgroup `Cₙ ≤ SL₂(ℂ) ≤ GL₂(ℂ)` of exact order `n` whose invariant
   subalgebra is generated precisely by the three Kleinian invariants:
   `ℂ[X₀, X₁]^{Cₙ} = Algebra.adjoin ℂ {X₀^n, X₁^n, X₀ * X₁}`,
   satisfying `(X₀^n) * (X₁^n) = (X₀ * X₁)^n`.
3. **Kleinian `D_{n+2}` Binary Dihedral Family**: For every `n ≥ 1`, there exists a finite binary
   dihedral subgroup `BD₂ₙ ≤ SL₂(ℂ) ≤ GL₂(ℂ)` of exact order `4 * n` whose invariant subalgebra
   contains `u = X₀^2 * X₁^2`, `v = X₀^(2*n) + X₁^(2*n)`, and
   `w = X₀ * X₁ * (X₀^(2*n) - X₁^(2*n))`, satisfying the `D_{n+2}` Kleinian surface singularity
   relation `w^2 = u * (v^2 - 4 * u^n)`.
4. **Weyl Unitarizability & Determinant Root-of-Unity**: For every finite subgroup `G ≤ GL₂(ℂ)`,
   every `g ∈ G` satisfies `(g : Matrix (Fin 2) (Fin 2) ℂ).det ^ Fintype.card G = 1`, and the
   averaged Hermitian matrix `H = ∑ g : G, gᴴ * g` is Hermitian (`Hᴴ = H`), `G`-invariant
   (`gᴴ * H * g = H`), and strictly positive definite (`0 < (∑ i, ∑ j, star (v i) * H i j * v j).re`
   for all nonzero `v : Fin 2 → ℂ`).
-/

namespace OMA.S_mo_55995

theorem main :
    ∃ ρ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ →*
        (MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ),
      (∀ (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (j : Fin 2),
        ρ g (MvPolynomial.X j) =
          ∑ i : Fin 2, ((g : Matrix (Fin 2) (Fin 2) ℂ) i j) • MvPolynomial.X i) ∧
      (∀ (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) [Fintype G],
        (∃ S : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ),
          (S : Set (MvPolynomial (Fin 2) ℂ)) = {f | ∀ g ∈ G, ρ g f = f}) ∧
        (∃ R : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ,
          (∀ f, R f = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g.1 f) ∧
          (∀ f (g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ), g ∈ G → ρ g (R f) = R f) ∧
          (∀ f, (∀ g ∈ G, ρ g f = f) → R f = f) ∧
          (∀ f (h : (Matrix (Fin 2) (Fin 2) ℂ)ˣ), h ∈ G → R (ρ h f) = R f) ∧
          (∀ p q, (∀ g ∈ G, ρ g p = p) → R (p * q) = p * R q))) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∃ (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (_ : Fintype G),
          Fintype.card G = n ∧
          (∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1) ∧
          (∀ f : MvPolynomial (Fin 2) ℂ,
            (∀ g ∈ G, ρ g f = f) ↔
              f ∈ Algebra.adjoin ℂ
                ({MvPolynomial.X 0 ^ n, MvPolynomial.X 1 ^ n,
                  MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℂ))) ∧
          (MvPolynomial.X (R := ℂ) (0 : Fin 2) ^ n * MvPolynomial.X 1 ^ n =
            (MvPolynomial.X 0 * MvPolynomial.X 1) ^ n)) ∧
      (∀ (n : ℕ), 1 ≤ n →
        ∃ (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (_ : Fintype G),
          Fintype.card G = 4 * n ∧
          (∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1) ∧
          (let u : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
           let v : MvPolynomial (Fin 2) ℂ :=
             MvPolynomial.X 0 ^ (2 * n) + MvPolynomial.X 1 ^ (2 * n)
           let w : MvPolynomial (Fin 2) ℂ :=
             MvPolynomial.X 0 * MvPolynomial.X 1 *
               (MvPolynomial.X 0 ^ (2 * n) - MvPolynomial.X 1 ^ (2 * n))
           (∀ g ∈ G, ρ g u = u ∧ ρ g v = v ∧ ρ g w = w) ∧
           w ^ 2 = u * (v ^ 2 - 4 * u ^ n))) ∧
      (∀ (G : Subgroup (Matrix (Fin 2) (Fin 2) ℂ)ˣ) [Fintype G],
        (∀ g ∈ G, (g : Matrix (Fin 2) (Fin 2) ℂ).det ^ Fintype.card G = 1) ∧
        (∃ H : Matrix (Fin 2) (Fin 2) ℂ,
          H.conjTranspose = H ∧
          (∀ g ∈ G,
            (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * H *
              (g : Matrix (Fin 2) (Fin 2) ℂ) = H) ∧
          (∀ v : Fin 2 → ℂ, v ≠ 0 →
            0 < (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * H i j * v j).re))) := by
  sorry

end OMA.S_mo_55995
