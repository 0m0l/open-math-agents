import Mathlib

/-!
# Congruences of Automorphic Galois Representations and Unramified Langlands Parameters

Source: https://mathoverflow.net/q/314897 (question body: given two automorphic
representations `pi_1, pi_2` with `rho_{pi_1, p} ≡ rho_{pi_2, p} (mod p)`,
their unramified Langlands parameters satisfy
`iota phi_{pi_1, v}(Fr_v) ≡ iota phi_{pi_2, v}(Fr_v) (mod p)`).

This statement formalizes the exact matrix/algebraic core of modulo-`p`
congruences of `n`-dimensional Galois representations over a commutative ring
`O` (such as `O_E`) modulo an ideal `I` (such as `(pi)` or `(p)`):

1. Congruence preservation for `GL_n(O)` representations: given
   `rho_1, rho_2 : G →* Matrix.GeneralLinearGroup (Fin n) O` whose entries are
   congruent modulo `I` (i.e., `∀ g i j, (rho_1 g).1 i j - (rho_2 g).1 i j ∈ I`):
   - traces agree modulo `I`: `trace (rho_1 g) - trace (rho_2 g) ∈ I`,
   - determinants agree modulo `I`: `det (rho_1 g) - det (rho_2 g) ∈ I`,
   - characteristic polynomials agree modulo `I`:
     `charpoly (rho_1 g) ≡ charpoly (rho_2 g) (mod I)` (every coefficient
     difference lies in `I`),
   - equivalence with entrywise congruence of the reduction maps
     `rho_1_bar, rho_2_bar : G →* GL_n(O ⧸ I)`.
2. Brauer-Nesbitt invariance of Frobenius traces/charpolys under conjugation:
   if `rho_1(g)` and `rho_2(g)` are conjugate in `GL_n(O)` modulo `I` (i.e.,
   there exists `U ∈ GL_n(O)` with `U * rho_1(g) * U⁻¹ ≡ rho_2(g) (mod I)`),
   then `charpoly (rho_1 g) ≡ charpoly (rho_2 g) (mod I)` (every coefficient
   difference is in `I`), so `trace` and `det` match modulo `I`.
3. `GL_2` Satake/Frobenius eigenvalue congruence: if two `2×2` matrices over
   a commutative ring `R` have equal trace and determinant (matching
   `Fr_v`-eigenvalues `alpha_1, beta_1` and `alpha_2, beta_2`), then the
   unordered pairs `{alpha_1, beta_1}` and `{alpha_2, beta_2}` coincide over
   any integral domain `R`! (Applying this to `R = O_E ⧸ m`, a field, gives
   exact equality of the unordered Satake parameters mod `p`.)
4. Sharpness counterexample: modulo `p`, equal characteristic polynomials
   (even equal Frobenius semisimple parts!) do NOT force matrix congruence —
   the unipotent `[[1, 1], [0, 1]]` and identity `[[1, 0], [0, 1]]` over
   `ZMod p` share trace, determinant, and characteristic polynomial, yet differ.

What is not formalized: the construction of `p`-adic Galois representations
attached to cuspidal automorphic representations of a reductive group `G`, or
lifting congruences to level-raising/integral automorphic forms mod `p`.

Credit: @yhay81
-/

namespace OMA.S_mo_314897

theorem main :
    (∀ (O : Type) [CommRing O] (I : Ideal O) (n : ℕ) (G : Type) [Group G]
        (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) O),
      (∀ g : G, ∀ i j : Fin n, (ρ₁ g).1 i j - (ρ₂ g).1 i j ∈ I) →
      (∀ g : G, (ρ₁ g).1.trace - (ρ₂ g).1.trace ∈ I) ∧
      (∀ g : G, (ρ₁ g).1.det - (ρ₂ g).1.det ∈ I) ∧
      (∀ g : G, ∀ k : ℕ, (ρ₁ g).1.charpoly.coeff k - (ρ₂ g).1.charpoly.coeff k ∈ I) ∧
      (∀ g : G, (ρ₁ g).1.map (Ideal.Quotient.mk I) = (ρ₂ g).1.map (Ideal.Quotient.mk I))) ∧
    (∀ (O : Type) [CommRing O] (I : Ideal O) (n : ℕ)
        (A B : Matrix (Fin n) (Fin n) O) (U : Matrix.GeneralLinearGroup (Fin n) O),
      (∀ i j : Fin n, (U.1 * A * U⁻¹.1) i j - B i j ∈ I) →
      (∀ k : ℕ, A.charpoly.coeff k - B.charpoly.coeff k ∈ I) ∧
      A.trace - B.trace ∈ I ∧
      A.det - B.det ∈ I) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (α₁ β₁ α₂ β₂ : R),
      α₁ + β₁ = α₂ + β₂ → α₁ * β₁ = α₂ * β₂ →
      (α₁ = α₂ ∧ β₁ = β₂) ∨ (α₁ = β₂ ∧ β₁ = α₂)) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)],
      let A : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 1; 0, 1]
      let B : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, 0; 0, 1]
      A.trace = B.trace ∧ A.det = B.det ∧ A.charpoly = B.charpoly ∧ A ≠ B) := by
  sorry

end OMA.S_mo_314897
