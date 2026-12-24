import Mathlib

/-!
# Unitary representations of pi_1 for genus 0 and 1: no rank > 1 irreps and simultaneous diagonalization

Source: https://mathoverflow.net/questions/90928 (comment [3] by @DonuArapura and answer comments
[0]: for genus g <= 1, pi_1 is trivial or Z^2, hence abelian, so there are no irreducible unitary
representations of rank r > 1, and for g = 1 the two commuting unitary matrices A, B can be
simultaneously unitarily diagonalized)
Credit: @yhay81

Claim:
1. For any commutative group `G` (and in particular for `PUnit` = `π₁(S²)` and
   `Multiplicative (ℤ × ℤ)` = `π₁(T²)`), every irreducible finite-dimensional complex unitary
   representation `ρ : G →* U(r)` has rank `r = 1`. Equivalently, for `r > 1` there is no
   irreducible rank-`r` unitary representation of `1` or `ℤ × ℤ`.
2. For every `r : ℕ` and every unitary representation `ρ : Multiplicative (ℤ × ℤ) →* U(r)`
   (equivalently, any two commuting unitary matrices `A, B ∈ U(r)`), there exist a unitary matrix
   `U ∈ U(r)` and unit-modulus eigenvalues `a, b : Fin r → ℂ` (`‖a i‖ = 1` and `‖b i‖ = 1`) such
   that `Uᴴ A U = diag(a)`, `Uᴴ B U = diag(b)`, and for all `(m, n) ∈ ℤ × ℤ`,
   `Uᴴ ρ(m, n) U = diag(fun i => a i ^ m * b i ^ n)`.

Conventions:
- `U(r)` is Mathlib's `Matrix.unitaryGroup (Fin r) ℂ`.
- `IsIrrep r ρ` means `r ≥ 1` and the only `ℂ`-submodules of `Fin r → ℂ` invariant under all
  `(ρ g).1.mulVec` are `⊥` and `⊤`.
- `Matrix.conjTranspose` is written `ᴴ` via `open scoped Matrix`.

Not stated here: holomorphic vector bundles, Narasimhan–Seshadri stability correspondence,
or the construction of line bundles `O(D_i)` from the characters `(a_i, b_i)` on an elliptic curve.
-/

namespace OMA.S_mo_90928

/-- A rank-`r` complex unitary representation `ρ : G →* U(r)` is irreducible if `r ≥ 1` and
its only invariant `ℂ`-subspaces of `Fin r → ℂ` are `⊥` and `⊤`. -/
def IsIrrep (r : ℕ) (G : Type) [Group G] (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ) : Prop :=
  1 ≤ r ∧ ∀ W : Submodule ℂ (Fin r → ℂ),
    (∀ g : G, ∀ v ∈ W, (ρ g).1.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

theorem main :
    (∀ (G : Type) [CommGroup G] (r : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin r) ℂ),
      IsIrrep r G ρ → r = 1) ∧
    (∀ r : ℕ, 1 < r →
      (∀ ρ : PUnit →* Matrix.unitaryGroup (Fin r) ℂ, ¬ IsIrrep r PUnit ρ) ∧
      (∀ ρ : Multiplicative (ℤ × ℤ) →* Matrix.unitaryGroup (Fin r) ℂ,
        ¬ IsIrrep r (Multiplicative (ℤ × ℤ)) ρ)) ∧
    (∀ (r : ℕ) (A B : Matrix.unitaryGroup (Fin r) ℂ),
      A * B = B * A →
      ∃ (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin r → ℂ),
        (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1) ∧
        U.1.conjTranspose * A.1 * U.1 = Matrix.diagonal a ∧
        U.1.conjTranspose * B.1 * U.1 = Matrix.diagonal b) ∧
    (∀ (r : ℕ) (ρ : Multiplicative (ℤ × ℤ) →* Matrix.unitaryGroup (Fin r) ℂ),
      ∃ (U : Matrix.unitaryGroup (Fin r) ℂ) (a b : Fin r → ℂ),
        (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1) ∧
        ∀ m n : ℤ,
          U.1.conjTranspose * (ρ (Multiplicative.ofAdd (m, n))).1 * U.1 =
            Matrix.diagonal (fun i => a i ^ m * b i ^ n)) := by
  sorry

end OMA.S_mo_90928
