import Mathlib

/-!
# Isotropy and Dimension Bound of the Unit-Root Subspace in `H^1_{dR}`

Source: https://mathoverflow.net/questions/383475 (question body noting that
for a semistable abelian variety `A_K` over a finite extension `K / ℚ_p`, the
unit-root subspace `W ⊂ H^1_{dR}(A_K)` is isotropic under the cup product,
with `dim W = dim A_K` in the ordinary case, specializing to genus-`2` odd
degree hyperelliptic curves `y^2 = x^5 + b_1 x^4 + ... + b_5`).

This statement formalizes four exact algebraic/`p`-adic pillars directly from
the question:

1. **Exact `p`-adic unit-root orthogonality (`ω(u, v) = 0`):**
   over `ℚ_[p]` (`p` prime), if a bilinear form `ω : V →ₗ[ℚ_[p]] V →ₗ[ℚ_[p]] ℚ_[p]`
   satisfies the Frobenius cup-product law `ω (F u) (F v) = (p : ℚ_[p]) * ω u v`,
   then ANY two unit-root eigenvectors `F u = α • u`, `F v = β • v` with
   `‖α‖ = 1` and `‖β‖ = 1` satisfy **`ω u v = 0`** (since `‖α * β‖ = 1 ≠ ‖p‖`)!
2. **Exact symplectic isotropic dimension bound (`2 * dim W ≤ dim V`):**
   for any field `K`, any finite-dimensional `K`-vector space `V`, any
   nondegenerate bilinear form `ω : V →ₗ[K] V →ₗ[K] K`
   (`∀ v, (∀ w, ω w v = 0) → v = 0`), and any isotropic subspace
   `W : Submodule K V` (`∀ u ∈ W, ∀ v ∈ W, ω u v = 0`),
   **`2 * Module.finrank K W ≤ Module.finrank K V`**!
   (In particular, for a genus-`2` Jacobian with `dim H^1_{dR} = 4`, **`dim W ≤ 2`**!)
3. **Standard genus-`2` symplectic matrix `J_4`:**
   `J_4 := !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]` satisfies
   `J_4ᵀ = -J_4`, `J_4 ^ 2 = -1`, `J_4.det = 1`, and the `2`-dimensional
   subspace `{v : Fin 4 → K | v 2 = 0 ∧ v 3 = 0}` is strictly isotropic!
4. **Even degree of a monic odd-degree hyperelliptic curve (`y^2 = f(x)`, `deg f = 2g + 1`):**
   for genus `g = 2`, `2 * g + 1 = 5` and `dim H^1_{dR} = 2 * g = 4`.

What is not formalized: Kedlaya's/Tuitman's `p`-adic cohomology algorithms or
explicit Frobenius matrix entries of `y^2 = x^5 + b_1 x^4 + ... + b_5`.

Credit: @yhay81
-/

namespace OMA.S_mo_383475

/-- Standard genus-`2` symplectic pairing matrix on `K^4`. -/
def J4 (K : Type) [CommRing K] : Matrix (Fin 4) (Fin 4) K :=
  !![0, 0, 1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, -1, 0, 0]

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module ℚ_[p] V]
      (ω : V →ₗ[ℚ_[p]] V →ₗ[ℚ_[p]] ℚ_[p]) (F : V →ₗ[ℚ_[p]] V),
      (∀ u v : V, ω (F u) (F v) = (p : ℚ_[p]) * ω u v) →
      ∀ (u v : V) (α β : ℚ_[p]),
        F u = α • u → F v = β • v → ‖α‖ = 1 → ‖β‖ = 1 →
        ω u v = 0) ∧
    (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
      (ω : V →ₗ[K] V →ₗ[K] K),
      (∀ v : V, (∀ w : V, ω w v = 0) → v = 0) →
      ∀ W : Submodule K V, (∀ u ∈ W, ∀ v ∈ W, ω u v = 0) →
        2 * Module.finrank K W ≤ Module.finrank K V) ∧
    (∀ (K : Type) [CommRing K],
      (J4 K).transpose = -J4 K ∧
      J4 K * J4 K = -1 ∧
      (J4 K).det = 1 ∧
      (∀ u v : Fin 4 → K, u 2 = 0 → u 3 = 0 → v 2 = 0 → v 3 = 0 →
        dotProduct u ((J4 K).mulVec v) = 0)) ∧
    (∀ (g : ℕ), 2 * g + 1 = 5 → g = 2 ∧ 2 * g = 4) := by
  sorry

end OMA.S_mo_383475
