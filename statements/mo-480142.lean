import Mathlib

/-!
# Equivariant K-Theory Künneth Map: Free-Module Rank and Localization vs Torsion Loss

Source: https://mathoverflow.net/questions/480142 (question body asking whether
the canonical Künneth map `K_0^G(F) ⊗_{R(G)} K_0^G(F) → K_0^G(F × F)` is an
isomorphism over `R(G)` for a partial flag variety `F = G/P`; comments `[1]`
noting that both sides are free `R(G)`-modules of equal rank, the map becomes
an isomorphism after tensoring with `Frac(R(G))` by Atiyah-Bott localization,
yet localization can lose torsion / fail integral surjectivity).

This statement formalizes four exact commutative-algebra pillars directly from
the question and comments `[1]`:

1. **Equal-rank free-module Künneth dimension identity:**
   if `M` and `N` are free of finite rank `r` over a commutative ring `R`, then
   `M ⊗_R N` (modeled by `(Fin r → R)` and `(Fin r → Fin r → R)`) has exact
   rank `r ^ 2` (matching `rk(K_0^G(F) ⊗ K_0^G(F)) = rk(K_0^G(F × F))`).
2. **Injectivity descends from `Frac(R)` while surjectivity can fail:**
   for any integral domain `R` and any `R`-linear map `f : (Fin d → R) →ₗ[R] (Fin d → R)`
   whose determinant `det A ≠ 0` (equivalently, invertible over `K = FractionRing R`,
   modeling the Atiyah-Bott localization isomorphism!):
   - `f` is **automatically injective** over `R` (`∀ x, A *ᵥ x = 0 → x = 0`),
   - `f` is an **isomorphism over `K = FractionRing R`** (`IsUnit (A.map (algebraMap R K)).det`),
   - `f` is surjective over `R` **iff** `IsUnit A.det` (so any non-unit nonzero
     determinant gives an injective map that is a `Frac(R)`-isomorphism yet
     **NOT** an integral isomorphism — losing `R / (det A)` torsion!).
3. **Explicit integral failure witness (`A = !![1, 0; 0, 2]` over `ℤ`):**
   `A.det = 2 ≠ 0` (invertible over `ℚ`, injective over `ℤ`), yet `![0, 1]` is
   NOT in the image of `A *ᵥ ·` over `ℤ`!
4. **Tensor-product rank multiplicativity:**
   over any field `K`, for finite-dimensional `U, V`,
   `Module.finrank K (TensorProduct K U V) = Module.finrank K U * Module.finrank K V`.

What is not formalized: equivariant K-theory `K_0^G(G/P)`, Atiyah-Bott
localization, or Goresky-Kottwitz-MacPherson theory.

Credit: @yhay81
-/

namespace OMA.S_mo_480142

theorem main :
    (∀ (R : Type) [CommRing R] [IsDomain R] (d : ℕ) (A : Matrix (Fin d) (Fin d) R),
      A.det ≠ 0 →
      (∀ x : Fin d → R, A.mulVec x = 0 → x = 0) ∧
      IsUnit ((A.map (algebraMap R (FractionRing R))).det)) ∧
    (∀ (R : Type) [CommRing R] (d : ℕ) (A : Matrix (Fin d) (Fin d) R),
      Function.Surjective A.mulVec ↔ IsUnit A.det) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 2]
     A.det = 2 ∧ A.det ≠ 0 ∧ ¬ ∃ x : Fin 2 → ℤ, A.mulVec x = ![0, 1]) ∧
    (∀ (K U V : Type) [Field K] [AddCommGroup U] [Module K U]
        [AddCommGroup V] [Module K V] [Module.Finite K U] [Module.Finite K V],
      Module.finrank K (TensorProduct K U V) = Module.finrank K U * Module.finrank K V) := by
  sorry

end OMA.S_mo_480142
