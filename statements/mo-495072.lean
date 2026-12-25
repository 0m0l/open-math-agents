import Mathlib

/-!
# Hecke-Algebra Quotients, Self-Adjoint Poincaré Duality, and `R / Ann(M) ≃+* R / Ann(N)`

Source: https://mathoverflow.net/questions/495072 (question body on Scholze
Proposition V.2.6 comparing `𝕋_{K^S}(H^i(X_K, ℤ/p^m))` and
`𝕋_{K^S}(H^i_c(X_K, ℤ/p^m))`; comment `[0]` noting the Poincaré duality
pairing between degree `i` and degree `2d - i`).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[0]`:

1. **Exact identification of the Hecke image with `R ⧸ Ann_R(M)`:**
   for any commutative ring `R` and `R`-module `M`, the algebra homomorphism
   `act : R →+* Module.End R M` (`r ↦ (m ↦ r • m)`) has kernel
   `Module.annihilator R M` and induces a ring isomorphism
   **`R ⧸ Module.annihilator R M ≃+* act.range`**!
2. **Exact Poincaré-duality annihilator equality (`Ann_R(M) = Ann_R(N)`):**
   for any commutative ring `R`, any `R`-modules `M, N`, and any additive
   group `A` with a nondegenerate `R`-self-adjoint pairing `B : M →+ N →+ A`
   (`∀ r m n, B (r • m) n = B m (r • n)`,
    `∀ m, (∀ n, B m n = 0) → m = 0`,
    `∀ n, (∀ m, B m n = 0) → n = 0`),
   **`Module.annihilator R M = Module.annihilator R N`** — and hence
   **`Nonempty ((R ⧸ Module.annihilator R M) ≃+* (R ⧸ Module.annihilator R N))`**
   (matching the Hecke-algebra isomorphism between `H^i` and `H_c^{2d-i}`!!)!
3. **Exact torsion-module annihilator inclusion (`p^m • M = 0 ⇒ p^m ∈ Ann_R(M)`):**
   for `M` killed by `p ^ m` (modeling `H^i(X_K, ℤ/p^m)`), `(p ^ m : ℤ)` lies
   in `Module.annihilator ℤ M`!
4. **Poincaré-duality degree involution `i ↦ 2 * d - i` (comment `[0]`):**
   for all `d, i : ℕ` with `i ≤ 2 * d`, `2 * d - (2 * d - i) = i`,
   `(2 * d - i = i ↔ i = d)`, and `(i < d ↔ d < 2 * d - i)`!

What is not formalized: compactly supported étale cohomology of Siegel modular
varieties or Scholze's proof of Proposition V.2.6.

Credit: @yhay81
-/

namespace OMA.S_mo_495072

theorem main :
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M],
      let act : R →+* Module.End R M := Algebra.lsmul R R M |>.toRingHom;
      RingHom.ker act = Module.annihilator R M ∧
      Nonempty ((R ⧸ Module.annihilator R M) ≃+* act.range)) ∧
    (∀ (R M N A : Type) [CommRing R] [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] [AddCommGroup A]
      (B : M →+ N →+ A),
      (∀ (r : R) (m : M) (n : N), B (r • m) n = B m (r • n)) →
      (∀ m : M, (∀ n : N, B m n = 0) → m = 0) →
      (∀ n : N, (∀ m : M, B m n = 0) → n = 0) →
      Module.annihilator R M = Module.annihilator R N ∧
      Nonempty ((R ⧸ Module.annihilator R M) ≃+* (R ⧸ Module.annihilator R N))) ∧
    (∀ (M : Type) [AddCommGroup M] (p m : ℕ),
      (∀ x : M, p ^ m • x = 0) → ((p ^ m : ℕ) : ℤ) ∈ Module.annihilator ℤ M) ∧
    (∀ d i : ℕ, i ≤ 2 * d →
      2 * d - (2 * d - i) = i ∧ (2 * d - i = i ↔ i = d) ∧ (i < d ↔ d < 2 * d - i)) := by
  sorry

end OMA.S_mo_495072
