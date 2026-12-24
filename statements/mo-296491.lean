import Mathlib

/-!
# Whitehead's universal quadratic function functor Gamma

Source: https://mathoverflow.net/questions/296491
Question body (background on J. H. C. Whitehead's 1950 universal quadratic function functor
`Gamma(A)` satisfying `Gamma_3(K) ~= Gamma(pi_2(K))` and asking about universal properties
and structure of the higher `Gamma_n(K)`).

Conventions mapped to Mathlib:
- A map `q : A -> B` between abelian groups is quadratic (`IsQuad`) if `q (-a) = q a` for all
  `a : A` and the associated symmetric bracket `b(x, y) = q (x + y) - q x - q y` is additive in
  the first variable (hence biadditive by symmetry).
- We formalize the universal quadratic group `Gamma(A)` (in `Type`) via its universal property
  `(G ->+ B) ~= { q : A -> B // IsQuad q }` for all abelian groups `B : Type`, and state:
  (1) Existence of a universal pair `(G, gamma)` for every `A : Type`, and uniqueness up to
      unique `AddEquiv` compatible with `gamma`.
  (2) Fundamental identities for every quadratic map `q : A -> B`: `q 0 = 0`,
      `q (n • a) = (n * n) • q a` for all `n : Z`, and `q (a + a) - q a - q a = 2 • q a`.
  (3) Whitehead's natural homomorphisms `s : G ->+ A ⊗[Z] A` (`gamma a |-> a ⊗ a`) and
      `w : A ⊗[Z] A ->+ G` (`a ⊗ b |-> gamma (a + b) - gamma a - gamma b`), satisfying
      `w (s g) = 2 • g` and `s (w (a ⊗ b)) = a ⊗ b + b ⊗ a`.
  (4) Product decomposition `Gamma(A x B) ~=+ Gamma(A) x Gamma(B) x (A ⊗[Z] B)` taking
      `gamma (a, b) |-> (gammaA a, gammaB b, a ⊗ b)`.
  (5) Explicit computations: `Gamma(Z) ~=+ Z` (`gamma n |-> n * n`), and
      `Gamma(ZMod 2) ~=+ ZMod 4` (`gamma 0 |-> 0`, `gamma 1 |-> 1`), together with
      non-injectivity of `s : Gamma(ZMod 2) ->+ ZMod 2 ⊗[Z] ZMod 2`.

Not formalized: the homotopy groups `Gamma_n(K)` for `n >= 4`, the CW-complex identification
`Gamma_3(K) ~= Gamma(pi_2(K))`, crossed complexes, or Scherer's exponent theorems mentioned in
comment [1].

Credit: @yhay81
-/

namespace OMA.S_mo_296491

open TensorProduct

theorem main :
    (∀ (A : Type) [AddCommGroup A],
      (∃ (G : Type) (_ : AddCommGroup G) (γ : A → G),
        (∀ a : A, γ (-a) = γ a) ∧
        (∀ a₁ a₂ b : A,
          γ (a₁ + a₂ + b) - γ (a₁ + a₂) - γ b =
            (γ (a₁ + b) - γ a₁ - γ b) + (γ (a₂ + b) - γ a₂ - γ b)) ∧
        ∀ (B : Type) [AddCommGroup B] (q : A → B),
          (∀ a : A, q (-a) = q a) →
          (∀ a₁ a₂ b : A,
            q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
              (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b)) →
          ∃! f : G →+ B, ∀ a : A, f (γ a) = q a) ∧
      (∀ (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂] (γ₁ : A → G₁) (γ₂ : A → G₂),
        ((∀ a : A, γ₁ (-a) = γ₁ a) ∧
         (∀ a₁ a₂ b : A,
           γ₁ (a₁ + a₂ + b) - γ₁ (a₁ + a₂) - γ₁ b =
             (γ₁ (a₁ + b) - γ₁ a₁ - γ₁ b) + (γ₁ (a₂ + b) - γ₁ a₂ - γ₁ b)) ∧
         ∀ (B : Type) [AddCommGroup B] (q : A → B),
           (∀ a : A, q (-a) = q a) →
           (∀ a₁ a₂ b : A,
             q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
               (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b)) →
           ∃! f : G₁ →+ B, ∀ a : A, f (γ₁ a) = q a) →
        ((∀ a : A, γ₂ (-a) = γ₂ a) ∧
         (∀ a₁ a₂ b : A,
           γ₂ (a₁ + a₂ + b) - γ₂ (a₁ + a₂) - γ₂ b =
             (γ₂ (a₁ + b) - γ₂ a₁ - γ₂ b) + (γ₂ (a₂ + b) - γ₂ a₂ - γ₂ b)) ∧
         ∀ (B : Type) [AddCommGroup B] (q : A → B),
           (∀ a : A, q (-a) = q a) →
           (∀ a₁ a₂ b : A,
             q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
               (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b)) →
           ∃! f : G₂ →+ B, ∀ a : A, f (γ₂ a) = q a) →
        ∃! e : G₁ ≃+ G₂, ∀ a : A, e (γ₁ a) = γ₂ a)) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (q : A → B),
      (∀ a : A, q (-a) = q a) →
      (∀ a₁ a₂ b : A,
        q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
          (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b)) →
      q 0 = 0 ∧
      (∀ a : A, q (a + a) - q a - q a = (2 : ℤ) • q a) ∧
      ∀ (n : ℤ) (a : A), q (n • a) = (n * n) • q a) ∧
    (∀ (A G : Type) [AddCommGroup A] [AddCommGroup G] (γ : A → G),
      (∀ a : A, γ (-a) = γ a) →
      (∀ a₁ a₂ b : A,
        γ (a₁ + a₂ + b) - γ (a₁ + a₂) - γ b =
          (γ (a₁ + b) - γ a₁ - γ b) + (γ (a₂ + b) - γ a₂ - γ b)) →
      (∀ (B : Type) [AddCommGroup B] (q : A → B),
        (∀ a : A, q (-a) = q a) →
        (∀ a₁ a₂ b : A,
          q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
            (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b)) →
        ∃! f : G →+ B, ∀ a : A, f (γ a) = q a) →
      ∃ (s : G →+ A ⊗[ℤ] A) (w : A ⊗[ℤ] A →+ G),
        (∀ a : A, s (γ a) = a ⊗ₜ[ℤ] a) ∧
        (∀ a b : A, w (a ⊗ₜ[ℤ] b) = γ (a + b) - γ a - γ b) ∧
        (∀ g : G, w (s g) = (2 : ℤ) • g) ∧
        (∀ a b : A, s (w (a ⊗ₜ[ℤ] b)) = a ⊗ₜ[ℤ] b + b ⊗ₜ[ℤ] a)) ∧
    (∀ (A B GA GB GAB : Type) [AddCommGroup A] [AddCommGroup B]
       [AddCommGroup GA] [AddCommGroup GB] [AddCommGroup GAB]
       (γA : A → GA) (γB : B → GB) (γAB : A × B → GAB),
      (∀ a : A, γA (-a) = γA a) →
      (∀ a₁ a₂ a₃ : A,
        γA (a₁ + a₂ + a₃) - γA (a₁ + a₂) - γA a₃ =
          (γA (a₁ + a₃) - γA a₁ - γA a₃) + (γA (a₂ + a₃) - γA a₂ - γA a₃)) →
      (∀ (C : Type) [AddCommGroup C] (q : A → C),
        (∀ a : A, q (-a) = q a) →
        (∀ a₁ a₂ a₃ : A,
          q (a₁ + a₂ + a₃) - q (a₁ + a₂) - q a₃ =
            (q (a₁ + a₃) - q a₁ - q a₃) + (q (a₂ + a₃) - q a₂ - q a₃)) →
        ∃! f : GA →+ C, ∀ a : A, f (γA a) = q a) →
      (∀ b : B, γB (-b) = γB b) →
      (∀ b₁ b₂ b₃ : B,
        γB (b₁ + b₂ + b₃) - γB (b₁ + b₂) - γB b₃ =
          (γB (b₁ + b₃) - γB b₁ - γB b₃) + (γB (b₂ + b₃) - γB b₂ - γB b₃)) →
      (∀ (C : Type) [AddCommGroup C] (q : B → C),
        (∀ b : B, q (-b) = q b) →
        (∀ b₁ b₂ b₃ : B,
          q (b₁ + b₂ + b₃) - q (b₁ + b₂) - q b₃ =
            (q (b₁ + b₃) - q b₁ - q b₃) + (q (b₂ + b₃) - q b₂ - q b₃)) →
        ∃! f : GB →+ C, ∀ b : B, f (γB b) = q b) →
      (∀ p : A × B, γAB (-p) = γAB p) →
      (∀ p₁ p₂ p₃ : A × B,
        γAB (p₁ + p₂ + p₃) - γAB (p₁ + p₂) - γAB p₃ =
          (γAB (p₁ + p₃) - γAB p₁ - γAB p₃) + (γAB (p₂ + p₃) - γAB p₂ - γAB p₃)) →
      (∀ (C : Type) [AddCommGroup C] (q : A × B → C),
        (∀ p : A × B, q (-p) = q p) →
        (∀ p₁ p₂ p₃ : A × B,
          q (p₁ + p₂ + p₃) - q (p₁ + p₂) - q p₃ =
            (q (p₁ + p₃) - q p₁ - q p₃) + (q (p₂ + p₃) - q p₂ - q p₃)) →
        ∃! f : GAB →+ C, ∀ p : A × B, f (γAB p) = q p) →
      ∃ e : GAB ≃+ GA × GB × (A ⊗[ℤ] B),
        ∀ a b, e (γAB (a, b)) = (γA a, γB b, a ⊗ₜ[ℤ] b)) ∧
    (∀ (GZ : Type) [AddCommGroup GZ] (γZ : ℤ → GZ),
      (∀ a : ℤ, γZ (-a) = γZ a) →
      (∀ a₁ a₂ b : ℤ,
        γZ (a₁ + a₂ + b) - γZ (a₁ + a₂) - γZ b =
          (γZ (a₁ + b) - γZ a₁ - γZ b) + (γZ (a₂ + b) - γZ a₂ - γZ b)) →
      (∀ (B : Type) [AddCommGroup B] (q : ℤ → B),
        (∀ a : ℤ, q (-a) = q a) →
        (∀ a₁ a₂ b : ℤ,
          q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
            (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b)) →
        ∃! f : GZ →+ B, ∀ a : ℤ, f (γZ a) = q a) →
      ∃ e : GZ ≃+ ℤ, ∀ n : ℤ, e (γZ n) = n * n) ∧
    (∀ (G2 : Type) [AddCommGroup G2] (γ2 : ZMod 2 → G2),
      (∀ a : ZMod 2, γ2 (-a) = γ2 a) →
      (∀ a₁ a₂ b : ZMod 2,
        γ2 (a₁ + a₂ + b) - γ2 (a₁ + a₂) - γ2 b =
          (γ2 (a₁ + b) - γ2 a₁ - γ2 b) + (γ2 (a₂ + b) - γ2 a₂ - γ2 b)) →
      (∀ (B : Type) [AddCommGroup B] (q : ZMod 2 → B),
        (∀ a : ZMod 2, q (-a) = q a) →
        (∀ a₁ a₂ b : ZMod 2,
          q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
            (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b)) →
        ∃! f : G2 →+ B, ∀ a : ZMod 2, f (γ2 a) = q a) →
      (∃ e : G2 ≃+ ZMod 4, e (γ2 0) = 0 ∧ e (γ2 1) = 1) ∧
      ∀ s : G2 →+ ZMod 2 ⊗[ℤ] ZMod 2,
        (∀ a : ZMod 2, s (γ2 a) = a ⊗ₜ[ℤ] a) → ¬ Function.Injective s) := by sorry

end OMA.S_mo_296491
