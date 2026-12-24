import Mathlib

/-!
# Diagram Chase for a Variant of the Cayley Trick on Chow Groups

Source: https://arxiv.org/abs/2012.06207
Robert Laterveer, *On the Chow groups of Pl\"ucker hypersurfaces in Grassmannians*,
Section 2, Proposition `variant` (and its proof via Bloch's higher Chow groups and the
projective bundle formula).

What is stated:
Over any commutative ring `R`, suppose we have a commutative diagram of `R`-modules with
exact rows:
```
  A₁ --α₁--> B₁ --β₁--> C₁ --γ₁--> D₁ → 0
  |fA        |φT        |φ         |fD
  A₂ --α₂--> B₂ --β₂--> C₂ --γ₂--> D₂ → 0
```
where `fA` and `fD` are bijective, `γ₁` and `γ₂` are surjective, and `φT` is surjective
with kernel `K := LinearMap.ker φT` (modeling the localization sequences of `Y_T ↪ Y` and
`T ↪ X` under the projective bundle maps `Φ = ∑_{j=0}^n p_* (h^j ∩ -)` and
`Φ_T = ∑_{j=0}^n p_* (h|_{Y_T}^j ∩ -)`). We state:
1. (General Cayley-trick diagram chase.) The induced sequence
   `K --(β₁ ∘ K.subtype)--> C₁ --φ--> C₂ → 0`
   is exact: `LinearMap.range (β₁.comp K.subtype) = LinearMap.ker φ` and
   `Function.Surjective φ`.
2. (Projective-bundle splitting, `n ≤ m`.) For any family of `R`-modules `G : ℕ → Type`,
   let `projLow : (∀ j : Fin (m + 1), G j) →ₗ[R] (∀ j : Fin (n + 1), G j)` be the
   projection onto indices `j ≤ n`. Then `projLow` is surjective, and `LinearMap.ker projLow`
   is `R`-linearly equivalent to `∀ j : Fin (m - n), G (n + 1 + j)` (corresponding to
   `⨁_{j=n+1}^m A_{i-j}(T)`). Combining (1) and (2) gives an exact sequence
   `(∀ j : Fin (m - n), G (n + 1 + j)) →ₗ[R] C₁ →ₗ[R] C₂ → 0`
   (the exact algebraic content of Proposition `variant`).
3. (Special case `m = n`.) When `φT` is bijective (`m = n`), `φ : C₁ →ₗ[R] C₂` is an
   isomorphism (the five-lemma / projective bundle formula consistency check).

Not stated:
- Construction of Bloch's higher Chow groups `A_i(-, j)`, projective bundles, the cycle
  class / pullback / pushforward maps, and the commutativity of the localization diagram.
- The main geometric vanishing theorems for smooth Plücker hyperplane sections
  `Gr(k, n) ∩ H` (`main`, `main2`, `ghc`, `cor2`) and the spreading-out proposition `spread`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2012_06207

def MainClaim : Prop :=
  (∀ (R A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Type) [CommRing R]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁]
    [AddCommGroup C₁] [Module R C₁] [AddCommGroup D₁] [Module R D₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂]
    [AddCommGroup C₂] [Module R C₂] [AddCommGroup D₂] [Module R D₂]
    (α₁ : A₁ →ₗ[R] B₁) (β₁ : B₁ →ₗ[R] C₁) (γ₁ : C₁ →ₗ[R] D₁)
    (α₂ : A₂ →ₗ[R] B₂) (β₂ : B₂ →ₗ[R] C₂) (γ₂ : C₂ →ₗ[R] D₂)
    (fA : A₁ →ₗ[R] A₂) (φT : B₁ →ₗ[R] B₂) (φ : C₁ →ₗ[R] C₂) (fD : D₁ →ₗ[R] D₂),
    Function.Exact α₁ β₁ → Function.Exact β₁ γ₁ → Function.Surjective γ₁ →
    Function.Exact α₂ β₂ → Function.Exact β₂ γ₂ → Function.Surjective γ₂ →
    φT.comp α₁ = α₂.comp fA → φ.comp β₁ = β₂.comp φT → fD.comp γ₁ = γ₂.comp φ →
    Function.Bijective fA → Function.Bijective fD → Function.Surjective φT →
    Function.Exact (β₁.comp (LinearMap.ker φT).subtype) φ ∧ Function.Surjective φ) ∧
  (∀ (R : Type) [CommRing R] (n m : ℕ) (hnm : n ≤ m)
    (G : ℕ → Type) [∀ j, AddCommGroup (G j)] [∀ j, Module R (G j)]
    (A₁ C₁ D₁ A₂ C₂ D₂ : Type)
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup C₁] [Module R C₁]
    [AddCommGroup D₁] [Module R D₁] [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup C₂] [Module R C₂] [AddCommGroup D₂] [Module R D₂]
    (α₁ : A₁ →ₗ[R] (∀ j : Fin (m + 1), G j.1))
    (β₁ : (∀ j : Fin (m + 1), G j.1) →ₗ[R] C₁) (γ₁ : C₁ →ₗ[R] D₁)
    (α₂ : A₂ →ₗ[R] (∀ j : Fin (n + 1), G j.1))
    (β₂ : (∀ j : Fin (n + 1), G j.1) →ₗ[R] C₂) (γ₂ : C₂ →ₗ[R] D₂)
    (fA : A₁ →ₗ[R] A₂) (φ : C₁ →ₗ[R] C₂) (fD : D₁ →ₗ[R] D₂),
    let φT : (∀ j : Fin (m + 1), G j.1) →ₗ[R] (∀ j : Fin (n + 1), G j.1) :=
      { toFun := fun x j => x ⟨j.1, by omega⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    Function.Exact α₁ β₁ → Function.Exact β₁ γ₁ → Function.Surjective γ₁ →
    Function.Exact α₂ β₂ → Function.Exact β₂ γ₂ → Function.Surjective γ₂ →
    φT.comp α₁ = α₂.comp fA → φ.comp β₁ = β₂.comp φT → fD.comp γ₁ = γ₂.comp φ →
    Function.Bijective fA → Function.Bijective fD →
    Nonempty ((LinearMap.ker φT) ≃ₗ[R] (∀ j : Fin (m - n), G (n + 1 + j.1))) ∧
    (∃ ψ : (∀ j : Fin (m - n), G (n + 1 + j.1)) →ₗ[R] C₁,
      Function.Exact ψ φ ∧ Function.Surjective φ) ∧
    (m = n → Function.Bijective φ))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2012_06207
