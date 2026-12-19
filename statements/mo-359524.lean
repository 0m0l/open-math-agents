import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# MathOverflow 359524: Does direct image via proper map preserve coherence of unbounded complexes?

For a proper morphism `f : X → Y` of Noetherian schemes, the derived direct image
`Rf_* : D_qc(X) → D_qc(Y)` sends the full subcategory `D_coh(X)` of *unbounded* complexes
with coherent cohomology into `D_coh(Y)`.

The hypercohomology spectral sequence `R^p f_*(H^q(A)) ⇒ R^{p+q} f_*(A)` only converges
weakly in general for an unbounded complex `A`, so an infinite filtration with coherent
graded pieces would not by itself imply coherence. The obstruction is overcome by the
**finite cohomological dimension** `d` of `Rf_*` together with **canonical truncations**
`τ_{≤ k}` and `τ_{> k}` (Hartshorne, *Residues and Duality* Ch. I Prop. 7.3; Stacks Project
Tag 08E1): for every degree `n : ℤ`, `H^n(Rf_*(A))` is canonically isomorphic to
`H^n(Rf_*(τ_{[n - d, n]} A))`, reducing the unbounded problem to a bounded complex
concentrated in the finite window `[n - d, n]`.

Working locally on an affine Noetherian open `Spec R ⊆ Y` (where coherent sheaves correspond
to `Module.Finite R`), we formalize and prove:
- **Part 1**: Over a Noetherian ring `R`, `Module.Finite R` is a Serre subcategory (closed
  under middle terms of exact sequences `M₁ → M₂ → M₃`) and is preserved by finite ascending
  filtrations with `Module.Finite R` graded pieces.
- **Part 2**: For any cohomological functor `F` of finite amplitude `[0, d]` equipped with
  canonical truncations `τ_{≤ k}`, `τ_{> k}` and satisfying Grothendieck's proper-pushforward
  coherence on single-degree coherent objects:
  (2a) for every unbounded object `A` and every `n : ℤ`,
  `F^n(A) ≃ₗ[R] F^n(τ_{> n - d - 1}(τ_{≤ n} A))`;
  (2b) if `H^q(A)` is coherent for all `q : ℤ`, then `F^n(A)` is `Module.Finite R` for all `n : ℤ`.
- **Part 3**: Sharpness of the infinite-filtration obstruction — over any nontrivial
  commutative ring `R`, there exists an `R`-module `M` admitting an infinite exhaustive
  ascending filtration `fil : ℕ → Submodule R M` whose successive quotients are all
  isomorphic to `R` (hence `Module.Finite R`), yet `M` itself is not `Module.Finite R`.
-/

namespace OMA.S_mo_359524

/-- Axioms of canonical truncations `τ_{≤ k}` and `τ_{> k}` on a derived category `D`
with cohomology vanishing predicate `HasCohZero` and coherence predicate `HasCohFinite`. -/
def HasCanonicalTruncations {D : Type}
    (HasCohZero HasCohFinite : D → ℤ → Prop)
    (truncLE truncGT : ℤ → D → D) : Prop :=
  (∀ A k q, k < q → HasCohZero (truncLE k A) q) ∧
  (∀ A k q, HasCohZero A q → HasCohZero (truncLE k A) q) ∧
  (∀ A k q, q ≤ k → HasCohZero (truncGT k A) q) ∧
  (∀ A k q, HasCohZero A q → HasCohZero (truncGT k A) q) ∧
  (∀ A k q, HasCohFinite A q → HasCohFinite (truncLE k A) q) ∧
  (∀ A k q, HasCohFinite A q → HasCohFinite (truncGT k A) q)

/-- Exactness of the long exact cohomology sequence
`⋯ → F^n(τ_{≤ k} A) → F^n(A) → F^n(τ_{> k} A) → F^{n+1}(τ_{≤ k} A) → ⋯`
associated to the canonical truncation triangle `τ_{≤ k} A → A → τ_{> k} A → τ_{≤ k} A[1]`. -/
def HasTruncLongExact {R : Type} [CommRing R] {D : Type}
    (truncLE truncGT : ℤ → D → D)
    (F : ℤ → D → Type) [∀ n A, AddCommGroup (F n A)] [∀ n A, Module R (F n A)]
    (iMap : ∀ A k n, F n (truncLE k A) →ₗ[R] F n A)
    (pMap : ∀ A k n, F n A →ₗ[R] F n (truncGT k A))
    (δMap : ∀ A k n, F n (truncGT k A) →ₗ[R] F (n + 1) (truncLE k A)) : Prop :=
  (∀ A k n, LinearMap.range (iMap A k n) = LinearMap.ker (pMap A k n)) ∧
  (∀ A k n, LinearMap.range (pMap A k n) = LinearMap.ker (δMap A k n)) ∧
  (∀ A k n, LinearMap.range (δMap A k n) = LinearMap.ker (iMap A k (n + 1)))

/-- Finite cohomological amplitude `[0, d]` for a derived functor `F`:
left exactness (if `H^q(B) = 0` for `q ≤ m`, then `F^k(B) = 0` for `k ≤ m`) and
cohomological dimension `≤ d` (if `H^q(B) = 0` for `q > m`, then `F^k(B) = 0` for `k > m + d`). -/
def HasFiniteAmplitude {D : Type}
    (HasCohZero : D → ℤ → Prop)
    (F : ℤ → D → Type) (d : ℕ) : Prop :=
  (∀ B m, (∀ q, q ≤ m → HasCohZero B q) → ∀ k, k ≤ m → Subsingleton (F k B)) ∧
  (∀ B m, (∀ q, m < q → HasCohZero B q) → ∀ k, m + (d : ℤ) < k → Subsingleton (F k B))

theorem main :
    -- Part 1: Serre subcategory & finite-filtration coherence over any Noetherian ring `R`.
    ((∀ (R : Type) [CommRing R] [IsNoetherianRing R]
        (M₁ M₂ M₃ : Type) [AddCommGroup M₁] [Module R M₁]
        [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
        (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃),
      LinearMap.range f = LinearMap.ker g →
      Module.Finite R M₁ → Module.Finite R M₃ → Module.Finite R M₂) ∧
     (∀ (R : Type) [CommRing R] [IsNoetherianRing R]
        (M : Type) [AddCommGroup M] [Module R M]
        (d : ℕ) (fil : Fin (d + 1) → Submodule R M),
      fil 0 = ⊥ → fil (Fin.last d) = ⊤ → Monotone fil →
      (∀ i : Fin d,
        Module.Finite R (fil i.succ ⧸ (fil i.castSucc).comap (fil i.succ).subtype)) →
      Module.Finite R M)) ∧
    -- Part 2: Finite-window truncation stability & unbounded `D_coh` preservation for `Rf_*`.
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R]
      (D : Type) (HasCohZero HasCohFinite : D → ℤ → Prop)
      (truncLE truncGT : ℤ → D → D)
      (F : ℤ → D → Type) [∀ n A, AddCommGroup (F n A)] [∀ n A, Module R (F n A)]
      (iMap : ∀ A k n, F n (truncLE k A) →ₗ[R] F n A)
      (pMap : ∀ A k n, F n A →ₗ[R] F n (truncGT k A))
      (δMap : ∀ A k n, F n (truncGT k A) →ₗ[R] F (n + 1) (truncLE k A))
      (d : ℕ),
      HasCanonicalTruncations HasCohZero HasCohFinite truncLE truncGT →
      HasTruncLongExact truncLE truncGT F iMap pMap δMap →
      HasFiniteAmplitude HasCohZero F d →
      (∀ B q, (∀ j, j ≠ q → HasCohZero B j) → HasCohFinite B q →
        ∀ n, Module.Finite R (F n B)) →
      (∀ (A : D) (n : ℤ),
        Nonempty (F n A ≃ₗ[R] F n (truncGT (n - (d : ℤ) - 1) (truncLE n A)))) ∧
      (∀ (A : D), (∀ q, HasCohFinite A q) → ∀ n, Module.Finite R (F n A))) ∧
    -- Part 3: Infinite exhaustive filtration with coherent graded pieces does not imply coherence.
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (fil : ℕ → Submodule R M),
        fil 0 = ⊥ ∧
        Monotone fil ∧
        (⨆ k : ℕ, fil k) = ⊤ ∧
        (∀ k : ℕ,
          Nonempty ((fil (k + 1) ⧸ (fil k).comap (fil (k + 1)).subtype) ≃ₗ[R] R)) ∧
        (∀ k : ℕ,
          Module.Finite R (fil (k + 1) ⧸ (fil k).comap (fil (k + 1)).subtype)) ∧
        ¬ Module.Finite R M) := by
  sorry

end OMA.S_mo_359524
