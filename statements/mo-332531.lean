import Mathlib

/-!
# Cartan determinants of minimal Auslander-Gorenstein algebras

Source: https://mathoverflow.net/questions/332531

**Question.** Iyama and Solberg introduced minimal Auslander-Gorenstein algebras as the algebras
whose dominant dimension is finite, at least `2`, and equal to the Gorenstein dimension; those of
finite global dimension are exactly the higher Auslander algebras.
1. If a minimal Auslander-Gorenstein algebra has infinite global dimension, is its Cartan
   determinant different from `1`?
2. If a minimal Auslander-Gorenstein algebra has finite global dimension, is its Cartan
   determinant equal to `1`?

The post has no answer; the same equivalence is posed again as Question 2.2 of R. Marczinzik and
D. Owens, Cluster tilting modules for local algebras (arXiv:2505.12915, 2025), phrased for
endomorphism rings of precluster tilting modules. `main` states the positive answer to both
parts at once: a minimal Auslander-Gorenstein algebra has finite global dimension if and only if
its Cartan determinant is `1`. A disproof is a single minimal Auslander-Gorenstein algebra
violating the equivalence.

Formalization.
* Algebras are finite dimensional over a field `K` and basic and split (quiver algebras `KQ/I`
  with admissible `I`, the setting of the post), so that the Cartan matrix is
  `(dim_K eᵢ A eⱼ)ᵢⱼ` for a complete set `e₁, …, e_r` of primitive orthogonal idempotents.
  `IsSplitBasicSystem K A e` says that `e` is a complete family of nonzero orthogonal idempotents
  whose classes span `A / rad A`; this holds exactly when `A / rad A ≅ K^r` with the `eᵢ` lifting
  the coordinate idempotents, i.e. `A` is basic and split and the `eᵢ` are a complete set of
  primitive orthogonal idempotents. All the notions involved are Morita invariant, so over an
  algebraically closed field this covers every finite dimensional algebra.
* Modules are left modules in `ModuleCat.{0} A`; `Ext` is `CategoryTheory.Abelian.Ext`.
* `DomDimGE A n`: there is an exact sequence `0 → A → I₀ → ⋯ → I_{n-1}` of `A`-modules with every
  `Iⱼ` projective and injective. This is equivalent to the first `n` terms of the minimal
  injective coresolution of `A` being projective (the minimal coresolution is a direct summand of
  any coresolution).
* `InjDimLE A m`: `Ext^{m+1}(X, A) = 0` for every module `X`, i.e. `id(A) ≤ m`. The Gorenstein
  dimension is the injective dimension of the regular module; by Iyama and Solberg the minimal
  Auslander-Gorenstein condition is left-right symmetric, so left modules suffice.
* `MinimalAuslanderGorenstein A`: for some `d ≥ 2` the dominant dimension of `A` is exactly `d`
  and the injective dimension of `A` is exactly `d`.
* `FiniteGlobalDim A`: `Ext^{n+1}` vanishes identically for some `n`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_332531

open CategoryTheory

/-- `e` is a complete family of nonzero orthogonal idempotents whose classes span `A / rad A`
over `K`: `A` is basic and split and `e` is a complete set of primitive orthogonal idempotents. -/
def IsSplitBasicSystem (K A : Type) [Field K] [Ring A] [Algebra K A] {r : ℕ} (e : Fin r → A) :
    Prop :=
  CompleteOrthogonalIdempotents e ∧ (∀ i, e i ≠ 0) ∧
    ∀ a : A, ∃ c : Fin r → K, a - ∑ i, c i • e i ∈ Ring.jacobson A

/-- The Cartan determinant `det (dim_K eᵢ A eⱼ)ᵢⱼ`. -/
noncomputable def cartanDet (K A : Type) [Field K] [Ring A] [Algebra K A] {r : ℕ}
    (e : Fin r → A) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin r =>
    (Module.finrank K (LinearMap.range ((LinearMap.mulLeft K (e i)).comp
      (LinearMap.mulRight K (e j)))) : ℤ))

/-- The dominant dimension of `A` is at least `n`: there is an exact sequence
`0 → A → I₀ → ⋯ → I_{n-1}` with every `Iⱼ` projective and injective. -/
def DomDimGE (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∃ (I : ℕ → ModuleCat.{0} A) (d : ∀ j : ℕ, I j →ₗ[A] I (j + 1)) (ι : A →ₗ[A] I 0),
    Function.Injective ι ∧ (2 ≤ n → Function.Exact ι (d 0)) ∧
      (∀ j : ℕ, j + 3 ≤ n → Function.Exact (d j) (d (j + 1))) ∧
      ∀ j : ℕ, j < n → Module.Projective A (I j) ∧ Module.Injective A (I j)

/-- The injective dimension of the regular module `A` is at most `m`. -/
def InjDimLE (A : Type) [Ring A] (m : ℕ) : Prop :=
  ∀ X : ModuleCat.{0} A, Subsingleton (Abelian.Ext.{0} X (ModuleCat.of A A) (m + 1))

/-- Minimal Auslander-Gorenstein: the dominant dimension is finite, at least `2`, and equal to the
Gorenstein dimension (the injective dimension of `A`). -/
def MinimalAuslanderGorenstein (A : Type) [Ring A] : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ DomDimGE A d ∧ ¬ DomDimGE A (d + 1) ∧ InjDimLE A d ∧ ¬ InjDimLE A (d - 1)

/-- `A` has finite (left) global dimension: `Ext^{n+1}` vanishes identically for some `n`. -/
def FiniteGlobalDim (A : Type) [Ring A] : Prop :=
  ∃ n : ℕ, ∀ M N : ModuleCat.{0} A, Subsingleton (Abelian.Ext.{0} M N (n + 1))

/-- A basic split minimal Auslander-Gorenstein algebra has finite global dimension if and only if
its Cartan determinant is `1`. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (r : ℕ)
      (e : Fin r → A), IsSplitBasicSystem K A e → MinimalAuslanderGorenstein A →
        (FiniteGlobalDim A ↔ cartanDet K A e = 1) := by
  sorry

end OMA.S_mo_332531
