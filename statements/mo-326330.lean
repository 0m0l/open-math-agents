import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Minimal Embedding for Flag Varieties

For the complex partial flag varieties `F(ℂ⁴, 1, 2)` and `F(ℂ⁴, 1, 3)` parametrizing nested
linear subspaces `V₁ ⊆ Vₖ ⊆ ℂ⁴` with `dim V₁ = 1` and `dim Vₖ = k` (`k = 2, 3`), equipped with
their projective variety structure inside `G(1, 4) × G(k, 4)` via homogeneous and Plücker
coordinates, Ageu Barbosa asks whether `ℙ⁸` is the minimal complex projective space into which
`F(ℂ⁴, 1, 2)` admits a closed algebraic embedding, and whether `ℙ⁶` is the minimal complex
projective space into which `F(ℂ⁴, 1, 3)` admits a closed algebraic embedding.

Source: https://mathoverflow.net/questions/326330
-/

namespace OMA.S_mo_326330

/-- The complex partial flag variety `F(ℂ⁴, 1, k)` of nested subspaces `V₁ ⊆ Vₖ ⊆ ℂ⁴` with
`dim_ℂ V₁ = 1` and `dim_ℂ Vₖ = k`. -/
def PartialFlag (k : ℕ) : Type :=
  {F : Submodule ℂ (Fin 4 → ℂ) × Submodule ℂ (Fin 4 → ℂ) //
    Module.finrank ℂ F.1 = 1 ∧ Module.finrank ℂ F.2 = k ∧ F.1 ≤ F.2}

/-- Complex projective `N`-space `ℙ^N(ℂ)`. -/
abbrev ProjSpace (N : ℕ) : Type :=
  Projectivization ℂ (Fin (N + 1) → ℂ)

/-- Strictly increasing `k`-tuples in `Fin 4`, indexing the Plücker coordinates of `G(k, 4)`. -/
def PluckerIdx (k : ℕ) : Type :=
  {σ : Fin k → Fin 4 // StrictMono σ}

/-- The Plücker coordinate vector of a `k`-tuple of vectors in `ℂ⁴`. -/
noncomputable def pluckerCoords {k : ℕ} (b : Fin k → Fin 4 → ℂ) (σ : PluckerIdx k) : ℂ :=
  Matrix.det (Matrix.of fun i j => b i (σ.1 j))

/-- Bihomogeneous coordinates `(v, p)` representing a flag `x = (V₁, Vₖ)` in `G(1, 4) × G(k, 4)`. -/
def IsFlagRep {k : ℕ} (x : PartialFlag k) (v : Fin 4 → ℂ) (p : PluckerIdx k → ℂ) : Prop :=
  v ≠ 0 ∧ Submodule.span ℂ {v} = x.1.1 ∧
    ∃ b : Fin k → Fin 4 → ℂ,
      LinearIndependent ℂ b ∧ Submodule.span ℂ (Set.range b) = x.1.2 ∧ p = pluckerCoords b

/-- A polynomial in `(v, p)` is bihomogeneous of bidegree `(d₁, d₂)`. -/
def IsBihomogeneous {k : ℕ} (P : MvPolynomial (Fin 4 ⊕ PluckerIdx k) ℂ) (d₁ d₂ : ℕ) : Prop :=
  ∀ (c₁ c₂ : ℂ) (v : Fin 4 → ℂ) (p : PluckerIdx k → ℂ),
    MvPolynomial.eval (Sum.elim (c₁ • v) (c₂ • p)) P =
      c₁ ^ d₁ * c₂ ^ d₂ * MvPolynomial.eval (Sum.elim v p) P

/-- A morphism of complex projective varieties `F(ℂ⁴, 1, k) → ℙ^N(ℂ)`, given locally by tuples of
bihomogeneous polynomials of common bidegree. -/
def IsRegularMorphism {k N : ℕ} (f : PartialFlag k → ProjSpace N) : Prop :=
  ∀ x : PartialFlag k,
    ∃ (d₁ d₂ : ℕ) (P : Fin (N + 1) → MvPolynomial (Fin 4 ⊕ PluckerIdx k) ℂ),
      (∀ j, IsBihomogeneous (P j) d₁ d₂) ∧
      (∃ v₀ p₀, IsFlagRep x v₀ p₀ ∧
        (fun j => MvPolynomial.eval (Sum.elim v₀ p₀) (P j)) ≠ 0) ∧
      ∀ (y : PartialFlag k) (v : Fin 4 → ℂ) (p : PluckerIdx k → ℂ),
        IsFlagRep y v p →
        ∀ hw : (fun j => MvPolynomial.eval (Sum.elim v p) (P j)) ≠ 0,
          f y = Projectivization.mk ℂ (fun j => MvPolynomial.eval (Sum.elim v p) (P j)) hw

/-- Normalized inhomogeneous coordinates on the standard affine open `{w_{j₀} ≠ 0} ⊆ ℙ^N(ℂ)`. -/
noncomputable def affineCoords {N : ℕ} (j₀ : Fin (N + 1)) (q : ProjSpace N) : Fin (N + 1) → ℂ :=
  (q.rep j₀)⁻¹ • q.rep

/-- Unramifiedness (injectivity of the differential on tangent spaces `𝔤𝔩₄(ℂ) / 𝔭_x → T_{f(x)} ℙ^N`)
at every point of `F(ℂ⁴, 1, k)`. -/
def IsUnramified {k N : ℕ} (f : PartialFlag k → ProjSpace N) : Prop :=
  ∀ (x : PartialFlag k) (A : Matrix (Fin 4) (Fin 4) ℂ) (γ : ℂ → PartialFlag k),
    (∀ᶠ t in nhds (0 : ℂ),
      (γ t).1.1 = Submodule.map (Matrix.mulVecLin (1 + t • A)) x.1.1 ∧
      (γ t).1.2 = Submodule.map (Matrix.mulVecLin (1 + t • A)) x.1.2) →
    (∀ j₀ : Fin (N + 1), (f x).rep j₀ ≠ 0 →
      ∀ j : Fin (N + 1), deriv (fun t : ℂ => affineCoords j₀ (f (γ t)) j) 0 = 0) →
    (∀ v ∈ x.1.1, A.mulVec v ∈ x.1.1) ∧ (∀ v ∈ x.1.2, A.mulVec v ∈ x.1.2)

/-- A closed algebraic embedding (closed immersion) of `F(ℂ⁴, 1, k)` into `ℙ^N(ℂ)`. -/
def IsProjectiveEmbedding {k N : ℕ} (f : PartialFlag k → ProjSpace N) : Prop :=
  IsRegularMorphism f ∧ Function.Injective f ∧ IsUnramified f

/-- Existence of a closed algebraic embedding of `F(ℂ⁴, 1, k)` into `ℙ^N(ℂ)`. -/
def HasProjectiveEmbedding (k N : ℕ) : Prop :=
  ∃ f : PartialFlag k → ProjSpace N, IsProjectiveEmbedding f

/-- Is `ℙ⁸` the minimal projective space into which `F(ℂ⁴, 1, 2)` embeds, or is `ℙ⁶` the minimal
projective space into which `F(ℂ⁴, 1, 3)` embeds? -/
theorem main :
    IsLeast {N : ℕ | HasProjectiveEmbedding 2 N} 8 ∨
      IsLeast {N : ℕ | HasProjectiveEmbedding 3 N} 6 := by
  sorry

end OMA.S_mo_326330
