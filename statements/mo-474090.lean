import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Topology.Maps.Proper.Basic

open scoped ContDiff Manifold

/-!
# MathOverflow 474090: Embeddings of symplectic singularities into smooth manifolds

Source: https://mathoverflow.net/questions/474090

Let `X` be a complex symplectic variety with terminal singularities of complex dimension `2n` and
let `σ ∈ H⁰(X^reg, Ω²_{X^reg})` be a holomorphic symplectic form on its regular locus. Given a
point `x ∈ X`, does there exist an open neighborhood `U` of `x` in `X` and a smooth complex
manifold `U'` carrying a holomorphic symplectic form `σ'` such that `U` embeds into `U'` as a
closed complex-analytic subvariety and the restriction of `σ'` to `U^reg` coincides with `σ`?

Formalization notes:
* Because the question is local around `x ∈ X` and every algebraic variety is covered by affine
  open charts, `X` is formulated as a normal irreducible affine complex variety `V(I) ⊆ ℂ^N` of
  Krull dimension `2n` (`I` prime, `ℂ[z₁, …, z_N] ⧸ I` integrally closed of `ringKrullDim` equal
  to `2n`), with regular locus `X^reg` given by the Jacobian criterion `dim_ℂ T_p X = 2n`.
* By Beauville's definition of symplectic singularities and the discrepancy criterion for terminal
  singularities (Kollár–Mori, Corollary 2.31), `(X, σ)` is a symplectic variety with terminal
  singularities when there exists a strong log resolution `π : X̃ → X` (proper, holomorphic,
  surjective, biholomorphic over `X^reg`, with `Exc(π) = π⁻¹(X \ X^reg)` a simple normal crossings
  divisor) such that `π* σ` extends to a global holomorphic `2`-form `σ̃` on `X̃` whose top exterior
  power `σ̃^∧n` (forming a global section of `K_{X̃}` extending `π*(σ^∧n)`) vanishes along `Exc(π)`,
  so every component of `Exc(π)` has strictly positive discrepancy.
* The ambient `(U', σ')` is allowed to be any smooth holomorphic symplectic manifold of any
  positive even complex dimension `2m`, `U` is allowed to be any analytic open neighborhood of `x`
  in `X`, and `i : U → U'` is a closed immersion of reduced complex-analytic spaces. We state the
  primary local embedding question; the post's second question asks in addition for compatibility
  with a Lagrangian fibration on an embedding as in the first question.
-/

namespace OMA.S_mo_474090

/-- The complex affine zero locus `V(I) ⊆ ℂ^N` of an ideal `I ⊆ ℂ[z₁, …, z_N]`. -/
def affineZeroLocus {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ)) : Set (Fin N → ℂ) :=
  {p | ∀ f ∈ I, MvPolynomial.eval p f = 0}

/-- The formal `ℂ`-linear differential `df_p : ℂ^N →ₗ[ℂ] ℂ` of a polynomial `f` at `p`. -/
noncomputable def polyDifferentialAt {N : ℕ} (f : MvPolynomial (Fin N) ℂ) (p : Fin N → ℂ) :
    (Fin N → ℂ) →ₗ[ℂ] ℂ :=
  ∑ j : Fin N, MvPolynomial.eval p (MvPolynomial.pderiv j f) • LinearMap.proj j

/-- The Zariski tangent space `T_p V(I) = ⋂_{f ∈ I} ker(df_p) ⊆ ℂ^N`. -/
noncomputable def zariskiTangent {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ)) (p : Fin N → ℂ) :
    Submodule ℂ (Fin N → ℂ) :=
  ⨅ f ∈ I, LinearMap.ker (polyDifferentialAt f p)

/-- The regular locus `X^reg` of a `d`-dimensional irreducible affine variety `V(I) ⊆ ℂ^N`. -/
def regularLocus (d : ℕ) {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ)) : Set (Fin N → ℂ) :=
  {p ∈ affineZeroLocus I | Module.finrank ℂ (zariskiTangent I p) = d}

/-- A `d`-dimensional holomorphic submanifold parametrization `φ : D → S` in `ℂ^N`: `D ⊆ ℂ^d` is
open, `φ` is a holomorphic immersion on `D`, and `φ` maps `D` homeomorphically onto an open subset
of `S` (in the subspace topology). -/
def IsSubmanifoldChart (d : ℕ) {N : ℕ} (S : Set (Fin N → ℂ))
    (D : Set (Fin d → ℂ)) (φ : (Fin d → ℂ) → (Fin N → ℂ)) : Prop :=
  IsOpen D ∧ ContDiffOn ℂ ⊤ φ D ∧ Set.MapsTo φ D S ∧ Set.InjOn φ D ∧
    (∀ V, V ⊆ D → IsOpen V → ∃ W : Set (Fin N → ℂ), IsOpen W ∧ φ '' V = W ∩ S) ∧
    ∀ u ∈ D, Function.Injective (fderiv ℂ φ u)

/-- A predicate stating that `σ` is a holomorphic `ℂ`-bilinear alternating `2`-form on a complex
submanifold `S ⊆ ℂ^N` of dimension `d`, closed (`dσ = 0`) and nondegenerate on `T_p V(I)` at every
`p ∈ S`, with `S` covered by `d`-dimensional holomorphic submanifold charts. -/
def IsHolomorphicSymplecticOnReg (n : ℕ) {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ))
    (σ : (Fin N → ℂ) → (Fin N → ℂ) → (Fin N → ℂ) → ℂ) : Prop :=
  let S := regularLocus (2 * n) I
  (∀ p ∈ S, ∃ D φ, IsSubmanifoldChart (2 * n) S D φ ∧ p ∈ φ '' D) ∧
  (∀ p ∈ S,
    (∀ v₁ v₂ w, v₁ ∈ zariskiTangent I p → v₂ ∈ zariskiTangent I p → w ∈ zariskiTangent I p →
      σ p (v₁ + v₂) w = σ p v₁ w + σ p v₂ w) ∧
    (∀ (c : ℂ) v w, v ∈ zariskiTangent I p → w ∈ zariskiTangent I p →
      σ p (c • v) w = c * σ p v w) ∧
    (∀ v w₁ w₂, v ∈ zariskiTangent I p → w₁ ∈ zariskiTangent I p → w₂ ∈ zariskiTangent I p →
      σ p v (w₁ + w₂) = σ p v w₁ + σ p v w₂) ∧
    (∀ (c : ℂ) v w, v ∈ zariskiTangent I p → w ∈ zariskiTangent I p →
      σ p v (c • w) = c * σ p v w) ∧
    (∀ v, v ∈ zariskiTangent I p → σ p v v = 0) ∧
    (∀ v, v ∈ zariskiTangent I p → (∀ w, w ∈ zariskiTangent I p → σ p v w = 0) → v = 0)) ∧
  (∀ D φ, IsSubmanifoldChart (2 * n) S D φ →
    let σφ : (Fin (2 * n) → ℂ) → (Fin (2 * n) → ℂ) → (Fin (2 * n) → ℂ) → ℂ :=
      fun u a b => σ (φ u) (fderiv ℂ φ u a) (fderiv ℂ φ u b)
    (∀ a b, ContDiffOn ℂ ⊤ (fun u => σφ u a b) D) ∧
    (∀ u ∈ D, ∀ a b c,
      fderiv ℂ (fun y => σφ y b c) u a - fderiv ℂ (fun y => σφ y a c) u b +
        fderiv ℂ (fun y => σφ y a b) u c = 0))

/-- A global `ℂ`-bilinear alternating holomorphic `2`-form on a `d`-dimensional complex manifold
`M`. -/
def IsHolomorphicTwoForm (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M]
    (η : (q : M) → TangentSpace 𝓘(ℂ, Fin d → ℂ) q → TangentSpace 𝓘(ℂ, Fin d → ℂ) q → ℂ) : Prop :=
  (∀ q : M,
    (∀ v₁ v₂ w, η q (v₁ + v₂) w = η q v₁ w + η q v₂ w) ∧
    (∀ (c : ℂ) v w, η q (c • v) w = c * η q v w) ∧
    (∀ v w₁ w₂, η q v (w₁ + w₂) = η q v w₁ + η q v w₂) ∧
    (∀ (c : ℂ) v w, η q v (c • w) = c * η q v w) ∧
    (∀ v, η q v v = 0)) ∧
  (∀ e ∈ atlas (Fin d → ℂ) M, ∀ a b : Fin d → ℂ,
    ContDiffOn ℂ ⊤
      (fun z => η (e.symm z)
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e.symm z a)
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e.symm z b))
      e.target)

/-- A holomorphic symplectic form on a `2m`-dimensional complex manifold `M`: a global holomorphic
`2`-form that is closed (`dη = 0` in every chart) and nondegenerate on every tangent space. -/
def IsHolomorphicSymplecticForm (m : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin (2 * m) → ℂ) M]
    (η : (q : M) → TangentSpace 𝓘(ℂ, Fin (2 * m) → ℂ) q →
      TangentSpace 𝓘(ℂ, Fin (2 * m) → ℂ) q → ℂ) : Prop :=
  IsHolomorphicTwoForm (2 * m) M η ∧
  (∀ e ∈ atlas (Fin (2 * m) → ℂ) M,
    let ηe : (Fin (2 * m) → ℂ) → (Fin (2 * m) → ℂ) → (Fin (2 * m) → ℂ) → ℂ :=
      fun z a b => η (e.symm z)
        (mfderiv 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) e.symm z a)
        (mfderiv 𝓘(ℂ, Fin (2 * m) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) e.symm z b)
    ∀ z ∈ e.target, ∀ a b c,
      fderiv ℂ (fun y => ηe y b c) z a - fderiv ℂ (fun y => ηe y a c) z b +
        fderiv ℂ (fun y => ηe y a b) z c = 0) ∧
  (∀ q : M, ∀ v, (∀ w, η q v w = 0) → v = 0)

/-- The `n`-th exterior power `β^∧n` of an alternating bilinear form `β : V → V → ℂ`, evaluated on
`2n` vectors `v₀, …, v_{2n-1}`. -/
def topExteriorPower (n : ℕ) {V : Type*} (β : V → V → ℂ) (v : Fin (2 * n) → V) : ℂ :=
  ∑ τ : Equiv.Perm (Fin (2 * n)), (Equiv.Perm.sign τ : ℤ) •
    ∏ k : Fin n,
      β (v (τ ⟨2 * k.1, Nat.mul_lt_mul_of_pos_left k.2 Nat.zero_lt_two⟩))
        (v (τ ⟨2 * k.1 + 1,
          Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k.1 + 1))
            (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt k.2))⟩))

/-- A subset `E` of a `d`-dimensional complex manifold `M` is a simple normal crossings divisor if
`E` is closed and around every `q ∈ E` there is a local biholomorphism `ψ : W → V ⊆ ℂ^d` sending
`q` to `0` and `W ∩ E` to `{z ∈ V | ∏_{j ∈ S} z_j = 0}` for some nonempty `S ⊆ Fin d`. -/
def IsSimpleNormalCrossingsDivisor (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] (E : Set M) : Prop :=
  IsClosed E ∧
  ∀ q ∈ E, ∃ (W : Set M) (V : Set (Fin d → ℂ)) (ψ : M → (Fin d → ℂ)) (S : Finset (Fin d)),
    S.Nonempty ∧ IsOpen W ∧ q ∈ W ∧ IsOpen V ∧ Set.BijOn ψ W V ∧
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ⊤ ψ W ∧
    (∀ g : (Fin d → ℂ) → M, (∀ z ∈ V, g z ∈ W ∧ ψ (g z) = z) →
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ⊤ g V) ∧
    ψ q = 0 ∧ ψ '' (W ∩ E) = {z ∈ V | (∏ j ∈ S, z j) = 0}

/-- A strong log resolution `π : M → V(I)` of a `2n`-dimensional affine variety `V(I) ⊆ ℂ^N`:
`M` is a connected `2n`-dimensional complex manifold, `π` is holomorphic, proper, surjective onto
`V(I)`, and restricts to a biholomorphism `π⁻¹(X^reg) → X^reg`, with `Exc(π) = π⁻¹(X \ X^reg)` a
simple normal crossings divisor. -/
def IsStrongLogResolution (n : ℕ) {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ))
    (M : Type) [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
    (π : M → (Fin N → ℂ)) : Prop :=
  let X := affineZeroLocus I
  let S := regularLocus (2 * n) I
  ConnectedSpace M ∧
  ContMDiff 𝓘(ℂ, Fin (2 * n) → ℂ) 𝓘(ℂ, Fin N → ℂ) ⊤ π ∧
  IsProperMap π ∧
  Set.range π = X ∧
  Set.BijOn π (π ⁻¹' S) S ∧
  (∀ D φ (g : (Fin (2 * n) → ℂ) → M),
    IsSubmanifoldChart (2 * n) S D φ →
    (∀ u ∈ D, g u ∈ π ⁻¹' S ∧ π (g u) = φ u) →
    ContMDiffOn 𝓘(ℂ, Fin (2 * n) → ℂ) 𝓘(ℂ, Fin (2 * n) → ℂ) ⊤ g D) ∧
  IsSimpleNormalCrossingsDivisor (2 * n) M (π ⁻¹' (X \ S))

/-- `(V(I), σ)` is a complex affine symplectic variety with terminal singularities of complex
dimension `2n`. -/
def IsTerminalSymplecticVariety (n : ℕ) {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ))
    (σ : (Fin N → ℂ) → (Fin N → ℂ) → (Fin N → ℂ) → ℂ) : Prop :=
  I.IsPrime ∧
  IsIntegrallyClosed (MvPolynomial (Fin N) ℂ ⧸ I) ∧
  ringKrullDim (MvPolynomial (Fin N) ℂ ⧸ I) = (2 * n : ℕ) ∧
  IsHolomorphicSymplecticOnReg n I σ ∧
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (_ : ChartedSpace (Fin (2 * n) → ℂ) M) (_ : IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ⊤ M)
    (π : M → (Fin N → ℂ))
    (σtilde : (q : M) → TangentSpace 𝓘(ℂ, Fin (2 * n) → ℂ) q →
      TangentSpace 𝓘(ℂ, Fin (2 * n) → ℂ) q → ℂ),
    IsStrongLogResolution n I M π ∧
    IsHolomorphicTwoForm (2 * n) M σtilde ∧
    (∀ q ∈ π ⁻¹' regularLocus (2 * n) I, ∀ v w,
      σtilde q v w =
        σ (π q) (mfderiv 𝓘(ℂ, Fin (2 * n) → ℂ) 𝓘(ℂ, Fin N → ℂ) π q v)
          (mfderiv 𝓘(ℂ, Fin (2 * n) → ℂ) 𝓘(ℂ, Fin N → ℂ) π q w)) ∧
    (∀ q ∈ π ⁻¹' (affineZeroLocus I \ regularLocus (2 * n) I),
      ∀ v : Fin (2 * n) → TangentSpace 𝓘(ℂ, Fin (2 * n) → ℂ) q,
        topExteriorPower n (σtilde q) v = 0)

/-- A map `i : U → U'` from an open subset `U` of `V(I) ⊆ ℂ^N` into a `2m`-dimensional complex
manifold `U'` is a closed complex-analytic embedding (closed immersion of reduced complex spaces):
it is a topological closed embedding, locally extends in charts to a holomorphic map on an open
subset of `ℂ^N`, locally admits holomorphic lifts of the ambient coordinate functions of `ℂ^N`, and
cuts out an analytic subset in local charts of `U'`. -/
def IsClosedAnalyticEmbedding {N : ℕ} (U : Set (Fin N → ℂ)) (m : ℕ) (U' : Type)
    [TopologicalSpace U'] [ChartedSpace (Fin (2 * m) → ℂ) U'] (i : U → U') : Prop :=
  Topology.IsClosedEmbedding i ∧
  (∀ p : U, ∃ (e : OpenPartialHomeomorph U' (Fin (2 * m) → ℂ))
    (W : Set (Fin N → ℂ)) (H : (Fin N → ℂ) → (Fin (2 * m) → ℂ)),
    e ∈ atlas (Fin (2 * m) → ℂ) U' ∧ i p ∈ e.source ∧ IsOpen W ∧ p.1 ∈ W ∧
    ContDiffOn ℂ ⊤ H W ∧
    ∀ y : U, y.1 ∈ W → i y ∈ e.source ∧ e (i y) = H y.1) ∧
  (∀ p : U, ∃ (e : OpenPartialHomeomorph U' (Fin (2 * m) → ℂ))
    (V : Set (Fin (2 * m) → ℂ)) (G : (Fin (2 * m) → ℂ) → (Fin N → ℂ))
    (r : ℕ) (g : Fin r → (Fin (2 * m) → ℂ) → ℂ),
    e ∈ atlas (Fin (2 * m) → ℂ) U' ∧ i p ∈ e.source ∧ IsOpen V ∧ V ⊆ e.target ∧ e (i p) ∈ V ∧
    ContDiffOn ℂ ⊤ G V ∧
    (∀ y : U, i y ∈ e.source → e (i y) ∈ V → G (e (i y)) = y.1) ∧
    (∀ k : Fin r, ContDiffOn ℂ ⊤ (g k) V) ∧
    {z ∈ V | e.symm z ∈ Set.range i} = {z ∈ V | ∀ k : Fin r, g k z = 0})

/-- The pullback of `σ'` along `i : U → U'` on the regular locus `U ∩ X^reg` coincides with `σ`. -/
def SymplecticFormRestrictsOnReg (n : ℕ) {N : ℕ} (I : Ideal (MvPolynomial (Fin N) ℂ))
    (σ : (Fin N → ℂ) → (Fin N → ℂ) → (Fin N → ℂ) → ℂ)
    (U : Set (Fin N → ℂ)) (m : ℕ) (U' : Type) [TopologicalSpace U']
    [ChartedSpace (Fin (2 * m) → ℂ) U']
    (σ' : (u : U') → TangentSpace 𝓘(ℂ, Fin (2 * m) → ℂ) u →
      TangentSpace 𝓘(ℂ, Fin (2 * m) → ℂ) u → ℂ)
    (i : U → U') : Prop :=
  ∀ (D : Set (Fin (2 * n) → ℂ)) (φ : (Fin (2 * n) → ℂ) → (Fin N → ℂ))
    (f : (Fin (2 * n) → ℂ) → U'),
    IsSubmanifoldChart (2 * n) (regularLocus (2 * n) I) D φ →
    (∀ u ∈ D, ∃ hu : φ u ∈ U, f u = i ⟨φ u, hu⟩) →
    ∀ u ∈ D, ∀ a b : Fin (2 * n) → ℂ,
      σ' (f u) (mfderiv 𝓘(ℂ, Fin (2 * n) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) f u a)
        (mfderiv 𝓘(ℂ, Fin (2 * n) → ℂ) 𝓘(ℂ, Fin (2 * m) → ℂ) f u b) =
      σ (φ u) (fderiv ℂ φ u a) (fderiv ℂ φ u b)

/-- Does every complex symplectic variety `(X, σ)` with terminal singularities of dimension `2n`
locally embed around every point `x ∈ X` as a closed complex-analytic subvariety of a smooth
holomorphic symplectic manifold `(U', σ')` whose symplectic form restricts on `U^reg` to `σ`? -/
theorem main :
    ∀ (n N : ℕ), 1 ≤ n →
      ∀ (I : Ideal (MvPolynomial (Fin N) ℂ))
        (σ : (Fin N → ℂ) → (Fin N → ℂ) → (Fin N → ℂ) → ℂ),
        IsTerminalSymplecticVariety n I σ →
        ∀ x ∈ affineZeroLocus I,
          ∃ W : Set (Fin N → ℂ), IsOpen W ∧ x ∈ W ∧
            ∃ (m : ℕ) (_ : 1 ≤ m) (U' : Type) (_ : TopologicalSpace U') (_ : T2Space U')
              (_ : SecondCountableTopology U') (_ : ChartedSpace (Fin (2 * m) → ℂ) U')
              (_ : IsManifold 𝓘(ℂ, Fin (2 * m) → ℂ) ⊤ U')
              (σ' : (u : U') → TangentSpace 𝓘(ℂ, Fin (2 * m) → ℂ) u →
                TangentSpace 𝓘(ℂ, Fin (2 * m) → ℂ) u → ℂ)
              (i : ↥(W ∩ affineZeroLocus I) → U'),
              IsHolomorphicSymplecticForm m U' σ' ∧
              IsClosedAnalyticEmbedding (W ∩ affineZeroLocus I) m U' i ∧
              SymplecticFormRestrictsOnReg n I σ (W ∩ affineZeroLocus I) m U' σ' i := by
  sorry

end OMA.S_mo_474090
