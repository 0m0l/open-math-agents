import Mathlib

/-!
# One-sided finite propagation speed for generalized d'Alembertians on Lorentzian manifolds

Source: https://mathoverflow.net/questions/492812/on-finite-propagation-speed-for-hyperbolic-operators-on-lorentzian-manifolds
Author: Dheghom (CC BY-SA 4.0)

Question: Let `(M, g)` be a globally hyperbolic Lorentzian manifold (`dim M ≥ 2`), let
`(E, ∇) → M` be a smooth vector bundle with a linear connection, and let
`D : Γ^∞(E) → Γ^∞(E)` be a generalized d'Alembertian (agreeing with `tr_g(∇²)` up to a smooth
zero-order bundle endomorphism). Given a spacelike Cauchy surface `Σ` with unit future-directed
timelike normal `ν`, set `s = D u`, `u₀ = u|_Σ`, and `u₁ = (∇_ν u)|_Σ`. Can the standard
finite-propagation-speed inclusion be strengthened to the one-sided inclusion
  `supp(u) ∩ J^±(Σ) ⊆ J^±((supp(s) ∩ J^±(Σ)) ∪ supp(u₀) ∪ supp(u₁))`?

Conventions:
* `(M, g)` is modeled as a connected, Hausdorff, second-countable smooth `n`-manifold (`2 ≤ n`)
  with a smooth Lorentzian metric `g` of signature `(-, +, ..., +)` and a smooth everywhere
  timelike vector field `T` fixing the time orientation.
* Causal curves are `C¹` curves whose velocity is everywhere future-directed causal
  (`g(v, v) ≤ 0` and either `g(v, T) < 0` or `v = 0`); `JplusSet` and `JminusSet` denote the
  corresponding causal future and past of a subset of `M`.
* Global hyperbolicity is expressed via absence of closed non-constant future-directed causal
  curves and compactness of causal diamonds `J⁺(p) ∩ J⁻(q)`.
* `Sigma0` is a closed smooth embedded spacelike hypersurface with smooth unit future-directed
  timelike normal `ν` that every inextendible future-directed causal curve meets exactly once
  (a spacelike Cauchy surface).
* `∇^LC` is the uniquely determined Levi-Civita connection of `(M, g)` (torsion-free and
  metric-compatible), and `D u p = ∑ i, ε_i (∇_{E_i} (∇_{E_i} u) - ∇_{∇^LC_{E_i} E_i} u) + B p (u p)`
  evaluated via any local smooth `g`-orthonormal frame `E_0, ..., E_{n-1}` near `p` (with
  `ε_0 = -1` and `ε_j = +1` for `j ≥ 1`).
* `supp(f)` is `closure {p | f p ≠ 0}` (and on the closed set `Sigma0`, `closure {p ∈ Sigma0 | f p ≠ 0}`).
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_492812

open Bundle Filter Manifold
open scoped BigOperators Bundle ContDiff Manifold Topology

/-- Euclidean `n`-space modeling `M`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real model fiber `ℝ^r` of the vector bundle `E`. -/
abbrev Fib (r : ℕ) := EuclideanSpace ℝ (Fin r)

/-- Lorentzian signature signs `(-1, +1, ..., +1)`. -/
def lorentzSign {n : ℕ} (i : Fin n) : ℝ :=
  if i.val = 0 then -1 else 1

/-- Smooth vector field `X : ∀ p, T_p M`. -/
def IsSmoothVF (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] (X : ∀ p : M, TangentSpace (𝓡 n) p) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 n) M))

/-- Smooth section of a real vector bundle `V` with model fiber `Fib r`. -/
def IsSmoothSec (n r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℝ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (s : ∀ p : M, V p) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Fib r)) ∞
    (fun p => (⟨p, s p⟩ : TotalSpace (Fib r) V))

/-- Smooth Lorentzian metric of signature `(-, +, ..., +)` on `M`. -/
def IsLorentzianMetric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ) : Prop :=
  (∀ p u v, g p u v = g p v u) ∧
  (∀ X Y, IsSmoothVF n M X → IsSmoothVF n M Y →
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p => g p (X p) (Y p))) ∧
  (∀ p : M, ∃ e : Fin n → TangentSpace (𝓡 n) p,
    LinearIndependent ℝ e ∧
    ∀ i j : Fin n, g p (e i) (e j) = if i = j then lorentzSign i else 0)

/-- Smooth linear connection (covariant derivative) on the tangent bundle `TM`. -/
def IsTangentConnection (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (lc : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, TangentSpace (𝓡 n) q) →
      TangentSpace (𝓡 n) p) : Prop :=
  (∀ p v₁ v₂ Y, lc p (v₁ + v₂) Y = lc p v₁ Y + lc p v₂ Y) ∧
  (∀ p (a : ℝ) v Y, lc p (a • v) Y = a • lc p v Y) ∧
  (∀ p v Y₁ Y₂, IsSmoothVF n M Y₁ → IsSmoothVF n M Y₂ →
    lc p v (fun q => Y₁ q + Y₂ q) = lc p v Y₁ + lc p v Y₂) ∧
  (∀ p v (f : M → ℝ) Y, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → IsSmoothVF n M Y →
    lc p v (fun q => f q • Y q) =
      (id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p v)) • Y p + f p • lc p v Y) ∧
  (∀ X Y, IsSmoothVF n M X → IsSmoothVF n M Y →
    IsSmoothVF n M (fun p => lc p (X p) Y))

/-- `lc` is the Levi-Civita connection of `g` (metric-compatible and torsion-free). -/
def IsLeviCivita (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
    (lc : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, TangentSpace (𝓡 n) q) →
      TangentSpace (𝓡 n) p) : Prop :=
  IsTangentConnection n M lc ∧
  (∀ p v Y Z, IsSmoothVF n M Y → IsSmoothVF n M Z →
    id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => g q (Y q) (Z q)) p v) =
      g p (lc p v Y) (Z p) + g p (Y p) (lc p v Z)) ∧
  (∀ X Y, IsSmoothVF n M X → IsSmoothVF n M Y →
    ∀ (f : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ p : M,
      id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p (lc p (X p) Y - lc p (Y p) X)) =
      id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
        (fun q => id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f q (Y q))) p (X p)) -
      id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
        (fun q => id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f q (X q))) p (Y p)))

/-- Future-directed causal tangent vector with respect to `(g, T)`. -/
def IsFutureCausal (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
    (T : ∀ p : M, TangentSpace (𝓡 n) p)
    (p : M) (v : TangentSpace (𝓡 n) p) : Prop :=
  g p v v ≤ 0 ∧ (g p v (T p) < 0 ∨ v = 0)

/-- `γ` is a future-directed `C¹` causal curve from `p` to `q` on `[0, 1]`. -/
def IsFutureCausalSegment (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
    (T : ∀ p : M, TangentSpace (𝓡 n) p)
    (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsFutureCausal n M g T (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ))

/-- Causal future relation `q ∈ J⁺(p)`. -/
def JRel (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
    (T : ∀ p : M, TangentSpace (𝓡 n) p)
    (p q : M) : Prop :=
  ∃ γ : ℝ → M, IsFutureCausalSegment n M g T γ ∧ γ 0 = p ∧ γ 1 = q

/-- Causal future `J⁺(A)`. -/
def JPlus (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
    (T : ∀ p : M, TangentSpace (𝓡 n) p)
    (A : Set M) : Set M :=
  {q : M | ∃ p ∈ A, JRel n M g T p q}

/-- Causal past `J⁻(A)`. -/
def JMinus (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
    (T : ∀ p : M, TangentSpace (𝓡 n) p)
    (A : Set M) : Set M :=
  {p : M | ∃ q ∈ A, JRel n M g T p q}

/-- Global hyperbolicity: causality (no non-constant closed future-directed causal curves) and
compactness of causal diamonds `J⁺(p) ∩ J⁻(q)`. -/
def IsGloballyHyperbolic (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
    (T : ∀ p : M, TangentSpace (𝓡 n) p) : Prop :=
  (∀ γ : ℝ → M, IsFutureCausalSegment n M g T γ → γ 0 = γ 1 →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ 0) ∧
  (∀ p q : M, IsCompact (JPlus n M g T {p} ∩ JMinus n M g T {q}))

/-- `Sigma0` is a closed smooth embedded spacelike Cauchy hypersurface with unit future-directed
timelike normal `ν`. -/
def IsSpacelikeCauchySurface (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
    (T : ∀ p : M, TangentSpace (𝓡 n) p)
    (Sigma0 : Set M) (ν : ∀ p : M, TangentSpace (𝓡 n) p) : Prop :=
  IsClosed Sigma0 ∧
  IsSmoothVF n M ν ∧
  (∀ p ∈ Sigma0, g p (ν p) (ν p) = -1 ∧ g p (ν p) (T p) < 0) ∧
  -- Local smooth defining function realizing `Sigma0` as a spacelike hypersurface with normal `ν`
  (∀ p ∈ Sigma0, ∃ (U : Set M) (φ : M → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ U ∧
    Sigma0 ∩ U = {q ∈ U | φ q = 0} ∧
    (∀ q ∈ U, ∀ v : TangentSpace (𝓡 n) q,
      id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) φ q v) = g q (ν q) v)) ∧
  -- Every inextendible future-directed `C¹` causal curve intersects `Sigma0` at a unique parameter
  (∀ (a b : ℝ) (γ : ℝ → M),
    a < b →
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Ioo a b) →
    (∀ t ∈ Set.Ioo a b,
      IsFutureCausal n M g T (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ))) →
    (∀ x : M, ¬ Tendsto γ (𝓝[>] a) (𝓝 x)) →
    (∀ y : M, ¬ Tendsto γ (𝓝[<] b) (𝓝 y)) →
    ∃! t : ℝ, t ∈ Set.Ioo a b ∧ γ t ∈ Sigma0)

/-- Smooth linear connection on the real vector bundle `V`. -/
def IsBundleConnection (n r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℝ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p) : Prop :=
  (∀ p v₁ v₂ s, cov p (v₁ + v₂) s = cov p v₁ s + cov p v₂ s) ∧
  (∀ p (a : ℝ) v s, cov p (a • v) s = a • cov p v s) ∧
  (∀ p v s₁ s₂, IsSmoothSec n r M V s₁ → IsSmoothSec n r M V s₂ →
    cov p v (fun q => s₁ q + s₂ q) = cov p v s₁ + cov p v s₂) ∧
  (∀ p v (f : M → ℝ) s, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → IsSmoothSec n r M V s →
    cov p v (fun q => f q • s q) =
      (id (α := ℝ) (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p v)) • s p + f p • cov p v s) ∧
  (∀ X s, IsSmoothVF n M X → IsSmoothSec n r M V s →
    IsSmoothSec n r M V (fun p => cov p (X p) s))

/-- `D` is a generalized d'Alembertian `tr_g(∇²) + B` on `V`. -/
def IsGenDAlembertian (n r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M]
    (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
    (lc : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, TangentSpace (𝓡 n) q) →
      TangentSpace (𝓡 n) p)
    (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)] [∀ p, AddCommGroup (V p)]
    [∀ p, Module ℝ (V p)] [∀ p, TopologicalSpace (V p)] [FiberBundle (Fib r) V]
    (cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p)
    (D : (∀ p : M, V p) → (∀ p : M, V p)) : Prop :=
  ∃ B : ∀ p : M, V p →ₗ[ℝ] V p,
    (∀ s, IsSmoothSec n r M V s → IsSmoothSec n r M V (fun p => B p (s p))) ∧
    ∀ (p : M) (U : Set M) (E : Fin n → ∀ q : M, TangentSpace (𝓡 n) q),
      IsOpen U → p ∈ U →
      (∀ i, IsSmoothVF n M (E i)) →
      (∀ q ∈ U, ∀ i j : Fin n, g q (E i q) (E j q) = if i = j then lorentzSign i else 0) →
      ∀ s, IsSmoothSec n r M V s →
        D s p =
          (∑ i : Fin n, lorentzSign i •
            (cov p (E i p) (fun q => cov q (E i q) s) - cov p (lc p (E i p) (E i)) s)) +
          B p (s p)

/-- Topological support of a dependent section `s` over `M`. -/
def secSupp {M : Type} [TopologicalSpace M] {V : M → Type} [∀ p, Zero (V p)]
    (s : ∀ p : M, V p) : Set M :=
  closure {p : M | s p ≠ 0}

/-- Support of the restriction of a section `s` to a subset `Sigma0`. -/
def secSuppOn {M : Type} [TopologicalSpace M] {V : M → Type} [∀ p, Zero (V p)]
    (Sigma0 : Set M) (s : ∀ p : M, V p) : Set M :=
  closure {p : M | p ∈ Sigma0 ∧ s p ≠ 0}

theorem main :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [SecondCountableTopology M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      (g : ∀ p : M, TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ)
      (T : ∀ p : M, TangentSpace (𝓡 n) p)
      (lc : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, TangentSpace (𝓡 n) q) →
        TangentSpace (𝓡 n) p)
      (Sigma0 : Set M)
      (ν : ∀ p : M, TangentSpace (𝓡 n) p)
      (r : ℕ) (V : M → Type) [TopologicalSpace (TotalSpace (Fib r) V)]
      [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)] [∀ p, TopologicalSpace (V p)]
      [FiberBundle (Fib r) V] [VectorBundle ℝ (Fib r) V]
      [ContMDiffVectorBundle ∞ (Fib r) V (𝓡 n)]
      (cov : ∀ p : M, TangentSpace (𝓡 n) p → (∀ q : M, V q) → V p)
      (D : (∀ p : M, V p) → (∀ p : M, V p))
      (u : ∀ p : M, V p),
      2 ≤ n →
      1 ≤ r →
      IsLorentzianMetric n M g →
      IsSmoothVF n M T →
      (∀ p : M, g p (T p) (T p) < 0) →
      IsLeviCivita n M g lc →
      IsGloballyHyperbolic n M g T →
      IsSpacelikeCauchySurface n M g T Sigma0 ν →
      IsBundleConnection n r M V cov →
      IsGenDAlembertian n r M g lc V cov D →
      IsSmoothSec n r M V u →
      (secSupp u ∩ JPlus n M g T Sigma0 ⊆
        JPlus n M g T ((secSupp (D u) ∩ JPlus n M g T Sigma0) ∪
          secSuppOn Sigma0 u ∪ secSuppOn Sigma0 (fun p => cov p (ν p) u))) ∧
      (secSupp u ∩ JMinus n M g T Sigma0 ⊆
        JMinus n M g T ((secSupp (D u) ∩ JMinus n M g T Sigma0) ∪
          secSuppOn Sigma0 u ∪ secSuppOn Sigma0 (fun p => cov p (ν p) u))) := by
  sorry

end OMA.S_mo_492812
