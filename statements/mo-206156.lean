import Mathlib

universe u

namespace OMA.S_mo_206156

open scoped ContDiff

/-- A subset `V` of an open set `U ⊆ ℂ^N` is a complex analytic subvariety of `U` if `V` is
locally cut out around every point of `U` by finitely many holomorphic functions. -/
def IsAnalyticSubvariety {N : ℕ} (U V : Set (Fin N → ℂ)) : Prop :=
  IsOpen U ∧ V ⊆ U ∧
    ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ fs : Finset ((Fin N → ℂ) → ℂ),
        (∀ f ∈ fs, DifferentiableOn ℂ f W) ∧
        V ∩ W = {y ∈ W | ∀ f ∈ fs, f y = 0}

/-- A map `φ : ℂ^{N₁} → ℂ^{N₂}` is holomorphic on a subset `V ⊆ ℂ^{N₁}` (in the sense of
reduced complex analytic spaces) if around every point of `V` it agrees on `V` with a
holomorphic map defined on an open neighborhood in `ℂ^{N₁}`. -/
def IsHolomorphicOnSubvariety {N₁ N₂ : ℕ}
    (V : Set (Fin N₁ → ℂ)) (φ : (Fin N₁ → ℂ) → (Fin N₂ → ℂ)) : Prop :=
  ∀ u ∈ V, ∃ W, IsOpen W ∧ u ∈ W ∧
    ∃ Φ : (Fin N₁ → ℂ) → (Fin N₂ → ℂ),
      DifferentiableOn ℂ Φ W ∧ ∀ w ∈ V ∩ W, φ w = Φ w

/-- A local analytic model chart embedding an open set `source ⊆ X` homeomorphically onto a
complex analytic subvariety `target` of an open set `ambient ⊆ ℂ^dim`. -/
structure AnalyticModelChart (X : Type u) [TopologicalSpace X] where
  dim : ℕ
  source : Set X
  ambient : Set (Fin dim → ℂ)
  target : Set (Fin dim → ℂ)
  isOpen_source : IsOpen source
  isAnalytic : IsAnalyticSubvariety ambient target
  toFun : X → (Fin dim → ℂ)
  invFun : (Fin dim → ℂ) → X
  mapsTo : Set.MapsTo toFun source target
  inv_mapsTo : Set.MapsTo invFun target source
  left_inv : ∀ x ∈ source, invFun (toFun x) = x
  right_inv : ∀ u ∈ target, toFun (invFun u) = u
  continuousOn_toFun : ContinuousOn toFun source
  continuousOn_invFun : ContinuousOn invFun target

/-- A (Hausdorff, second-countable) reduced complex analytic space structure on `X`, given by a
holomorphically compatible atlas of local embeddings onto complex analytic subvarieties of open
subsets of `ℂ^N`. -/
structure ReducedComplexSpace (X : Type u) [TopologicalSpace X] where
  t2 : T2Space X
  secondCountable : SecondCountableTopology X
  charts : Set (AnalyticModelChart X)
  cover : ∀ x : X, ∃ c ∈ charts, x ∈ c.source
  compat : ∀ c₁ ∈ charts, ∀ c₂ ∈ charts,
    IsHolomorphicOnSubvariety (c₁.toFun '' (c₁.source ∩ c₂.source)) (c₂.toFun ∘ c₁.invFun)

/-- A local holomorphic manifold chart on the nonsingular locus `X_reg` of a reduced complex
analytic space `(X, S)`: a biholomorphism from an open subset `source ⊆ X` onto an open subset
`target ⊆ ℂ^dim`. The union of all such `source` is `X_reg`. -/
structure RegChart {X : Type u} [TopologicalSpace X] (S : ReducedComplexSpace X) where
  dim : ℕ
  source : Set X
  target : Set (Fin dim → ℂ)
  isOpen_source : IsOpen source
  isOpen_target : IsOpen target
  toFun : X → (Fin dim → ℂ)
  invFun : (Fin dim → ℂ) → X
  mapsTo : Set.MapsTo toFun source target
  inv_mapsTo : Set.MapsTo invFun target source
  left_inv : ∀ x ∈ source, invFun (toFun x) = x
  right_inv : ∀ z ∈ target, toFun (invFun z) = z
  continuousOn_toFun : ContinuousOn toFun source
  continuousOn_invFun : ContinuousOn invFun target
  holomorphic_to_chart : ∀ c ∈ S.charts,
    DifferentiableOn ℂ (c.toFun ∘ invFun) (toFun '' (source ∩ c.source))
  holomorphic_from_chart : ∀ c ∈ S.charts,
    IsHolomorphicOnSubvariety (c.toFun '' (source ∩ c.source)) (toFun ∘ c.invFun)

/-- Complex-valued differential `k`-forms on `ℂ^d`. -/
abbrev CForm (d k : ℕ) : Type :=
  (Fin d → ℂ) → ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℂ)

/-- Pullback of a complex differential `k`-form along a map `Φ : ℂ^{d₁} → ℂ^{d₂}`. -/
noncomputable def formPullback {d₁ d₂ k : ℕ}
    (Φ : (Fin d₁ → ℂ) → (Fin d₂ → ℂ)) (α : CForm d₂ k) : CForm d₁ k :=
  fun x => (α (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x)

/-- An `ℝ`-multilinear alternating `(p + q)`-form `ω` on `ℂ^d` has complex bidegree `(p, q)` iff
rescaling every tangent argument by `c ∈ ℂ` multiplies `ω` by `c^p * conj(c)^q`. -/
def IsBidegree (p q : ℕ) {d : ℕ} (θ : (Fin d → ℂ) [⋀^Fin (p + q)]→L[ℝ] ℂ) : Prop :=
  ∀ (c : ℂ) (v : Fin (p + q) → (Fin d → ℂ)),
    θ (fun i => c • v i) = c ^ p * (starRingEnd ℂ c) ^ q * θ v

/-- The Dolbeault operator `∂̄ : A^{p, q} → A^{p, q+1}` on `ℂ^d`, obtained by projecting the
exterior derivative `d α` onto its bidegree `(p, q + 1)` component. -/
noncomputable def rawDbar {d p q : ℕ} (α : CForm d (p + q))
    (x : Fin d → ℂ) (v : Fin (p + (q + 1)) → (Fin d → ℂ)) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((p : ℤ) - ((q + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) *
        extDeriv α x (fun i => Complex.exp ((θ : ℂ) * Complex.I) • v i)

/-- Ambient `ℂ`-vector space of chart-indexed `k`-forms on the regular locus `X_reg`. -/
abbrev RegFormRaw {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (k : ℕ) : Type u :=
  ∀ r : RegChart S, CForm r.dim k

/-- J. R. King's smooth complex `k`-forms `A^k(X)` on a reduced complex analytic space `(X, S)`:
forms on `X_reg` that locally around every point of `X` are restrictions to `X_reg` of smooth
ambient `k`-forms `α ∈ A^k(W)` (identifying two ambient forms when their pullbacks to `X_reg`
coincide, so locally `A^k(V) = A^k(W) / I_V^k(W)`). -/
def IsKingDeRhamForm {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (k : ℕ) (η : RegFormRaw S k) : Prop :=
  (∀ (r : RegChart S) (z : Fin r.dim → ℂ), z ∉ r.target → η r z = 0) ∧
    ∀ c ∈ S.charts, ∀ x ∈ c.source,
      ∃ W, IsOpen W ∧ c.toFun x ∈ W ∧ W ⊆ c.ambient ∧
        ∃ α : CForm c.dim k, ContDiffOn ℝ ∞ α W ∧
          ∀ (r : RegChart S) (y : X),
            y ∈ r.source ∩ c.source → c.toFun y ∈ W →
              η r (r.toFun y) = formPullback (c.toFun ∘ r.invFun) α (r.toFun y)

/-- J. R. King's smooth `(p, q)`-forms `A^{p, q}(X)` on a reduced complex analytic space
`(X, S)`: forms on `X_reg` that locally around every point of `X` are restrictions to `X_reg`
of smooth ambient `(p, q)`-forms `α ∈ A^{p, q}(W)` (modulo `I_X^{p, q}`, forms vanishing when
pulled back to `X_reg`). -/
def IsKingDolbeaultForm {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (p q : ℕ) (η : RegFormRaw S (p + q)) : Prop :=
  (∀ (r : RegChart S) (z : Fin r.dim → ℂ), z ∉ r.target → η r z = 0) ∧
    ∀ c ∈ S.charts, ∀ x ∈ c.source,
      ∃ W, IsOpen W ∧ c.toFun x ∈ W ∧ W ⊆ c.ambient ∧
        ∃ α : CForm c.dim (p + q), ContDiffOn ℝ ∞ α W ∧
          (∀ u ∈ W, IsBidegree p q (α u)) ∧
          ∀ (r : RegChart S) (y : X),
            y ∈ r.source ∩ c.source → c.toFun y ∈ W →
              η r (r.toFun y) = formPullback (c.toFun ∘ r.invFun) α (r.toFun y)

/-- `d`-closed forms in `A^k(X)`. -/
def IsDeRhamClosed {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (k : ℕ) (η : RegFormRaw S k) : Prop :=
  IsKingDeRhamForm S k η ∧
    ∀ (r : RegChart S) (z : Fin r.dim → ℂ), z ∈ r.target → extDeriv (η r) z = 0

/-- `d`-exact forms in `A^k(X)`. -/
def IsDeRhamExact {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) : (k : ℕ) → RegFormRaw S k → Prop
  | 0, η => η = 0
  | k + 1, η =>
      ∃ β : RegFormRaw S k, IsKingDeRhamForm S k β ∧
        (∀ (r : RegChart S) (z : Fin r.dim → ℂ), z ∉ r.target → η r z = 0) ∧
        ∀ (r : RegChart S) (z : Fin r.dim → ℂ), z ∈ r.target → η r z = extDeriv (β r) z

/-- Ambient `ℂ`-vector space of pointwise chart-indexed evaluations on `X_reg`, into which
`RegFormRaw S k` embeds `ℂ`-linearly and injectively via `regFormEval`. -/
abbrev RegFormEval {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (k : ℕ) : Type u :=
  ∀ r : RegChart S, (Fin r.dim → ℂ) → (Fin k → (Fin r.dim → ℂ)) → ℂ

/-- Injective `ℂ`-linear evaluation embedding `RegFormRaw S k ↪ RegFormEval S k`. -/
noncomputable def regFormEval {X : Type u} [TopologicalSpace X]
    {S : ReducedComplexSpace X} {k : ℕ} (η : RegFormRaw S k) : RegFormEval S k :=
  fun r z v => η r z v

/-- Subspace of `d`-closed forms in `A^k(X)`. -/
noncomputable def deRhamClosed {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (k : ℕ) : Submodule ℂ (RegFormEval S k) :=
  Submodule.span ℂ (regFormEval '' {η | IsDeRhamClosed S k η})

/-- Subspace of `d`-exact forms in `A^k(X)`. -/
noncomputable def deRhamExact {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (k : ℕ) : Submodule ℂ (RegFormEval S k) :=
  Submodule.span ℂ (regFormEval '' {η | IsDeRhamExact S k η})

/-- The de Rham cohomology `ℂ`-vector space `H^k_{DR}(X) = ker d / im d` of King's complex
`(A^•(X), d)`. -/
noncomputable abbrev deRhamCohomology {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (k : ℕ) : Type u :=
  ↥(deRhamClosed S k) ⧸ (deRhamExact S k).comap (deRhamClosed S k).subtype

/-- `∂̄`-closed forms in `A^{p, q}(X)`. -/
def IsDolbeaultClosed {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (p q : ℕ) (η : RegFormRaw S (p + q)) : Prop :=
  IsKingDolbeaultForm S p q η ∧
    ∀ (r : RegChart S) (z : Fin r.dim → ℂ), z ∈ r.target →
      ∀ v : Fin (p + (q + 1)) → (Fin r.dim → ℂ), rawDbar (η r) z v = 0

/-- `∂̄`-exact forms in `A^{p, q}(X)`. -/
def IsDolbeaultExact {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (p : ℕ) : (q : ℕ) → RegFormRaw S (p + q) → Prop
  | 0, η => η = 0
  | q + 1, η =>
      ∃ β : RegFormRaw S (p + q), IsKingDolbeaultForm S p q β ∧
        (∀ (r : RegChart S) (z : Fin r.dim → ℂ), z ∉ r.target → η r z = 0) ∧
        ∀ (r : RegChart S) (z : Fin r.dim → ℂ), z ∈ r.target →
          ∀ v : Fin (p + (q + 1)) → (Fin r.dim → ℂ), η r z v = rawDbar (β r) z v

/-- Subspace of `∂̄`-closed forms in `A^{p, q}(X)`. -/
noncomputable def dolbeaultClosed {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (p q : ℕ) : Submodule ℂ (RegFormEval S (p + q)) :=
  Submodule.span ℂ (regFormEval '' {η | IsDolbeaultClosed S p q η})

/-- Subspace of `∂̄`-exact forms in `A^{p, q}(X)`. -/
noncomputable def dolbeaultExact {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (p q : ℕ) : Submodule ℂ (RegFormEval S (p + q)) :=
  Submodule.span ℂ (regFormEval '' {η | IsDolbeaultExact S p q η})

/-- The Dolbeault cohomology `ℂ`-vector space `H^{p, q}_{∂̄}(X) = ker ∂̄ / im ∂̄` of King's
complex `(A^{p, •}(X), ∂̄)`. -/
noncomputable abbrev dolbeaultCohomology {X : Type u} [TopologicalSpace X]
    (S : ReducedComplexSpace X) (p q : ℕ) : Type u :=
  ↥(dolbeaultClosed S p q) ⧸ (dolbeaultExact S p q).comap (dolbeaultClosed S p q).subtype

/-- Are both the de Rham cohomology groups `H^k_{DR}(X)` and the Dolbeault cohomology groups
`H^{p, q}_{∂̄}(X)` (defined via J. R. King's restricted smooth differential forms) finite-
dimensional for every compact reduced complex analytic space `X`? -/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] (S : ReducedComplexSpace X),
      (∀ k : ℕ, Module.Finite ℂ (deRhamCohomology S k)) ∧
      (∀ p q : ℕ, Module.Finite ℂ (dolbeaultCohomology S p q)) := by
  sorry

end OMA.S_mo_206156
