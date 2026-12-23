import Mathlib

/-!
# Approximation of exact-form currents by homologically trivial submanifolds

Source: https://mathoverflow.net/questions/413168/approximation-of-currents
Author: Adrien (CC BY-SA 4.0)

Let `M` be a closed oriented Riemannian manifold of dimension `d`, and let `dα` be a smooth exact
`p`-form (`1 ≤ p ≤ d`, with `α` a smooth `(p - 1)`-form). Consider the current
  `T_{dα}(β) := ∫_M β ∧ dα`
acting on smooth `(d - p)`-forms `β`. The question asks whether there exists a sequence `(S_n)`
of closed oriented embedded homologically trivial smooth `(d - p)`-submanifolds of `M` such that
the Cesàro averages
  `(1 / N) ∑_{n=0}^{N-1} ∫_{S_n}`
converge to `T_{dα}` in the flat norm as `N → ∞`.

Conventions:
* `M` is a compact, connected, Hausdorff, second-countable smooth `d`-manifold without boundary
  (`d = q + (p + 1)`), equipped with a smooth Riemannian bundle structure and an oriented finite
  smooth atlas. (The source leaves orientability implicit in `∫_M β ∧ dα` and `∫_{S_n}`.)
* Smooth `k`-forms are families of continuous alternating `k`-linear maps on `TangentSpace (𝓡 d) x`
  whose chart pullbacks are `C^∞`. The exterior derivative uses Mathlib's
  `DifferentialForm.extDeriv` in local charts, and the wedge product uses
  `ContinuousMultilinearMap.alternatization` with the standard shuffle normalization
  (`1 / (q! * p!)`, so `dx₁ ∧ ⋯ ∧ dx_k` evaluates to `1` on `(e₁, …, e_k)`).
* Integration of a smooth `d`-form over an oriented closed `d`-manifold uses a smooth partition
  of unity subordinate to the oriented finite atlas and Lebesgue integral on `EuclideanSpace ℝ (Fin d)`.
* A closed oriented embedded `q`-submanifold `S` is represented by a compact, Hausdorff,
  second-countable smooth oriented `q`-manifold `N` together with a smooth injective immersion
  `emb : N → M`. Homological triviality (`[S] = 0 ∈ H_q(M; ℤ)`) is expressed by the existence of
  a finite integral smooth `(q + 1)`-chain whose boundary current equals `∫_S` on all smooth
  `q`-forms (via integration of `σ* (dβ)` over the standard simplex).
* Flat-norm convergence uses the equivalent dual flat norm
  `sup { |T β| : ‖β‖_∞ ≤ 1 ∧ ‖dβ‖_∞ ≤ 1 }` (pointwise operator norm on unit tangent vectors,
  equivalent up to a constant depending only on `d` and `q` to the comass norm).
* `main` states the affirmative answer to the precise Cesàro-average question.
* The theorem body stays `sorry`; a person reviews the translation before merging.
-/

namespace OMA.S_mo_413168

open Bundle Filter Manifold MeasureTheory
open scoped BigOperators Bundle ContDiff Manifold Topology

/-- Euclidean `d`-space. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A (not yet assumed smooth) differential `k`-form on a smooth `d`-manifold `M`. -/
abbrev DiffForm (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E d) M] (k : ℕ) :=
  ∀ x : M, (TangentSpace (𝓡 d) x) [⋀^Fin k]→L[ℝ] ℝ

/-- Pullback of a `k`-form into the chart `extChartAt (𝓡 d) x₀`. -/
noncomputable def chartForm {d k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    (eta : DiffForm d M k) (x₀ : M) (y : E d) : (E d) [⋀^Fin k]→L[ℝ] ℝ :=
  let φ := (extChartAt (𝓡 d) x₀).symm
  (eta (φ y)).compContinuousLinearMap (mfderiv (𝓡 d) (𝓡 d) φ y)

/-- A differential `k`-form is smooth if its coordinate representation is `C^∞` in every chart. -/
def IsSmoothForm {d k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    (eta : DiffForm d M k) : Prop :=
  ∀ x₀ : M, ContDiffOn ℝ ∞ (chartForm eta x₀) (extChartAt (𝓡 d) x₀).target

/-- Exterior derivative of a `k`-form on a smooth manifold, computed via `extDeriv` in charts. -/
noncomputable def formExtDeriv {d k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    (eta : DiffForm d M k) : DiffForm d M (k + 1) :=
  fun x =>
    let ψ := extChartAt (𝓡 d) x
    (extDeriv (chartForm eta x) (ψ x)).compContinuousLinearMap (mfderiv (𝓡 d) (𝓡 d) ψ x)

/-- Pullback of a `q`-form along a smooth map `f : N → M`. -/
noncomputable def pullbackForm {k d q : ℕ} {N M : Type}
    [TopologicalSpace N] [ChartedSpace (E k) N]
    [TopologicalSpace M] [ChartedSpace (E d) M]
    (f : N → M) (eta : DiffForm d M q) : DiffForm k N q :=
  fun x => (eta (f x)).compContinuousLinearMap (mfderiv (𝓡 k) (𝓡 d) f x)

/-- Pointwise tensor product of a `q`-form and a `p`-form as a continuous multilinear map. -/
noncomputable def tensorMul {d q p : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    (β : DiffForm d M q) (γ : DiffForm d M p) (x : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (q + p) => TangentSpace (𝓡 d) x) ℝ where
  toFun v := β x (fun i => v (Fin.castAdd p i)) * γ x (fun j => v (Fin.natAdd q j))
  map_update_add' := by
    intro _ v i a b
    by_cases h : i.val < q
    · let i₀ : Fin q := ⟨i.val, h⟩
      have hcast : ∀ y,
          (fun k : Fin q => Function.update v i y (Fin.castAdd p k)) =
          Function.update (fun k : Fin q => v (Fin.castAdd p k)) i₀ y := by
        intro y; funext k
        by_cases hk : k = i₀
        · subst hk; have : Fin.castAdd p i₀ = i := Fin.ext rfl; simp [this]
        · have : Fin.castAdd p k ≠ i := fun he => hk (Fin.ext (by simpa [i₀] using congrArg Fin.val he))
          simp [hk, this]
      have hnat : ∀ y,
          (fun k : Fin p => Function.update v i y (Fin.natAdd q k)) =
          (fun k : Fin p => v (Fin.natAdd q k)) := by
        intro y; funext k
        have : Fin.natAdd q k ≠ i := fun he => by
          have := congrArg Fin.val he; simp at this; omega
        exact Function.update_of_ne this _ _
      simp only [hcast, hnat]
      rw [ContinuousAlternatingMap.map_update_add]
      ring
    · let i₀ : Fin p := ⟨i.val - q, by omega⟩
      have hcast : ∀ y,
          (fun k : Fin q => Function.update v i y (Fin.castAdd p k)) =
          (fun k : Fin q => v (Fin.castAdd p k)) := by
        intro y; funext k
        have : Fin.castAdd p k ≠ i := fun he => by
          have := congrArg Fin.val he; simp at this; omega
        exact Function.update_of_ne this _ _
      have hnat : ∀ y,
          (fun k : Fin p => Function.update v i y (Fin.natAdd q k)) =
          Function.update (fun k : Fin p => v (Fin.natAdd q k)) i₀ y := by
        intro y; funext k
        by_cases hk : k = i₀
        · subst hk; have : Fin.natAdd q i₀ = i := Fin.ext (by simp [i₀]; omega); simp [this]
        · have : Fin.natAdd q k ≠ i := fun he => hk (Fin.ext (by
            have := congrArg Fin.val he; simp at this; simp [i₀]; omega))
          simp [hk, this]
      simp only [hcast, hnat]
      rw [ContinuousAlternatingMap.map_update_add]
      ring
  map_update_smul' := by
    intro _ v i c a
    by_cases h : i.val < q
    · let i₀ : Fin q := ⟨i.val, h⟩
      have hcast : ∀ y,
          (fun k : Fin q => Function.update v i y (Fin.castAdd p k)) =
          Function.update (fun k : Fin q => v (Fin.castAdd p k)) i₀ y := by
        intro y; funext k
        by_cases hk : k = i₀
        · subst hk; have : Fin.castAdd p i₀ = i := Fin.ext rfl; simp [this]
        · have : Fin.castAdd p k ≠ i := fun he => hk (Fin.ext (by simpa [i₀] using congrArg Fin.val he))
          simp [hk, this]
      have hnat : ∀ y,
          (fun k : Fin p => Function.update v i y (Fin.natAdd q k)) =
          (fun k : Fin p => v (Fin.natAdd q k)) := by
        intro y; funext k
        have : Fin.natAdd q k ≠ i := fun he => by
          have := congrArg Fin.val he; simp at this; omega
        exact Function.update_of_ne this _ _
      simp only [hcast, hnat]
      rw [ContinuousAlternatingMap.map_update_smul, smul_eq_mul]
      ring
    · let i₀ : Fin p := ⟨i.val - q, by omega⟩
      have hcast : ∀ y,
          (fun k : Fin q => Function.update v i y (Fin.castAdd p k)) =
          (fun k : Fin q => v (Fin.castAdd p k)) := by
        intro y; funext k
        have : Fin.castAdd p k ≠ i := fun he => by
          have := congrArg Fin.val he; simp at this; omega
        exact Function.update_of_ne this _ _
      have hnat : ∀ y,
          (fun k : Fin p => Function.update v i y (Fin.natAdd q k)) =
          Function.update (fun k : Fin p => v (Fin.natAdd q k)) i₀ y := by
        intro y; funext k
        by_cases hk : k = i₀
        · subst hk; have : Fin.natAdd q i₀ = i := Fin.ext (by simp [i₀]; omega); simp [this]
        · have : Fin.natAdd q k ≠ i := fun he => hk (Fin.ext (by
            have := congrArg Fin.val he; simp at this; simp [i₀]; omega))
          simp [hk, this]
      simp only [hcast, hnat]
      rw [ContinuousAlternatingMap.map_update_smul, smul_eq_mul]
      ring
  cont :=
    ((β x).cont.comp (continuous_pi fun i => continuous_apply (Fin.castAdd p i))).mul
      ((γ x).cont.comp (continuous_pi fun j => continuous_apply (Fin.natAdd q j)))

/-- Pointwise wedge product of a `q`-form and a `p`-form with standard shuffle normalization. -/
noncomputable def wedgeForm {d q p : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    (β : DiffForm d M q) (γ : DiffForm d M p) : DiffForm d M (q + p) :=
  fun x =>
    (((q.factorial * p.factorial : ℕ) : ℝ)⁻¹) •
      ContinuousMultilinearMap.alternatization (tensorMul β γ x)

/-- An oriented finite atlas together with a subordinate smooth partition of unity on a smooth
`d`-manifold `M`. -/
structure OrientedAtlas (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E d) M]
    [IsManifold (𝓡 d) ∞ M] where
  ι : Type
  fintype : Fintype ι
  center : ι → M
  cover : (⋃ i : ι, (extChartAt (𝓡 d) (center i)).source) = Set.univ
  oriented : ∀ (i j : ι) (y : E d),
    y ∈ (extChartAt (𝓡 d) (center i)).target →
    (extChartAt (𝓡 d) (center i)).symm y ∈ (extChartAt (𝓡 d) (center j)).source →
    0 < (fderiv ℝ (extChartAt (𝓡 d) (center j) ∘ (extChartAt (𝓡 d) (center i)).symm) y).det
  pou : SmoothPartitionOfUnity ι (𝓡 d) M Set.univ
  subordinate : pou.IsSubordinate (fun i => (extChartAt (𝓡 d) (center i)).source)

/-- Integral of a `d`-form over a smooth manifold equipped with an oriented finite atlas. -/
noncomputable def integrateForm {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    [IsManifold (𝓡 d) ∞ M] (A : OrientedAtlas d M) (eta : DiffForm d M d) : ℝ :=
  letI : Fintype A.ι := A.fintype
  ∑ i : A.ι,
    ∫ y in (extChartAt (𝓡 d) (A.center i)).target,
      A.pou i ((extChartAt (𝓡 d) (A.center i)).symm y) *
        chartForm eta (A.center i) y (fun k => EuclideanSpace.single k 1)

/-- Integral of a `k`-form over the standard `k`-simplex parametrized by
`t : Fin k → ℝ` with `0 ≤ t j` and `∑ j, t j ≤ 1`. -/
noncomputable def integrateSimplex {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E d) M] (σ : (Fin k → ℝ) → M) (eta : DiffForm d M k) : ℝ :=
  let stdS : Set (Fin k → ℝ) := {t | (∀ j, 0 ≤ t j) ∧ (∑ j, t j) ≤ 1}
  ∫ t in stdS,
    eta (σ t) (fun j => mfderiv 𝓘(ℝ, Fin k → ℝ) (𝓡 d) σ t (Pi.single j 1))

/-- A closed oriented embedded `k`-submanifold of `M`, realized as an injective smooth immersion
from a closed oriented smooth `k`-manifold `N`. -/
structure ClosedOrientedSubmanifold (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (E d) M] [IsManifold (𝓡 d) ∞ M] (k : ℕ) where
  N : Type
  topN : TopologicalSpace N
  t2N : @T2Space N topN
  scN : @SecondCountableTopology N topN
  cmpN : @CompactSpace N topN
  chartsN : @ChartedSpace (E k) _ N topN
  smoothN : letI := topN; letI := chartsN; IsManifold (𝓡 k) ∞ N
  atlasN : letI := topN; letI := chartsN; letI := smoothN; OrientedAtlas k N
  emb : N → M
  contMDiff_emb : letI := topN; letI := chartsN; ContMDiff (𝓡 k) (𝓡 d) ∞ emb
  inj_emb : Function.Injective emb
  imm_emb : letI := topN; letI := chartsN; ∀ x : N, Function.Injective (mfderiv (𝓡 k) (𝓡 d) emb x)

/-- Integration current of a closed oriented `k`-submanifold evaluated on a smooth `k`-form. -/
noncomputable def submanifoldCurrent {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E d) M] [IsManifold (𝓡 d) ∞ M]
    (S : ClosedOrientedSubmanifold d M k) (β : DiffForm d M k) : ℝ :=
  letI := S.topN
  letI := S.chartsN
  letI := S.smoothN
  integrateForm S.atlasN (pullbackForm S.emb β)

/-- `S` is homologically trivial if its integration current equals the boundary of a finite
integral smooth `(k + 1)`-chain on all smooth `k`-forms. -/
def IsHomologicallyTrivial {d k : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E d) M] [IsManifold (𝓡 d) ∞ M]
    (S : ClosedOrientedSubmanifold d M k) : Prop :=
  ∃ chain : List (ℤ × ((Fin (k + 1) → ℝ) → M)),
    (∀ entry ∈ chain, ContMDiff 𝓘(ℝ, Fin (k + 1) → ℝ) (𝓡 d) ∞ entry.2) ∧
    ∀ β : DiffForm d M k, IsSmoothForm β →
      submanifoldCurrent S β =
        (chain.map fun entry =>
          (entry.1 : ℝ) * integrateSimplex entry.2 (formExtDeriv β)).sum

/-- Pointwise operator-norm supremum of a `q`-form with respect to the Riemannian metric. -/
noncomputable def formSupNorm {d q : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E d) M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 d) x)]
    (eta : DiffForm d M q) : ℝ :=
  sSup {r : ℝ | ∃ (x : M) (v : Fin q → TangentSpace (𝓡 d) x),
    (∀ i, ‖v i‖ ≤ 1) ∧ r = |eta x v|}

/-- Dual flat norm of a linear functional (current) on smooth `q`-forms. -/
noncomputable def flatNorm {d q : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E d) M] [RiemannianBundle (fun x : M => TangentSpace (𝓡 d) x)]
    (T : DiffForm d M q → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ β : DiffForm d M q,
    IsSmoothForm β ∧ formSupNorm β ≤ 1 ∧ formSupNorm (formExtDeriv β) ≤ 1 ∧ r = |T β|}

theorem main :
    ∀ (q p : ℕ)
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (E (q + (p + 1))) M] [IsManifold (𝓡 (q + (p + 1))) ∞ M]
      [RiemannianBundle (fun x : M => TangentSpace (𝓡 (q + (p + 1))) x)]
      [IsContMDiffRiemannianBundle (𝓡 (q + (p + 1))) ∞ (E (q + (p + 1)))
        (fun x : M => TangentSpace (𝓡 (q + (p + 1))) x)]
      [IsContinuousRiemannianBundle (E (q + (p + 1)))
        (fun x : M => TangentSpace (𝓡 (q + (p + 1))) x)]
      (A : OrientedAtlas (q + (p + 1)) M)
      (α : DiffForm (q + (p + 1)) M p),
      IsSmoothForm α →
      let T : DiffForm (q + (p + 1)) M q → ℝ :=
        fun β => integrateForm A (wedgeForm β (formExtDeriv α))
      ∃ Ss : ℕ → ClosedOrientedSubmanifold (q + (p + 1)) M q,
        (∀ n : ℕ, IsHomologicallyTrivial (Ss n)) ∧
        Tendsto (fun N : ℕ =>
          flatNorm (fun β =>
            ((∑ n ∈ Finset.range (N + 1), submanifoldCurrent (Ss n) β) /
              ((N + 1 : ℕ) : ℝ)) - T β))
          atTop (𝓝 0) := by
  sorry

end OMA.S_mo_413168
