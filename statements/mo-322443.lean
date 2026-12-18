import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Topological Dual of Continuous Sections of a Hermitian Vector Bundle (mo-322443)

Let `X` be a compact Hausdorff space and let `(E, h) → X` be a finite-rank topological Hermitian
vector bundle over `X`. By the Serre–Swan theorem, every such bundle is represented as the image
subbundle `E_P` of a continuous family of orthogonal projections `P : X → End(ℂ^N)` (`P(x)² = P(x)`
and `P(x)* = P(x)`), with fiberwise Hermitian inner product induced from `EuclideanSpace ℂ (Fin N)`
and space of continuous sections `Γ(X, E_P) = {s ∈ C(X, ℂ^N) | ∀ x, P(x)(s(x)) = s(x)}` equipped
with the uniform norm `‖s‖ = sup_{x ∈ X} ‖s(x)‖₂`.

MathOverflow question 322443 asks for a canonical, partition-of-unity-free description of the
topological dual `Γ(X, E_P)*` generalizing the classical Riesz–Markov–Kakutani theorem for
`C(X, ℂ)`. We formalize from first principles:

1. **Canonical variation functional (partition-of-unity-free)**: For every `Λ ∈ Γ(X, E_P)*`, the
   functional `|Λ|(f) = sup {Re(Λ s) | s ∈ Γ(X, E_P), ∀ x, ‖s(x)‖ ≤ f(x)}` on `C(X, ℝ≥0)` is
   positively homogeneous, monotone, **additive** (via the global scalar partition
   `u_ε = (f + ε) / (f + g + 2ε)` without any partition of unity), satisfies `|Λ|(1) = ‖Λ‖`,
   and dominates `‖Λ s‖ ≤ |Λ|(‖s(·)‖)`.
2. **Canonical Riesz–Markov–Kakutani + polar integral representation**: For every `Λ ∈ Γ(X, E_P)*`,
   there exist a **unique** regular Borel measure `ν` on `X` and an `AEStronglyMeasurable` section
   `σ : X → ℂ^N` of `E_P` (`∀ x, P x (σ x) = σ x`) such that:
   - `∫ x, f x ∂ν = |Λ|(f)` for every nonnegative `f ∈ C(X, ℝ)`;
   - `ν.real Set.univ = ‖Λ‖`;
   - `‖Λ s‖ ≤ ∫ x, ‖s(x)‖ ∂ν` for every `s ∈ Γ(X, E_P)`;
   - `Λ s = ∫ x, ⟪σ x, s(x)⟫_ℂ ∂ν` for every `s ∈ Γ(X, E_P)`.
3. **Converse and exact isometry for unit sections**: Every finite regular Borel measure `ν` paired
   with a continuous section `σ ∈ Γ(X, E_P)` defines a functional `Λ ∈ Γ(X, E_P)*` with
   `‖Λ‖ ≤ ∫ x, ‖σ(x)‖ ∂ν`; when `∀ x, ‖σ(x)‖ = 1`, we have exact isometry `‖Λ‖ = ν.real Set.univ`
   and `|Λ|(f) = ∫ x, f x ∂ν` for all nonnegative `f ∈ C(X, ℝ)`.
4. **Canonical isometric identification inside `C(X, ℂ^N)*`**: The orthogonal-projection extension
   `Λ ↦ (f ↦ Λ(P · f))` is a linear isometry from `Γ(X, E_P)*` onto the closed subspace of
   `P`-invariant functionals `{Ψ ∈ C(X, ℂ^N)* | ∀ f, Ψ(P · f) = Ψ f}`.
-/

namespace OMA.S_mo_322443

open scoped InnerProductSpace
open MeasureTheory

/-- A continuous family of orthogonal projections `P : X → End(ℂ^N)` defining a finite-rank
Hermitian vector subbundle `E_P ⊆ X × ℂ^N`. -/
def IsHermitianProj {X : Type*} [TopologicalSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))) : Prop :=
  Continuous P ∧
  (∀ x, P x ∘L P x = P x) ∧
  (∀ x (u v : EuclideanSpace ℂ (Fin N)), ⟪P x u, v⟫_ℂ = ⟪u, P x v⟫_ℂ)

/-- The Banach space `Γ(X, E_P)` of continuous sections of the Hermitian bundle defined by `P`,
equipped with the uniform fiberwise Hermitian norm `‖s‖ = sup_{x ∈ X} ‖s(x)‖₂`. -/
structure SectionSpace {X : Type*} [TopologicalSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))) where
  toFun : C(X, EuclideanSpace ℂ (Fin N))
  proj_eq : ∀ x, P x (toFun x) = toFun x

namespace SectionSpace

noncomputable section

variable {X : Type*} [TopologicalSpace X] {N : ℕ}
variable {P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))}

instance : Zero (SectionSpace P) :=
  ⟨⟨0, fun x => map_zero (P x)⟩⟩

instance : Add (SectionSpace P) :=
  ⟨fun s t => ⟨s.toFun + t.toFun, fun x => by
    change P x (s.toFun x + t.toFun x) = s.toFun x + t.toFun x
    rw [map_add, s.proj_eq x, t.proj_eq x]⟩⟩

instance : Neg (SectionSpace P) :=
  ⟨fun s => ⟨-s.toFun, fun x => by
    change P x (-s.toFun x) = -s.toFun x
    rw [map_neg, s.proj_eq x]⟩⟩

instance : Sub (SectionSpace P) :=
  ⟨fun s t => ⟨s.toFun - t.toFun, fun x => by
    change P x (s.toFun x - t.toFun x) = s.toFun x - t.toFun x
    rw [map_sub, s.proj_eq x, t.proj_eq x]⟩⟩

instance : SMul ℂ (SectionSpace P) :=
  ⟨fun c s => ⟨c • s.toFun, fun x => by
    change P x (c • s.toFun x) = c • s.toFun x
    rw [map_smul, s.proj_eq x]⟩⟩

instance : AddCommGroup (SectionSpace P) where
  add_assoc a b c := by
    cases a with | mk fa ha => cases b with | mk fb hb => cases c with | mk fc hc =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (add_assoc fa fb fc)
  zero_add a := by
    cases a with | mk fa ha =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (zero_add fa)
  add_zero a := by
    cases a with | mk fa ha =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (add_zero fa)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    cases a with | mk fa ha =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (neg_add_cancel fa)
  add_comm a b := by
    cases a with | mk fa ha => cases b with | mk fb hb =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (add_comm fa fb)
  sub_eq_add_neg a b := by
    cases a with | mk fa ha => cases b with | mk fb hb =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (sub_eq_add_neg fa fb)

instance : Module ℂ (SectionSpace P) where
  one_smul a := by
    cases a with | mk fa ha =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (one_smul ℂ fa)
  mul_smul c d a := by
    cases a with | mk fa ha =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (mul_smul c d fa)
  smul_zero c := by
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (by ext x; exact smul_zero c)
  smul_add c a b := by
    cases a with | mk fa ha => cases b with | mk fb hb =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (smul_add c fa fb)
  add_smul c d a := by
    cases a with | mk fa ha =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (add_smul c d fa)
  zero_smul a := by
    cases a with | mk fa ha =>
    exact SectionSpace.mk.injEq _ _ _ _ |>.mpr (zero_smul ℂ fa)

/-- The inclusion `Γ(X, E_P) → C(X, ℂ^N)` as an `AddMonoidHom`. -/
def toFunAddHom : SectionSpace P →+ C(X, EuclideanSpace ℂ (Fin N)) where
  toFun := SectionSpace.toFun
  map_zero' := rfl
  map_add' _ _ := rfl

instance [CompactSpace X] : NormedAddCommGroup (SectionSpace P) :=
  NormedAddCommGroup.induced (SectionSpace P) C(X, EuclideanSpace ℂ (Fin N))
    toFunAddHom (fun a b h => by cases a; cases b; cases h; rfl)

instance [CompactSpace X] : NormedSpace ℂ (SectionSpace P) where
  norm_smul_le c s := by
    change ‖c • s.toFun‖ ≤ ‖c‖ * ‖s.toFun‖
    exact norm_smul_le c s.toFun

end

end SectionSpace

/-- Pointwise orthogonal projection of a continuous map `f : C(X, ℂ^N)` onto `Γ(X, E_P)`. -/
noncomputable def projSection {X : Type*} [TopologicalSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (hP : IsHermitianProj P) (f : C(X, EuclideanSpace ℂ (Fin N))) : SectionSpace P :=
  ⟨⟨fun x => P x (f x), hP.1.clm_apply f.continuous⟩, fun x => by
    exact congrArg (fun T => T (f x)) (hP.2.1 x)⟩

/-- The canonical, partition-of-unity-free variation functional `|Λ|(f)` of a dual element
`Λ ∈ Γ(X, E_P)*` evaluated on a continuous function `f : C(X, ℝ)`. -/
noncomputable def canonicalVariation {X : Type*} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
    (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
    (Λ : SectionSpace P →L[ℂ] ℂ) (f : C(X, ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ s : SectionSpace P, (∀ x, ‖s.toFun x‖ ≤ f x) ∧ r = (Λ s).re}

/-- **Canonical Riesz–Markov–Kakutani duality for continuous sections of a Hermitian vector bundle
(mo-322443)**:
1. Partition-of-unity-free additivity, positive homogeneity, monotonicity, operator-norm
   normalization, and pointwise domination of `canonicalVariation P Λ`.
2. Existence and uniqueness of the canonical regular Borel measure `ν` together with an
   `AEStronglyMeasurable` bundle section `σ` representing `Λ s = ∫ x, ⟪σ x, s(x)⟫_ℂ ∂ν` with
   `ν.real Set.univ = ‖Λ‖`.
3. Converse pairing from any finite regular Borel measure and continuous section, with exact
   isometry and variation recovery for unit sections.
4. Canonical isometric identification of `Γ(X, E_P)*` with the `P`-invariant subspace of
   `C(X, ℂ^N)*`. -/
theorem main :
    -- (1) Canonical variation functional properties (partition-of-unity-free)
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {N : ℕ}
      (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
      (_hP : IsHermitianProj P) (Λ : SectionSpace P →L[ℂ] ℂ),
      (∀ c : ℝ, 0 ≤ c → ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) →
        canonicalVariation P Λ (c • f) = c * canonicalVariation P Λ f) ∧
      (∀ f g : C(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ g x) →
        canonicalVariation P Λ f ≤ canonicalVariation P Λ g) ∧
      (∀ f g : C(X, ℝ), (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
        canonicalVariation P Λ (f + g) =
          canonicalVariation P Λ f + canonicalVariation P Λ g) ∧
      canonicalVariation P Λ (ContinuousMap.const X (1 : ℝ)) = ‖Λ‖ ∧
      (∀ s : SectionSpace P,
        ‖Λ s‖ ≤ canonicalVariation P Λ ⟨fun x => ‖s.toFun x‖, s.toFun.continuous.norm⟩)) ∧
    -- (2) Canonical Riesz–Markov–Kakutani + polar integral representation
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X] {N : ℕ}
      (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
      (_hP : IsHermitianProj P) (Λ : SectionSpace P →L[ℂ] ℂ),
      ∃ (ν : Measure X) (σ : X → EuclideanSpace ℂ (Fin N)),
        ν.Regular ∧
        IsFiniteMeasure ν ∧
        AEStronglyMeasurable σ ν ∧
        (∀ x, P x (σ x) = σ x) ∧
        (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν = canonicalVariation P Λ f) ∧
        ν.real Set.univ = ‖Λ‖ ∧
        (∀ s : SectionSpace P, ‖Λ s‖ ≤ ∫ x, ‖s.toFun x‖ ∂ν) ∧
        (∀ s : SectionSpace P, Λ s = ∫ x, ⟪σ x, s.toFun x⟫_ℂ ∂ν) ∧
        (∀ ν' : Measure X, ν'.Regular →
          (∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → ∫ x, f x ∂ν' = canonicalVariation P Λ f) →
          ν' = ν)) ∧
    -- (3) Converse pairing and exact isometry for unit sections
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [MeasurableSpace X] [BorelSpace X] {N : ℕ}
      (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
      (_hP : IsHermitianProj P) (ν : Measure X) [IsFiniteMeasure ν]
      (σ : SectionSpace P),
      ∃ Λ : SectionSpace P →L[ℂ] ℂ,
        (∀ s : SectionSpace P, Λ s = ∫ x, ⟪σ.toFun x, s.toFun x⟫_ℂ ∂ν) ∧
        ‖Λ‖ ≤ ∫ x, ‖σ.toFun x‖ ∂ν ∧
        ((∀ x, ‖σ.toFun x‖ = 1) →
          ‖Λ‖ = ν.real Set.univ ∧
          ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → canonicalVariation P Λ f = ∫ x, f x ∂ν)) ∧
    -- (4) Canonical isometric identification of Γ(X, E_P)* inside C(X, ℂ^N)*
    (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {N : ℕ}
      (P : X → (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)))
      (hP : IsHermitianProj P),
      ∃ E : (SectionSpace P →L[ℂ] ℂ) →ₗ[ℂ]
          (C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] ℂ),
        (∀ Λ f, E Λ f = Λ (projSection P hP f)) ∧
        (∀ Λ, ‖E Λ‖ = ‖Λ‖) ∧
        (∀ Λ f, E Λ (projSection P hP f).toFun = E Λ f) ∧
        (∀ Ψ : C(X, EuclideanSpace ℂ (Fin N)) →L[ℂ] ℂ,
          (∀ f, Ψ (projSection P hP f).toFun = Ψ f) →
          ∃! Λ, E Λ = Ψ)) := by
  sorry

end OMA.S_mo_322443
