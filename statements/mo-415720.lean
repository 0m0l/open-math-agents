import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# MathOverflow 415720: Topological properties of the dual of differential forms

Source: https://mathoverflow.net/questions/415720

For a bounded open set `U` in `R^n` and a closed Euclidean ball `B = closedBall x_0 R` contained
in `U` (`n >= 1`, `R > 0`), let `D^k(U)` denote the space of smooth compactly supported
differential `k`-forms on `U`, `D_k(U)` its topological dual (the space of `k`-currents on `U`),
`d : D^k(U) -> D^{k+1}(U)` the exterior derivative, `boundary : D_{k+1}(U) -> D_k(U)` the dual
boundary operator, `D_k(B)` the `k`-currents supported in `B`, and `flatNorm` the flat norm
`F(T) = inf { M(T - boundary S) + M(S) : S in D_{k+1}(B) }`.

Let `X` be the set of `0`-currents `b` in `D_0(B)` for which there exists an integer-multiplicity
rectifiable `1`-current `T` in `U` with `boundary T = b`, equipped with the topology induced by
the flat norm. The question asks whether for every point-finite open cover `U_cov` of `X`, the set
`D = { x in X : U_cov is locally finite at x }` is dense in `X`.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology MeasureTheory

namespace OMA.S_mo_415720

/-- Euclidean `n`-space `R^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Space of alternating `k`-covectors on `R^n`. -/
abbrev AltCovector (n k : ℕ) : Type := Euc n [⋀^Fin k]→L[ℝ] ℝ

/-- Smooth compactly supported differential `k`-forms `D^k(U)` on an open set `U` in `R^n`. -/
structure TestForm (n k : ℕ) (U : Set (Euc n)) where
  toFun : Euc n → AltCovector n k
  smooth' : ContDiff ℝ ∞ toFun
  hasCompactSupport' : HasCompactSupport toFun
  tsupport_subset' : tsupport toFun ⊆ U

namespace TestForm

instance instZero {n k : ℕ} {U : Set (Euc n)} : Zero (TestForm n k U) :=
  ⟨⟨0, contDiff_const, HasCompactSupport.zero,
    (tsupport_eq_empty_iff.mpr rfl).trans_subset (empty_subset U)⟩⟩

instance instAdd {n k : ℕ} {U : Set (Euc n)} : Add (TestForm n k U) :=
  ⟨fun η₁ η₂ => ⟨η₁.toFun + η₂.toFun, η₁.smooth'.add η₂.smooth',
    η₁.hasCompactSupport'.add η₂.hasCompactSupport',
    (tsupport_add η₁.toFun η₂.toFun).trans (union_subset η₁.tsupport_subset' η₂.tsupport_subset')⟩⟩

instance instNeg {n k : ℕ} {U : Set (Euc n)} : Neg (TestForm n k U) :=
  ⟨fun η => ⟨-η.toFun, η.smooth'.neg, η.hasCompactSupport'.neg,
    (tsupport_neg η.toFun).trans_subset η.tsupport_subset'⟩⟩

instance instSub {n k : ℕ} {U : Set (Euc n)} : Sub (TestForm n k U) :=
  ⟨fun η₁ η₂ => η₁ + -η₂⟩

instance instSMul {n k : ℕ} {U : Set (Euc n)} : SMul ℝ (TestForm n k U) :=
  ⟨fun c η => ⟨c • η.toFun, contDiff_const.smul η.smooth', η.hasCompactSupport'.smul_left,
    (tsupport_smul_subset_right (fun _ : Euc n => c) η.toFun).trans η.tsupport_subset'⟩⟩

/-- Exterior derivative `d : D^k(U) -> D^{k+1}(U)`. -/
noncomputable def d {n k : ℕ} {U : Set (Euc n)} (η : TestForm n k U) : TestForm n (k + 1) U where
  toFun := extDeriv η.toFun
  smooth' := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Euc n) ℝ).contDiff.comp
    (η.smooth'.fderiv_right (le_of_eq rfl))
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact η.hasCompactSupport'
    ((Function.support_comp_subset (map_zero _) _).trans
      (support_fderiv_subset ℝ))
  tsupport_subset' := (closure_minimal
    ((Function.support_comp_subset (map_zero _) _).trans
      (support_fderiv_subset ℝ))
    (isClosed_tsupport η.toFun)).trans η.tsupport_subset'

end TestForm

/-- The space `D_k(U)` of `k`-currents on `U`: real linear functionals on `D^k(U)` continuous for
the standard LF topology of smooth compactly supported differential forms. -/
structure Current (n k : ℕ) (U : Set (Euc n)) where
  toFun : TestForm n k U → ℝ
  map_add' : ∀ η₁ η₂ : TestForm n k U, toFun (η₁ + η₂) = toFun η₁ + toFun η₂
  map_smul' : ∀ (c : ℝ) (η : TestForm n k U), toFun (c • η) = c * toFun η
  continuous' : ∀ K : Set (Euc n), IsCompact K → K ⊆ U →
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ η : TestForm n k U, tsupport η.toFun ⊆ K →
      |toFun η| ≤ C * ∑ j ∈ Finset.range (m + 1),
        sSup ((fun x => ‖iteratedFDeriv ℝ j η.toFun x‖) '' K)

/-- Difference of two `k`-currents on `U`. -/
noncomputable def subCurrent {n k : ℕ} {U : Set (Euc n)}
    (T₁ T₂ : Current n k U) : Current n k U where
  toFun η := T₁.toFun η - T₂.toFun η
  map_add' η₁ η₂ := sub_add_sub_comm (T₁.toFun η₁) (T₂.toFun η₁) (T₁.toFun η₂) (T₂.toFun η₂) ▸
    congrArg₂ Sub.sub (T₁.map_add' η₁ η₂) (T₂.map_add' η₁ η₂)
  map_smul' c η := (mul_sub c (T₁.toFun η) (T₂.toFun η)).symm ▸
    congrArg₂ Sub.sub (T₁.map_smul' c η) (T₂.map_smul' c η)
  continuous' K hK hKU :=
    let ⟨m₁, C₁, hC₁, h₁⟩ := T₁.continuous' K hK hKU
    let ⟨m₂, C₂, hC₂, h₂⟩ := T₂.continuous' K hK hKU
    ⟨max m₁ m₂, C₁ + C₂, add_nonneg hC₁ hC₂, fun η hη =>
      let f : ℕ → ℝ := fun j => sSup ((fun x => ‖iteratedFDeriv ℝ j η.toFun x‖) '' K)
      have hf : ∀ j, 0 ≤ f j := fun _ => Real.sSup_nonneg (fun _ ⟨_, _, hy⟩ => hy ▸ norm_nonneg _)
      (abs_sub (T₁.toFun η) (T₂.toFun η)).trans
        ((add_le_add
          ((h₁ η hη).trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ (le_max_left m₁ m₂))) (fun j _ _ => hf j)) hC₁))
          ((h₂ η hη).trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ (le_max_right m₁ m₂))) (fun j _ _ => hf j))
            hC₂))).trans_eq (add_mul C₁ C₂ _).symm)⟩

/-- Boundary of a `(k + 1)`-current, defined by duality `(boundary T)(omega) = T(d omega)`. -/
noncomputable def boundaryValue {n k : ℕ} {U : Set (Euc n)} (T : Current n (k + 1) U)
    (η : TestForm n k U) : ℝ :=
  T.toFun η.d

/-- Two functional representations of `k`-currents agree on all test forms. -/
def IsBoundaryOf {n k : ℕ} {U : Set (Euc n)}
    (T : Current n (k + 1) U) (b : Current n k U) : Prop :=
  ∀ η : TestForm n k U, b.toFun η = T.toFun η.d

/-- A current `T` in `D_k(U)` has support contained in `S` (defining `D_k(B)` when `S = B`). -/
def IsSupportedIn {n k : ℕ} {U : Set (Euc n)} (T : Current n k U) (S : Set (Euc n)) : Prop :=
  ∀ η : TestForm n k U, Disjoint (tsupport η.toFun) S → T.toFun η = 0

/-- A test `k`-form has pointwise Federer comass at most `1` (its magnitude on every simple
`k`-vector of Euclidean norm at most `1`, equivalently every pairwise orthogonal tuple of vectors
of norm at most `1`, is at most `1`). -/
def HasComassAtMostOne {n k : ℕ} {U : Set (Euc n)} (η : TestForm n k U) : Prop :=
  ∀ (x : Euc n) (v : Fin k → Euc n),
    (∀ i : Fin k, ‖v i‖ ≤ 1) →
    Pairwise (fun i j : Fin k => @inner ℝ (Euc n) _ (v i) (v j) = 0) →
    |η.toFun x v| ≤ 1

/-- Mass `M(f)` of a linear functional on `D^k(U)`: supremum of `|f(omega)|` over test `k`-forms
of comass at most `1`. -/
noncomputable def massFun {n k : ℕ} {U : Set (Euc n)} (f : TestForm n k U → ℝ) : ENNReal :=
  ⨆ η : {η : TestForm n k U // HasComassAtMostOne η}, ENNReal.ofReal |f η.1|

/-- Mass `M(T)` of a `k`-current `T` in `D_k(U)`. -/
noncomputable def mass {n k : ℕ} {U : Set (Euc n)} (T : Current n k U) : ENNReal :=
  massFun T.toFun

/-- Flat norm `F(T) = inf { M(T - boundary S) + M(S) : S in D_{k+1}(B) }` of a `k`-current `T`. -/
noncomputable def flatNorm {n k : ℕ} {U : Set (Euc n)}
    (B : Set (Euc n)) (T : Current n k U) : ENNReal :=
  ⨅ S : {S : Current n (k + 1) U // IsSupportedIn S B},
    massFun (fun η => T.toFun η - boundaryValue S.1 η) + mass S.1

/-- Topology on a subset `X` of `D_k(B)` induced by the flat-norm pseudometric
`(x, y) |-> F(x - y)`. -/
noncomputable abbrev flatTopology {n k : ℕ} (U B : Set (Euc n))
    (X : Set (Current n k U)) : TopologicalSpace X :=
  TopologicalSpace.generateFrom
    {O : Set X | ∃ (x : X) (r : ENNReal), 0 < r ∧
      O = {y : X | flatNorm B (subCurrent y.1 x.1) < r}}

/-- A subset `M` of `R^n` is countably `1`-rectifiable if `H^1`-almost all of `M` is covered by
countably many Lipschitz images of `R`. -/
def IsCountablyOneRectifiable {n : ℕ} (M : Set (Euc n)) : Prop :=
  ∃ (N₀ : Set (Euc n)) (f : ℕ → ℝ → Euc n) (K : ℕ → NNReal),
    μH[1] N₀ = 0 ∧ (∀ j : ℕ, LipschitzWith (K j) (f j)) ∧ M ⊆ N₀ ∪ ⋃ j : ℕ, range (f j)

/-- Unit vector `u` spans the `1`-dimensional approximate tangent line of `M` at `x`. -/
def HasApproxTangentLine {n : ℕ} (M : Set (Euc n)) (x u : Euc n) : Prop :=
  ‖u‖ = 1 ∧ ∀ g : Euc n → ℝ, Continuous g → HasCompactSupport g →
    Tendsto (fun r : ℝ => r⁻¹ * ∫ y in M, g (r⁻¹ • (y - x)) ∂μH[1])
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t : ℝ, g (t • u)))

/-- A `1`-current `T` in `D_1(U)` is an (integer-multiplicity) rectifiable `1`-current on `U`
(Federer 4.1.28): it is compactly supported in `U` and given by integration against a positive
integer multiplicity `theta` with finite `H^1`-integral and an `H^1`-a.e. approximate unit
tangent vector field `xi` along an `H^1`-measurable countably `1`-rectifiable set `M` in `U`. -/
def IsRectifiableOneCurrent {n : ℕ} (U : Set (Euc n)) (T : Current n 1 U) : Prop :=
  ∃ (K M : Set (Euc n)) (θ : Euc n → ℕ) (ξ : Euc n → Euc n),
    IsCompact K ∧ K ⊆ U ∧ M ⊆ K ∧
    NullMeasurableSet M μH[1] ∧ IsCountablyOneRectifiable M ∧
    AEMeasurable θ (μH[1].restrict M) ∧ (∀ x ∈ M, 1 ≤ θ x) ∧
    (∫⁻ x in M, (θ x : ENNReal) ∂μH[1]) < ⊤ ∧
    AEStronglyMeasurable ξ (μH[1].restrict M) ∧
    (∀ᵐ x ∂(μH[1].restrict M), HasApproxTangentLine M x (ξ x)) ∧
    ∀ η : TestForm n 1 U,
      T.toFun η = ∫ x in M, (θ x : ℝ) * η.toFun x (fun _ => ξ x) ∂μH[1]

/-- The space `X = { b in D_0(B) : exists rectifiable 1-current T with boundary T = b }`. -/
def rectBoundaryZeroCurrents {n : ℕ} (U B : Set (Euc n)) : Set (Current n 0 U) :=
  {b : Current n 0 U | IsSupportedIn b B ∧
    ∃ T : Current n 1 U, IsRectifiableOneCurrent U T ∧ IsBoundaryOf T b}

/-- A collection of subsets `S` of `alpha` is point-finite if every point belongs to at most
finitely many members of `S`. -/
def IsPointFinite {α : Type*} (𝒮 : Set (Set α)) : Prop :=
  ∀ x : α, {s ∈ 𝒮 | x ∈ s}.Finite

/-- A collection `U_cov` of subsets of a topological space is an open cover. -/
def IsOpenCover {α : Type*} [TopologicalSpace α] (𝒰 : Set (Set α)) : Prop :=
  (∀ u ∈ 𝒰, IsOpen u) ∧ ⋃₀ 𝒰 = univ

/-- A collection `S` of subsets of a topological space is locally finite at `x` if some
neighborhood of `x` intersects only finitely many members of `S`. -/
def IsLocallyFiniteAt {α : Type*} [TopologicalSpace α] (𝒮 : Set (Set α)) (x : α) : Prop :=
  ∃ V ∈ 𝓝 x, {s ∈ 𝒮 | (V ∩ s).Nonempty}.Finite

/-- For every dimension `n >= 1`, every bounded open set `U` in `R^n`, every closed Euclidean ball
`B = closedBall x_0 R` contained in `U` (`R > 0`), and every point-finite open cover `U_cov` of
`X = { b in D_0(B) : exists rectifiable 1-current T with boundary T = b }` equipped with the
flat-norm topology, the set `D = { x in X : U_cov is locally finite at x }` is dense in `X`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (U : Set (Euc n)), IsOpen U → Bornology.IsBounded U →
    ∀ (x₀ : Euc n) (R : ℝ), 0 < R → Metric.closedBall x₀ R ⊆ U →
    let B : Set (Euc n) := Metric.closedBall x₀ R
    let X : Set (Current n 0 U) := rectBoundaryZeroCurrents U B
    letI : TopologicalSpace X := flatTopology U B X
    ∀ (𝒰 : Set (Set X)), IsOpenCover 𝒰 → IsPointFinite 𝒰 →
      Dense {x : X | IsLocallyFiniteAt 𝒰 x} := by
  sorry

end OMA.S_mo_415720
