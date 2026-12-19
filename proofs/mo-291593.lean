import OMAStatements.S_mo_291593
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.ProperSpace.Real

namespace Mathoverflow291593

open Real (exp_le_one_iff exp_lt_one_iff exp_le_exp exp_lt_exp exp_nat_mul exp_add exp_sub
  exp_neg exp_mul exp_pos exp_zero exp_log exp_bound one_le_exp add_one_le_exp
  sum_le_exp_of_nonneg continuous_exp tendsto_exp_neg_atTop_nhds_zero tendsto_exp_atTop
  hasDerivAt_exp exp sqrt_le_sqrt sqrt_lt_sqrt sqrt_nonneg sqrt_pos sqrt_sq_eq_abs sqrt_sq
  sq_sqrt sqrt_one lt_sqrt_of_sq_lt continuous_sqrt sqrt log_le_iff_le_exp log_le_log log_exp
  log_mul log_div log_nonneg log cosh_sq_sub_sinh_sq cosh_pos cosh_sub continuous_cosh cosh
  continuous_sinh sinh rpow_le_rpow_of_exponent_le rpow_le_rpow rpow_natCast rpow_add rpow_mul
  rpow_neg rpow_nonneg mul_rpow inv_rpow volume_real_Icc_of_le norm_eq_abs norm_of_nonneg)
open Finset (sum_congr sum_const sum_le_sum_of_subset_of_nonneg sum_le_sum sum_nonneg
  sum_add_distrib sum_sub_distrib sum_eq_zero sum_eq_single sum_insert sum_range_succ
  sum_range_zero sum_biUnion sum_image sum_filter sum_product_right sum_bij mul_sum sum_mul
  prod_const prod_le_prod prod_mul_distrib mem_range mem_filter mem_map mem_biUnion mem_product
  mem_erase mem_insert card_univ card_filter_le card_insert_le inf'_le filter_biUnion
  disjoint_filter_filter)
open ENNReal (ofReal_lt_ofReal_iff ofReal_le_ofReal ofReal_mul ofReal_pos ofReal_prod_of_nonneg
  toReal_ofReal toReal_nonneg toReal_mono toReal_mul ofReal)
open FreeGroup (isReduced_cons_cons isReduced_toWord IsReduced mk_toWord lift_mk of_injective)
open Multiplicative (toAdd ofAdd)
open ContinuousLinearMap (inCoordinates)
open Function (Injective)
open Int (natCast_natAbs natAbs_ne_zero natAbs)
open Filter (eventually_atTop frequently_atTop)
open EuclideanSpace (single)
open Nat (lt_floor_add_one ceil_lt_add_one floor_le le_floor le_ceil lt_succ_of_le succ_le_succ
  one_le_iff_ne_zero one_le_floor_iff)
open Fintype (card_fin card_pi card_prod card_bool equivFin piFinset mem_piFinset)
open List (mem_cons_self mem_cons_of_mem mem_cons cons_ne_nil ne_nil_of_mem length_singleton
  length_cons length_pos_iff ofFn_get get_mem)

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)
lemma mul_le_l {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc
lemma mul_le_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
lemma div_le_l {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a / b ≤ a / c :=
  div_le_div_of_nonneg_left ha hc h
lemma div_le_r {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  div_le_div_of_nonneg_right h hc

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Bundle ContDiff ENNReal Topology

/-! ### Section 1: Textbook Riemannian, Cartan-Hadamard, and orbital counting definitions -/

/-- A vector field `X` on a smooth `n`-manifold `M` is `C^∞` smooth as a section of the tangent
bundle. -/
def IsSmoothVectorField (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : (x : M) → TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
    (fun x : M => (X x : TangentBundle (𝓡 n) M))

/-- Riemann curvature operator `R(X, Y) Z = ∇_X(∇_Y Z) - ∇_Y(∇_X Z) - ∇_{[X, Y]} Z`. -/
noncomputable def riemannCurvature (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _))
    (X Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) : TangentSpace (𝓡 n) x :=
  cov (fun y => cov Z y (Y y)) x (X x) - cov (fun y => cov Z y (X y)) x (Y x) -
    cov Z x (VectorField.mlieBracket (𝓡 n) X Y x)

/-- Metric-compatible and torsion-free (Levi-Civita) connection on the tangent bundle. -/
def IsLeviCivitaConnection (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)) : Prop :=
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  cov.IsMetricCompatible ∧ cov.torsion = 0

/-- The Gram area-squared `‖v‖^2 ‖w‖^2 - ⟪v, w⟫^2` of a pair of tangent vectors `v, w`. -/
noncomputable def planeAreaSq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v w : V) : ℝ :=
  @inner ℝ V _ v v * @inner ℝ V _ w w - (@inner ℝ V _ v w) ^ 2

/-- Nonpositive sectional curvature `K(σ) ≤ 0` on all nondegenerate tangent 2-planes. -/
def HasNonposSectionalCurvature (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧ ∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
        IsSmoothVectorField n X → IsSmoothVectorField n Y →
          ∀ x : M, @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ≤ 0

/-- Two-sided sectional curvature pinching `k₁ ≤ K(σ) ≤ k₂` on all tangent 2-planes. -/
def HasPinchedSectionalCurvature (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (k₁ k₂ : ℝ) : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧ ∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
        IsSmoothVectorField n X → IsSmoothVectorField n Y → ∀ x : M, k₁ * planeAreaSq (X x) (Y x) ≤
              @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ∧
            @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) ≤
              k₂ * planeAreaSq (X x) (Y x)

/-- Constant sectional curvature `K(σ) = k` on all nondegenerate tangent 2-planes. -/
def HasConstantSectionalCurvature (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (k : ℝ) : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧ ∀ X Y : (x : M) → TangentSpace (𝓡 n) x,
        IsSmoothVectorField n X → IsSmoothVectorField n Y → ∀ x : M,
            @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x) =
              k * planeAreaSq (X x) (Y x)

/-- Cartan-Hadamard `n`-manifold: complete, connected, simply connected, and `K ≤ 0`. -/
def IsCartanHadamardManifold (n : ℕ) (M : Type*) [MetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    [IsRiemannianManifold (𝓡 n) M] : Prop :=
  CompleteSpace M ∧ ConnectedSpace M ∧ SimplyConnectedSpace M ∧ HasNonposSectionalCurvature n M

/-- Canonical Riemannian volume measure predicate on a smooth Riemannian `n`-manifold. -/
def IsRiemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
    μ s = ∫⁻ y in e '' s, ofReal (sqrt ((Matrix.of fun i j : Fin n =>
        @inner ℝ (TangentSpace (𝓡 n) (e.symm y)) _ (mfderiv (𝓡 n) (𝓡 n) e.symm y (single i 1))
          (mfderiv (𝓡 n) (𝓡 n) e.symm y (single j 1))).det))

/-- Properly discontinuous (discrete) subgroup `Γ ≤ (M ≃ᵢ M)`. -/
def IsDiscreteIsometrySubgroup {M : Type*} [MetricSpace M] (Γ : Subgroup (M ≃ᵢ M)) : Prop :=
  ∀ ⦃K L : Set M⦄, IsCompact K → IsCompact L → {γ : Γ | (⇑γ.1 '' K ∩ L).Nonempty}.Finite

/-- Cocompact discrete isometry subgroup `Γ ≤ (M ≃ᵢ M)`. -/
def IsCocompactIsometrySubgroup {M : Type*} [MetricSpace M] (Γ : Subgroup (M ≃ᵢ M)) : Prop :=
  ∃ x : M, ∃ D : ℝ, 0 < D ∧ ∀ y : M, ∃ γ : Γ, dist (γ.1 x) y ≤ D

/-- The orbital counting function `N_Γ(x, ρ) = #{γ ∈ Γ : dist x (γ x) ≤ ρ}`. -/
noncomputable def orbitalCount {M : Type*} [MetricSpace M]
    (Γ : Subgroup (M ≃ᵢ M)) (x : M) (ρ : ℝ) : ℕ :=
  Set.ncard {γ : Γ | dist x (γ.1 x) ≤ ρ}

/-- The Riemannian volume `V(x, ρ) = Vol(B(x, ρ))` of the open metric ball of radius `ρ` centered
at `x`. -/
noncomputable def ballVolume {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (x : M) (ρ : ℝ) : ℝ :=
  (μ (Metric.ball x ρ)).toReal

/-- The normalized orbital counting ratio `N_Γ(x, ρ) / V(x, ρ)`. -/
noncomputable def orbitalVolumeRatio {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)) (x : M) (ρ : ℝ) : ℝ :=
  (orbitalCount Γ x ρ : ℝ) / ballVolume μ x ρ

/-- Eventual quasi-decreasing property of `N_Γ(x, ρ) / V(x, ρ)` (MathOverflow #291593). -/
def IsOrbitalVolumeQuasiDecreasing {M : Type*} [MetricSpace M] [MeasurableSpace M]
    (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)) (x : M) : Prop :=
  ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₀ ≤ ρ₁ → ρ₁ ≤ ρ₂ →
      orbitalVolumeRatio μ Γ x ρ₂ ≤ C * orbitalVolumeRatio μ Γ x ρ₁

/-- Asymptotic equivalence of `F : ℝ → ℝ` to an eventually positive nonincreasing profile. -/
def IsAsymptoticallyDecreasing (F : ℝ → ℝ) : Prop :=
  ∃ G : ℝ → ℝ, Antitone G ∧ (∀ᶠ ρ in atTop, 0 < G ρ) ∧ Tendsto (fun ρ => F ρ / G ρ) atTop (nhds 1)

/-- Poincaré critical exponent `δ(Γ) = inf {s ≥ 0 : ∑_{γ ∈ Γ} exp (-s d(x, γ x)) < ∞}`. -/
noncomputable def criticalExponent {M : Type*} [MetricSpace M]
    (Γ : Subgroup (M ≃ᵢ M)) (x : M) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ => exp (-s * dist x (γ.1 x)))}

/-! #### Foundational lemmas on curvature pinching, discreteness, and asymptotic monotonicity -/
lemma planeAreaSq_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v w : V) : 0 ≤ planeAreaSq v w := by
  unfold planeAreaSq
  have hcs := abs_real_inner_le_norm v w
  have hsq : (@inner ℝ V _ v w) ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 := by
    rw [← sq_abs (@inner ℝ V _ v w)]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hsq; linarith
lemma HasPinchedSectionalCurvature.hasNonposSectionalCurvature {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    {k₁ k₂ : ℝ} (h : HasPinchedSectionalCurvature n M k₁ k₂) (hk₂ : k₂ ≤ 0) :
    HasNonposSectionalCurvature n M := by
  rcases h with ⟨cov, hlc, hcurv⟩
  refine ⟨cov, hlc, fun X Y hX hY x => (hcurv X Y hX hY x).2.trans ?_⟩
  exact mul_nonpos_of_nonpos_of_nonneg hk₂ (planeAreaSq_nonneg (X x) (Y x))
lemma HasConstantSectionalCurvature.hasPinchedSectionalCurvature {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    {k : ℝ} (h : HasConstantSectionalCurvature n M k) :
    HasPinchedSectionalCurvature n M k k := by
  rcases h with ⟨cov, hlc, hcurv⟩
  exact ⟨cov, hlc, fun X Y hX hY x => by rw [hcurv X Y hX hY x]; exact ⟨le_rfl, le_rfl⟩⟩
lemma HasConstantSectionalCurvature.hasNonposSectionalCurvature {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    {k : ℝ} (h : HasConstantSectionalCurvature n M k) (hk : k ≤ 0) :
    HasNonposSectionalCurvature n M :=
  h.hasPinchedSectionalCurvature.hasNonposSectionalCurvature hk

/-- Uniqueness of the Riemannian volume measure on a second-countable Riemannian manifold. -/
theorem isRiemannianVolume_unique {n : ℕ} {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ₁ μ₂ : Measure M}
    (h₁ : IsRiemannianVolume n M μ₁) (h₂ : IsRiemannianVolume n M μ₂) :
    μ₁ = μ₂ := by
  obtain ⟨c, hc_count, hc_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : M => (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x => (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source)
  have hfull : (⋃ x ∈ c, (chartAt (EuclideanSpace ℝ (Fin n)) x).source) = Set.univ := by
    rw [hc_cov]
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, mem_chart_source (Euc n) x⟩
  classical
  have _ : Countable c := hc_count.to_subtype
  obtain ⟨f_enc, hf_inj⟩ := exists_injective_nat c
  let U : ℕ → Set M := fun k => if h : ∃ i : c, f_enc i = k then
      (chartAt (EuclideanSpace ℝ (Fin n)) (Classical.choose h).1).source
    else ∅
  have hU_meas : ∀ k : ℕ, MeasurableSet (U k) := fun k => by
    dsimp only [U]
    split_ifs with h
    · exact (chartAt (EuclideanSpace ℝ (Fin n)) (Classical.choose h).1).open_source.measurableSet
    · exact MeasurableSet.empty
  ext s hs
  have huniv : (⋃ k : ℕ, U k) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have hy : y ∈ ⋃ x ∈ c, (chartAt (EuclideanSpace ℝ (Fin n)) x).source := by rw [hfull]; trivial
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hxc, hyx⟩
    refine Set.mem_iUnion.mpr ⟨f_enc ⟨x, hxc⟩, ?_⟩
    have hex : ∃ i : c, f_enc i = f_enc ⟨x, hxc⟩ := ⟨⟨x, hxc⟩, rfl⟩
    have hch : Classical.choose hex = ⟨x, hxc⟩ := hf_inj (Classical.choose_spec hex)
    dsimp only [U]; rw [dif_pos hex, hch]; exact hyx
  have hdecomp : s = ⋃ k : ℕ, s ∩ disjointed U k := by
    rw [← Set.inter_iUnion, iUnion_disjointed, huniv, Set.inter_univ]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => s ∩ disjointed U k) :=
    (disjoint_disjointed U).mono fun _ _ hij =>
      hij.mono Set.inter_subset_right Set.inter_subset_right
  have hpiece_meas : ∀ k : ℕ, MeasurableSet (s ∩ disjointed U k) :=
    fun k => hs.inter (MeasurableSet.disjointed hU_meas k)
  rw [hdecomp, measure_iUnion hdisj hpiece_meas, measure_iUnion hdisj hpiece_meas]
  refine tsum_congr fun k => ?_
  have hsub : s ∩ disjointed U k ⊆ U k := Set.inter_subset_right.trans (disjointed_subset U k)
  dsimp only [U] at hsub
  split_ifs at hsub with h
  · have hmem : chartAt (EuclideanSpace ℝ (Fin n)) (Classical.choose h).1 ∈ atlas (Euc n) M :=
      chart_mem_atlas (Euc n) (Classical.choose h).1
    exact (h₁ _ hmem _ (hpiece_meas k) hsub).trans (h₂ _ hmem _ (hpiece_meas k) hsub).symm
  · rw [Set.subset_empty_iff.mp hsub, measure_empty, measure_empty]

/-- On a proper metric space, `Γ ≤ (M ≃ᵢ M)` is discrete iff all orbital balls are finite. -/
theorem isDiscreteIsometrySubgroup_iff_orbital_finite {M : Type*} [MetricSpace M] [ProperSpace M]
    (Γ : Subgroup (M ≃ᵢ M)) :
    IsDiscreteIsometrySubgroup Γ ↔ ∀ (x : M) (ρ : ℝ), {γ : Γ | dist x (γ.1 x) ≤ ρ}.Finite := by
  refine ⟨fun hΓ x ρ => ?_, fun horb K L hK hL => ?_⟩
  · refine (hΓ (isCompact_singleton (x := x)) (isCompact_closedBall x ρ)).subset ?_
    intro γ hγ
    refine ⟨γ.1 x, Set.mem_image_of_mem _ rfl, ?_⟩
    rw [mem_closedBall, dist_comm]; exact hγ
  · rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · refine Set.Finite.subset Set.finite_empty ?_
      intro γ ⟨y, hy, _⟩; simp only [Set.image_empty, Set.mem_empty_iff_false] at hy
    · obtain ⟨rK, hrK⟩ := hK.isBounded.subset_closedBall x
      obtain ⟨rL, hrL⟩ := hL.isBounded.subset_closedBall x
      refine (horb x (rK + rL)).subset ?_
      rintro γ ⟨_, ⟨y, hyK, rfl⟩, hyL⟩
      have h1 : dist y x ≤ rK := mem_closedBall.mp (hrK hyK)
      have h2 : dist (γ.1 y) x ≤ rL := mem_closedBall.mp (hrL hyL)
      change dist x (γ.1 x) ≤ rK + rL
      calc dist x (γ.1 x)
          ≤ dist x (γ.1 y) + dist (γ.1 y) (γ.1 x) := dist_triangle _ _ _
        _ = dist (γ.1 y) x + dist y x := by rw [dist_comm x (γ.1 y), γ.1.dist_eq]
        _ ≤ rK + rL := by linarith
lemma orb_fin {M : Type*} [MetricSpace M] [ProperSpace M]
    {Γ : Subgroup (M ≃ᵢ M)} (hΓ : IsDiscreteIsometrySubgroup Γ) (x : M) (ρ : ℝ) :
    {γ : Γ | dist x (γ.1 x) ≤ ρ}.Finite :=
  (isDiscreteIsometrySubgroup_iff_orbital_finite Γ).mp hΓ x ρ
lemma orbitalCount_pos {M : Type*} [MetricSpace M] [ProperSpace M]
    {Γ : Subgroup (M ≃ᵢ M)} (hΓ : IsDiscreteIsometrySubgroup Γ) (x : M) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < orbitalCount Γ x ρ :=
  (Set.ncard_pos (orb_fin hΓ x ρ)).mpr ⟨1, by simpa using hρ⟩
lemma orbitalCount_mono {M : Type*} [MetricSpace M] [ProperSpace M]
    {Γ : Subgroup (M ≃ᵢ M)} (hΓ : IsDiscreteIsometrySubgroup Γ) (x : M)
    {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    orbitalCount Γ x ρ₁ ≤ orbitalCount Γ x ρ₂ :=
  ncard_le_ncard (fun _ hγ => le_trans hγ h) (orb_fin hΓ x ρ₂)
lemma orb_bp_le {M : Type*} [MetricSpace M] [ProperSpace M]
    {Γ : Subgroup (M ≃ᵢ M)} (hΓ : IsDiscreteIsometrySubgroup Γ) (x y : M) (ρ : ℝ) :
    orbitalCount Γ x ρ ≤ orbitalCount Γ y (ρ + 2 * dist x y) := by
  refine ncard_le_ncard (fun γ hγ => ?_) (orb_fin hΓ y (ρ + 2 * dist x y))
  change dist y (γ.1 y) ≤ ρ + 2 * dist x y
  have h1 : dist y (γ.1 y) ≤ dist y x + dist x (γ.1 x) + dist (γ.1 x) (γ.1 y) :=
    dist_triangle4 y x (γ.1 x) (γ.1 y)
  rw [dist_comm y x, γ.1.dist_eq] at h1
  have hγ' : dist x (γ.1 x) ≤ ρ := hγ
  linarith

/-- Asymptotic decrease of `N_Γ(x, ρ) / V(x, ρ)` implies `IsOrbitalVolumeQuasiDecreasing`. -/
theorem isOrbitalVolumeQuasiDecreasing_of_isAsymptoticallyDecreasing {M : Type*} [MetricSpace M]
    [MeasurableSpace M] {μ : Measure M} {Γ : Subgroup (M ≃ᵢ M)} {x : M}
    (h : IsAsymptoticallyDecreasing (orbitalVolumeRatio μ Γ x)) :
    IsOrbitalVolumeQuasiDecreasing μ Γ x := by
  rcases h with ⟨G, hG_anti, hG_pos, hlim⟩
  have hband : ∀ᶠ ρ in atTop, (1 / 2 : ℝ) < orbitalVolumeRatio μ Γ x ρ / G ρ ∧
        orbitalVolumeRatio μ Γ x ρ / G ρ < (3 / 2 : ℝ) :=
    hlim.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  rcases (eventually_atTop.mp (hG_pos.and hband)) with ⟨R, hR⟩
  refine ⟨max R 1, by positivity, 3, by norm_num, fun ρ₁ ρ₂ _ hρ₁ hρ₂ => ?_⟩
  have h1R : R ≤ ρ₁ := (le_max_left R 1).trans hρ₁
  have h2R : R ≤ ρ₂ := h1R.trans hρ₂
  obtain ⟨hG1, h1_lo, _⟩ := hR ρ₁ h1R
  obtain ⟨hG2, _, h2_hi⟩ := hR ρ₂ h2R
  have hlo : (1 / 2 : ℝ) * G ρ₁ < orbitalVolumeRatio μ Γ x ρ₁ := (lt_div_iff₀ hG1).mp h1_lo
  have hhi : orbitalVolumeRatio μ Γ x ρ₂ < (3 / 2 : ℝ) * G ρ₂ := (div_lt_iff₀ hG2).mp h2_hi
  have hmono : G ρ₂ ≤ G ρ₁ := hG_anti hρ₂
  linarith
lemma not_qd_jmp {M : Type*} [MetricSpace M]
    [MeasurableSpace M] {μ : Measure M} {Γ : Subgroup (M ≃ᵢ M)} {x : M}
    (hjump : ∀ R C : ℝ, 0 ≤ R → 0 < C → ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ R ≤ ρ₁ ∧ ρ₁ ≤ ρ₂ ∧
        C * orbitalVolumeRatio μ Γ x ρ₁ < orbitalVolumeRatio μ Γ x ρ₂) :
    ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x := by
  rintro ⟨ρ₀, hρ₀, C, hC, hle⟩
  obtain ⟨ρ₁, ρ₂, hpos, h1, h12, hgt⟩ := hjump ρ₀ C hρ₀ hC
  exact not_le_of_gt hgt (hle ρ₁ ρ₂ hpos h1 h12)

/-! ### Section 2: Universal positive theorems — homogeneous spaces, cocompact groups, and `ℝ^n` -/

/-- Radius-dependent ball volumes `V(x, ρ) = V(y, ρ)` with `0 < V(x, ρ) < ∞` for `ρ > 0`. -/
def HasHomogeneousBalls {M : Type*} [MetricSpace M] [MeasurableSpace M] (μ : Measure M) : Prop :=
  (∀ (x y : M) {r : ℝ}, 0 < r → μ (Metric.ball x r) = μ (Metric.ball y r)) ∧
    ∀ (x : M) {r : ℝ}, 0 < r → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤
lemma HasHomogeneousBalls.ballVolume_pos {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {μ : Measure M} (hμ : HasHomogeneousBalls μ) (x : M) {r : ℝ} (hr : 0 < r) :
    0 < ballVolume μ x r :=
  ENNReal.toReal_pos (hμ.2 x hr).1.ne' (hμ.2 x hr).2.ne
lemma HasHomogeneousBalls.ballVolume_eq {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {μ : Measure M} (hμ : HasHomogeneousBalls μ) (x y : M) {r : ℝ} (hr : 0 < r) :
    ballVolume μ x r = ballVolume μ y r :=
  congrArg ENNReal.toReal (hμ.1 x y hr)
lemma card_separated_le_ballVolume_div {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} (hμ : HasHomogeneousBalls μ)
    (x : M) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) {A : Set M}
    (hA_sub : A ⊆ closedBall x R)
    (hA_sep : A.Pairwise fun y z => δ ≤ dist y z) :
    A.Finite ∧ (A.ncard : ℝ) ≤ ballVolume μ x (R + δ / 2) / ballVolume μ x (δ / 2) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hRδ : 0 < R + δ / 2 := by linarith
  have hdisj : A.PairwiseDisjoint fun y => Metric.ball y (δ / 2) := by
    intro y hy z hz hyz
    refine Metric.ball_disjoint_ball ?_
    have h := hA_sep hy hz hyz
    linarith
  have hsub_ball : ∀ y ∈ A, Metric.ball y (δ / 2) ⊆ Metric.ball x (R + δ / 2) := by
    intro y hy w hw; rw [mem_ball] at hw ⊢
    have hyx : dist y x ≤ R := mem_closedBall.mp (hA_sub hy)
    calc dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
      _ < δ / 2 + R := by linarith
      _ = R + δ / 2 := add_comm _ _
  have hfin_bound : ∀ F : Finset M, (↑F : Set M) ⊆ A →
      (F.card : ℝ) * ballVolume μ x (δ / 2) ≤ ballVolume μ x (R + δ / 2) := by
    intro F hFA
    have hle : (∑ y ∈ F, μ (Metric.ball y (δ / 2))) ≤ μ (Metric.ball x (R + δ / 2)) := by
      rw [← measure_biUnion_finset (hdisj.subset hFA) (fun _ _ => isOpen_ball.measurableSet)]
      exact measure_mono (Set.iUnion₂_subset fun y hy => hsub_ball y (hFA hy))
    have hconst : ∑ y ∈ F, μ (Metric.ball y (δ / 2)) = F.card • μ (Metric.ball x (δ / 2)) := by
      rw [← sum_const]; exact sum_congr rfl fun y _ => (hμ.1 x y hδ2).symm
    rw [hconst, nsmul_eq_mul] at hle
    have htop : (F.card : ℝ≥0∞) * μ (Metric.ball x (δ / 2)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hμ.2 x hδ2).2.ne
    have hreal := (ENNReal.toReal_le_toReal htop (hμ.2 x hRδ).2.ne).mpr hle
    simpa only [toReal_mul, ENNReal.toReal_natCast, ballVolume] using hreal
  have hvpos : 0 < ballVolume μ x (δ / 2) := hμ.ballVolume_pos x hδ2
  obtain ⟨N, hN⟩ := exists_nat_gt (ballVolume μ x (R + δ / 2) / ballVolume μ x (δ / 2))
  have hAfin : A.Finite := by
    by_contra hinf
    obtain ⟨F, hFA, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hb : (F.card : ℝ) ≤ ballVolume μ x (R + δ / 2) / ballVolume μ x (δ / 2) :=
      (le_div_iff₀ hvpos).mpr (hfin_bound F hFA)
    rw [hFcard] at hb; exact not_lt_of_ge hb hN
  refine ⟨hAfin, (le_div_iff₀ hvpos).mpr ?_⟩
  simpa only [Set.Finite.coe_toFinset, Set.ncard_eq_toFinset_card A hAfin] using
    hfin_bound hAfin.toFinset (by simp)

/-- Universal homogeneous covering inequality. -/
theorem homogeneous_orbitalCount_covering {M : Type*} [MetricSpace M] [ProperSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} (hμ : HasHomogeneousBalls μ)
    {Γ : Subgroup (M ≃ᵢ M)} (hΓ : IsDiscreteIsometrySubgroup Γ)
    (x : M) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 ≤ ρ₂) :
    (orbitalCount Γ x ρ₂ : ℝ) ≤
      (ballVolume μ x (ρ₂ + ρ₁ / 4) / ballVolume μ x (ρ₁ / 4)) * (orbitalCount Γ x ρ₁ : ℝ) := by
  let S : Set M := (fun γ : Γ => γ.1 x) '' {γ : Γ | dist x (γ.1 x) ≤ ρ₂}
  have hS_sub : S ⊆ closedBall x ρ₂ := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [mem_closedBall, dist_comm]; exact hγ
  have hS_fin : S.Finite := (orb_fin hΓ x ρ₂).image _
  let P : Set (Set M) := {A | A ⊆ S ∧ A.Pairwise fun y z => ρ₁ / 2 ≤ dist y z}
  have hP_fin : P.Finite := hS_fin.finite_subsets.subset fun A hA => hA.1
  have hP_ne : P.Nonempty := ⟨∅, Set.empty_subset _, Set.pairwise_empty _⟩
  obtain ⟨A, hA_max⟩ := hP_fin.exists_maximal hP_ne
  have hA_sub : A ⊆ S := hA_max.prop.1
  have hA_sep : A.Pairwise fun y z => ρ₁ / 2 ≤ dist y z := hA_max.prop.2
  have hA_cov : ∀ z ∈ S, ∃ a ∈ A, dist z a < ρ₁ / 2 := by
    intro z hz
    by_contra hno
    have hinsert : insert z A ∈ P := by
      refine ⟨Set.insert_subset hz hA_sub, hA_sep.insert fun a ha hza => ?_⟩
      have hge : ρ₁ / 2 ≤ dist z a := le_of_not_gt fun hlt => hno ⟨a, ha, hlt⟩
      exact ⟨hge, by rwa [dist_comm]⟩
    have hsub : insert z A ⊆ A := hA_max.le_of_ge hinsert (Set.subset_insert z A)
    have hzA : z ∈ A := hsub (Set.mem_insert z A)
    exact hno ⟨z, hzA, by simpa using half_pos hρ₁⟩
  have hA_card : A.Finite ∧
      (A.ncard : ℝ) ≤ ballVolume μ x (ρ₂ + ρ₁ / 4) / ballVolume μ x (ρ₁ / 4) := by
    have h := card_separated_le_ballVolume_div hμ x hρ₂ (half_pos hρ₁) (hA_sub.trans hS_sub) hA_sep
    have heq : ρ₁ / 2 / 2 = ρ₁ / 4 := by ring
    rwa [heq] at h
  let G₂ : Set Γ := {γ : Γ | dist x (γ.1 x) ≤ ρ₂}
  have hG₂_fin : G₂.Finite := orb_fin hΓ x ρ₂
  have hG₂_cov : G₂ ⊆ ⋃ a ∈ A, {γ : Γ | dist (γ.1 x) a < ρ₁ / 2} := by
    intro γ hγ
    obtain ⟨a, ha, hlt⟩ := hA_cov (γ.1 x) ⟨γ, hγ, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨a, ha, hlt⟩
  have hfiber : ∀ a ∈ A, ({γ : Γ | dist (γ.1 x) a < ρ₁ / 2} ∩ G₂).ncard ≤ orbitalCount Γ x ρ₁ := by
    intro a ha
    obtain ⟨γ₀, _, rfl⟩ := hA_sub ha
    have hfin₁ : {γ : Γ | dist x (γ.1 x) ≤ ρ₁}.Finite := orb_fin hΓ x ρ₁
    refine Set.ncard_le_ncard_of_injOn (fun γ => γ₀⁻¹ * γ) ?_ (fun _ _ _ _ h => mul_left_cancel h)
      hfin₁
    rintro γ ⟨hγa, _⟩
    change dist x ((γ₀⁻¹ * γ).1 x) ≤ ρ₁
    have heq : dist x ((γ₀⁻¹ * γ).1 x) = dist (γ₀.1 x) (γ.1 x) := by
      have h := γ₀.1.dist_eq x ((γ₀⁻¹ * γ).1 x)
      have happ : γ₀.1 ((γ₀⁻¹ * γ).1 x) = γ.1 x := by
        change (γ₀ * (γ₀⁻¹ * γ)).1 x = γ.1 x; rw [mul_inv_cancel_left]
      rw [happ] at h; exact h.symm
    rw [heq, dist_comm]
    have hlt : dist (γ.1 x) (γ₀.1 x) < ρ₁ / 2 := hγa
    linarith
  have hbiUnion_ncard : ∀ (s : Finset M) (f : M → Set Γ),
      (∀ a ∈ s, (f a).Finite) → (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s has ih =>
      intro hfin
      have hfs : (⋃ b ∈ s, f b).Finite :=
        s.finite_toSet.biUnion fun b hb => hfin b (Finset.mem_insert_of_mem hb)
      rw [Finset.set_biUnion_insert, sum_insert has]
      exact (Set.ncard_union_le (f a) _).trans
        (Nat.add_le_add_left (ih fun b hb => hfin b (Finset.mem_insert_of_mem hb)) _)
  have hncard_le : orbitalCount Γ x ρ₂ ≤ A.ncard * orbitalCount Γ x ρ₁ := by
    classical
    let AF : Finset M := hA_card.1.toFinset
    have hunion : G₂ = ⋃ a ∈ AF, ({γ : Γ | dist (γ.1 x) a < ρ₁ / 2} ∩ G₂) := by
      ext γ; simp only [AF, Set.Finite.mem_toFinset, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hγ => ?_, fun ⟨_, _, _, hγ⟩ => hγ⟩
      obtain ⟨a, ha, hlt⟩ := Set.mem_iUnion₂.mp (hG₂_cov hγ)
      exact ⟨a, ha, hlt, hγ⟩
    calc orbitalCount Γ x ρ₂
        = (⋃ a ∈ AF, ({γ : Γ | dist (γ.1 x) a < ρ₁ / 2} ∩ G₂)).ncard := by
          change G₂.ncard = _; rw [← hunion]
      _ ≤ ∑ a ∈ AF, ({γ : Γ | dist (γ.1 x) a < ρ₁ / 2} ∩ G₂).ncard :=
          hbiUnion_ncard AF _ fun _ _ => hG₂_fin.subset Set.inter_subset_right
      _ ≤ ∑ _a ∈ AF, orbitalCount Γ x ρ₁ :=
          sum_le_sum fun a ha => hfiber a (hA_card.1.mem_toFinset.mp ha)
      _ = A.ncard * orbitalCount Γ x ρ₁ := by
          rw [sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card A hA_card.1]
  calc (orbitalCount Γ x ρ₂ : ℝ)
      ≤ (A.ncard : ℝ) * (orbitalCount Γ x ρ₁ : ℝ) := by exact_mod_cast hncard_le
    _ ≤ (ballVolume μ x (ρ₂ + ρ₁ / 4) / ballVolume μ x (ρ₁ / 4)) * (orbitalCount Γ x ρ₁ : ℝ) :=
        mul_le_r hA_card.2 (Nat.cast_nonneg _)

/-- Universal homogeneous upper bound. -/
theorem homogeneous_orbitalVolume_bddAbove {M : Type*} [MetricSpace M] [ProperSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} (hμ : HasHomogeneousBalls μ)
    {Γ : Subgroup (M ≃ᵢ M)} (hΓ : IsDiscreteIsometrySubgroup Γ) (x : M)
    {K : ℝ} (hK : 0 < K)
    (hstep : ∀ ρ : ℝ, 1 ≤ ρ → ballVolume μ x (ρ + 1 / 4) ≤ K * ballVolume μ x ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : ℝ, 1 ≤ ρ → orbitalVolumeRatio μ Γ x ρ ≤ B := by
  have hv4 : 0 < ballVolume μ x (1 / 4) := hμ.ballVolume_pos x (by norm_num)
  have hn1 : 0 < (orbitalCount Γ x 1 : ℝ) := Nat.cast_pos.mpr (orbitalCount_pos hΓ x zero_le_one)
  refine ⟨K * (orbitalCount Γ x 1 : ℝ) / ballVolume μ x (1 / 4), by positivity, fun ρ hρ => ?_⟩
  have hvρ : 0 < ballVolume μ x ρ := hμ.ballVolume_pos x (lt_of_lt_of_le zero_lt_one hρ)
  unfold orbitalVolumeRatio; rw [div_le_iff₀ hvρ]
  have hcov := homogeneous_orbitalCount_covering hμ hΓ x zero_lt_one (zero_le_one.trans hρ)
  have hst := hstep ρ hρ
  calc (orbitalCount Γ x ρ : ℝ)
      ≤ (ballVolume μ x (ρ + 1 / 4) / ballVolume μ x (1 / 4)) * (orbitalCount Γ x 1 : ℝ) := hcov
    _ ≤ (K * ballVolume μ x ρ / ballVolume μ x (1 / 4)) * (orbitalCount Γ x 1 : ℝ) := by
        gcongr
    _ = K * (orbitalCount Γ x 1 : ℝ) / ballVolume μ x (1 / 4) * ballVolume μ x ρ := by ring

/-- Universal cocompact positive theorem. -/
theorem cocompact_orbitalVolume_quasiDecreasing {M : Type*} [MetricSpace M] [ProperSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} (hμ : HasHomogeneousBalls μ)
    {Γ : Subgroup (M ≃ᵢ M)} (hΓ : IsDiscreteIsometrySubgroup Γ)
    (hcoc : IsCocompactIsometrySubgroup Γ) (x : M) {K : ℝ} (hK : 0 < K)
    (hstep : ∀ ρ : ℝ, 1 ≤ ρ → ballVolume μ x (ρ + 1 / 4) ≤ K * ballVolume μ x ρ) :
    IsOrbitalVolumeQuasiDecreasing μ Γ x := by
  obtain ⟨B, hB, hup⟩ := homogeneous_orbitalVolume_bddAbove hμ hΓ x hK hstep
  rcases hcoc with ⟨x₀, D₀, hD₀, hcov₀⟩
  let D : ℝ := D₀ + dist x₀ x + 1
  have hD : 0 < D := by positivity
  have hcov : ∀ y : M, ∃ γ : Γ, dist (γ.1 x) y < D := by
    intro y
    obtain ⟨γ, hγ⟩ := hcov₀ y
    refine ⟨γ, ?_⟩
    calc dist (γ.1 x) y
        ≤ dist (γ.1 x) (γ.1 x₀) + dist (γ.1 x₀) y := dist_triangle _ _ _
      _ = dist x₀ x + dist (γ.1 x₀) y := by rw [γ.1.dist_eq, dist_comm]
      _ < D := by dsimp [D]; linarith
  have hvD : 0 < ballVolume μ x D := hμ.ballVolume_pos x hD
  obtain ⟨m, hm⟩ := exists_nat_ge (4 * D)
  have hiter : ∀ k : ℕ, ∀ r : ℝ, 1 ≤ r →
      ballVolume μ x (r + (k : ℝ) / 4) ≤ (max K 1) ^ k * ballVolume μ x r := by
    intro k
    induction k with
    | zero => intro r _; simp
    | succ k ih =>
      intro r hr
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / 4 := by positivity
      have hrk : 1 ≤ r + (k : ℝ) / 4 := by linarith
      have heq : r + ((k + 1 : ℕ) : ℝ) / 4 = r + (k : ℝ) / 4 + 1 / 4 := by push_cast; ring
      rw [heq]
      calc ballVolume μ x (r + (k : ℝ) / 4 + 1 / 4)
          ≤ K * ballVolume μ x (r + (k : ℝ) / 4) := hstep _ hrk
        _ ≤ max K 1 * ((max K 1) ^ k * ballVolume μ x r) :=
            mul_le_mul (le_max_left K 1) (ih r hr)
              (hμ.ballVolume_pos x (by linarith)).le (by positivity)
        _ = (max K 1) ^ (k + 1) * ballVolume μ x r := by rw [pow_succ']; ring
  let c₀ : ℝ := 1 / ((max K 1) ^ m * ballVolume μ x D)
  have hc₀ : 0 < c₀ := by positivity
  have hlo : ∀ ρ : ℝ, D + 1 ≤ ρ → c₀ ≤ orbitalVolumeRatio μ Γ x ρ := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := by linarith
    have hρD_one : 1 ≤ ρ - D := by linarith
    have hρD_pos : 0 < ρ - D := by linarith
    have hvρ : 0 < ballVolume μ x ρ := hμ.ballVolume_pos x hρ_pos
    let G : Set Γ := {γ : Γ | dist x (γ.1 x) ≤ ρ}
    have hG_fin : G.Finite := orb_fin hΓ x ρ
    have hball_cov : Metric.ball x (ρ - D) ⊆ ⋃ γ ∈ G, Metric.ball (γ.1 x) D := by
      intro y hy
      obtain ⟨γ, hγy⟩ := hcov y
      refine Set.mem_iUnion₂.mpr ⟨γ, ?_, ?_⟩
      · change dist x (γ.1 x) ≤ ρ
        have hyx : dist y x < ρ - D := mem_ball.mp hy
        calc dist x (γ.1 x) ≤ dist x y + dist y (γ.1 x) := dist_triangle _ _ _
          _ ≤ ρ := by rw [dist_comm x y, dist_comm y (γ.1 x)]; linarith
      · rwa [mem_ball, dist_comm]
    have hvol_le : ballVolume μ x (ρ - D) ≤ (orbitalCount Γ x ρ : ℝ) * ballVolume μ x D := by
      classical
      let GF : Finset Γ := hG_fin.toFinset
      have hmeas : μ (Metric.ball x (ρ - D)) ≤ ∑ γ ∈ GF, μ (Metric.ball (γ.1 x) D) := by
        refine (measure_mono ?_).trans (measure_biUnion_finset_le GF _)
        intro y hy
        obtain ⟨γ, hγ, hyγ⟩ := Set.mem_iUnion₂.mp (hball_cov hy)
        exact Set.mem_iUnion₂.mpr ⟨γ, hG_fin.mem_toFinset.mpr hγ, hyγ⟩
      have hconst : ∑ γ ∈ GF, μ (Metric.ball (γ.1 x) D) = GF.card • μ (Metric.ball x D) := by
        rw [← sum_const]; exact sum_congr rfl fun γ _ => (hμ.1 x (γ.1 x) hD).symm
      rw [hconst, nsmul_eq_mul] at hmeas
      have htop : (GF.card : ℝ≥0∞) * μ (Metric.ball x D) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hμ.2 x hD).2.ne
      have hr := (ENNReal.toReal_le_toReal (hμ.2 x hρD_pos).2.ne htop).mpr hmeas
      simpa only [toReal_mul, ENNReal.toReal_natCast, ballVolume, orbitalCount, GF, G,
        Set.ncard_eq_toFinset_card G hG_fin] using hr
    have hρ_le_step : ρ ≤ ρ - D + (m : ℝ) / 4 := by linarith
    have hmono : ballVolume μ x ρ ≤ ballVolume μ x (ρ - D + (m : ℝ) / 4) := by
      have htop := (hμ.2 x (show 0 < ρ - D + (m : ℝ) / 4 by linarith)).2.ne
      exact (ENNReal.toReal_le_toReal (hμ.2 x hρ_pos).2.ne htop).mpr
        (measure_mono (Metric.ball_subset_ball hρ_le_step))
    have hbd : ballVolume μ x ρ ≤
        ((max K 1) ^ m * ballVolume μ x D) * (orbitalCount Γ x ρ : ℝ) := by
      calc ballVolume μ x ρ
          ≤ ballVolume μ x (ρ - D + (m : ℝ) / 4) := hmono
        _ ≤ (max K 1) ^ m * ballVolume μ x (ρ - D) := hiter m (ρ - D) hρD_one
        _ ≤ (max K 1) ^ m * ((orbitalCount Γ x ρ : ℝ) * ballVolume μ x D) :=
            mul_le_l hvol_le (by positivity)
        _ = ((max K 1) ^ m * ballVolume μ x D) * (orbitalCount Γ x ρ : ℝ) := by ring
    unfold orbitalVolumeRatio; rw [le_div_iff₀ hvρ]
    have hden : 0 < (max K 1) ^ m * ballVolume μ x D := by positivity
    dsimp only [c₀]; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hden]; linarith
  refine ⟨D + 1, by positivity, B / c₀, by positivity, fun ρ₁ ρ₂ _ hρ₁ hρ₂ => ?_⟩
  have h1 : c₀ ≤ orbitalVolumeRatio μ Γ x ρ₁ := hlo ρ₁ hρ₁
  have h2 : orbitalVolumeRatio μ Γ x ρ₂ ≤ B := hup ρ₂ (by linarith)
  calc orbitalVolumeRatio μ Γ x ρ₂
      ≤ B := h2
    _ = (B / c₀) * c₀ := by rw [div_mul_cancel₀ B hc₀.ne']
    _ ≤ (B / c₀) * orbitalVolumeRatio μ Γ x ρ₁ :=
        mul_le_l h1 (by positivity)

/-! #### Flat Euclidean space `ℝ^n`: Cartan-Hadamard structure and universal `5^n` monotonicity -/
private lemma diff_mdiff {n : ℕ} {σ : (x : EuclideanSpace ℝ (Fin n)) → TangentSpace (𝓡 n) x}
    {x : EuclideanSpace ℝ (Fin n)} (hσ : MDiffAt (T% σ) x) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) => (σ y : Euc n)) x := by
  rw [mdifferentiableAt_totalSpace] at hσ
  have h2 : MDifferentiableAt (𝓡 n) (𝓡 n) (fun y : Euc n => (σ y : Euc n)) x := by
    simpa [TangentSpace] using hσ.2
  exact mdifferentiableAt_iff_differentiableAt.mp h2
private lemma cDiff_smVF {n : ℕ} {X : (x : Euc n) → TangentSpace (𝓡 n) x}
    (hX : IsSmoothVectorField n X) :
    ContDiff ℝ ∞ (fun y : Euc n => (X y : Euc n)) := by
  refine contMDiff_iff_contDiff.mp fun x => ?_
  have h2 := (contMDiffAt_totalSpace.mp (hX.contMDiffAt (x := x))).2
  simpa [TangentSpace] using h2
private noncomputable def eucCov (n : ℕ) : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : EuclideanSpace ℝ (Fin n) → Type _) where
  toFun σ x := fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => (σ y : EuclideanSpace ℝ (Fin n))) x
  isCovariantDerivativeOnUniv := by
    refine ⟨fun {σ σ' x} hσ hσ' _ => ?_, fun {σ g x} hσ hg _ => ?_⟩
    · exact fderiv_add (diff_mdiff hσ) (diff_mdiff hσ')
    · have dσ := diff_mdiff hσ
      have dg : DifferentiableAt ℝ g x := mdifferentiableAt_iff_differentiableAt.mp hg
      ext v
      let v0 : EuclideanSpace ℝ (Fin n) := v
      let s0 : EuclideanSpace ℝ (Fin n) := σ x
      let fσ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => σ y
      have hsm : fderiv ℝ (fun y => g y • fσ y) x v0 =
          g x • fderiv ℝ fσ x v0 + (fderiv ℝ g x v0) • s0 := by
        have h := congrArg (fun L => L v0) (fderiv_smul dg dσ)
        change fderiv ℝ (fun y => g y • fσ y) x v0 =
          g x • fderiv ℝ fσ x v0 + (fderiv ℝ g x v0) • s0 at h
        exact h
      have hmf : (d% g x v : ℝ) = fderiv ℝ g x v0 := by
        change (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g x v : ℝ) = _; rw [mfderiv_eq_fderiv]; rfl
      change fderiv ℝ (fun y => g y • fσ y) x v0 = g x • fderiv ℝ fσ x v0 + (d% g x v : ℝ) • s0
      rw [hmf, hsm]

/-- Euclidean Cartan-Hadamard theorem. -/
theorem euclidean_isCartanHadamardManifold (n : ℕ) :
    IsCartanHadamardManifold n (EuclideanSpace ℝ (Fin n)) ∧
      HasConstantSectionalCurvature n (EuclideanSpace ℝ (Fin n)) 0 ∧
      IsRiemannianVolume n (EuclideanSpace ℝ (Fin n)) volume := by
  have hcurv : HasConstantSectionalCurvature n (Euc n) 0 := by
    let cov := eucCov n
    have hmc : cov.IsMetricCompatible := by
      rw [CovariantDerivative.isMetricCompatible_iff]
      intro x X σ τ _ hσ hτ
      have dσ := diff_mdiff hσ
      have dτ := diff_mdiff hτ
      have hfd := (dσ.hasFDerivAt.inner ℝ dτ.hasFDerivAt).fderiv
      have happ := congrArg (fun L => L (X x : Euc n)) hfd
      have hmf : (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y : Euc n =>
            @inner ℝ (Euc n) _ (σ y) (τ y)) x (X x) : ℝ) =
          fderiv ℝ (fun y : Euc n => @inner ℝ (Euc n) _ (σ y) (τ y)) x (X x) := by
        rw [mfderiv_eq_fderiv]; rfl
      change (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y : Euc n =>
            @inner ℝ (Euc n) _ (σ y) (τ y)) x (X x) : ℝ) =
        @inner ℝ (Euc n) _ (fderiv ℝ (fun y => (σ y : Euc n)) x (X x)) (τ x) +
        @inner ℝ (Euc n) _ (σ x) (fderiv ℝ (fun y => (τ y : Euc n)) x (X x))
      rw [hmf, happ]
      change @inner ℝ (Euc n) _ (σ x) (fderiv ℝ (fun y => (τ y : Euc n)) x (X x)) +
        @inner ℝ (Euc n) _ (fderiv ℝ (fun y => (σ y : Euc n)) x (X x)) (τ x) = _
      exact add_comm _ _
    have hbr_eq : ∀ (X Y : (x : Euc n) → TangentSpace (𝓡 n) x) (x : Euc n),
        (VectorField.mlieBracket (𝓡 n) X Y x : Euc n) = fderiv ℝ (fun y => (Y y : Euc n)) x (X x) -
            fderiv ℝ (fun y => (X y : Euc n)) x (Y x) := by
      intro X Y x
      let fX : Euc n → Euc n := fun y => X y
      let fY : Euc n → Euc n := fun y => Y y
      have h1 : (VectorField.mlieBracket (𝓡 n) X Y x : Euc n) =
          VectorField.lieBracketWithin ℝ fX fY Set.univ x := by
        rw [← VectorField.mlieBracketWithin_univ,
          VectorField.mlieBracketWithin_eq_lieBracketWithin]
      rw [h1, VectorField.lieBracketWithin_univ]
      rfl
    have htor : cov.torsion = 0 := by
      rw [CovariantDerivative.torsion_eq_zero_iff]
      intro X Y x _ _; exact (hbr_eq X Y x).symm
    refine ⟨cov, ⟨hmc, htor⟩, fun X Y hX hY x => ?_⟩
    rw [zero_mul]
    have cX : ContDiff ℝ ∞ (fun y : Euc n => (X y : Euc n)) := cDiff_smVF hX
    have cY : ContDiff ℝ ∞ (fun y : Euc n => (Y y : Euc n)) := cDiff_smVF hY
    have hflat : riemannCurvature n cov X Y Y x = 0 := by
      let fX : Euc n → Euc n := fun y => X y
      let fY : Euc n → Euc n := fun y => Y y
      change fderiv ℝ (fun y => fderiv ℝ fY y (fY y)) x (fX x) -
          fderiv ℝ (fun y => fderiv ℝ fY y (fX y)) x (fY x) -
          fderiv ℝ fY x (VectorField.mlieBracket (𝓡 n) X Y x) = 0
      rw [hbr_eq X Y x]
      have cY2 : ContDiff ℝ 2 fY := cY.of_le (WithTop.coe_le_coe.mpr le_top)
      have d2Y : DifferentiableAt ℝ (fderiv ℝ fY) x :=
        (cY2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
      have dY : DifferentiableAt ℝ fY x := cY2.differentiable (by norm_num) x
      have cX1 : ContDiff ℝ 1 fX := cX.of_le (WithTop.coe_le_coe.mpr le_top)
      have dX : DifferentiableAt ℝ fX x := cX1.differentiable one_ne_zero x
      have h1 := d2Y.hasFDerivAt.clm_apply dY.hasFDerivAt
      have h2 := d2Y.hasFDerivAt.clm_apply dX.hasFDerivAt
      rw [h1.fderiv, h2.fderiv]
      have hsymm : fderiv ℝ (fderiv ℝ fY) x (fX x) (fY x) =
          fderiv ℝ (fderiv ℝ fY) x (fY x) (fX x) :=
        cY2.contDiffAt.isSymmSndFDerivAt (by simp) (fX x) (fY x)
      simp only [add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, map_sub]
      rw [hsymm]; abel
    rw [hflat, inner_zero_left]
  have hvol : IsRiemannianVolume n (EuclideanSpace ℝ (Fin n)) volume := by
    intro e he s _ _
    have herfl : e = OpenPartialHomeomorph.refl (Euc n) := by simpa [atlas] using he
    subst herfl
    have hcoe : ⇑(OpenPartialHomeomorph.refl (Euc n)).symm = (id : Euc n → Euc n) := rfl
    have hdet : ∀ y : Euc n, (Matrix.of fun i j : Fin n => @inner ℝ (TangentSpace (𝓡 n) y) _
            (mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl (Euc n)).symm y (single i 1))
            (mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl (Euc n)).symm y
              (single j 1))) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      intro y
      ext i j; rw [Matrix.of_apply, Matrix.one_apply, hcoe]
      have hid : ∀ k : Fin n, (mfderiv (𝓡 n) (𝓡 n) (id : Euc n → Euc n) y (single k 1) : Euc n) =
            single k 1 := by
        intro k; rw [mfderiv_id]; rfl
      change @inner ℝ (Euc n) _ (mfderiv (𝓡 n) (𝓡 n) (id : Euc n → Euc n) y (single i 1))
        (mfderiv (𝓡 n) (𝓡 n) (id : Euc n → Euc n) y (single j 1)) = _
      rw [hid i, hid j, EuclideanSpace.inner_single_right, PiLp.single_apply]
      by_cases hij : j = i
      · subst hij; simp
      · have hij' : i ≠ j := fun h => hij h.symm
        simp [hij, hij']
    have himg : ⇑(OpenPartialHomeomorph.refl (Euc n)) '' s = s := Set.image_id s
    rw [himg]
    have hcongr : ∀ y : Euc n, ofReal (sqrt ((Matrix.of fun i j : Fin n =>
          @inner ℝ (TangentSpace (𝓡 n) ((OpenPartialHomeomorph.refl (Euc n)).symm y)) _
            (mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl (Euc n)).symm y (single i 1))
            (mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl (Euc n)).symm y
              (single j 1))).det)) = 1 := fun y => by
      change ofReal (sqrt ((Matrix.of fun i j : Fin n => @inner ℝ (TangentSpace (𝓡 n) y) _
            (mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl (Euc n)).symm y (single i 1))
            (mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl (Euc n)).symm y
              (single j 1))).det)) = 1
      rw [hdet y, Matrix.det_one, sqrt_one, ENNReal.ofReal_one]
    simp_rw [hcongr]
    simp
  have hsc : SimplyConnectedSpace (Euc n) := SimplyConnectedSpace.ofContractible (Euc n)
  exact ⟨⟨inferInstance, inferInstance, hsc,
    hcurv.hasNonposSectionalCurvature le_rfl⟩, hcurv, hvol⟩
lemma euc_homB {n : ℕ} (hn : 1 ≤ n) : HasHomogeneousBalls (volume : Measure (Euc n)) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : Nontrivial (Euc n) := inferInstance
  refine ⟨fun x y r hr => ?_, fun x r hr => ?_⟩
  · rw [Measure.addHaar_ball volume x hr.le, Measure.addHaar_ball volume y hr.le]
  · exact ⟨Metric.measure_ball_pos volume x hr, measure_ball_lt_top⟩

/-- Universal Euclidean positive theorem. -/
theorem euclidean_orbitalVolume_quasiDecreasing {n : ℕ} (hn : 1 ≤ n)
    {Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n))}
    (hΓ : IsDiscreteIsometrySubgroup Γ) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ ≤ ρ₂ →
      orbitalVolumeRatio (volume : Measure (EuclideanSpace ℝ (Fin n))) Γ x ρ₂ ≤ (5 : ℝ) ^ n *
          orbitalVolumeRatio (volume : Measure (EuclideanSpace ℝ (Fin n))) Γ x ρ₁) ∧
      IsOrbitalVolumeQuasiDecreasing (volume : Measure (EuclideanSpace ℝ (Fin n))) Γ x := by
  let μ : Measure (Euc n) := volume
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have _ : Nontrivial (Euc n) := inferInstance
  have hμ : HasHomogeneousBalls μ := euc_homB hn
  have hmain : ∀ ρ₁ ρ₂ : ℝ, 0 < ρ₁ → ρ₁ ≤ ρ₂ →
      orbitalVolumeRatio μ Γ x ρ₂ ≤ (5 : ℝ) ^ n * orbitalVolumeRatio μ Γ x ρ₁ := by
    intro ρ₁ ρ₂ hρ₁ hρ₁₂
    have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le hρ₁ hρ₁₂
    have hcov := homogeneous_orbitalCount_covering hμ hΓ x hρ₁ hρ₂.le
    have hv2 : 0 < ballVolume μ x ρ₂ := hμ.ballVolume_pos x hρ₂
    have hvol_formula : ∀ r : ℝ, 0 < r →
        ballVolume μ x r = r ^ n * ballVolume μ (0 : Euc n) 1 := by
      intro r hr; unfold ballVolume
      rw [Measure.addHaar_ball μ x hr.le, finrank_euclideanSpace, card_fin,
        toReal_mul, toReal_ofReal (pow_nonneg hr.le n)]
    have hc1 : 0 < ballVolume μ (0 : Euc n) 1 := hμ.ballVolume_pos 0 zero_lt_one
    have hratio : ballVolume μ x (ρ₂ + ρ₁ / 4) / ballVolume μ x (ρ₁ / 4) ≤
        (5 : ℝ) ^ n * (ballVolume μ x ρ₂ / ballVolume μ x ρ₁) := by
      rw [hvol_formula (ρ₂ + ρ₁ / 4) (by linarith), hvol_formula (ρ₁ / 4) (by linarith),
        hvol_formula ρ₂ hρ₂, hvol_formula ρ₁ hρ₁,
        mul_div_mul_right _ _ hc1.ne', mul_div_mul_right _ _ hc1.ne',
        ← div_pow, ← div_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have h1 : (ρ₂ + ρ₁ / 4) / (ρ₁ / 4) = 4 * (ρ₂ / ρ₁) + 1 := by field_simp
      have h2 : (1 : ℝ) ≤ ρ₂ / ρ₁ := (one_le_div hρ₁).mpr hρ₁₂
      rw [h1]; linarith
    unfold orbitalVolumeRatio; rw [div_le_iff₀ hv2]
    calc (orbitalCount Γ x ρ₂ : ℝ)
        ≤ (5 : ℝ) ^ n * (ballVolume μ x ρ₂ / ballVolume μ x ρ₁) * (orbitalCount Γ x ρ₁ : ℝ) :=
          hcov.trans (mul_le_r hratio (Nat.cast_nonneg _))
      _ = (5 : ℝ) ^ n * ((orbitalCount Γ x ρ₁ : ℝ) / ballVolume μ x ρ₁) *
            ballVolume μ x ρ₂ := by ring
  exact ⟨hmain, ⟨0, le_rfl, (5 : ℝ) ^ n, by positivity, fun ρ₁ ρ₂ h1 _ h12 => hmain ρ₁ ρ₂ h1 h12⟩⟩

/-! ### Section 3: Multi-warped Cartan-Hadamard `n`-manifolds `WarpedSpace` (`n = m + 1 ≥ 2`) -/

/-- Smooth warping profiles `w : Fin m → ℝ → ℝ` with `w_i(0) = 0`. -/
structure WarpingData (m : ℕ) where
  /-- The logarithmic horospherical warping profile `w_i : ℝ → ℝ` of the `i`-th fiber factor. -/
  w : Fin m → ℝ → ℝ
  /-- Each warping profile `w_i` is `C^∞` smooth on `ℝ`. -/
  smooth : ∀ i : Fin m, ContDiff ℝ ∞ (w i)
lemma wKer_cont {m : ℕ} (W : WarpingData m) (ρ u₀ : ℝ) :
    Continuous (fun u : ℝ => exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u))) :=
  continuous_exp.comp (continuous_finsetSum _ fun i _ => ((W.smooth i).continuous.comp
    (((continuous_const.add continuous_const).add continuous_id).div_const 2)).sub
    (W.smooth i).continuous)
/-- The `(m + 1)`-dimensional multi-warped smooth manifold `ℝ × ℝ^m` for `W : WarpingData m`. -/
structure WarpedSpace {m : ℕ} (_W : WarpingData m) where
  /-- The underlying coordinate vector in `ℝ^{m + 1}`. -/
  coords : EuclideanSpace ℝ (Fin (m + 1))

section WarpedManifold

variable {m : ℕ} (W : WarpingData m)

/-- Global topology on `WarpedSpace W` induced from `EuclideanSpace ℝ (Fin (m + 1))`. -/
instance instTopologicalSpaceWarpedSpace : TopologicalSpace (WarpedSpace W) :=
  TopologicalSpace.induced WarpedSpace.coords inferInstance

/-- The canonical global coordinate homeomorphism `WarpedSpace W ≃ₜ EuclideanSpace ℝ (Fin (m +
1))`. -/
def wChart : WarpedSpace W ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) where
  toFun := WarpedSpace.coords
  invFun := WarpedSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
instance instChartedSpaceWarpedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) (WarpedSpace W) where
  atlas := {(wChart W).toOpenPartialHomeomorph}
  chartAt _ := (wChart W).toOpenPartialHomeomorph
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl
instance instIsManifoldWarpedSpace : IsManifold (𝓡 (m + 1)) ∞ (WarpedSpace W) where
  compatible := by
    intro e e' he he'
    have h1 : e = (wChart W).toOpenPartialHomeomorph := he
    have h2 : e' = (wChart W).toOpenPartialHomeomorph := he'
    subst h1 h2
    have htrans : (wChart W).toOpenPartialHomeomorph.symm.trans
        (wChart W).toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl (Euc (m + 1)) := by
      ext y <;> simp
    rw [htrans]; exact (contDiffGroupoid ∞ (𝓡 (m + 1))).id_mem
instance instT3SpaceWarpedSpace : T3Space (WarpedSpace W) := (wChart W).isEmbedding.t3Space
instance instSecondCountableWarpedSpace : SecondCountableTopology (WarpedSpace W) :=
  (wChart W).secondCountableTopology
instance instConnectedSpaceWarpedSpace : ConnectedSpace (WarpedSpace W) :=
  (wChart W).symm.surjective.connectedSpace (wChart W).symm.continuous
instance instSimplyConnectedSpaceWarpedSpace : SimplyConnectedSpace (WarpedSpace W) :=
  ContinuousMap.HomotopyEquiv.simplyConnectedSpace
    (hY := @SimplyConnectedSpace.ofContractible (EuclideanSpace ℝ (Fin (m + 1))) _
      RealTopologicalVectorSpace.contractibleSpace)
    (wChart W).toHomotopyEquiv
instance instMeasurableSpaceWarpedSpace : MeasurableSpace (WarpedSpace W) := borel (WarpedSpace W)
instance instBorelSpaceWarpedSpace : BorelSpace (WarpedSpace W) := ⟨rfl⟩

/-- Coordinate projection `k : Fin (m + 1)` as a continuous linear functional on `ℝ^{m + 1}`. -/
noncomputable def pCLM (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

@[simp]
lemma pCLM_ap {n : ℕ} (k : Fin n) (v : EuclideanSpace ℝ (Fin n)) : pCLM n k v = v.ofLp k := rfl

/-- Rank-one symmetric bilinear form `(ξ, η) ↦ ξ_k * η_k` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordBilinCLM (n : ℕ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) ℝ (pCLM n k)).comp (pCLM n k)

@[simp]
lemma coordBilinCLM_apply {n : ℕ} (k : Fin n) (v w : EuclideanSpace ℝ (Fin n)) :
    coordBilinCLM n k v w = v.ofLp k * w.ofLp k := by
  simp [coordBilinCLM, mul_comm]

/-- Diagonal warped metric bilinear form `g_u` on `ℝ^{m + 1}` at radial coordinate `u`. -/
noncomputable def wInn (u : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  coordBilinCLM (m + 1) 0 + ∑ i : Fin m, exp (-2 * W.w i u) • coordBilinCLM (m + 1) i.succ
lemma wInn_ap (u : ℝ) (ξ η : EuclideanSpace ℝ (Fin (m + 1))) : wInn W u ξ η = ξ.ofLp 0 * η.ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i u) * (ξ.ofLp i.succ * η.ofLp i.succ) := by
  simp [wInn]

/-- Rank-one scaling `r ↦ r • coordBilinCLM n k` as a continuous linear map. -/
noncomputable def scaleCoordBilinCLM (n : ℕ) (k : Fin n) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (coordBilinCLM n k)
lemma cDiff_wInn : ContDiff ℝ ∞ (wInn W) := by
  let _ : NormedAddCommGroup (Euc (m + 1) →L[ℝ] Euc (m + 1) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (Euc (m + 1) →L[ℝ] Euc (m + 1) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have heq : wInn W = fun u : ℝ => coordBilinCLM (m + 1) 0 +
        ∑ i : Fin m, scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u)) := rfl
  rw [heq]
  have hsum : ∀ s : Finset (Fin m), ContDiff ℝ ∞ (fun u : ℝ =>
      ∑ i ∈ s, scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]; exact contDiff_const
    | insert i s his ih =>
      have hi : ContDiff ℝ ∞ (fun u : ℝ =>
          scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u))) :=
        (scaleCoordBilinCLM (m + 1) i.succ).contDiff.comp
          (Real.contDiff_exp.comp ((contDiff_const (c := (-2 : ℝ))).mul (W.smooth i)))
      have hfeq : (fun u : ℝ =>
          ∑ j ∈ insert i s, scaleCoordBilinCLM (m + 1) j.succ (exp (-2 * W.w j u))) =
          fun u : ℝ => scaleCoordBilinCLM (m + 1) i.succ (exp (-2 * W.w i u)) +
            ∑ j ∈ s, scaleCoordBilinCLM (m + 1) j.succ (exp (-2 * W.w j u)) :=
        funext fun _ => sum_insert his
      rw [hfeq]; exact hi.add ih
  exact contDiff_const.add (hsum Finset.univ)
lemma wTriv_snd (p q : WarpedSpace W) (v : TangentSpace (𝓡 (m + 1)) q) :
    (trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡 (m + 1))) p
      ⟨q, v⟩).2 = (v : Euc (m + 1)) := by
  have h := congrArg Prod.snd (TangentBundle.trivializationAt_apply (I := 𝓡 (m + 1)) p ⟨q, v⟩)
  dsimp only at h
  have hwr : (((chartAt (EuclideanSpace ℝ (Fin (m + 1))) p).extend (𝓡 (m + 1))) ∘
      ((chartAt (EuclideanSpace ℝ (Fin (m + 1))) q).extend (𝓡 (m + 1))).symm) = id := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  rw [h, hwr, hrg, fderivWithin_univ, fderiv_id]
  rfl
lemma wMet_sym (p : WarpedSpace W) (ξ η : TangentSpace (𝓡 (m + 1)) p) :
    wInn W (p.coords.ofLp 0) ξ η = wInn W (p.coords.ofLp 0) η ξ := by
  let a : Euc (m + 1) := ξ
  let b : Euc (m + 1) := η
  change wInn W (p.coords.ofLp 0) a b = wInn W (p.coords.ofLp 0) b a
  rw [wInn_ap, wInn_ap]; simp only [mul_comm]
lemma wMet_pos (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) (hξ : ξ ≠ 0) :
    0 < wInn W (p.coords.ofLp 0) ξ ξ := by
  let a : Euc (m + 1) := ξ
  change 0 < wInn W (p.coords.ofLp 0) a a; rw [wInn_ap]
  have hS : ∀ i : Fin m, 0 ≤ exp (-2 * W.w i (p.coords.ofLp 0)) *
      (a.ofLp i.succ * a.ofLp i.succ) := fun _ => mul_nonneg (exp_pos _).le (mul_self_nonneg _)
  have hne : ∃ k : Fin (m + 1), a.ofLp k ≠ 0 := by
    by_contra h; apply hξ; change a = 0; ext k; exact Classical.not_not.mp fun hk => h ⟨k, hk⟩
  rcases hne with ⟨k, hk⟩
  exact Fin.cases (fun h => add_pos_of_pos_of_nonneg (mul_self_pos.mpr h)
      (sum_nonneg fun j _ => hS j))
    (fun i hi => add_pos_of_nonneg_of_pos (mul_self_nonneg _) (Finset.sum_pos' (fun j _ => hS j)
      ⟨i, Finset.mem_univ i, mul_pos (exp_pos _) (mul_self_pos.mpr hi)⟩)) k hk
lemma wMet_vN (p : WarpedSpace W) : Bornology.IsVonNBounded ℝ
    {ξ : TangentSpace (𝓡 (m + 1)) p | wInn W (p.coords.ofLp 0) ξ ξ < 1} := by
  let u : ℝ := p.coords.ofLp 0
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (Fin.cases (1 : ℝ) fun i : Fin m => exp (-2 * W.w i u))
  have hcp : 0 < c := (Finset.lt_inf'_iff _).mpr fun k _ =>
    Fin.cases zero_lt_one (fun i => exp_pos (-2 * W.w i u)) k
  have hcl : ∀ k : Fin (m + 1), c ≤ Fin.cases (1 : ℝ) (fun i : Fin m => exp (-2 * W.w i u)) k :=
    fun k => inf'_le _ (Finset.mem_univ k)
  refine (NormedSpace.isVonNBounded_ball ℝ (Euc (m + 1)) (sqrt (1 / c))).subset fun ξ hξ => ?_
  let a : Euc (m + 1) := ξ
  have hlt : wInn W u a a < 1 := hξ
  have hns : c * ‖a‖ ^ 2 ≤ wInn W u a a := by
    rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_succ, mul_add, mul_sum, wInn_ap]
    have h0 : c * ‖a.ofLp 0‖ ^ 2 ≤ 1 * (a.ofLp 0 * a.ofLp 0) := by
      rw [norm_eq_abs, sq_abs, sq]; exact mul_le_r (hcl 0) (mul_self_nonneg _)
    have hs : ∑ i : Fin m, c * ‖a.ofLp i.succ‖ ^ 2 ≤
        ∑ i : Fin m, exp (-2 * W.w i u) * (a.ofLp i.succ * a.ofLp i.succ) :=
      sum_le_sum fun i _ => by
        rw [norm_eq_abs, sq_abs, sq]; exact mul_le_r (hcl i.succ) (mul_self_nonneg _)
    linarith
  change a ∈ Metric.ball (0 : Euc (m + 1)) (sqrt (1 / c)); rw [mem_ball, dist_zero_right]
  exact lt_sqrt_of_sq_lt ((lt_div_iff₀ hcp).mpr (by rw [mul_comm]; linarith))
lemma wMet_sm : ContMDiff (𝓡 (m + 1)) ((𝓡 (m + 1)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)) ∞
      (fun p : WarpedSpace W => TotalSpace.mk'
        (E := fun r : WarpedSpace W =>
          TangentSpace (𝓡 (m + 1)) r →L[ℝ] TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ)
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) p
        (wInn W (p.coords.ofLp 0))) := fun p => by
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have hco : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (fun q : WarpedSpace W => q.coords) :=
    contMDiff_iff.mpr ⟨continuous_induced_dom, fun _ _ => contDiffOn_id⟩
  refine (((cDiff_wInn W).comp (pCLM (m + 1) 0).contDiff).contDiffAt.contMDiffAt.comp p
    hco.contMDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  ext ξ η
  let tr := trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡 (m + 1))) p
  have hmem : q ∈ tr.baseSet := mem_univ q
  have hsymm : ∀ v : EuclideanSpace ℝ (Fin (m + 1)),
      tr.symmL ℝ q v = (v : TangentSpace (𝓡 (m + 1)) q) := fun v =>
    (tr.linearEquivAt ℝ q hmem).injective (by
      have h := tr.continuousLinearMapAt_symmL (R := ℝ) hmem v
      rw [Trivialization.continuousLinearMapAt_apply, tr.coe_linearMapAt_of_mem hmem] at h
      exact h.trans (wTriv_snd W p q v).symm)
  have h1s := congrArg (fun z => z.2 ξ η) (hom_trivializationAt_apply (σ := RingHom.id ℝ)
    (F₁ := EuclideanSpace ℝ (Fin (m + 1)))
    (E₁ := (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _))
    (F₂ := EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (E₂ := fun r : WarpedSpace W => TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ)
    p ⟨q, wInn W (q.coords.ofLp 0)⟩)
  have h2 : ∀ α : TangentSpace (𝓡 (m + 1)) q →L[ℝ] ℝ,
      (trivializationAt (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
        (fun r : WarpedSpace W => TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ) p ⟨q, α⟩).2 η =
        α (tr.symmL ℝ q η) := fun α => by
    have hhs := congrArg (fun z => z.2 η) (hom_trivializationAt_apply (σ := RingHom.id ℝ)
      (F₁ := EuclideanSpace ℝ (Fin (m + 1)))
      (E₁ := (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _))
      (F₂ := ℝ) (E₂ := fun _ : WarpedSpace W => ℝ) p ⟨q, α⟩)
    dsimp only [inCoordinates, ContinuousLinearMap.comp_apply] at hhs
    rw [hhs, Trivialization.continuousLinearMapAt_apply,
      (trivializationAt ℝ (fun _ : WarpedSpace W => ℝ) p).coe_linearMapAt_of_mem
        (show q ∈ (trivializationAt ℝ (fun _ : WarpedSpace W => ℝ) p).baseSet from mem_univ q)]
    rfl
  dsimp only [inCoordinates, ContinuousLinearMap.comp_apply] at h1s
  rw [h1s, Trivialization.continuousLinearMapAt_apply,
    (trivializationAt (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
      (fun r : WarpedSpace W => TangentSpace (𝓡 (m + 1)) r →L[ℝ] ℝ) p).coe_linearMapAt_of_mem
      (by simp [mem_univ])]
  refine (h2 _).trans ?_
  change wInn W (q.coords.ofLp 0) (tr.symmL ℝ q ξ) (tr.symmL ℝ q η) =
    wInn W (q.coords.ofLp 0) ξ η
  rw [hsymm ξ, hsymm η]
/-- Smooth Riemannian metric tensor on `WarpedSpace W`. -/
noncomputable def warpedRiemannianMetric :
    ContMDiffRiemannianMetric (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) where
  inner p := wInn W (p.coords.ofLp 0)
  symm := wMet_sym W
  pos := wMet_pos W
  isVonNBounded := wMet_vN W
  contMDiff := wMet_sm W
noncomputable instance instRiemannianBundleWarpedSpace :
    RiemannianBundle (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
  ⟨(warpedRiemannianMetric W).toRiemannianMetric⟩
instance instIsContMDiffRiemannianBundleWarpedSpace :
    IsContMDiffRiemannianBundle (𝓡 (m + 1)) ∞ (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
  ⟨(warpedRiemannianMetric W).inner, (warpedRiemannianMetric W).contMDiff, fun _ _ _ => rfl⟩
instance instIsContinuousRiemannianBundleWarpedSpace :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
  ⟨(warpedRiemannianMetric W).inner, (warpedRiemannianMetric W).contMDiff.continuous,
    fun _ _ _ => rfl⟩
lemma wInner (p : WarpedSpace W) (ξ η : TangentSpace (𝓡 (m + 1)) p) :
    @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _ ξ η = (ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp 0 *
          (η : EuclideanSpace ℝ (Fin (m + 1))).ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i (p.coords.ofLp 0)) *
          ((ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp i.succ *
            (η : EuclideanSpace ℝ (Fin (m + 1))).ofLp i.succ) :=
  wInn_ap W (p.coords.ofLp 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) (η : EuclideanSpace ℝ (Fin (m + 1)))
lemma wNorm (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) : ‖ξ‖ = sqrt
      ((ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp 0 ^ 2 +
        ∑ i : Fin m, exp (-2 * W.w i (p.coords.ofLp 0)) *
          (ξ : EuclideanSpace ℝ (Fin (m + 1))).ofLp i.succ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, wInner]; simp only [sq]
lemma wSm_coords : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ (fun q : WarpedSpace W => q.coords) :=
  contMDiff_iff.mpr ⟨continuous_induced_dom, fun _ _ => contDiffOn_id⟩
lemma wSm_mk : ContMDiff (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (fun y : Euc (m + 1) => (⟨y⟩ : WarpedSpace W)) :=
  contMDiff_iff.mpr ⟨(wChart W).symm.continuous, fun _ _ => contDiffOn_id⟩
lemma warped_mfderiv_mk_apply (y v : Euc (m + 1)) : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
      (fun z : Euc (m + 1) => (⟨z⟩ : WarpedSpace W)) y v :
      Euc (m + 1)) = v := by
  let mkW : Euc (m + 1) → WarpedSpace W := fun z => ⟨z⟩
  have hmd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) mkW y :=
    (wSm_mk W).contMDiffAt.mdifferentiableAt (by simp)
  have hdef : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) mkW y v : Euc (m + 1)) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) y y) v := by
    classical
    have hif : (if MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) mkW y then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW)
          (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) y y) else 0) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) y y) := if_pos hmd
    exact congrArg (fun L => L v) hif
  have hwr : writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) y mkW = id := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  rw [hdef, hwr, hrg, fderivWithin_univ, fderiv_id]
  rfl
lemma warped_mfderiv_coords_apply (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) :
    (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun q : WarpedSpace W => q.coords) p ξ :
      Euc (m + 1)) = (ξ : Euc (m + 1)) := by
  let coW : WarpedSpace W → Euc (m + 1) := fun q => q.coords
  have hmd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) coW p :=
    (wSm_coords W).contMDiffAt.mdifferentiableAt (by simp)
  have hdef : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) coW p ξ : Euc (m + 1)) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p)
        (ξ : Euc (m + 1)) := by
    classical
    have hif : (if MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) coW p then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW)
          (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) else 0) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) := if_pos hmd
    exact congrArg (fun L => L (ξ : Euc (m + 1))) hif
  have hwr : writtenInExtChartAt (𝓡 (m + 1)) (𝓡 (m + 1)) p coW = id := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  rw [hdef, hwr, hrg, fderivWithin_univ, fderiv_id]
  rfl
lemma wMfd_real {g : WarpedSpace W → ℝ} {p : WarpedSpace W}
    (hgc : DifferentiableAt ℝ (fun y : Euc (m + 1) => g ⟨y⟩) p.coords)
    (ξ : TangentSpace (𝓡 (m + 1)) p) :
    (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p ξ : ℝ) = fderiv ℝ (fun y : Euc (m + 1) => g ⟨y⟩) p.coords
        (ξ : Euc (m + 1)) := by
  let gc : Euc (m + 1) → ℝ := fun y => g ⟨y⟩
  have hmd : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p :=
    (mdifferentiableAt_iff_differentiableAt.mpr hgc).comp p
      ((wSm_coords W).contMDiffAt.mdifferentiableAt (by simp))
  have hdef : (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p ξ : ℝ) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p)
        (ξ : Euc (m + 1)) := by
    classical
    have hif : (if MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p then
        fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g)
          (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) else 0) =
      fderivWithin ℝ (writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g)
        (Set.range (𝓡 (m + 1))) (extChartAt (𝓡 (m + 1)) p p) := if_pos hmd
    exact congrArg (fun L => L (ξ : Euc (m + 1))) hif
  have hwr : writtenInExtChartAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) p g = gc := rfl
  have hrg : Set.range (𝓡 (m + 1)) = Set.univ := by simp
  have hex : extChartAt (𝓡 (m + 1)) p p = p.coords := rfl
  rw [hdef, hwr, hrg, fderivWithin_univ, hex]
lemma wMfd_one {c : ℝ → Euc (m + 1)} {t : ℝ} (hc : DifferentiableAt ℝ c t) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (fun s => (⟨c s⟩ : WarpedSpace W)) t 1 :
      Euc (m + 1)) = deriv c t := by
  let mkW : Euc (m + 1) → WarpedSpace W := fun y => ⟨y⟩
  have h1 : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) mkW (c t) :=
    (wSm_mk W).contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t :=
    mdifferentiableAt_iff_differentiableAt.mpr hc
  have hcomp := mfderiv_comp t h1 h2
  change ((mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) (mkW ∘ c) t) 1 : Euc (m + 1)) = deriv c t
  rw [hcomp, ContinuousLinearMap.comp_apply]
  have hmc : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t 1 : EuclideanSpace ℝ (Fin (m + 1))) = deriv c t := by
    change (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) c t) (1 : ℝ) = fderiv ℝ c t (1 : ℝ); rw [mfderiv_eq_fderiv]
    rfl
  exact (warped_mfderiv_mk_apply W (c t) _).trans hmc
lemma warped_riemannianEDist_ne_top (p q : WarpedSpace W) :
    riemannianEDist (𝓡 (m + 1)) p q ≠ ⊤ := by
  let c : ℝ → Euc (m + 1) := fun t => AffineMap.lineMap p.coords q.coords t
  let γ : ℝ → WarpedSpace W := fun t => ⟨c t⟩
  have hc_smooth : ContDiff ℝ ∞ c :=
    (ContinuousAffineMap.lineMap (R := ℝ) p.coords q.coords).contDiff
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 γ (Icc 0 1) :=
    ((wSm_mk W).comp hc_smooth.contMDiff).contMDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have hle : riemannianEDist (𝓡 (m + 1)) p q ≤ pathELength (𝓡 (m + 1)) γ 0 1 :=
    riemannianEDist_le_pathELength hγ_smooth (by simp [γ, c]) (by simp [γ, c]) zero_le_one
  refine ne_top_of_le_ne_top ?_ hle
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  let spd : ℝ → ℝ := fun t => ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1‖
  have hspd_cont : Continuous spd := by
    have hfun : spd = fun t => sqrt ((deriv c t).ofLp 0 ^ 2 +
          ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (deriv c t).ofLp i.succ ^ 2) := by
      ext t; dsimp only [spd]
      rw [wNorm, wMfd_one W (hc_smooth.differentiable (by simp) t)]
    rw [hfun]
    have hc1 : ContDiff ℝ 1 c := hc_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
    have hdc : Continuous (deriv c) := hc1.continuous_deriv le_rfl
    have hc0 : Continuous (fun t => (c t).ofLp 0) :=
      (pCLM (m + 1) 0).continuous.comp hc_smooth.continuous
    refine continuous_sqrt.comp (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
    · exact ((pCLM (m + 1) 0).continuous.comp hdc).pow 2
    · refine Continuous.mul ?_ (((pCLM (m + 1) i.succ).continuous.comp hdc).pow 2)
      exact continuous_exp.comp (continuous_const.mul ((W.smooth i).continuous.comp hc0))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hspd_cont.continuousOn
  have hbd : ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1‖ₑ ≤
      ∫⁻ _t in Icc (0 : ℝ) 1, ofReal (max B 0) := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    rw [← ofReal_norm]
    refine ofReal_le_ofReal ?_
    have htB : ‖spd t‖ ≤ B := hB t ht
    rw [norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at htB; exact htB.trans (le_max_left B 0)
  refine ne_top_of_le_ne_top ?_ hbd
  simp

/-- Canonical Riemannian path-length `MetricSpace` instance on `WarpedSpace W`. -/
noncomputable instance instMetricSpaceWarpedSpace : MetricSpace (WarpedSpace W) :=
  (EMetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (WarpedSpace W)).toMetricSpace
    (warped_riemannianEDist_ne_top W)
instance instIsRiemannianManifoldWarpedSpace : IsRiemannianManifold (𝓡 (m + 1)) (WarpedSpace W) :=
  ⟨fun _ _ => rfl⟩
lemma wDist_int {p q : WarpedSpace W}
    {c : ℝ → EuclideanSpace ℝ (Fin (m + 1))} {a b : ℝ} (hab : a ≤ b)
    (hc : ContDiff ℝ 1 c) (ha : c a = p.coords) (hb : c b = q.coords) :
    dist p q ≤ ∫ t in Icc a b, sqrt ((deriv c t).ofLp 0 ^ 2 +
        ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (deriv c t).ofLp i.succ ^ 2) := by
  let γ : ℝ → WarpedSpace W := fun t => ⟨c t⟩
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 γ (Icc a b) :=
    (((wSm_mk W).of_le (WithTop.coe_le_coe.mpr le_top)).comp hc.contMDiff).contMDiffOn
  have hed : edist p q ≤ pathELength (𝓡 (m + 1)) γ a b :=
    riemannianEDist_le_pathELength hγ (congrArg WarpedSpace.mk ha) (congrArg WarpedSpace.mk hb) hab
  let f : ℝ → ℝ := fun t => sqrt ((deriv c t).ofLp 0 ^ 2 +
      ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (deriv c t).ofLp i.succ ^ 2)
  have hf_nn : ∀ t, 0 ≤ f t := fun _ => sqrt_nonneg _
  have hf_cont : Continuous f := by
    have hdc : Continuous (deriv c) := hc.continuous_deriv le_rfl
    have hc0 : Continuous (fun t => (c t).ofLp 0) := (pCLM (m + 1) 0).continuous.comp hc.continuous
    refine continuous_sqrt.comp (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
    · exact ((pCLM (m + 1) 0).continuous.comp hdc).pow 2
    · refine Continuous.mul ?_ (((pCLM (m + 1) i.succ).continuous.comp hdc).pow 2)
      exact continuous_exp.comp (continuous_const.mul ((W.smooth i).continuous.comp hc0))
  have hpath : pathELength (𝓡 (m + 1)) γ a b = ofReal (∫ t in Icc a b, f t) := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    have hlint : ∫⁻ t in Icc a b, ofReal (f t) = ofReal (∫ t in Icc a b, f t) :=
      (ofReal_integral_eq_lintegral_ofReal
        (hf_cont.continuousOn.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall hf_nn)).symm
    rw [← hlint]
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [← ofReal_norm, wNorm W (γ t)]
    have hv := wMfd_one W (hc.differentiable one_ne_zero t)
    exact congrArg (fun r => ofReal (sqrt r))
      (congrArg₂ (· + ·) (congrArg (fun z => z.ofLp 0 ^ 2) hv) (sum_congr rfl fun i _ =>
          congrArg (fun z => exp (-2 * W.w i ((c t).ofLp 0)) * z.ofLp i.succ ^ 2) hv))
  rw [dist_edist]
  calc (edist p q).toReal ≤ (ofReal (∫ t in Icc a b, f t)).toReal :=
        toReal_mono ENNReal.ofReal_ne_top (hed.trans_eq hpath)
    _ = ∫ t in Icc a b, f t :=
        toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun t _ => hf_nn t)
lemma wCurve_lt {p q : WarpedSpace W} {ρ : ℝ} (hρ : dist p q < ρ) : ∃ c : ℝ → Euc (m + 1),
      ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = p.coords ∧ c 1 = q.coords ∧ ∫ t in Icc (0 : ℝ) 1, sqrt
          ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
              (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2) < ρ := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt dist_nonneg hρ
  have hed : riemannianEDist (𝓡 (m + 1)) p q < ofReal ρ := by
    change edist p q < ofReal ρ; rwa [edist_lt_ofReal]
  obtain ⟨γ, hγ0, hγ1, hγ_smooth, hlen, _, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed (zero_lt_one' ℝ)
  let c : ℝ → Euc (m + 1) := fun t => (γ t).coords
  have hc_on : ContDiffOn ℝ 1 c (Icc 0 1) := by
    have hcm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 (m + 1)) 1 c (Icc 0 1) :=
      (((wSm_coords W).of_le (WithTop.coe_le_coe.mpr le_top)).comp hγ_smooth).contMDiffOn
    exact contMDiffOn_iff_contDiffOn.mp hcm
  refine ⟨c, hc_on, congrArg WarpedSpace.coords hγ0, congrArg WarpedSpace.coords hγ1, ?_⟩
  let spd : ℝ → ℝ := fun t => sqrt ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
      ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2)
  have hspd_nn : ∀ t, 0 ≤ spd t := fun _ => sqrt_nonneg _
  have hspd_cont : ContinuousOn spd (Icc 0 1) := by
    have hdc : ContinuousOn (derivWithin c (Icc 0 1)) (Icc 0 1) :=
      hc_on.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hc0 : ContinuousOn (fun t => (c t).ofLp 0) (Icc 0 1) :=
      (pCLM (m + 1) 0).continuous.comp_continuousOn hc_on.continuousOn
    refine continuous_sqrt.comp_continuousOn
      (ContinuousOn.add ?_ (continuousOn_finsetSum _ fun i _ => ?_))
    · exact ((pCLM (m + 1) 0).continuous.comp_continuousOn hdc).pow 2
    · refine ContinuousOn.mul ?_ (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hdc).pow 2)
      exact continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((W.smooth i).continuous.comp_continuousOn hc0))
  have hspd_int : IntegrableOn spd (Icc 0 1) := hspd_cont.integrableOn_compact isCompact_Icc
  have hpath : pathELength (𝓡 (m + 1)) γ 0 1 = ofReal (∫ t in Icc (0 : ℝ) 1, spd t) := by
    rw [pathELength_eq_lintegral_mfderiv_Ioo, ← restrict_Ioo_eq_restrict_Icc]
    have hlint : ∫⁻ t in Ioo (0 : ℝ) 1, ofReal (spd t) = ofReal (∫ t in Ioo (0 : ℝ) 1, spd t) :=
      (ofReal_integral_eq_lintegral_ofReal (hspd_int.mono_set Ioo_subset_Icc_self)
        (Eventually.of_forall hspd_nn)).symm
    rw [← hlint]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hcd : DifferentiableAt ℝ c t :=
      (hc_on.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt hnhds
    have hdw : deriv c t = derivWithin c (Icc 0 1) t := (hcd.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ⟨ht.1.le, ht.2.le⟩)).symm
    have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1 : EuclideanSpace ℝ (Fin (m + 1))) =
        derivWithin c (Icc 0 1) t := (wMfd_one W hcd).trans hdw
    rw [← ofReal_norm, wNorm W (γ t)]
    exact congrArg (fun r => ofReal (sqrt r))
      (congrArg₂ (· + ·) (congrArg (fun z => z.ofLp 0 ^ 2) hv) (sum_congr rfl fun i _ =>
          congrArg (fun z => exp (-2 * W.w i ((c t).ofLp 0)) * z.ofLp i.succ ^ 2) hv))
  rw [hpath, ofReal_lt_ofReal_iff hρ0] at hlen; exact hlen
private lemma abs_sub_le_setIntegral_derivWithin {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |f b - f a| ≤ ∫ t in Icc a b, |derivWithin f (Icc 0 1) t| := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have hct : ContinuousOn (derivWithin f (Icc 0 1)) (Icc a b) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono hsub
  have hftc : ∫ t in a..b, derivWithin f (Icc 0 1) t = f b - f a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le (hf.continuousOn.mono hsub)
      (fun t ht => ?_) (hct.intervalIntegrable_of_Icc hlt.le)
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds (lt_of_le_of_lt ha ht.1)
      (lt_of_lt_of_le ht.2 hb)
    have hd : DifferentiableAt ℝ f t :=
      (hf.differentiableOn one_ne_zero t (hsub ⟨ht.1.le, ht.2.le⟩)).differentiableAt hnhds
    have heq : derivWithin f (Icc 0 1) t = deriv f t := hd.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (hsub ⟨ht.1.le, ht.2.le⟩))
    rw [heq]; exact hd.hasDerivAt
  rw [← hftc, intervalIntegral.integral_of_le hlt.le, ← restrict_Ioc_eq_restrict_Icc]
  simpa only [norm_eq_abs] using norm_integral_le_integral_norm (f := derivWithin f (Icc 0 1))
lemma wCoord0_le (p q : WarpedSpace W) :
    |q.coords.ofLp 0 - p.coords.ofLp 0| ≤ dist p q := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c, hc, hc0, hc1, hlen⟩ := wCurve_lt W (lt_add_of_pos_right _ hε)
  let u : ℝ → ℝ := fun t => (c t).ofLp 0
  have hu : ContDiffOn ℝ 1 u (Icc 0 1) := (pCLM (m + 1) 0).contDiff.comp_contDiffOn hc
  have hdu : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin u (Icc 0 1) t =
      (derivWithin c (Icc 0 1) t).ofLp 0 := by
    intro t ht
    have hd := (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    exact (((pCLM (m + 1) 0).hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht))
  have hftc : |u 1 - u 0| ≤ ∫ t in Icc (0 : ℝ) 1, |derivWithin u (Icc 0 1) t| :=
    abs_sub_le_setIntegral_derivWithin hu le_rfl zero_le_one le_rfl
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, |derivWithin u (Icc 0 1) t| ≤ sqrt
      ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
          (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2) := by
    intro t ht; rw [hdu t ht, ← sqrt_sq_eq_abs]
    refine sqrt_le_sqrt (le_add_of_nonneg_right ?_)
    exact sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (sq_nonneg _)
  have hspd_int : IntegrableOn (fun t => sqrt ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
        ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
          (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2)) (Icc 0 1) := by
    have hdc := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hc0' := (pCLM (m + 1) 0).continuous.comp_continuousOn hc.continuousOn
    refine (continuous_sqrt.comp_continuousOn (ContinuousOn.add
      (((pCLM (m + 1) 0).continuous.comp_continuousOn hdc).pow 2)
      (continuousOn_finsetSum _ fun i _ => ContinuousOn.mul (continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((W.smooth i).continuous.comp_continuousOn hc0')))
        (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hdc).pow 2)
      ))).integrableOn_compact isCompact_Icc
  have hdu_int : IntegrableOn (fun t => |derivWithin u (Icc 0 1) t|) (Icc 0 1) :=
    ((hu.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).abs).integrableOn_compact
      isCompact_Icc
  have hint_le := setIntegral_mono_on hdu_int hspd_int measurableSet_Icc hpt
  have habs : |q.coords.ofLp 0 - p.coords.ofLp 0| = |u 1 - u 0| := by dsimp only [u]; rw [hc0, hc1]
  linarith

/-- Every multi-warped Riemannian manifold `WarpedSpace W` is a proper (and hence complete) metric
space. -/
instance instProperSpaceWarpedSpace : ProperSpace (WarpedSpace W) := by
  refine ⟨fun p r => ?_⟩
  by_cases hr : r < 0
  · rw [Metric.closedBall_eq_empty.mpr hr]
    exact isCompact_empty
  have hr0 : 0 ≤ r := le_of_not_gt hr
  let R : ℝ := r + 1
  have hR : 0 < R := by linarith
  let u₀ : ℝ := p.coords.ofLp 0
  have hM : ∀ i : Fin m, ∃ M : ℝ, ∀ u ∈ Icc (u₀ - R) (u₀ + R), W.w i u ≤ M := fun i => by
    obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : u₀ - R ≤ u₀ + R)) (W.smooth i).continuous.continuousOn
    exact ⟨W.w i x, fun u hu => hx hu⟩
  choose M hM using hM
  let box : Set (Euc (m + 1)) := (EuclideanSpace.equiv (Fin (m + 1)) ℝ) ⁻¹'
      Set.pi Set.univ (Fin.cases (Icc (u₀ - R) (u₀ + R)) fun i : Fin m =>
        Icc (p.coords.ofLp i.succ - R * exp (M i)) (p.coords.ofLp i.succ + R * exp (M i)))
  have hbox_compact : IsCompact ((wChart W).symm '' box) := by
    refine IsCompact.image ?_ (wChart W).symm.continuous
    exact (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi (Fin.cases isCompact_Icc fun _ => isCompact_Icc))
  refine hbox_compact.of_isClosed_subset Metric.isClosed_closedBall fun q hq => ?_
  have hdist : dist p q < R := lt_of_le_of_lt (by rwa [dist_comm, ← mem_closedBall])
    (lt_add_one r)
  obtain ⟨c, hc, hc0, hc1, hlen⟩ := wCurve_lt W hdist
  let spd : ℝ → ℝ := fun t => sqrt ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
      ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2)
  have hspd_int : IntegrableOn spd (Icc 0 1) := by
    have hdc := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hc0' := (pCLM (m + 1) 0).continuous.comp_continuousOn hc.continuousOn
    refine (continuous_sqrt.comp_continuousOn (ContinuousOn.add
      (((pCLM (m + 1) 0).continuous.comp_continuousOn hdc).pow 2)
      (continuousOn_finsetSum _ fun i _ => ContinuousOn.mul (continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((W.smooth i).continuous.comp_continuousOn hc0')))
        (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hdc).pow 2)
      ))).integrableOn_compact isCompact_Icc
  have hcoord_deriv : ∀ (k : Fin (m + 1)) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      derivWithin (fun s => (c s).ofLp k) (Icc 0 1) t = (derivWithin c (Icc 0 1) t).ofLp k := by
    intro k t ht
    have hd := (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    exact ((pCLM (m + 1) k).hasFDerivAt.comp_hasDerivWithinAt t hd).derivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht)
  have hu_in : ∀ t ∈ Icc (0 : ℝ) 1, (c t).ofLp 0 ∈ Icc (u₀ - R) (u₀ + R) := by
    intro t ht
    have hu : ContDiffOn ℝ 1 (fun s => (c s).ofLp 0) (Icc 0 1) :=
      (pCLM (m + 1) 0).contDiff.comp_contDiffOn hc
    have h1 := abs_sub_le_setIntegral_derivWithin hu le_rfl ht.1 ht.2
    have h2 : ∫ s in Icc 0 t, |derivWithin (fun τ => (c τ).ofLp 0) (Icc 0 1) s| ≤
        ∫ s in Icc (0 : ℝ) 1, spd s := by
      calc ∫ s in Icc 0 t, |derivWithin (fun τ => (c τ).ofLp 0) (Icc 0 1) s|
          ≤ ∫ s in Icc 0 t, spd s := by
            refine setIntegral_mono_on
              (((hu.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
                le_rfl).abs).integrableOn_compact isCompact_Icc |>.mono_set
                (Icc_subset_Icc le_rfl ht.2))
              (hspd_int.mono_set (Icc_subset_Icc le_rfl ht.2)) measurableSet_Icc fun s hs => ?_
            have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
            rw [hcoord_deriv 0 s hs', ← sqrt_sq_eq_abs]
            exact sqrt_le_sqrt (le_add_of_nonneg_right
              (sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (sq_nonneg _)))
        _ ≤ ∫ s in Icc (0 : ℝ) 1, spd s :=
            setIntegral_mono_set hspd_int (Eventually.of_forall fun _ => sqrt_nonneg _)
              (Eventually.of_forall (Icc_subset_Icc le_rfl ht.2))
    have habs : |(c t).ofLp 0 - u₀| ≤ R := by
      have h0eq : (c 0).ofLp 0 = u₀ := by rw [hc0]
      rw [h0eq] at h1; exact (h1.trans h2).trans hlen.le
    rw [abs_le] at habs
    exact ⟨by linarith, by linarith⟩
  refine ⟨q.coords, ?_, by cases q; rfl⟩
  intro k _
  refine Fin.cases ?_ (fun i => ?_) k
  · have h1 := hu_in 1 ⟨zero_le_one, le_rfl⟩
    rw [hc1] at h1; exact h1
  · have hvi : ContDiffOn ℝ 1 (fun s => (c s).ofLp i.succ) (Icc 0 1) :=
      (pCLM (m + 1) i.succ).contDiff.comp_contDiffOn hc
    have h1 := abs_sub_le_setIntegral_derivWithin hvi le_rfl zero_le_one le_rfl
    have h2 : ∫ s in Icc (0 : ℝ) 1, |derivWithin (fun τ => (c τ).ofLp i.succ) (Icc 0 1) s| ≤
        ∫ s in Icc (0 : ℝ) 1, exp (M i) * spd s := by
      refine setIntegral_mono_on (((hvi.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
          le_rfl).abs).integrableOn_compact isCompact_Icc)
        (hspd_int.const_mul _) measurableSet_Icc fun s hs => ?_
      rw [hcoord_deriv i.succ s hs]
      have hwle : W.w i ((c s).ofLp 0) ≤ M i := hM i _ (hu_in s hs)
      have hexp : exp (-M i) ≤ exp (-W.w i ((c s).ofLp 0)) :=
        exp_le_exp.mpr (by linarith)
      have hterm : exp (-W.w i ((c s).ofLp 0)) * |(derivWithin c (Icc 0 1) s).ofLp i.succ| ≤
          spd s := by
        have hsq : (exp (-W.w i ((c s).ofLp 0)) *
            |(derivWithin c (Icc 0 1) s).ofLp i.succ|) ^ 2 =
            exp (-2 * W.w i ((c s).ofLp 0)) * (derivWithin c (Icc 0 1) s).ofLp i.succ ^ 2 := by
          rw [mul_pow, sq_abs, ← exp_nat_mul]
          congr 2
          ring
        rw [← sqrt_sq (mul_nonneg (exp_pos _).le (abs_nonneg _)), hsq]
        refine sqrt_le_sqrt ?_
        have hsing := Finset.single_le_sum (f := fun j : Fin m => exp (-2 * W.w j ((c s).ofLp 0)) *
            (derivWithin c (Icc 0 1) s).ofLp j.succ ^ 2)
          (fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _)) (Finset.mem_univ i)
        exact hsing.trans (le_add_of_nonneg_left (sq_nonneg _))
      have hmul : exp (-M i) * |(derivWithin c (Icc 0 1) s).ofLp i.succ| ≤ spd s :=
        (mul_le_r hexp (abs_nonneg _)).trans hterm
      calc |(derivWithin c (Icc 0 1) s).ofLp i.succ|
          = exp (M i) * (exp (-M i) * |(derivWithin c (Icc 0 1) s).ofLp i.succ|) := by
            rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
        _ ≤ exp (M i) * spd s := mul_le_l hmul (exp_pos _).le
    rw [integral_const_mul] at h2
    have habs : |q.coords.ofLp i.succ - p.coords.ofLp i.succ| ≤ R * exp (M i) := by
      have h0eq : (c 0).ofLp i.succ = p.coords.ofLp i.succ := by rw [hc0]
      have h1eq : (c 1).ofLp i.succ = q.coords.ofLp i.succ := by rw [hc1]
      rw [h0eq, h1eq] at h1
      have h3 : exp (M i) * ∫ s in Icc (0 : ℝ) 1, spd s ≤ R * exp (M i) := by
        rw [mul_comm (exp (M i))]; exact mul_le_r hlen.le (exp_pos _).le
      exact (h1.trans h2).trans h3
    rw [abs_le] at habs
    change q.coords.ofLp i.succ ∈ Icc (p.coords.ofLp i.succ - R * exp (M i))
        (p.coords.ofLp i.succ + R * exp (M i))
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-! #### Levi-Civita connection, sectional curvature, and Riemannian volume on `WarpedSpace` -/

/-- Christoffel bilinear operator on `ℝ^{m + 1}` for the diagonal warped metric of `W`. -/
noncomputable def wChr (u : ℝ) (ξ η : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  (∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
      (ξ.ofLp i.succ * η.ofLp i.succ)) • single 0 (1 : ℝ) +
    ∑ i : Fin m, (-deriv (W.w i) u * (ξ.ofLp 0 * η.ofLp i.succ + ξ.ofLp i.succ * η.ofLp 0)) •
      single i.succ (1 : ℝ)
lemma wChr_0 (u : ℝ) (ξ η : EuclideanSpace ℝ (Fin (m + 1))) : (wChr W u ξ η).ofLp 0 =
      ∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) * (ξ.ofLp i.succ * η.ofLp i.succ) := by
  simp [wChr, Fin.succ_ne_zero]
lemma wChr_s (u : ℝ) (ξ η : Euc (m + 1)) (i : Fin m) : (wChr W u ξ η).ofLp i.succ =
      -deriv (W.w i) u * (ξ.ofLp 0 * η.ofLp i.succ + ξ.ofLp i.succ * η.ofLp 0) := by
  have hsum_ofLp : ∀ (f : Fin m → Euc (m + 1)) (k : Fin (m + 1)),
      (∑ j : Fin m, f j).ofLp k = ∑ j : Fin m, (f j).ofLp k := fun _ _ => by simp
  simp only [wChr, PiLp.add_apply, hsum_ofLp, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Fin.succ_inj]
  rw [sum_eq_single i (fun j _ hji => by simp [hji.symm])
    (fun hi => (hi (Finset.mem_univ i)).elim)]
  simp
lemma wChr_sym (u : ℝ) (ξ η : Euc (m + 1)) : wChr W u ξ η = wChr W u η ξ := by
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wChr_0]; congr 1; ext i; ring
  · simp only [wChr_s]; ring

/-- `wChr W u (·) η` as a continuous linear map in the first slot `ξ`. -/
noncomputable def wChrC (u : ℝ) (η : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (∑ i : Fin m, (deriv (W.w i) u * exp (-2 * W.w i u) * η.ofLp i.succ) •
      (pCLM (m + 1) i.succ).smulRight (single 0 (1 : ℝ))) +
    ∑ i : Fin m, (-deriv (W.w i) u) • (η.ofLp i.succ • (pCLM (m + 1) 0) +
        η.ofLp 0 • (pCLM (m + 1) i.succ)).smulRight
        (single i.succ (1 : ℝ))
lemma wChrC_ap (u : ℝ) (ξ η : EuclideanSpace ℝ (Fin (m + 1))) : wChrC W u η ξ = wChr W u ξ η := by
  have hsum_ofLp : ∀ (f : Fin m → Euc (m + 1)) (k : Fin (m + 1)),
      (∑ j : Fin m, f j).ofLp k = ∑ j : Fin m, (f j).ofLp k := by
    intro f k; simp
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wChrC, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, pCLM_ap, PiLp.add_apply, hsum_ofLp,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, wChr_0]
    have hzero : ∀ j : Fin m, (0 : Fin (m + 1)) ≠ j.succ := fun j => (Fin.succ_ne_zero j).symm
    simp only [↓reduceIte, mul_one, hzero, mul_zero, Finset.sum_const_zero, add_zero]
    exact sum_congr rfl fun j _ => by ring
  · simp only [wChrC, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, pCLM_ap, PiLp.add_apply, hsum_ofLp,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, wChr_s,
      Fin.succ_ne_zero, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add, Fin.succ_inj]
    rw [sum_eq_single i (fun j _ hji => by simp [hji.symm])
      (fun hi => (hi (Finset.mem_univ i)).elim)]
    simp only [↓reduceIte, mul_one]; ring
lemma wChrC_add (u : ℝ) (η₁ η₂ : Euc (m + 1)) : wChrC W u (η₁ + η₂) =
      wChrC W u η₁ + wChrC W u η₂ := by
  ext ξ k; simp only [add_apply, wChrC_ap, PiLp.add_apply]
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wChr_0, PiLp.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  · simp only [wChr_s, PiLp.add_apply]; ring
lemma wChrC_sm (u : ℝ) (a : ℝ) (η : Euc (m + 1)) : wChrC W u (a • η) = a • wChrC W u η := by
  ext ξ k; simp only [smul_apply, wChrC_ap, PiLp.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [wChr_0, PiLp.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · simp only [wChr_s, PiLp.smul_apply, smul_eq_mul]; ring

/-- Coordinate representation `ℝ^{m+1} → ℝ^{m+1}` of a vector field on `WarpedSpace W`. -/
def wVec (σ : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  σ ⟨y⟩
private lemma wDiff_vec {σ : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p} {p : WarpedSpace W}
    (hσ : MDifferentiableAt (𝓡 (m + 1)) ((𝓡 (m + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))))
      (fun q : WarpedSpace W => (σ q : TangentBundle (𝓡 (m + 1)) (WarpedSpace W))) p) :
    DifferentiableAt ℝ (wVec W σ) p.coords := by
  rw [mdifferentiableAt_totalSpace] at hσ
  have h1 : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1))
      (fun q : WarpedSpace W => (σ q : Euc (m + 1))) p :=
    hσ.2.congr_of_eventuallyEq (Eventually.of_forall fun q => (wTriv_snd W p q (σ q)).symm)
  have h2 : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) (wVec W σ) p.coords :=
    h1.comp p.coords ((wSm_mk W).contMDiffAt.mdifferentiableAt (by simp))
  exact mdifferentiableAt_iff_differentiableAt.mp h2
private lemma warped_contDiff_vecCoord {X : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p}
    (hX : IsSmoothVectorField (m + 1) X) :
    ContDiff ℝ ∞ (wVec W X) := by
  refine contMDiff_iff_contDiff.mp fun y => ?_
  have hx := hX.contMDiffAt (x := (⟨y⟩ : WarpedSpace W))
  rw [contMDiffAt_totalSpace] at hx
  have h1 : ContMDiffAt (𝓡 (m + 1)) (𝓡 (m + 1)) ∞
      (fun q : WarpedSpace W => (X q : Euc (m + 1))) ⟨y⟩ :=
    hx.2.congr_of_eventuallyEq (Eventually.of_forall fun q => (wTriv_snd W ⟨y⟩ q (X q)).symm)
  exact h1.comp y (wSm_mk W).contMDiffAt
lemma wCov_isCov : IsCovariantDerivativeOn (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin (m + 1)))
    (I := 𝓡 (m + 1)) (V := (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _))
    (fun σ p => fderiv ℝ (wVec W σ) p.coords + wChrC W (p.coords.ofLp 0) (σ p)) Set.univ := by
    refine ⟨fun {σ σ' p} hσ hσ' _ => ?_, fun {σ g p} hσ hg _ => ?_⟩
    · have hadd : wVec W (σ + σ') = wVec W σ + wVec W σ' := rfl
      have hfd := fderiv_add (wDiff_vec W hσ) (wDiff_vec W hσ')
      let s1 : Euc (m + 1) := σ p
      let s2 : Euc (m + 1) := σ' p
      change fderiv ℝ (wVec W (σ + σ')) p.coords + wChrC W (p.coords.ofLp 0) (s1 + s2) =
        (fderiv ℝ (wVec W σ) p.coords + wChrC W (p.coords.ofLp 0) s1) +
          (fderiv ℝ (wVec W σ') p.coords + wChrC W (p.coords.ofLp 0) s2)
      rw [hadd, hfd, wChrC_add]; abel
    · have dσ := wDiff_vec W hσ
      let gc : Euc (m + 1) → ℝ := fun y => g ⟨y⟩
      have dgc : DifferentiableAt ℝ gc p.coords := mdifferentiableAt_iff_differentiableAt.mp
          (hg.comp p.coords ((wSm_mk W).contMDiffAt.mdifferentiableAt (by simp)))
      have hsm_eq : wVec W (g • σ) = fun y => gc y • wVec W σ y := rfl
      ext ξ k
      let v : Euc (m + 1) := ξ
      let s0 : Euc (m + 1) := σ p
      have hfd : fderiv ℝ (fun y => gc y • wVec W σ y) p.coords v =
          gc p.coords • fderiv ℝ (wVec W σ) p.coords v + (fderiv ℝ gc p.coords v) • s0 := by
        have h := congrArg (fun L => L v) (fderiv_smul dgc dσ)
        change fderiv ℝ (fun y => gc y • wVec W σ y) p.coords v =
          gc p.coords • fderiv ℝ (wVec W σ) p.coords v + (fderiv ℝ gc p.coords v) • s0 at h
        exact h
      let dg : ℝ := mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g p ξ
      have hmf : dg = fderiv ℝ gc p.coords v := wMfd_real W dgc ξ
      let gs0 : Euc (m + 1) := g p • s0
      have hchr : wChrC W (p.coords.ofLp 0) gs0 v = g p • wChrC W (p.coords.ofLp 0) s0 v := by
        dsimp only [gs0]; rw [wChrC_sm, smul_apply]
      have hgoal : fderiv ℝ (wVec W (g • σ)) p.coords v + wChrC W (p.coords.ofLp 0) gs0 v =
        g p • (fderiv ℝ (wVec W σ) p.coords v + wChrC W (p.coords.ofLp 0) s0 v) + dg • s0 := by
        have hgcp : gc p.coords = g p := rfl
        rw [hsm_eq, hfd, hchr, hmf, hgcp, smul_add]; abel
      exact congrArg (fun z : Euc (m + 1) => z.ofLp _) hgoal

/-- The explicit Levi-Civita covariant derivative on `WarpedSpace W`. -/
noncomputable def warpedCovariantDerivative :
    CovariantDerivative (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) where
  toFun σ p := fderiv ℝ (wVec W σ) p.coords + wChrC W (p.coords.ofLp 0) (σ p)
  isCovariantDerivativeOnUniv := wCov_isCov W
lemma wCov_ap (σ : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p)
    (p : WarpedSpace W) (ξ : TangentSpace (𝓡 (m + 1)) p) :
    (warpedCovariantDerivative W σ p ξ : EuclideanSpace ℝ (Fin (m + 1))) =
      fderiv ℝ (wVec W σ) p.coords (ξ : EuclideanSpace ℝ (Fin (m + 1))) + wChr W (p.coords.ofLp 0)
          (ξ : EuclideanSpace ℝ (Fin (m + 1))) (σ p : EuclideanSpace ℝ (Fin (m + 1))) :=
  congrArg₂ (· + ·) rfl (wChrC_ap W (p.coords.ofLp 0)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) (σ p : EuclideanSpace ℝ (Fin (m + 1))))
lemma warped_mlieBracket_eq (X Y : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p)
    (p : WarpedSpace W) :
    (VectorField.mlieBracket (𝓡 (m + 1)) X Y p : EuclideanSpace ℝ (Fin (m + 1))) =
      fderiv ℝ (wVec W Y) p.coords (X p) - fderiv ℝ (wVec W X) p.coords (Y p) := by
  have hpb_mk : ∀ Z : (q : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) q, (fun y : Euc (m + 1) =>
        (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
          (fun z : Euc (m + 1) => (⟨z⟩ : WarpedSpace W)) Z y :
          Euc (m + 1))) =
      wVec W Z := by
    intro Z
    funext y
    have hid : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun z : Euc (m + 1) => (⟨z⟩ : WarpedSpace W)) y :
        Euc (m + 1) →L[ℝ] Euc (m + 1)) =
        ContinuousLinearMap.id ℝ (Euc (m + 1)) :=
      ContinuousLinearMap.ext fun v => warped_mfderiv_mk_apply W y v
    have hinv : ∀ (L : Euc (m + 1) →L[ℝ] Euc (m + 1)) (w : Euc (m + 1)),
        L = ContinuousLinearMap.id ℝ (Euc (m + 1)) → L.inverse w = w := by
      intro L w hL; rw [hL, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
    exact hinv _ (Z ⟨y⟩) hid
  have hpb_co : ∀ (V : (y : Euc (m + 1)) → TangentSpace (𝓡 (m + 1)) y),
      (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1)) (fun q : WarpedSpace W => q.coords) V p :
        Euc (m + 1)) =
      (V p.coords : Euc (m + 1)) := by
    intro V
    have hid : (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (fun q : WarpedSpace W => q.coords) p :
        Euc (m + 1) →L[ℝ] Euc (m + 1)) =
        ContinuousLinearMap.id ℝ (Euc (m + 1)) :=
      ContinuousLinearMap.ext fun v => warped_mfderiv_coords_apply W p v
    have hinv : ∀ (L : Euc (m + 1) →L[ℝ] Euc (m + 1)) (w : Euc (m + 1)),
        L = ContinuousLinearMap.id ℝ (Euc (m + 1)) → L.inverse w = w := by
      intro L w hL; rw [hL, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
    exact hinv _ (V p.coords) hid
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_def]
  have hpull := hpb_co (fun y => VectorField.lieBracketWithin ℝ
    (fun z => (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
      (fun w : Euc (m + 1) => (⟨w⟩ : WarpedSpace W)) X z :
      Euc (m + 1)))
    (fun z => (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
      (fun w : Euc (m + 1) => (⟨w⟩ : WarpedSpace W)) Y z :
      Euc (m + 1)))
    Set.univ y)
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
    Function.comp_id, OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_univ, Set.univ_inter, VectorField.mpullbackWithin_univ]
  refine hpull.trans ?_
  have hbr_eq : VectorField.lieBracketWithin ℝ
      (fun z => (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
        (fun w : Euc (m + 1) => (⟨w⟩ : WarpedSpace W)) X z :
        Euc (m + 1)))
      (fun z => (VectorField.mpullback (𝓡 (m + 1)) (𝓡 (m + 1))
        (fun w : Euc (m + 1) => (⟨w⟩ : WarpedSpace W)) Y z :
        Euc (m + 1)))
      Set.univ p.coords =
      VectorField.lieBracketWithin ℝ (wVec W X) (wVec W Y) Set.univ p.coords := by
    rw [hpb_mk X, hpb_mk Y]
  exact hbr_eq.trans (by rw [VectorField.lieBracketWithin_univ]; rfl)

/-- `warpedCovariantDerivative W` is the Levi-Civita connection of `WarpedSpace W` (both
metric-compatible and torsion-free). -/
theorem warpedCovariantDerivative_isLeviCivita :
    IsLeviCivitaConnection (m + 1) (warpedCovariantDerivative W) := by
  let _ : IsContMDiffRiemannianBundle (𝓡 (m + 1)) 1 (EuclideanSpace ℝ (Fin (m + 1)))
      (TangentSpace (𝓡 (m + 1)) : WarpedSpace W → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  refine ⟨?_, ?_⟩
  · rw [CovariantDerivative.isMetricCompatible_iff]
    intro p X σ τ _ hσ hτ
    have dσ := wDiff_vec W hσ
    have dτ := wDiff_vec W hτ
    let y : Euc (m + 1) := p.coords
    let u : ℝ := y.ofLp 0
    let ξ : Euc (m + 1) := X p
    let s : Euc (m + 1) := σ p
    let t : Euc (m + 1) := τ p
    let ds : Euc (m + 1) := fderiv ℝ (wVec W σ) y ξ
    let dt : Euc (m + 1) := fderiv ℝ (wVec W τ) y ξ
    let F : Euc (m + 1) → ℝ := fun z => (wVec W σ z).ofLp 0 * (wVec W τ z).ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i (z.ofLp 0)) *
          ((wVec W σ z).ofLp i.succ * (wVec W τ z).ofLp i.succ)
    have hcoord_hd : ∀ (f : Euc (m + 1) → Euc (m + 1))
        (hf : DifferentiableAt ℝ f y) (k : Fin (m + 1)),
        HasFDerivAt (fun z => (f z).ofLp k) ((pCLM (m + 1) k).comp (fderiv ℝ f y)) y :=
      fun f hf k => (pCLM (m + 1) k).hasFDerivAt.comp y hf.hasFDerivAt
    have hexp_hd : ∀ i : Fin m, HasFDerivAt (fun z : Euc (m + 1) => exp (-2 * W.w i (z.ofLp 0)))
        ((-2 * deriv (W.w i) u * exp (-2 * W.w i u)) • pCLM (m + 1) 0) y := by
      intro i
      have hw : HasDerivAt (W.w i) (deriv (W.w i) u) u :=
        ((W.smooth i).differentiable (by simp) u).hasDerivAt
      have h1 : HasDerivAt (fun r => exp (-2 * W.w i r))
          (exp (-2 * W.w i u) * (-2 * deriv (W.w i) u)) u :=
        (hw.const_mul (-2)).exp
      have h2 := h1.comp_hasFDerivAt y (pCLM (m + 1) 0).hasFDerivAt
      refine h2.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    have hF_sum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hexp_hd i).mul ((hcoord_hd _ dσ i.succ).mul (hcoord_hd _ dτ i.succ))
    have hF_hd := ((hcoord_hd _ dσ 0).mul (hcoord_hd _ dτ 0)).add hF_sum
    have hF_eq : F = _ := rfl
    have hF_val : fderiv ℝ F y ξ = (ds.ofLp 0 * t.ofLp 0 + s.ofLp 0 * dt.ofLp 0) +
          ∑ i : Fin m, ((-2 * deriv (W.w i) u * exp (-2 * W.w i u) * ξ.ofLp 0) *
              (s.ofLp i.succ * t.ofLp i.succ) +
            exp (-2 * W.w i u) *
              (ds.ofLp i.succ * t.ofLp i.succ + s.ofLp i.succ * dt.ofLp i.succ)) := by
      have hf := congrArg (fun L => L ξ) hF_hd.fderiv
      have hfeq : fderiv ℝ F y = _ := hF_hd.fderiv
      rw [hfeq]
      have _ := hf
      have _ := hF_eq
      simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        pCLM_ap, smul_eq_mul]
      have hsy : wVec W σ y = s := rfl
      have hty : wVec W τ y = t := rfl
      have hdsy : fderiv ℝ (wVec W σ) y ξ = ds := rfl
      have hdty : fderiv ℝ (wVec W τ) y ξ = dt := rfl
      have huy : y.ofLp 0 = u := rfl
      simp only [hsy, hty, hdsy, hdty, huy]
      congr 1
      · ring
      · refine sum_congr rfl fun i _ => ?_
        change exp (-2 * W.w i u) * (s.ofLp i.succ * dt.ofLp i.succ +
            t.ofLp i.succ * ds.ofLp i.succ) +
          (s.ofLp i.succ * t.ofLp i.succ) *
            ((-2 * deriv (W.w i) u * exp (-2 * W.w i u)) * ξ.ofLp 0) = _
        ring
    have hmf : (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ)
        (fun q => @inner ℝ (TangentSpace (𝓡 (m + 1)) q) _ (σ q) (τ q)) p (X p) : ℝ) =
        fderiv ℝ F y ξ := by
      have hgc : (fun z : Euc (m + 1) =>
          @inner ℝ (TangentSpace (𝓡 (m + 1)) (⟨z⟩ : WarpedSpace W)) _ (σ ⟨z⟩) (τ ⟨z⟩)) = F := by
        ext z; exact wInner W ⟨z⟩ (σ ⟨z⟩) (τ ⟨z⟩)
      have hFdiff : DifferentiableAt ℝ F y := hF_hd.differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
      have h := wMfd_real W (g := fun q => @inner ℝ (TangentSpace (𝓡 (m + 1)) q) _ (σ q) (τ q))
        (by rw [hgc]; exact hFdiff) (X p)
      rwa [hgc] at h
    change (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ)
        (fun q => @inner ℝ (TangentSpace (𝓡 (m + 1)) q) _ (σ q) (τ q)) p (X p) : ℝ) =
      @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _ (warpedCovariantDerivative W σ p (X p)) (τ p) +
        @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _ (σ p) (warpedCovariantDerivative W τ p (X p))
    rw [hmf, hF_val, wInner W p (warpedCovariantDerivative W σ p (X p)) (τ p),
      wInner W p (σ p) (warpedCovariantDerivative W τ p (X p)),
      wCov_ap, wCov_ap]
    have hsp : (σ p : Euc (m + 1)) = s := rfl
    have htp : (τ p : Euc (m + 1)) = t := rfl
    have hxp : (X p : Euc (m + 1)) = ξ := rfl
    have hdsy : fderiv ℝ (wVec W σ) p.coords ξ = ds := rfl
    have hdty : fderiv ℝ (wVec W τ) p.coords ξ = dt := rfl
    have huy : p.coords.ofLp 0 = u := rfl
    simp only [hsp, htp, hxp, hdsy, hdty, huy, PiLp.add_apply, wChr_0, wChr_s]
    have hspl : ((ds.ofLp 0 + ∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
            (ξ.ofLp i.succ * s.ofLp i.succ)) * t.ofLp 0 +
          ∑ i : Fin m, exp (-2 * W.w i u) *
            ((ds.ofLp i.succ + -deriv (W.w i) u * (ξ.ofLp 0 * s.ofLp i.succ +
              ξ.ofLp i.succ * s.ofLp 0)) * t.ofLp i.succ)) +
        (s.ofLp 0 * (dt.ofLp 0 + ∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
            (ξ.ofLp i.succ * t.ofLp i.succ)) +
          ∑ i : Fin m, exp (-2 * W.w i u) *
            (s.ofLp i.succ * (dt.ofLp i.succ + -deriv (W.w i) u * (ξ.ofLp 0 * t.ofLp i.succ +
              ξ.ofLp i.succ * t.ofLp 0)))) =
        (ds.ofLp 0 * t.ofLp 0 + s.ofLp 0 * dt.ofLp 0) +
          ∑ i : Fin m, ((-2 * deriv (W.w i) u * exp (-2 * W.w i u) * ξ.ofLp 0) *
              (s.ofLp i.succ * t.ofLp i.succ) +
            exp (-2 * W.w i u) *
              (ds.ofLp i.succ * t.ofLp i.succ + s.ofLp i.succ * dt.ofLp i.succ)) := by
      have hrw : (∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
              (ξ.ofLp i.succ * s.ofLp i.succ)) * t.ofLp 0 +
          s.ofLp 0 * (∑ i : Fin m, deriv (W.w i) u * exp (-2 * W.w i u) *
              (ξ.ofLp i.succ * t.ofLp i.succ)) +
          (∑ i : Fin m, exp (-2 * W.w i u) *
              ((ds.ofLp i.succ + -deriv (W.w i) u * (ξ.ofLp 0 * s.ofLp i.succ +
                ξ.ofLp i.succ * s.ofLp 0)) * t.ofLp i.succ)) +
          (∑ i : Fin m, exp (-2 * W.w i u) *
              (s.ofLp i.succ * (dt.ofLp i.succ + -deriv (W.w i) u * (ξ.ofLp 0 * t.ofLp i.succ +
                ξ.ofLp i.succ * t.ofLp 0)))) =
          ∑ i : Fin m, ((-2 * deriv (W.w i) u * exp (-2 * W.w i u) * ξ.ofLp 0) *
              (s.ofLp i.succ * t.ofLp i.succ) +
            exp (-2 * W.w i u) *
              (ds.ofLp i.succ * t.ofLp i.succ + s.ofLp i.succ * dt.ofLp i.succ)) := by
        rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith
    exact hspl.symm
  · rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y p _ _
    change (warpedCovariantDerivative W Y p (X p) -
        warpedCovariantDerivative W X p (Y p) : EuclideanSpace ℝ (Fin (m + 1))) =
      (VectorField.mlieBracket (𝓡 (m + 1)) X Y p : Euc (m + 1))
    have h1 := wCov_ap W Y p (X p)
    have h2 := wCov_ap W X p (Y p)
    have hsub : (warpedCovariantDerivative W Y p (X p) -
        warpedCovariantDerivative W X p (Y p) : EuclideanSpace ℝ (Fin (m + 1))) =
      (warpedCovariantDerivative W Y p (X p) : EuclideanSpace ℝ (Fin (m + 1))) -
        (warpedCovariantDerivative W X p (Y p) : EuclideanSpace ℝ (Fin (m + 1))) := rfl
    rw [hsub, h1, h2, wChr_sym W (p.coords.ofLp 0) (Y p) (X p), warped_mlieBracket_eq]; abel

/-- Exact sectional-curvature identity for multi-warped manifolds `WarpedSpace W`. -/
theorem warped_sectionalCurvature_eq (X Y : (p : WarpedSpace W) → TangentSpace (𝓡 (m + 1)) p)
    (hX : IsSmoothVectorField (m + 1) X) (hY : IsSmoothVectorField (m + 1) Y)
    (p : WarpedSpace W) :
    let u : ℝ := p.coords.ofLp 0
    let ξ : EuclideanSpace ℝ (Fin (m + 1)) := X p
    let η : EuclideanSpace ℝ (Fin (m + 1)) := Y p
    @inner ℝ (TangentSpace (𝓡 (m + 1)) p) _
        (riemannCurvature (m + 1) (warpedCovariantDerivative W) X Y Y p) (X p) =
      (∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
          (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2) -
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (deriv (W.w i) u * deriv (W.w j) u) * exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 := by
  intro u ξ η
  let E := Euc (m + 1)
  let y : E := p.coords
  let fX : E → E := wVec W X
  let fY : E → E := wVec W Y
  have cX : ContDiff ℝ ∞ fX := warped_contDiff_vecCoord W hX
  have cY : ContDiff ℝ ∞ fY := warped_contDiff_vecCoord W hY
  have cY2 : ContDiff ℝ 2 fY := cY.of_le (WithTop.coe_le_coe.mpr le_top)
  have cX1 : ContDiff ℝ 1 fX := cX.of_le (WithTop.coe_le_coe.mpr le_top)
  have dX : DifferentiableAt ℝ fX y := cX1.differentiable one_ne_zero y
  have dY : DifferentiableAt ℝ fY y := cY2.differentiable (by norm_num) y
  have d2Y : DifferentiableAt ℝ (fderiv ℝ fY) y :=
    (cY2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  let dΓ : ℝ → E → E := fun du a =>
    (du * ∑ i : Fin m, (deriv (deriv (W.w i)) u - 2 * deriv (W.w i) u ^ 2) *
        exp (-2 * W.w i u) * (a.ofLp i.succ * η.ofLp i.succ)) •
        single 0 (1 : ℝ) +
      ∑ i : Fin m, (du * (-deriv (deriv (W.w i)) u *
          (a.ofLp 0 * η.ofLp i.succ + a.ofLp i.succ * η.ofLp 0))) •
        single i.succ (1 : ℝ)
  have hchr_fderiv : ∀ (fA : E → E), DifferentiableAt ℝ fA y → ∀ v : E,
      fderiv ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y v = dΓ (v.ofLp 0) (fA y) +
          wChr W u (fderiv ℝ fA y v) η +
          wChr W u (fA y) (fderiv ℝ fY y v) := by
    intro fA dA v
    have hcoord : ∀ (f : E → E), DifferentiableAt ℝ f y → ∀ k : Fin (m + 1),
        HasFDerivAt (fun z => (f z).ofLp k) ((pCLM (m + 1) k).comp (fderiv ℝ f y)) y :=
      fun f df k => (pCLM (m + 1) k).hasFDerivAt.comp y df.hasFDerivAt
    have hwi' : ∀ i : Fin m, HasFDerivAt (fun z : E => deriv (W.w i) (z.ofLp 0))
        (deriv (deriv (W.w i)) u • pCLM (m + 1) 0) y := fun i => by
      have hd : HasDerivAt (deriv (W.w i)) (deriv (deriv (W.w i)) u) u :=
        (((W.smooth i).iterate_deriv 1).differentiable (by simp) u).hasDerivAt
      exact hd.comp_hasFDerivAt y (pCLM (m + 1) 0).hasFDerivAt
    have hcoef0 : ∀ i : Fin m,
        HasFDerivAt (fun z : E => deriv (W.w i) (z.ofLp 0) * exp (-2 * W.w i (z.ofLp 0)))
          (((deriv (deriv (W.w i)) u - 2 * deriv (W.w i) u ^ 2) * exp (-2 * W.w i u)) •
            pCLM (m + 1) 0) y := fun i => by
      have hw : HasDerivAt (W.w i) (deriv (W.w i) u) u :=
        ((W.smooth i).differentiable (by simp) u).hasDerivAt
      have hexp := (HasDerivAt.exp (hw.const_mul (-2))).comp_hasFDerivAt y
        (pCLM (m + 1) 0).hasFDerivAt
      refine ((hwi' i).mul hexp).congr_fderiv ?_
      ext z
      have huy : y.ofLp 0 = u := rfl
      simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply, pCLM_ap, huy]; ring
    ext k
    refine Fin.cases ?_ (fun i => ?_) k
    · have hfn : (fun z : E => (wChr W (z.ofLp 0) (fA z) (fY z)).ofLp 0) =
          fun z => ∑ j : Fin m, (deriv (W.w j) (z.ofLp 0) * exp (-2 * W.w j (z.ofLp 0))) *
            ((fA z).ofLp j.succ * (fY z).ofLp j.succ) := by
        ext z; exact wChr_0 W _ _ _
      have hsum := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
        (hcoef0 j).mul ((hcoord fA dA j.succ).mul (hcoord fY dY j.succ))
      have hcomp : (fderiv ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y v).ofLp 0 =
          fderiv ℝ (fun z : E => (wChr W (z.ofLp 0) (fA z) (fY z)).ofLp 0) y v := by
        have hd_all : DifferentiableAt ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y := by
          unfold wChr
          refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun j _ => ?_)
          · exact hsum.differentiableAt.smul_const (single (0 : Fin (m + 1)) (1 : ℝ))
          · refine DifferentiableAt.smul_const ?_ (single j.succ (1 : ℝ))
            exact ((hwi' j).neg.mul (((hcoord fA dA 0).mul (hcoord fY dY j.succ)).add
              ((hcoord fA dA j.succ).mul (hcoord fY dY 0)))).differentiableAt
        exact (congrArg (fun L => L v)
          (((pCLM (m + 1) 0).hasFDerivAt (x := wChr W u (fA y) η)).comp y
            hd_all.hasFDerivAt).fderiv).symm
      have hsf : fderiv ℝ (fun z : E => ∑ j : Fin m,
          (deriv (W.w j) (z.ofLp 0) * exp (-2 * W.w j (z.ofLp 0))) *
            ((fA z).ofLp j.succ * (fY z).ofLp j.succ)) y = _ := hsum.fderiv
      have hdΓ0 : (dΓ (v.ofLp 0) (fA y)).ofLp 0 =
          v.ofLp 0 * ∑ j : Fin m, (deriv (deriv (W.w j)) u - 2 * deriv (W.w j) u ^ 2) *
            exp (-2 * W.w j u) * ((fA y).ofLp j.succ * η.ofLp j.succ) := by
        have hsum0 : ∀ (s : Finset (Fin m)) (g : Fin m → Euc (m + 1)),
            (∑ j ∈ s, g j).ofLp 0 = ∑ j ∈ s, (g j).ofLp 0 := by
          intro s g; induction s using Finset.induction_on with
          | empty => rfl
          | insert a s has ih =>
            rw [sum_insert has, sum_insert has]; exact congrArg ((g a).ofLp 0 + ·) ih
        have hadd0 : ∀ p q : E, (p + q).ofLp 0 = p.ofLp 0 + q.ofLp 0 := fun _ _ => rfl
        have hsm0 : ∀ (r : ℝ) (p : E), (r • p).ofLp 0 = r * p.ofLp 0 := fun _ _ => rfl
        have hsing0 : (single (0 : Fin (m + 1)) (1 : ℝ)).ofLp 0 = 1 := by
          rw [PiLp.single_apply, if_pos rfl]
        have hsings : ∀ j : Fin m,
            (single j.succ (1 : ℝ) : E).ofLp 0 = 0 := fun j => by
          rw [PiLp.single_apply, if_neg (Fin.succ_ne_zero j).symm]
        dsimp only [dΓ]
        rw [hadd0, hsm0, hsing0, mul_one, hsum0, sum_eq_zero (fun j _ =>
            (hsm0 _ _).trans (by rw [hsings j, mul_zero])), add_zero]
      rw [hcomp, hfn, hsf]
      change _ = (dΓ (v.ofLp 0) (fA y)).ofLp 0 + (wChr W u (fderiv ℝ fA y v) η).ofLp 0 +
        (wChr W u (fA y) (fderiv ℝ fY y v)).ofLp 0
      rw [hdΓ0, wChr_0, wChr_0, sum_apply, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, pCLM_ap,
        smul_eq_mul, Pi.mul_apply]
      have hfYy : fY y = η := rfl
      have huy : y.ofLp 0 = u := rfl
      have hp0 : (pCLM (m + 1) 0) v = v.ofLp 0 := rfl
      rw [hfYy, huy, hp0]; ring
    · have hfn : (fun z : E => (wChr W (z.ofLp 0) (fA z) (fY z)).ofLp i.succ) =
          fun z => -deriv (W.w i) (z.ofLp 0) *
            ((fA z).ofLp 0 * (fY z).ofLp i.succ + (fA z).ofLp i.succ * (fY z).ofLp 0) := by
        ext z; exact wChr_s W _ _ _ i
      have hterm := (hwi' i).neg.mul (((hcoord fA dA 0).mul (hcoord fY dY i.succ)).add
        ((hcoord fA dA i.succ).mul (hcoord fY dY 0)))
      have hd_all : DifferentiableAt ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y := by
        unfold wChr
        refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun j _ => ?_)
        · refine DifferentiableAt.smul_const ?_ _
          exact (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
            (hcoef0 j).mul ((hcoord fA dA j.succ).mul (hcoord fY dY j.succ))).differentiableAt
        · refine DifferentiableAt.smul_const ?_ _
          exact ((hwi' j).neg.mul (((hcoord fA dA 0).mul (hcoord fY dY j.succ)).add
            ((hcoord fA dA j.succ).mul (hcoord fY dY 0)))).differentiableAt
      have hcomp : (fderiv ℝ (fun z : E => wChr W (z.ofLp 0) (fA z) (fY z)) y v).ofLp i.succ =
          fderiv ℝ (fun z : E => (wChr W (z.ofLp 0) (fA z) (fY z)).ofLp i.succ) y v :=
        (congrArg (fun L => L v) (((pCLM (m + 1) i.succ).hasFDerivAt
            (x := wChr W u (fA y) η)).comp y hd_all.hasFDerivAt).fderiv).symm
      have htf : fderiv ℝ (fun z : E => -deriv (W.w i) (z.ofLp 0) *
          ((fA z).ofLp 0 * (fY z).ofLp i.succ + (fA z).ofLp i.succ * (fY z).ofLp 0)) y = _ :=
        hterm.fderiv
      have hdΓi : (dΓ (v.ofLp 0) (fA y)).ofLp i.succ = v.ofLp 0 * (-deriv (deriv (W.w i)) u *
            ((fA y).ofLp 0 * η.ofLp i.succ + (fA y).ofLp i.succ * η.ofLp 0)) := by
        have hsums : ∀ (s : Finset (Fin m)) (g : Fin m → Euc (m + 1)),
            (∑ j ∈ s, g j).ofLp i.succ = ∑ j ∈ s, (g j).ofLp i.succ := by
          intro s g; induction s using Finset.induction_on with
          | empty => rfl
          | insert a s has ih =>
            rw [sum_insert has, sum_insert has]; exact congrArg ((g a).ofLp i.succ + ·) ih
        change _ * (single (0 : Fin (m + 1)) (1 : ℝ)).ofLp i.succ +
          (∑ j : Fin m, _ • (single j.succ (1 : ℝ) : Euc (m + 1))).ofLp i.succ = _
        rw [PiLp.single_apply, if_neg (Fin.succ_ne_zero i), mul_zero, zero_add, hsums,
          sum_eq_single i (fun j _ hji => by
            change _ * (single j.succ (1 : ℝ)).ofLp i.succ = 0
            rw [PiLp.single_apply, if_neg (fun h => hji (Fin.succ_inj.mp h.symm)), mul_zero])
            (fun hi => (hi (Finset.mem_univ i)).elim)]
        change _ * (single i.succ (1 : ℝ)).ofLp i.succ = _
        rw [PiLp.single_apply, if_pos rfl, mul_one]
      rw [hcomp, hfn, htf]
      change _ = (dΓ (v.ofLp 0) (fA y)).ofLp i.succ + (wChr W u (fderiv ℝ fA y v) η).ofLp i.succ +
        (wChr W u (fA y) (fderiv ℝ fY y v)).ofLp i.succ
      rw [hdΓi, wChr_s, wChr_s]
      simp only [add_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
        pCLM_ap, smul_eq_mul, Pi.mul_apply, Pi.add_apply, Pi.neg_apply]
      have hfYy : fY y = η := rfl
      have huy : y.ofLp 0 = u := rfl
      have hp0 : (pCLM (m + 1) 0) v = v.ofLp 0 := rfl
      rw [hfYy, huy, hp0]; ring
  have hR_alg : (riemannCurvature (m + 1) (warpedCovariantDerivative W) X Y Y p : E) =
      (dΓ (ξ.ofLp 0) η - dΓ (η.ofLp 0) ξ) + (wChr W u ξ (wChr W u η η) -
          wChr W u η (wChr W u ξ η)) := by
    have hYY : wVec W (fun q => warpedCovariantDerivative W Y q (Y q)) =
        fun z => fderiv ℝ fY z (fY z) + wChr W (z.ofLp 0) (fY z) (fY z) := by
      ext z k; exact congrArg (fun v : E => v.ofLp k) (wCov_ap W Y ⟨z⟩ (Y ⟨z⟩))
    have hXY : wVec W (fun q => warpedCovariantDerivative W Y q (X q)) =
        fun z => fderiv ℝ fY z (fX z) + wChr W (z.ofLp 0) (fX z) (fY z) := by
      ext z k; exact congrArg (fun v : E => v.ofLp k) (wCov_ap W Y ⟨z⟩ (X ⟨z⟩))
    have hd1 := d2Y.hasFDerivAt.clm_apply dY.hasFDerivAt
    have hd2 := d2Y.hasFDerivAt.clm_apply dX.hasFDerivAt
    have hdΓY : DifferentiableAt ℝ (fun z : E => wChr W (z.ofLp 0) (fY z) (fY z)) y := by
      unfold wChr
      refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun j _ => ?_)
      · refine DifferentiableAt.smul_const (DifferentiableAt.fun_sum fun j _ => ?_) _
        have h0 : DifferentiableAt ℝ (fun z : E => z.ofLp 0) y := (pCLM (m + 1) 0).differentiableAt
        have hw1 : DifferentiableAt ℝ (deriv (W.w j)) u :=
          ((W.smooth j).iterate_deriv 1).differentiable (by simp) u
        have hw0 : DifferentiableAt ℝ (W.w j) u := (W.smooth j).differentiable (by simp) u
        have hj : DifferentiableAt ℝ (fun z : E => (fY z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dY
        exact ((hw1.comp y h0).mul (Real.differentiable_exp.differentiableAt.comp y
          ((hw0.comp y h0).const_mul (-2)))).mul (hj.mul hj)
      · refine DifferentiableAt.smul_const ?_ _
        have h0 : DifferentiableAt ℝ (fun z : E => z.ofLp 0) y := (pCLM (m + 1) 0).differentiableAt
        have hw1 : DifferentiableAt ℝ (deriv (W.w j)) u :=
          ((W.smooth j).iterate_deriv 1).differentiable (by simp) u
        have hj : DifferentiableAt ℝ (fun z : E => (fY z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dY
        have hy0 : DifferentiableAt ℝ (fun z : E => (fY z).ofLp 0) y :=
          (pCLM (m + 1) 0).differentiableAt.comp y dY
        exact (hw1.comp y h0).neg.mul ((hy0.mul hj).add (hj.mul hy0))
    have hdΓX : DifferentiableAt ℝ (fun z : E => wChr W (z.ofLp 0) (fX z) (fY z)) y := by
      unfold wChr
      refine DifferentiableAt.add ?_ (DifferentiableAt.fun_sum fun j _ => ?_)
      · refine DifferentiableAt.smul_const (DifferentiableAt.fun_sum fun j _ => ?_) _
        have h0 : DifferentiableAt ℝ (fun z : E => z.ofLp 0) y := (pCLM (m + 1) 0).differentiableAt
        have hw1 : DifferentiableAt ℝ (deriv (W.w j)) u :=
          ((W.smooth j).iterate_deriv 1).differentiable (by simp) u
        have hw0 : DifferentiableAt ℝ (W.w j) u := (W.smooth j).differentiable (by simp) u
        have hjX : DifferentiableAt ℝ (fun z : E => (fX z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dX
        have hjY : DifferentiableAt ℝ (fun z : E => (fY z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dY
        exact ((hw1.comp y h0).mul (Real.differentiable_exp.differentiableAt.comp y
          ((hw0.comp y h0).const_mul (-2)))).mul (hjX.mul hjY)
      · refine DifferentiableAt.smul_const ?_ _
        have h0 : DifferentiableAt ℝ (fun z : E => z.ofLp 0) y := (pCLM (m + 1) 0).differentiableAt
        have hw1 : DifferentiableAt ℝ (deriv (W.w j)) u :=
          ((W.smooth j).iterate_deriv 1).differentiable (by simp) u
        have hjX : DifferentiableAt ℝ (fun z : E => (fX z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dX
        have hjY : DifferentiableAt ℝ (fun z : E => (fY z).ofLp j.succ) y :=
          (pCLM (m + 1) j.succ).differentiableAt.comp y dY
        have hx0 : DifferentiableAt ℝ (fun z : E => (fX z).ofLp 0) y :=
          (pCLM (m + 1) 0).differentiableAt.comp y dX
        have hy0 : DifferentiableAt ℝ (fun z : E => (fY z).ofLp 0) y :=
          (pCLM (m + 1) 0).differentiableAt.comp y dY
        exact (hw1.comp y h0).neg.mul ((hx0.mul hjY).add (hjX.mul hy0))
    have hsymm : fderiv ℝ (fderiv ℝ fY) y ξ η = fderiv ℝ (fderiv ℝ fY) y η ξ :=
      cY2.contDiffAt.isSymmSndFDerivAt (by simp) ξ η
    let br : E := VectorField.mlieBracket (𝓡 (m + 1)) X Y p
    have hbr : br = fderiv ℝ fY y ξ - fderiv ℝ fX y η := warped_mlieBracket_eq W X Y p
    have hrc_expand : (riemannCurvature (m + 1) (warpedCovariantDerivative W) X Y Y p : E) =
        (fderiv ℝ (wVec W (fun q => warpedCovariantDerivative W Y q (Y q))) y ξ +
          wChr W u ξ (fderiv ℝ fY y η + wChr W u η η)) -
        (fderiv ℝ (wVec W (fun q => warpedCovariantDerivative W Y q (X q))) y η +
          wChr W u η (fderiv ℝ fY y ξ + wChr W u ξ η)) -
        (fderiv ℝ fY y br + wChr W u br η) := by
      have ht1 := wCov_ap W (fun q => warpedCovariantDerivative W Y q (Y q)) p (X p)
      have ht2 := wCov_ap W (fun q => warpedCovariantDerivative W Y q (X q)) p (Y p)
      have ht3 := wCov_ap W Y p (VectorField.mlieBracket (𝓡 (m + 1)) X Y p)
      have hs1 := wCov_ap W Y p (Y p)
      have hs2 := wCov_ap W Y p (X p)
      rw [hs1] at ht1; rw [hs2] at ht2; exact congrArg₂ (· - ·) (congrArg₂ (· - ·) ht1 ht2) ht3
    rw [hrc_expand, hYY, hXY, fderiv_fun_add hd1.differentiableAt hdΓY,
      fderiv_fun_add hd2.differentiableAt hdΓX,
      add_apply, add_apply, hd1.fderiv, hd2.fderiv, hchr_fderiv fY dY ξ, hchr_fderiv fX dX η, hbr]
    have hlin1 : wChr W u ξ (fderiv ℝ fY y η + wChr W u η η) = wChr W u ξ (fderiv ℝ fY y η) +
          wChr W u ξ (wChr W u η η) := by
      rw [← wChrC_ap, wChrC_add, add_apply, wChrC_ap, wChrC_ap]
    have hlin2 : wChr W u η (fderiv ℝ fY y ξ + wChr W u ξ η) = wChr W u η (fderiv ℝ fY y ξ) +
          wChr W u η (wChr W u ξ η) := by
      rw [← wChrC_ap, wChrC_add, add_apply, wChrC_ap, wChrC_ap]
    have hlin3 : wChr W u (fderiv ℝ fY y ξ - fderiv ℝ fX y η) η = wChr W u (fderiv ℝ fY y ξ) η -
          wChr W u (fderiv ℝ fX y η) η := by
      rw [← wChrC_ap, map_sub, wChrC_ap, wChrC_ap]
    rw [hlin1, hlin2, hlin3, map_sub, wChr_sym W u η (fderiv ℝ fY y ξ),
      wChr_sym W u ξ (fderiv ℝ fY y η)]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    have hfXy : fX y = ξ := rfl
    have hfYy : fY y = η := rfl
    simp only [hfXy, hfYy]; rw [hsymm]
    have hadd_k : ∀ (k : Fin (m + 1)) (a b : Euc (m + 1)),
        (a + b).ofLp k = a.ofLp k + b.ofLp k := fun _ _ _ => rfl
    have hsub_k : ∀ (k : Fin (m + 1)) (a b : Euc (m + 1)),
        (a - b).ofLp k = a.ofLp k - b.ofLp k := fun _ _ _ => rfl
    refine PiLp.ext fun k => ?_
    simp only [wChr_sym W u (fderiv ℝ fY y ξ) η,
      wChr_sym W u (fderiv ℝ fY y η) ξ, hadd_k k, hsub_k k]
    ring
  have hsum_ofLp : ∀ (s : Finset (Fin m)) (f : Fin m → Euc (m + 1)) (k : Fin (m + 1)),
      (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
    intro s f k
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s has ih =>
      rw [sum_insert has, sum_insert has]; exact congrArg ((f a).ofLp k + ·) ih
  have hdΓ0 : ∀ (du : ℝ) (a : E), (dΓ du a).ofLp 0 =
      du * ∑ i : Fin m, (deriv (deriv (W.w i)) u - 2 * deriv (W.w i) u ^ 2) *
        exp (-2 * W.w i u) * (a.ofLp i.succ * η.ofLp i.succ) := by
    intro du a
    change (_ * (single (0 : Fin (m + 1)) (1 : ℝ)).ofLp 0) +
      (∑ i : Fin m, (du * (-deriv (deriv (W.w i)) u *
        (a.ofLp 0 * η.ofLp i.succ + a.ofLp i.succ * η.ofLp 0))) •
        single i.succ (1 : ℝ)).ofLp 0 = _
    rw [hsum_ofLp, PiLp.single_apply, if_pos rfl, mul_one]
    have hz : ∑ i : Fin m, ((du * (-deriv (deriv (W.w i)) u *
        (a.ofLp 0 * η.ofLp i.succ + a.ofLp i.succ * η.ofLp 0))) •
        (single i.succ (1 : ℝ) : E)).ofLp 0 = 0 := by
      refine sum_eq_zero fun i _ => ?_
      change _ * (single i.succ (1 : ℝ)).ofLp 0 = 0
      rw [PiLp.single_apply, if_neg (Fin.succ_ne_zero i).symm, mul_zero]
    rw [hz, add_zero]
  have hdΓs : ∀ (du : ℝ) (a : E) (i : Fin m), (dΓ du a).ofLp i.succ =
      du * (-deriv (deriv (W.w i)) u * (a.ofLp 0 * η.ofLp i.succ + a.ofLp i.succ * η.ofLp 0)) := by
    intro du a i
    change (_ * (single (0 : Fin (m + 1)) (1 : ℝ)).ofLp i.succ) +
      (∑ j : Fin m, (du * (-deriv (deriv (W.w j)) u *
        (a.ofLp 0 * η.ofLp j.succ + a.ofLp j.succ * η.ofLp 0))) •
        (single j.succ (1 : ℝ) : E)).ofLp i.succ = _
    rw [PiLp.single_apply, if_neg (Fin.succ_ne_zero i), mul_zero, zero_add, hsum_ofLp,
      sum_eq_single i (fun j _ hji => ?_) (fun hi => (hi (Finset.mem_univ i)).elim)]
    · change _ * (single i.succ (1 : ℝ)).ofLp i.succ = _
      rw [PiLp.single_apply, if_pos rfl, mul_one]
    · change _ * (single j.succ (1 : ℝ)).ofLp i.succ = 0
      rw [PiLp.single_apply, if_neg (fun h => hji (Fin.succ_inj.mp h.symm)), mul_zero]
  rw [wInner, hR_alg]
  let Rvec : E := (dΓ (ξ.ofLp 0) η - dΓ (η.ofLp 0) ξ) + (wChr W u ξ (wChr W u η η) -
      wChr W u η (wChr W u ξ η))
  have hR0 : Rvec.ofLp 0 =
      ∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
        η.ofLp i.succ * (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) := by
    have heq : Rvec.ofLp 0 = (dΓ (ξ.ofLp 0) η).ofLp 0 - (dΓ (η.ofLp 0) ξ).ofLp 0 +
          ((wChr W u ξ (wChr W u η η)).ofLp 0 - (wChr W u η (wChr W u ξ η)).ofLp 0) := rfl
    rw [heq, hdΓ0, hdΓ0, wChr_0, wChr_0]
    simp only [wChr_s, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hRi : ∀ i : Fin m, Rvec.ofLp i.succ =
      -(deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * η.ofLp 0 *
          (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) -
        ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
          η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) := by
    intro i
    have heq : Rvec.ofLp i.succ = (dΓ (ξ.ofLp 0) η).ofLp i.succ - (dΓ (η.ofLp 0) ξ).ofLp i.succ +
          ((wChr W u ξ (wChr W u η η)).ofLp i.succ -
            (wChr W u η (wChr W u ξ η)).ofLp i.succ) := rfl
    simp only [heq, hdΓs, wChr_s, wChr_0]
    have hsum_part : -deriv (W.w i) u * (ξ.ofLp i.succ * ∑ j : Fin m, deriv (W.w j) u *
            exp (-2 * W.w j u) * (η.ofLp j.succ * η.ofLp j.succ)) -
        (-deriv (W.w i) u * (η.ofLp i.succ * ∑ j : Fin m, deriv (W.w j) u *
            exp (-2 * W.w j u) * (ξ.ofLp j.succ * η.ofLp j.succ))) =
        -(∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
            η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)) := by
      simp only [mul_sum, ← Finset.sum_neg_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    linarith
  change Rvec.ofLp 0 * ξ.ofLp 0 +
      ∑ i : Fin m, exp (-2 * W.w i u) * (Rvec.ofLp i.succ * ξ.ofLp i.succ) = _
  rw [hR0]
  simp_rw [hRi]
  have hantisym : ∑ i : Fin m, ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u *
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          (deriv (W.w i) u * deriv (W.w j) u) * exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 := by
    let term : Fin m → Fin m → ℝ := fun i j => deriv (W.w i) u * deriv (W.w j) u *
        exp (-2 * W.w i u) * exp (-2 * W.w j u) *
        (ξ.ofLp i.succ * η.ofLp j.succ) *
        (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)
    have hdouble : 2 * (∑ i : Fin m, ∑ j : Fin m, term i j) =
        ∑ i : Fin m, ∑ j : Fin m, (term i j + term j i) := by
      calc 2 * (∑ i : Fin m, ∑ j : Fin m, term i j)
          = (∑ i : Fin m, ∑ j : Fin m, term i j) + ∑ j : Fin m, ∑ i : Fin m, term j i := by
            rw [two_mul]
        _ = (∑ i : Fin m, ∑ j : Fin m, term i j) + ∑ i : Fin m, ∑ j : Fin m, term j i := by
            rw [Finset.sum_comm (f := fun j i => term j i)]
        _ = ∑ i : Fin m, ∑ j : Fin m, (term i j + term j i) := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_add_distrib.symm
    have hpair : ∀ i : Fin m, ∑ j : Fin m, (term i j + term j i) =
        ∑ j ∈ Finset.univ.erase i, (deriv (W.w i) u * deriv (W.w j) u) *
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 := by
      intro i; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : term i i + term i i = 0 := by dsimp [term]; ring
      rw [hdiag, zero_add]
      exact sum_congr rfl fun j _ => by dsimp [term]; ring
    have hsum2 : 2 * (∑ i : Fin m, ∑ j : Fin m, term i j) =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (deriv (W.w i) u * deriv (W.w j) u) *
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 := by
      rw [hdouble]; exact sum_congr rfl fun i _ => hpair i
    dsimp only [term] at hsum2; linarith
  have hcombine :
      (∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
          η.ofLp i.succ * (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0)) * ξ.ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i u) *
          ((-(deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * η.ofLp 0 *
              (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) -
            ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
              η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)) *
            ξ.ofLp i.succ) =
      (∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
          (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2) -
        ∑ i : Fin m, ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u *
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) := by
    have h1 : ∀ i : Fin m, exp (-2 * W.w i u) *
          ((-(deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * η.ofLp 0 *
              (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) -
            ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
              η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)) *
            ξ.ofLp i.succ) =
        exp (-2 * W.w i u) * (-(deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) *
          η.ofLp 0 * ξ.ofLp i.succ * (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0)) -
          ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u *
            exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (ξ.ofLp i.succ * η.ofLp j.succ) *
            (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) := by
      intro i
      have hsub_mul : (∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u * exp (-2 * W.w j u) *
            η.ofLp j.succ * (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ)) *
          (exp (-2 * W.w i u) * ξ.ofLp i.succ) =
          ∑ j : Fin m, deriv (W.w i) u * deriv (W.w j) u *
            exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (ξ.ofLp i.succ * η.ofLp j.succ) *
            (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
      linarith
    simp_rw [h1]
    rw [sum_sub_distrib, sum_mul, ← add_sub_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [hcombine, hantisym]
lemma warped_planeAreaSq_eq (p : WarpedSpace W) (ξ η : TangentSpace (𝓡 (m + 1)) p) :
    let u : ℝ := p.coords.ofLp 0
    let a : Euc (m + 1) := ξ
    let b : Euc (m + 1) := η
    planeAreaSq ξ η =
      (∑ i : Fin m, exp (-2 * W.w i u) *
        (a.ofLp 0 * b.ofLp i.succ - a.ofLp i.succ * b.ofLp 0) ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          exp (-2 * W.w i u) * exp (-2 * W.w j u) *
            (a.ofLp i.succ * b.ofLp j.succ - a.ofLp j.succ * b.ofLp i.succ) ^ 2 := by
  intro u a b; unfold planeAreaSq; rw [wInner, wInner, wInner]
  change (a.ofLp 0 * a.ofLp 0 + ∑ i : Fin m, exp (-2 * W.w i u) * (a.ofLp i.succ * a.ofLp i.succ)) *
      (b.ofLp 0 * b.ofLp 0 + ∑ i : Fin m, exp (-2 * W.w i u) * (b.ofLp i.succ * b.ofLp i.succ)) -
      (a.ofLp 0 * b.ofLp 0 +
        ∑ i : Fin m, exp (-2 * W.w i u) * (a.ofLp i.succ * b.ofLp i.succ)) ^ 2 = _
  let e : Fin m → ℝ := fun i => exp (-2 * W.w i u)
  have hlag : (∑ i : Fin m, e i * (a.ofLp i.succ * a.ofLp i.succ)) *
        (∑ j : Fin m, e j * (b.ofLp j.succ * b.ofLp j.succ)) -
      (∑ i : Fin m, e i * (a.ofLp i.succ * b.ofLp i.succ)) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        e i * e j * (a.ofLp i.succ * b.ofLp j.succ - a.ofLp j.succ * b.ofLp i.succ) ^ 2 := by
    let t : Fin m → Fin m → ℝ := fun i j => e i * e j * (a.ofLp i.succ ^ 2 * b.ofLp j.succ ^ 2 -
        a.ofLp i.succ * b.ofLp i.succ * a.ofLp j.succ * b.ofLp j.succ)
    have hlhs : (∑ i : Fin m, e i * (a.ofLp i.succ * a.ofLp i.succ)) *
          (∑ j : Fin m, e j * (b.ofLp j.succ * b.ofLp j.succ)) -
        (∑ i : Fin m, e i * (a.ofLp i.succ * b.ofLp i.succ)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, t i j := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by dsimp [t]; ring
    have h2 : 2 * ∑ i : Fin m, ∑ j : Fin m, t i j = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
          e i * e j * (a.ofLp i.succ * b.ofLp j.succ - a.ofLp j.succ * b.ofLp i.succ) ^ 2 := by
      rw [two_mul]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : t i i + t i i = 0 := by dsimp [t]; ring
      rw [hdiag, zero_add]
      exact sum_congr rfl fun j _ => by dsimp [t]; ring
    rw [hlhs]; linarith
  have hmix : a.ofLp 0 * a.ofLp 0 * (∑ i : Fin m, e i * (b.ofLp i.succ * b.ofLp i.succ)) +
      (∑ i : Fin m, e i * (a.ofLp i.succ * a.ofLp i.succ)) * (b.ofLp 0 * b.ofLp 0) -
      2 * (a.ofLp 0 * b.ofLp 0) * (∑ i : Fin m, e i * (a.ofLp i.succ * b.ofLp i.succ)) =
      ∑ i : Fin m, e i * (a.ofLp 0 * b.ofLp i.succ - a.ofLp i.succ * b.ofLp 0) ^ 2 := by
    rw [mul_sum, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  dsimp only [e] at hlag hmix; linarith

/-- Two-sided sectional curvature pinching criterion for `WarpedSpace W`. -/
theorem warped_hasPinchedSectionalCurvature {k₁ k₂ : ℝ} (hmix : ∀ (i : Fin m) (u : ℝ),
      k₁ ≤ deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2 ∧
        deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2 ≤ k₂)
    (hhor : ∀ (i j : Fin m), i ≠ j → ∀ u : ℝ, k₁ ≤ -(deriv (W.w i) u * deriv (W.w j) u) ∧
        -(deriv (W.w i) u * deriv (W.w j) u) ≤ k₂) :
    HasPinchedSectionalCurvature (m + 1) (WarpedSpace W) k₁ k₂ := by
  refine ⟨warpedCovariantDerivative W, warpedCovariantDerivative_isLeviCivita W,
    fun X Y hX hY p => ?_⟩
  rw [warped_sectionalCurvature_eq W X Y hX hY p, warped_planeAreaSq_eq W p (X p) (Y p)]
  let u : ℝ := p.coords.ofLp 0
  let ξ : Euc (m + 1) := X p
  let η : Euc (m + 1) := Y p
  have h1_lo : k₁ * ∑ i : Fin m, exp (-2 * W.w i u) *
        (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2 ≤
      ∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
        (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]; exact mul_le_r (hmix i u).1 (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have h1_hi : ∑ i : Fin m, (deriv (deriv (W.w i)) u - deriv (W.w i) u ^ 2) * exp (-2 * W.w i u) *
        (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2 ≤
      k₂ * ∑ i : Fin m, exp (-2 * W.w i u) *
        (ξ.ofLp 0 * η.ofLp i.succ - ξ.ofLp i.succ * η.ofLp 0) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc]; exact mul_le_r (hmix i u).2 (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have h2_lo : k₁ * ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2) ≤
      -((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        (deriv (W.w i) u * deriv (W.w j) u) * exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2) := by
    rw [← mul_assoc, mul_comm k₁ (1 / 2 : ℝ), mul_assoc, ← mul_neg, mul_sum,
      ← Finset.sum_neg_distrib]
    refine mul_le_l (sum_le_sum fun i _ => ?_) (by norm_num)
    rw [mul_sum, ← Finset.sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hnn : 0 ≤ exp (-2 * W.w i u) * exp (-2 * W.w j u) *
        (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 :=
      mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (sq_nonneg _)
    have hb := mul_le_r (hhor i j hji.symm u).1 hnn
    linarith
  have h2_hi : -((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        (deriv (W.w i) u * deriv (W.w j) u) * exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2) ≤
      k₂ * ((1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        exp (-2 * W.w i u) * exp (-2 * W.w j u) *
          (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2) := by
    rw [← mul_assoc, mul_comm k₂ (1 / 2 : ℝ), mul_assoc, ← mul_neg, mul_sum,
      ← Finset.sum_neg_distrib]
    refine mul_le_l (sum_le_sum fun i _ => ?_) (by norm_num)
    rw [mul_sum, ← Finset.sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    have hji : j ≠ i := (mem_erase.mp hj).1
    have hnn : 0 ≤ exp (-2 * W.w i u) * exp (-2 * W.w j u) *
        (ξ.ofLp i.succ * η.ofLp j.succ - ξ.ofLp j.succ * η.ofLp i.succ) ^ 2 :=
      mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (sq_nonneg _)
    have hb := mul_le_r (hhor i j hji.symm u).2 hnn
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Cartan-Hadamard theorem for `WarpedSpace W` under the nonpositive curvature condition. -/
theorem warped_isCartanHadamardManifold (hpos : ∀ (i : Fin m) (u : ℝ), 0 ≤ deriv (W.w i) u)
    (hconv : ∀ (i : Fin m) (u : ℝ), deriv (deriv (W.w i)) u ≤ deriv (W.w i) u ^ 2) :
    IsCartanHadamardManifold (m + 1) (WarpedSpace W) := by
  refine ⟨inferInstance, inferInstance, inferInstance,
    ⟨warpedCovariantDerivative W, warpedCovariantDerivative_isLeviCivita W, fun X Y hX hY p => ?_⟩⟩
  rw [warped_sectionalCurvature_eq W X Y hX hY p]
  have h1 : ∑ i : Fin m,
      (deriv (deriv (W.w i)) (p.coords.ofLp 0) - deriv (W.w i) (p.coords.ofLp 0) ^ 2) *
        exp (-2 * W.w i (p.coords.ofLp 0)) *
        ((X p : Euc (m + 1)).ofLp 0 * (Y p : Euc (m + 1)).ofLp i.succ -
          (X p : Euc (m + 1)).ofLp i.succ * (Y p : Euc (m + 1)).ofLp 0) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hconv i _)) (exp_pos _).le)
      (sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
      (deriv (W.w i) (p.coords.ofLp 0) * deriv (W.w j) (p.coords.ofLp 0)) *
        exp (-2 * W.w i (p.coords.ofLp 0)) *
        exp (-2 * W.w j (p.coords.ofLp 0)) *
        ((X p : Euc (m + 1)).ofLp i.succ * (Y p : Euc (m + 1)).ofLp j.succ -
          (X p : Euc (m + 1)).ofLp j.succ * (Y p : Euc (m + 1)).ofLp i.succ) ^ 2 :=
    mul_nonneg (by norm_num) (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hpos i _) (hpos j _))
        (exp_pos _).le) (exp_pos _).le) (sq_nonneg _))
  linarith

/-- The canonical Riemannian volume measure `exp(-∑_i w_i(u)) du dv` on `WarpedSpace W`. -/
noncomputable def warpedVolume : Measure (WarpedSpace W) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).withDensity fun y =>
    ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0)))).map
    (wChart W).symm

/-- `warpedVolume W` satisfies the canonical chart-wise predicate `IsRiemannianVolume`. -/
theorem warpedVolume_isRiemannianVolume :
    IsRiemannianVolume (m + 1) (WarpedSpace W) (warpedVolume W) := by
  intro e he s hs _
  have heq : e = (wChart W).toOpenPartialHomeomorph := he
  subst heq
  let dens : Euc (m + 1) → ℝ≥0∞ := fun y => ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0)))
  have hdens_meas : Measurable dens := by
    refine ENNReal.measurable_ofReal.comp (continuous_exp.measurable.comp ?_)
    refine Continuous.measurable (Continuous.neg (continuous_finsetSum _ fun i _ => ?_))
    exact (W.smooth i).continuous.comp (pCLM (m + 1) 0).continuous
  have hme : MeasurableEmbedding (wChart W).symm :=
    (wChart W).symm.isClosedEmbedding.measurableEmbedding
  have hpre : (wChart W).symm ⁻¹' s = (wChart W) '' s := by
    ext y; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hy => ⟨⟨y⟩, hy, rfl⟩, fun ⟨q, hq, hqy⟩ => by rw [← hqy]; cases q; exact hq⟩
  have himg_meas : MeasurableSet ((wChart W) '' s) := by rw [← hpre]; exact hme.measurable hs
  unfold warpedVolume; rw [hme.map_apply, hpre, withDensity_apply _ himg_meas]
  change ∫⁻ y in (wChart W) '' s, dens y = ∫⁻ y in (wChart W) '' s, _
  refine setLIntegral_congr_fun himg_meas fun y _ => ?_
  have hsymm_mf : ∀ k : Fin (m + 1), (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1))
        (wChart W).toOpenPartialHomeomorph.symm y
        (single k (1 : ℝ)) : Euc (m + 1)) =
      single k (1 : ℝ) :=
    fun k => warped_mfderiv_mk_apply W y (single k (1 : ℝ))
  have hmat : (Matrix.of fun k l : Fin (m + 1) => @inner ℝ (TangentSpace (𝓡 (m + 1))
          ((wChart W).toOpenPartialHomeomorph.symm y)) _
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (wChart W).toOpenPartialHomeomorph.symm y
          (single k (1 : ℝ)))
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (wChart W).toOpenPartialHomeomorph.symm y
          (single l (1 : ℝ)))) =
      Matrix.diagonal (Fin.cases (1 : ℝ) fun i : Fin m => exp (-2 * W.w i (y.ofLp 0))) := by
    ext k l; rw [Matrix.of_apply, wInner, hsymm_mf k, hsymm_mf l]
    change (single k (1 : ℝ)).ofLp 0 * (single l (1 : ℝ)).ofLp 0 +
      ∑ i : Fin m, exp (-2 * W.w i (y.ofLp 0)) * ((single k (1 : ℝ)).ofLp i.succ *
          (single l (1 : ℝ)).ofLp i.succ) = _
    have h0s : ∀ r : Fin m, (0 : Fin (m + 1)) ≠ r.succ := fun r => (Fin.succ_ne_zero r).symm
    refine Fin.cases ?_ (fun i => ?_) k <;> refine Fin.cases ?_ (fun j => ?_) l
    · simp [Fin.succ_ne_zero]
    · simp [Matrix.diagonal_apply_ne, h0s]
    · simp [Matrix.diagonal_apply_ne, Fin.succ_ne_zero, h0s]
    · by_cases hij : i = j
      · subst hij
        simp [PiLp.single_apply, h0s, Fin.succ_inj]
      · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
        rw [Matrix.diagonal_apply_ne _ hne]
        simp only [PiLp.single_apply, h0s, ↓reduceIte, mul_zero, zero_add, Fin.succ_inj]
        refine sum_eq_zero fun r _ => ?_
        by_cases hri : r = i
        · subst hri; simp [hij]
        · simp [hri]
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, one_mul, ← Real.exp_sum]
  have hsq : exp (∑ i : Fin m, -2 * W.w i (y.ofLp 0)) =
      (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) ^ 2 := by
    rw [← exp_nat_mul]
    congr 1
    rw [mul_neg, mul_sum, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hsq, sqrt_sq (exp_pos _).le]
lemma warpedVolume_apply {s : Set (WarpedSpace W)} (hs : MeasurableSet s) :
    warpedVolume W s = ∫⁻ y in WarpedSpace.coords '' s,
      ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) := by
  have hme : MeasurableEmbedding (wChart W).symm :=
    (wChart W).symm.isClosedEmbedding.measurableEmbedding
  have hpre : (wChart W).symm ⁻¹' s = WarpedSpace.coords '' s := by
    ext y
    exact ⟨fun hy => ⟨⟨y⟩, hy, rfl⟩, fun ⟨q, hq, hqy⟩ => by rw [← hqy]; cases q; exact hq⟩
  have hmeas : MeasurableSet (WarpedSpace.coords '' s) := by rw [← hpre]; exact hme.measurable hs
  unfold warpedVolume; rw [hme.map_apply, hpre, withDensity_apply _ hmeas]

/-! ### Section 3B: Busemann distance estimates, horospherical lattices, and ball-volume bounds -/

/-- Build a point of `WarpedSpace W` from its vertical coordinate `u : ℝ` and horizontal fiber
coordinates `v : Fin m → ℝ`. -/
noncomputable def wMk (u : ℝ) (v : Fin m → ℝ) : WarpedSpace W :=
  ⟨WithLp.toLp 2 (Fin.cases u v)⟩
@[simp] lemma warpedMk_zero (u : ℝ) (v : Fin m → ℝ) : (wMk W u v).coords.ofLp 0 = u := rfl
@[simp] lemma warpedMk_succ (u : ℝ) (v : Fin m → ℝ) (i : Fin m) :
    (wMk W u v).coords.ofLp i.succ = v i := rfl
lemma warpedMk_eta (p : WarpedSpace W) :
    wMk W (p.coords.ofLp 0) (fun i => p.coords.ofLp i.succ) = p := by
  cases p with
  | mk y =>
    exact congrArg WarpedSpace.mk (PiLp.ext fun k => Fin.cases rfl (fun _ => rfl) k)
lemma warped_dist_le_vertical (u₀ u₁ : ℝ) (v : Fin m → ℝ) :
    dist (wMk W u₀ v) (wMk W u₁ v) ≤ |u₁ - u₀| := by
  let p₀ : Euc (m + 1) := (wMk W u₀ v).coords
  let p₁ : Euc (m + 1) := (wMk W u₁ v).coords
  let c : ℝ → Euc (m + 1) := fun t => p₀ + t • (p₁ - p₀)
  have hc : ContDiff ℝ 1 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv : ∀ t : ℝ, deriv c t = p₁ - p₀ := fun t => by
    have hd : HasDerivAt c ((1 : ℝ) • (p₁ - p₀)) t :=
      ((hasDerivAt_id t).smul_const (p₁ - p₀)).const_add p₀
    rw [one_smul] at hd; exact hd.deriv
  have hc0 : c 0 = (wMk W u₀ v).coords := by simp [c, p₀]
  have hc1 : c 1 = (wMk W u₁ v).coords := by simp [c, p₀, p₁]
  have hle := wDist_int W (zero_le_one' ℝ) hc hc0 hc1
  refine hle.trans ?_
  have hint_eq : ∀ t : ℝ, sqrt
      ((deriv c t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
        (deriv c t).ofLp i.succ ^ 2) = |u₁ - u₀| := fun t => by
    rw [hderiv t]
    have h0 : (p₁ - p₀).ofLp 0 = u₁ - u₀ := rfl
    have hs : ∀ i : Fin m, (p₁ - p₀).ofLp i.succ = 0 := fun i => sub_self (v i)
    simp only [h0, hs, zero_pow two_ne_zero, mul_zero,
      Finset.sum_const_zero, add_zero, sqrt_sq_eq_abs]
  have hint_const : ∫ _t in Icc (0 : ℝ) 1, |u₁ - u₀| = |u₁ - u₀| := by
    rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (zero_le_one' ℝ), sub_zero, one_mul]
  exact (setIntegral_congr_fun measurableSet_Icc fun t _ => hint_eq t).trans hint_const |>.le
lemma warped_dist_le_horizontal (U : ℝ) (v₀ v₁ : Fin m → ℝ) :
    dist (wMk W U v₀) (wMk W U v₁) ≤
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (v₁ i - v₀ i) ^ 2) := by
  let p₀ : Euc (m + 1) := (wMk W U v₀).coords
  let p₁ : Euc (m + 1) := (wMk W U v₁).coords
  let c : ℝ → Euc (m + 1) := fun t => p₀ + t • (p₁ - p₀)
  have hc : ContDiff ℝ 1 c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv : ∀ t : ℝ, deriv c t = p₁ - p₀ := fun t => by
    have hd : HasDerivAt c ((1 : ℝ) • (p₁ - p₀)) t :=
      ((hasDerivAt_id t).smul_const (p₁ - p₀)).const_add p₀
    rw [one_smul] at hd; exact hd.deriv
  have hc0 : c 0 = (wMk W U v₀).coords := by simp [c, p₀]
  have hc1 : c 1 = (wMk W U v₁).coords := by simp [c, p₀, p₁]
  refine (wDist_int W (zero_le_one' ℝ) hc hc0 hc1).trans ?_
  have hint_eq : ∀ t : ℝ, sqrt
      ((deriv c t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
        (deriv c t).ofLp i.succ ^ 2) =
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (v₁ i - v₀ i) ^ 2) := fun t => by
    rw [hderiv t]
    have h0 : (p₁ - p₀).ofLp 0 = 0 := sub_self U
    have hct0 : (c t).ofLp 0 = U := by change U + t * (U - U) = U; ring
    have hs : ∀ i : Fin m, (p₁ - p₀).ofLp i.succ = v₁ i - v₀ i := fun _ => rfl
    simp only [h0, hct0, hs, zero_pow two_ne_zero, zero_add]
  have hint_const : ∫ _t in Icc (0 : ℝ) 1,
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (v₁ i - v₀ i) ^ 2) =
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (v₁ i - v₀ i) ^ 2) := by
    rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (zero_le_one' ℝ), sub_zero, one_mul]
  exact ((setIntegral_congr_fun measurableSet_Icc fun t _ => hint_eq t).trans hint_const).le
lemma wBridge (p q : WarpedSpace W) {U : ℝ}
    (hpU : p.coords.ofLp 0 ≤ U) (hqU : q.coords.ofLp 0 ≤ U) :
    dist p q ≤ (2 * U - p.coords.ofLp 0 - q.coords.ofLp 0) +
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) *
        (q.coords.ofLp i.succ - p.coords.ofLp i.succ) ^ 2) := by
  let vp : Fin m → ℝ := fun i => p.coords.ofLp i.succ
  let vq : Fin m → ℝ := fun i => q.coords.ofLp i.succ
  have htri : dist p q ≤ dist p (wMk W U vp) +
      dist (wMk W U vp) (wMk W U vq) + dist (wMk W U vq) q :=
    (dist_triangle4 p (wMk W U vp) (wMk W U vq) q)
  have h1 : dist p (wMk W U vp) ≤ U - p.coords.ofLp 0 := by
    conv_lhs => rw [← warpedMk_eta W p]
    exact (warped_dist_le_vertical W _ U vp).trans_eq (abs_of_nonneg (sub_nonneg.mpr hpU))
  have h2 : dist (wMk W U vp) (wMk W U vq) ≤
      sqrt (∑ i : Fin m, exp (-2 * W.w i U) * (vq i - vp i) ^ 2) :=
    warped_dist_le_horizontal W U vp vq
  have h3 : dist (wMk W U vq) q ≤ U - q.coords.ofLp 0 := by
    rw [dist_comm]
    conv_lhs => rw [← warpedMk_eta W q]
    exact (warped_dist_le_vertical W _ U vq).trans_eq (abs_of_nonneg (sub_nonneg.mpr hqU))
  linarith

/-- Explicit constant controlling horizontal layer integrals on `WarpedSpace W`. -/
noncomputable def layerConst (b : ℝ) : ℝ := (2 / b + 2) / (1 - exp (-b)) + 2 / (1 - exp (-b)) ^ 2
lemma lC_pos {b : ℝ} (hb : 0 < b) : 0 < layerConst b := by
  have h1 : 0 < 1 - exp (-b) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  unfold layerConst; positivity
lemma wSub_ge {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {b : ℝ}
    (hb : ∀ t, b ≤ deriv f t) {u v : ℝ} (huv : u ≤ v) :
    b * (v - u) ≤ f v - f u := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  exact Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc u v)
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun t _ => hb t) u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv
lemma wSub_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ}
    (ha : ∀ t, deriv f t ≤ a) {u v : ℝ} (huv : u ≤ v) :
    f v - f u ≤ a * (v - u) := by
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  exact Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc u v)
    hdiff.continuous.continuousOn hdiff.differentiableOn
    (fun t _ => ha t) u (left_mem_Icc.mpr huv) v (right_mem_Icc.mpr huv) huv
private lemma geom_ag {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r)) ∧
      (∑ k ∈ Finset.range K, (k : ℝ) * r ^ k ≤ 1 / (1 - r) ^ 2) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hg : ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
    have hmul : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr hr1.ne) h1mr.ne']; ring
    rw [geom_sum_eq hr1.ne, hmul]; exact div_le_r (sub_le_self 1 (pow_nonneg hr0 K)) h1mr.le
  refine ⟨hg, ?_⟩
  have htele : ∀ n : ℕ,
      (1 - r) * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      have haux : (1 - r) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * r ^ k +
          (n : ℝ) * r ^ (n + 1) = ∑ k ∈ Finset.range n, r ^ (k + 1) := by
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [sum_range_succ, sum_range_succ (fun k => r ^ (k + 1)), mul_add]; push_cast at ihm ⊢
          linarith [show (1 - r) * (((m : ℝ) + 1) * r ^ (m + 1)) +
              ((m : ℝ) + 1) * r ^ (m + 2) - (m : ℝ) * r ^ (m + 1) = r ^ (m + 1) by ring]
      have hnn : 0 ≤ (n : ℝ) * r ^ (n + 1) := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 _)
      have hsub : ∑ k ∈ Finset.range n, r ^ (k + 1) ≤ ∑ k ∈ Finset.range (n + 1), r ^ k := by
        rw [Finset.sum_range_succ' (fun k => r ^ k) n]
        linarith [show (0 : ℝ) ≤ r ^ 0 by simp]
      linarith
  have h2 : (1 - r) * ∑ k ∈ Finset.range K, (k : ℝ) * r ^ k ≤ 1 / (1 - r) := (htele K).trans hg
  rw [le_div_iff₀ (sq_pos_of_pos h1mr)]
  calc (∑ k ∈ Finset.range K, (k : ℝ) * r ^ k) * (1 - r) ^ 2
      = ((1 - r) * ∑ k ∈ Finset.range K, (k : ℝ) * r ^ k) * (1 - r) := by ring
    _ ≤ (1 / (1 - r)) * (1 - r) := mul_le_r h2 h1mr.le
    _ = 1 := one_div_mul_cancel h1mr.ne'
private lemma coord_sub_le_setIntegral_Icc {c : ℝ → Euc (m + 1)}
    (hc : ContDiffOn ℝ 1 c (Icc 0 1)) (k : Fin (m + 1)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |(c t).ofLp k - (c s).ofLp k| ≤ ∫ τ in Icc s t, |(derivWithin c (Icc 0 1) τ).ofLp k| := by
  by_cases heq : s = t
  · subst heq; simp [Measure.restrict_singleton]
  have hlt : s < t := lt_of_le_of_ne hst heq
  let g : ℝ → ℝ := fun τ => (c τ).ofLp k
  let g' : ℝ → ℝ := fun τ => (derivWithin c (Icc 0 1) τ).ofLp k
  have hg_cont : ContinuousOn g (Icc s t) :=
    ((pCLM (m + 1) k).continuous.comp_continuousOn hc.continuousOn).mono (Icc_subset_Icc hs ht)
  have hg'_cont : ContinuousOn g' (Icc 0 1) := (pCLM (m + 1) k).continuous.comp_continuousOn
      (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  have hg_hd : ∀ τ ∈ Ioo s t, HasDerivAt g (g' τ) τ := fun τ hτ => by
    have h0 : 0 < τ := lt_of_le_of_lt hs hτ.1
    have h1 : τ < 1 := lt_of_lt_of_le hτ.2 ht
    have hcd : DifferentiableAt ℝ c τ :=
      (hc.differentiableOn one_ne_zero τ ⟨h0.le, h1.le⟩).differentiableAt (Icc_mem_nhds h0 h1)
    have hdw : deriv c τ = derivWithin c (Icc 0 1) τ :=
      (hcd.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one τ ⟨h0.le, h1.le⟩)).symm
    have hcomp := (pCLM (m + 1) k).hasFDerivAt.comp_hasDerivAt τ hcd.hasDerivAt
    have hval : (pCLM (m + 1) k) (deriv c τ) = g' τ := by rw [hdw]; rfl
    exact hval ▸ hcomp
  have hg'_int : IntervalIntegrable g' volume s t :=
    (hg'_cont.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst
  have hftc : ∫ τ in s..t, g' τ = g t - g s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hg_cont hg_hd hg'_int
  rw [← hftc, intervalIntegral.integral_of_le hst, restrict_Ioc_eq_restrict_Icc]
  exact norm_integral_le_integral_norm g'
lemma wCoord_le {b : ℝ} (hb : 0 < b) (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u)
    (p q : WarpedSpace W) (i : Fin m) :
    |q.coords.ofLp i.succ - p.coords.ofLp i.succ| ≤
      layerConst b * exp (W.w i ((dist p q + p.coords.ofLp 0 + q.coords.ofLp 0) / 2)) := by
  let u₀ : ℝ := p.coords.ofLp 0
  let u₁ : ℝ := q.coords.ofLp 0
  have hfor_lt : ∀ ρ : ℝ, dist p q < ρ →
      |q.coords.ofLp i.succ - p.coords.ofLp i.succ| ≤
        layerConst b * exp (W.w i ((ρ + u₀ + u₁) / 2)) := by
    intro ρ hρ
    obtain ⟨c, hc, hc0, hc1, hlen⟩ := wCurve_lt W hρ
    let u : ℝ → ℝ := fun t => (c t).ofLp 0
    let spd : ℝ → ℝ := fun t => sqrt ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
        ∑ j : Fin m, exp (-2 * W.w j (u t)) * (derivWithin c (Icc 0 1) t).ofLp j.succ ^ 2)
    have hu_cont : ContinuousOn u (Icc 0 1) :=
      (pCLM (m + 1) 0).continuous.comp_continuousOn hc.continuousOn
    have hspd_nn : ∀ t, 0 ≤ spd t := fun _ => sqrt_nonneg _
    have hspd_cont : ContinuousOn spd (Icc 0 1) := by
      have hdc := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      refine continuous_sqrt.comp_continuousOn
        (ContinuousOn.add ?_ (continuousOn_finsetSum _ fun j _ => ?_))
      · exact ((pCLM (m + 1) 0).continuous.comp_continuousOn hdc).pow 2
      · exact (continuous_exp.comp_continuousOn (continuousOn_const.mul
          ((W.smooth j).continuous.comp_continuousOn hu_cont))).mul
          (((pCLM (m + 1) j.succ).continuous.comp_continuousOn hdc).pow 2)
    have hspd_int : IntegrableOn spd (Icc 0 1) := hspd_cont.integrableOn_compact isCompact_Icc
    have hu0_spd : ∀ t, |(derivWithin c (Icc 0 1) t).ofLp 0| ≤ spd t := fun t => by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (le_add_of_nonneg_right
        (sum_nonneg fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _)))
    have hvi_spd : ∀ t, |(derivWithin c (Icc 0 1) t).ofLp i.succ| ≤
        exp (W.w i (u t)) * spd t := fun t => by
      have hterm : exp (-2 * W.w i (u t)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2 ≤
          spd t ^ 2 := by
        have hsq : spd t ^ 2 = (derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
            ∑ j : Fin m, exp (-2 * W.w j (u t)) * (derivWithin c (Icc 0 1) t).ofLp j.succ ^ 2 :=
          sq_sqrt (add_nonneg (sq_nonneg _)
            (sum_nonneg fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _)))
        rw [hsq]
        have hsing : exp (-2 * W.w i (u t)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2 ≤
            ∑ j : Fin m, exp (-2 * W.w j (u t)) * (derivWithin c (Icc 0 1) t).ofLp j.succ ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin m => exp (-2 * W.w j (u t)) *
              (derivWithin c (Icc 0 1) t).ofLp j.succ ^ 2)
            (fun j _ => mul_nonneg (exp_pos _).le (sq_nonneg _)) (Finset.mem_univ i)
        exact le_add_of_nonneg_of_le (sq_nonneg _) hsing
      have hmul : (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2 ≤
          (exp (W.w i (u t)) * spd t) ^ 2 := by
        calc (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2
            = exp (2 * W.w i (u t)) *
                (exp (-2 * W.w i (u t)) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2) := by
              rw [← mul_assoc, ← exp_add]
              have hz : 2 * W.w i (u t) + -2 * W.w i (u t) = 0 := by ring
              rw [hz, exp_zero, one_mul]
          _ ≤ exp (2 * W.w i (u t)) * spd t ^ 2 :=
              mul_le_l hterm (exp_pos _).le
          _ = (exp (W.w i (u t)) * spd t) ^ 2 := by
              rw [mul_pow, ← exp_nat_mul]; push_cast; ring
      rw [← sqrt_sq_eq_abs]
      exact (sqrt_le_sqrt hmul).trans_eq (sqrt_sq (mul_nonneg (exp_pos _).le (hspd_nn t)))
    have hsplit3 : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 →
        (u s - u₀) + (∫ τ in Icc s t, spd τ) + (u t - u₁) ≤ ρ := by
      intro s t hs hst ht
      have h1 : u s - u₀ ≤ ∫ τ in Icc 0 s, spd τ := by
        have huc0 : u 0 = u₀ := congrArg (fun z => z.ofLp 0) hc0
        calc u s - u₀ = u s - u 0 := by rw [huc0]
          _ ≤ |u s - u 0| := le_abs_self _
          _ ≤ ∫ τ in Icc 0 s, |(derivWithin c (Icc 0 1) τ).ofLp 0| :=
              coord_sub_le_setIntegral_Icc hc 0 le_rfl hs (hst.trans ht)
          _ ≤ ∫ τ in Icc 0 s, spd τ := setIntegral_mono_on
              (((pCLM (m + 1) 0).continuous.comp_continuousOn
                (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).norm.mono
                (Icc_subset_Icc le_rfl (hst.trans ht)) |>.integrableOn_compact isCompact_Icc)
              (hspd_int.mono_set (Icc_subset_Icc le_rfl (hst.trans ht)))
              measurableSet_Icc (fun τ _ => hu0_spd τ)
      have h3 : u t - u₁ ≤ ∫ τ in Icc t 1, spd τ := by
        have huc1 : u 1 = u₁ := congrArg (fun z => z.ofLp 0) hc1
        calc u t - u₁ = -(u 1 - u t) := by rw [huc1]; ring
          _ ≤ |u 1 - u t| := neg_le_abs _
          _ ≤ ∫ τ in Icc t 1, |(derivWithin c (Icc 0 1) τ).ofLp 0| :=
              coord_sub_le_setIntegral_Icc hc 0 (hs.trans hst) ht le_rfl
          _ ≤ ∫ τ in Icc t 1, spd τ := setIntegral_mono_on
              (((pCLM (m + 1) 0).continuous.comp_continuousOn
                (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).norm.mono
                (Icc_subset_Icc (hs.trans hst) le_rfl) |>.integrableOn_compact isCompact_Icc)
              (hspd_int.mono_set (Icc_subset_Icc (hs.trans hst) le_rfl))
              measurableSet_Icc (fun τ _ => hu0_spd τ)
      have hsum : (∫ τ in Icc 0 s, spd τ) + (∫ τ in Icc s t, spd τ) +
          (∫ τ in Icc t 1, spd τ) = ∫ τ in Icc (0 : ℝ) 1, spd τ := by
        simp only [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hs,
          ← intervalIntegral.integral_of_le hst, ← intervalIntegral.integral_of_le ht,
          ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
        have hi1 : IntervalIntegrable spd volume 0 s :=
          (hspd_cont.mono (Icc_subset_Icc le_rfl (hst.trans ht))).intervalIntegrable_of_Icc hs
        have hi2 : IntervalIntegrable spd volume s t :=
          (hspd_cont.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst
        have hi3 : IntervalIntegrable spd volume t 1 :=
          (hspd_cont.mono (Icc_subset_Icc (hs.trans hst) le_rfl)).intervalIntegrable_of_Icc ht
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          intervalIntegral.integral_add_adjacent_intervals
            ((hspd_cont.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans hst))
            hi3]
      have hlen' : ∫ τ in Icc (0 : ℝ) 1, spd τ < ρ := hlen
      have hle1 : u s - u₀ + ∫ τ in Icc s t, spd τ ≤
          (∫ τ in Icc 0 s, spd τ) + ∫ τ in Icc s t, spd τ :=
        add_le_add h1 (le_refl _)
      exact (add_le_add hle1 h3).trans (hsum.trans_lt hlen').le
    obtain ⟨tM, htM, hUM⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (zero_le_one' ℝ)) hu_cont
    obtain ⟨tm, htm, hUm⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (zero_le_one' ℝ)) hu_cont
    let U : ℝ := u tM
    have hU_ge : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ U := fun t ht => hUM ht
    have hUm_le : ∀ t ∈ Icc (0 : ℝ) 1, u tm ≤ u t := fun t ht => hUm ht
    have h2U : 2 * U - u₀ - u₁ ≤ ρ := by
      have h : (U - u₀) + (∫ τ in Icc tM tM, spd τ) + (U - u₁) ≤ ρ := hsplit3 htM.1 le_rfl htM.2
      have h0 : ∫ τ in Icc tM tM, spd τ = 0 := by simp [Measure.restrict_singleton]
      linarith
    let δ : ℝ := (ρ + u₀ + u₁) / 2 - U
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; linarith
    let uR : Icc (0 : ℝ) 1 → ℝ := fun x => u x.1
    have huR_cont : Continuous uR := hu_cont.comp_continuous continuous_subtype_val fun x => x.2
    let S : ℕ → Set ℝ := fun k => {t ∈ Icc (0 : ℝ) 1 | U - (k : ℝ) - 1 < u t ∧ u t ≤ U - (k : ℝ)}
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k => by
      have hpre : ((↑) : Icc (0 : ℝ) 1 → ℝ) ''
          (uR ⁻¹' Ioc (U - (k : ℝ) - 1) (U - (k : ℝ))) = S k := by
        ext t
        exact ⟨fun ⟨a, h1, h2⟩ => by subst h2; exact ⟨a.2, h1⟩,
          fun ⟨ht, h1⟩ => ⟨⟨t, ht⟩, h1, rfl⟩⟩
      rw [← hpre]
      exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
        (huR_cont.measurable measurableSet_Ioc)
    have hS_budget : ∀ k : ℕ, ∫ τ in S k, spd τ ≤ 2 * δ + 2 * (k : ℝ) + 2 := fun k => by
      let E : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | U - (k : ℝ) - 1 ≤ u t}
      have hE_ne : E.Nonempty := ⟨tM, htM, by dsimp [U]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩
      have hE_closed : IsClosed E := by
        have heq : E = ((↑) : Icc (0 : ℝ) 1 → ℝ) '' (uR ⁻¹' Ici (U - (k : ℝ) - 1)) := by
          ext t
          exact ⟨fun ⟨ht, h⟩ => ⟨⟨t, ht⟩, h, rfl⟩, fun ⟨a, h, he⟩ => by subst he; exact ⟨a.2, h⟩⟩
        rw [heq]
        have hcomp : IsCompact (uR ⁻¹' Ici (U - (k : ℝ) - 1)) :=
          (isCompact_iff_compactSpace.mp isCompact_Icc).isCompact_univ.of_isClosed_subset
            (isClosed_Ici.preimage huR_cont) (Set.subset_univ _)
        exact (hcomp.image continuous_subtype_val).isClosed
      have hE_bddB : BddBelow E := ⟨0, fun t ht => ht.1.1⟩
      have hE_bddA : BddAbove E := ⟨1, fun t ht => ht.1.2⟩
      let ak : ℝ := sInf E
      let bk : ℝ := sSup E
      have hak : ak ∈ E := hE_closed.csInf_mem hE_ne hE_bddB
      have hbk : bk ∈ E := hE_closed.csSup_mem hE_ne hE_bddA
      have hab : ak ≤ bk := csInf_le hE_bddB hbk
      have hsub : S k ⊆ Icc ak bk := fun t ht =>
        ⟨csInf_le hE_bddB ⟨ht.1, ht.2.1.le⟩, le_csSup hE_bddA ⟨ht.1, ht.2.1.le⟩⟩
      have hmono : ∫ τ in S k, spd τ ≤ ∫ τ in Icc ak bk, spd τ :=
        setIntegral_mono_set (hspd_int.mono_set (Icc_subset_Icc hak.1.1 hbk.1.2))
          (Eventually.of_forall hspd_nn) hsub.eventuallyLE
      have hsp : (u ak - u₀) + (∫ τ in Icc ak bk, spd τ) + (u bk - u₁) ≤ ρ :=
        hsplit3 hak.1.1 hab hbk.1.2
      have haku : U - (k : ℝ) - 1 ≤ u ak := hak.2
      have hbku : U - (k : ℝ) - 1 ≤ u bk := hbk.2
      have hbud : ∫ τ in Icc ak bk, spd τ ≤ 2 * δ + 2 * (k : ℝ) + 2 := by
        calc ∫ τ in Icc ak bk, spd τ
            ≤ ρ - (u ak - u₀) - (u bk - u₁) := by linarith
          _ ≤ ρ - (U - (k : ℝ) - 1 - u₀) - (U - (k : ℝ) - 1 - u₁) := by linarith
          _ = 2 * δ + 2 * (k : ℝ) + 2 := by dsimp [δ]; ring
      exact hmono.trans hbud
    let K : ℕ := Nat.floor (U - u tm) + 1
    have hS_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := fun k₁ k₂ hne =>
      Set.disjoint_left.mpr fun t ht1 ht2 => by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith [ht1.2.1, ht2.2.2]
        · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith [ht2.2.1, ht1.2.2]
    have hS_union : (⋃ k ∈ Finset.range K, S k) = Icc (0 : ℝ) 1 := by
      ext t; simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨fun ⟨k, _, htk⟩ => htk.1, fun ht => ?_⟩
      let k : ℕ := Nat.floor (U - u t)
      have hnn : 0 ≤ U - u t := sub_nonneg.mpr (hU_ge t ht)
      have hk1 : (k : ℝ) ≤ U - u t := floor_le hnn
      have hk2 : U - u t < (k : ℝ) + 1 := lt_floor_add_one (U - u t)
      have hkK : k < K := lt_succ_of_le (Nat.floor_mono (sub_le_sub_left (hUm_le t ht) U))
      exact ⟨k, hkK, ht, by linarith, by linarith⟩
    let vi' : ℝ → ℝ := fun t => |(derivWithin c (Icc 0 1) t).ofLp i.succ|
    have hvi'_int : IntegrableOn vi' (Icc 0 1) :=
      (((pCLM (m + 1) i.succ).continuous.comp_continuousOn
        (hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).norm
        |>.integrableOn_compact isCompact_Icc)
    have hstep1 : |q.coords.ofLp i.succ - p.coords.ofLp i.succ| ≤
        ∑ k ∈ Finset.range K, ∫ t in S k, vi' t := by
      have h01 := coord_sub_le_setIntegral_Icc hc i.succ le_rfl (zero_le_one' ℝ) le_rfl
      rw [hc0, hc1] at h01
      refine h01.trans_eq ?_
      change ∫ t in Icc (0 : ℝ) 1, vi' t = _
      rw [← hS_union, integral_biUnion_finset (Finset.range K) (fun k _ => hS_meas k)
        (fun k₁ _ k₂ _ hne => hS_disj k₁ k₂ hne)
        (fun k _ => hvi'_int.mono_set (fun t ht => ht.1))]
    have hslice : ∀ k ∈ Finset.range K, ∫ t in S k, vi' t ≤
        exp (W.w i U) * ((2 * δ + 2 * (k : ℝ) + 2) * (exp (-b)) ^ k) := by
      intro k _
      have hpt : ∀ t ∈ S k, vi' t ≤ exp (W.w i U - b * (k : ℝ)) * spd t := fun t ht => by
        have hwle : W.w i (u t) ≤ W.w i U - b * (k : ℝ) := by
          have h1 := wSub_ge (W.smooth i) (hwb i) (hU_ge t ht.1)
          have h2 : (k : ℝ) ≤ U - u t := by linarith [ht.2.2]
          have h3 : b * (k : ℝ) ≤ b * (U - u t) := mul_le_l h2 hb.le
          linarith
        exact (hvi_spd t).trans (mul_le_r (exp_le_exp.mpr hwle) (hspd_nn t))
      have hint : ∫ t in S k, vi' t ≤ exp (W.w i U - b * (k : ℝ)) * ∫ t in S k, spd t := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hvi'_int.mono_set fun t ht => ht.1)
          ((hspd_int.mono_set fun t ht => ht.1).const_mul _) (hS_meas k) hpt
      have hpow : exp (W.w i U - b * (k : ℝ)) = exp (W.w i U) * (exp (-b)) ^ k := by
        rw [sub_eq_add_neg, exp_add, ← exp_nat_mul]
        congr 2; ring
      calc ∫ t in S k, vi' t
          ≤ exp (W.w i U - b * (k : ℝ)) * ∫ t in S k, spd t := hint
        _ ≤ exp (W.w i U - b * (k : ℝ)) * (2 * δ + 2 * (k : ℝ) + 2) :=
            mul_le_l (hS_budget k) (exp_pos _).le
        _ = exp (W.w i U) * ((2 * δ + 2 * (k : ℝ) + 2) * (exp (-b)) ^ k) := by
            rw [hpow]; ring
    have hwU : exp (W.w i U) ≤ exp (W.w i ((ρ + u₀ + u₁) / 2)) * exp (-b * δ) := by
      have hle : U ≤ (ρ + u₀ + u₁) / 2 := by dsimp [δ] at hδ_nn; linarith
      have hm := wSub_ge (W.smooth i) (hwb i) hle
      have hsub : b * ((ρ + u₀ + u₁) / 2 - U) = b * δ := rfl
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    let r : ℝ := exp (-b)
    have hr0 : 0 ≤ r := (exp_pos _).le
    have hr1 : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
    obtain ⟨hgeom, harith⟩ := geom_ag hr0 hr1 K
    have hsum_split : ∑ k ∈ Finset.range K, (2 * δ + 2 * (k : ℝ) + 2) * r ^ k =
        (2 * δ + 2) * (∑ k ∈ Finset.range K, r ^ k) +
          2 * (∑ k ∈ Finset.range K, (k : ℝ) * r ^ k) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    have hsum_le : ∑ k ∈ Finset.range K, (2 * δ + 2 * (k : ℝ) + 2) * r ^ k ≤
        (2 * δ + 2) * (1 / (1 - r)) + 2 * (1 / (1 - r) ^ 2) := by
      rw [hsum_split]
      exact add_le_add (mul_le_l hgeom (by positivity))
        (mul_le_l harith zero_le_two)
    have hδ_exp : exp (-b * δ) * (2 * δ + 2) ≤ 2 / b + 2 := by
      have h1 : δ * exp (-b * δ) ≤ 1 / b := by
        rw [le_div_iff₀ hb]
        have hpos : 0 < exp (b * δ) := exp_pos _
        have hle : b * δ ≤ exp (b * δ) :=
          (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (b * δ))
        calc δ * exp (-b * δ) * b
            = (b * δ) * exp (-(b * δ)) := by ring
          _ ≤ exp (b * δ) * exp (-(b * δ)) :=
              mul_le_r hle (exp_pos _).le
          _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have h2 : exp (-b * δ) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith)
      calc exp (-b * δ) * (2 * δ + 2)
          = 2 * (δ * exp (-b * δ)) + 2 * exp (-b * δ) := by ring
        _ ≤ 2 * (1 / b) + 2 * 1 := add_le_add
            (mul_le_l h1 zero_le_two) (mul_le_l h2 zero_le_two)
        _ = 2 / b + 2 := by ring
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hcoeff : exp (-b * δ) *
        ((2 * δ + 2) * (1 / (1 - r)) + 2 * (1 / (1 - r) ^ 2)) ≤ layerConst b := by
      have h2 : exp (-b * δ) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      have ha1 : exp (-b * δ) * ((2 * δ + 2) * (1 / (1 - r))) ≤ (2 / b + 2) / (1 - r) := by
        calc exp (-b * δ) * ((2 * δ + 2) * (1 / (1 - r)))
            = (exp (-b * δ) * (2 * δ + 2)) / (1 - r) := by ring
          _ ≤ (2 / b + 2) / (1 - r) := div_le_r hδ_exp h1mr.le
      have ha2 : exp (-b * δ) * (2 * (1 / (1 - r) ^ 2)) ≤ 2 / (1 - r) ^ 2 := by
        calc exp (-b * δ) * (2 * (1 / (1 - r) ^ 2))
            ≤ 1 * (2 * (1 / (1 - r) ^ 2)) := mul_le_r h2 (by positivity)
          _ = 2 / (1 - r) ^ 2 := by ring
      unfold layerConst; dsimp [r] at ha1 ha2; linarith
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, (2 * δ + 2 * (k : ℝ) + 2) * r ^ k :=
      sum_nonneg fun k _ => mul_nonneg (by positivity) (pow_nonneg hr0 k)
    calc |q.coords.ofLp i.succ - p.coords.ofLp i.succ|
        ≤ ∑ k ∈ Finset.range K, ∫ t in S k, vi' t := hstep1
      _ ≤ ∑ k ∈ Finset.range K,
            exp (W.w i U) * ((2 * δ + 2 * (k : ℝ) + 2) * r ^ k) :=
          sum_le_sum hslice
      _ = exp (W.w i U) * ∑ k ∈ Finset.range K, (2 * δ + 2 * (k : ℝ) + 2) * r ^ k :=
          (mul_sum _ _ _).symm
      _ ≤ (exp (W.w i ((ρ + u₀ + u₁) / 2)) * exp (-b * δ)) *
            ((2 * δ + 2) * (1 / (1 - r)) + 2 * (1 / (1 - r) ^ 2)) :=
          mul_le_mul hwU hsum_le hsum_nn (by positivity)
      _ = exp (W.w i ((ρ + u₀ + u₁) / 2)) *
            (exp (-b * δ) * ((2 * δ + 2) * (1 / (1 - r)) + 2 * (1 / (1 - r) ^ 2))) :=
          mul_assoc _ _ _
      _ ≤ exp (W.w i ((ρ + u₀ + u₁) / 2)) * layerConst b :=
          mul_le_l hcoeff (exp_pos _).le
      _ = layerConst b * exp (W.w i ((ρ + u₀ + u₁) / 2)) := mul_comm _ _
  have hct : Continuous (fun ρ : ℝ => layerConst b * exp (W.w i ((ρ + u₀ + u₁) / 2))) :=
    continuous_const.mul (continuous_exp.comp ((W.smooth i).continuous.comp
      (((continuous_id.add continuous_const).add continuous_const).div_const 2)))
  have hseq : Tendsto (fun n : ℕ => dist p q + 1 / ((n : ℝ) + 1)) atTop (𝓝 (dist p q)) := by
    have h := tendsto_const_nhds (x := dist p q).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h
  have hseq2 : Tendsto (fun n : ℕ => layerConst b *
      exp (W.w i (((dist p q + 1 / ((n : ℝ) + 1)) + u₀ + u₁) / 2))) atTop
      (𝓝 (layerConst b * exp (W.w i ((dist p q + u₀ + u₁) / 2)))) :=
    hct.continuousAt.tendsto.comp hseq
  exact ge_of_tendsto' hseq2 fun n =>
    hfor_lt _ (lt_add_of_pos_right _ (one_div_pos.mpr (Nat.cast_add_one_pos n)))

/-! #### Horospherical translation isometries and discrete finitely generated lattices -/

/-- Horizontal translation vector `(0, τ) ∈ ℝ^{m + 1}`. -/
noncomputable def horoVec (τ : Fin m → ℝ) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cases 0 τ)
@[simp] lemma horoVec_zero (τ : Fin m → ℝ) : (horoVec τ).ofLp 0 = 0 := rfl
@[simp] lemma horoVec_succ (τ : Fin m → ℝ) (i : Fin m) : (horoVec τ).ofLp i.succ = τ i := rfl
lemma hV_0 : horoVec (0 : Fin m → ℝ) = 0 := PiLp.ext fun k => Fin.cases rfl (fun _ => rfl) k
lemma hV_add (τ₁ τ₂ : Fin m → ℝ) : horoVec (τ₁ + τ₂) = horoVec τ₁ + horoVec τ₂ :=
  PiLp.ext fun k => Fin.cases (zero_add (0 : ℝ)).symm (fun _ => rfl) k
lemma hV_neg (τ : Fin m → ℝ) : horoVec (-τ) = -horoVec τ :=
  PiLp.ext fun k => Fin.cases (neg_zero (G := ℝ)).symm (fun _ => rfl) k
lemma horoTr_inv (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (⟨(⟨p.coords + horoVec τ⟩ : WarpedSpace W).coords + horoVec (-τ)⟩ : WarpedSpace W) = p := by
  cases p; simp [hV_neg]
lemma horoTr_rinv (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (⟨(⟨p.coords + horoVec (-τ)⟩ : WarpedSpace W).coords + horoVec τ⟩ : WarpedSpace W) = p := by
  cases p; simp [hV_neg]
lemma horoTr_isom (τ : Fin m → ℝ) :
    Isometry (fun p : WarpedSpace W => (⟨p.coords + horoVec τ⟩ : WarpedSpace W)) := by
    have hnonexp : ∀ (σ : Fin m → ℝ) (p q : WarpedSpace W),
        dist (⟨p.coords + horoVec σ⟩ : WarpedSpace W) ⟨q.coords + horoVec σ⟩ ≤ dist p q := by
      intro σ p q
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hlt : dist p q < dist p q + ε := lt_add_of_pos_right _ hε
      have hed : riemannianEDist (𝓡 (m + 1)) p q < ofReal (dist p q + ε) := by
        change edist p q < ofReal (dist p q + ε); rwa [edist_lt_ofReal]
      obtain ⟨γ, hγ0, hγ1, hγs, hlen, _, _⟩ :=
        exists_lt_locally_constant_of_riemannianEDist_lt hed (zero_lt_one' ℝ)
      let c : ℝ → Euc (m + 1) := fun t => (γ t).coords + horoVec σ
      have hc_orig : ContDiff ℝ 1 (fun t => (γ t).coords) := contMDiff_iff_contDiff.mp
          (((wSm_coords W).of_le (WithTop.coe_le_coe.mpr le_top)).comp hγs)
      have hc : ContDiff ℝ 1 c := hc_orig.add contDiff_const
      have h0 : c 0 = (⟨p.coords + horoVec σ⟩ : WarpedSpace W).coords := by simp [c, hγ0]
      have h1 : c 1 = (⟨q.coords + horoVec σ⟩ : WarpedSpace W).coords := by simp [c, hγ1]
      have hle := wDist_int W (zero_le_one' ℝ) hc h0 h1
      have hd_eq : ∀ t, deriv c t = deriv (fun s => (γ s).coords) t := fun t =>
        ((hc_orig.differentiable one_ne_zero t).hasDerivAt.add_const (horoVec σ)).deriv
      have hu_eq : ∀ t, (c t).ofLp 0 = (γ t).coords.ofLp 0 := fun t => by
        change (γ t).coords.ofLp 0 + (horoVec σ).ofLp 0 = _; simp
      let f : ℝ → ℝ := fun t => sqrt
        ((deriv c t).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c t).ofLp 0)) *
          (deriv c t).ofLp i.succ ^ 2)
      have hf_nn : ∀ t, 0 ≤ f t := fun _ => sqrt_nonneg _
      have hf_cont : Continuous f := by
        have hdc := hc.continuous_deriv le_rfl
        have hc0 := (pCLM (m + 1) 0).continuous.comp hc.continuous
        refine continuous_sqrt.comp (Continuous.add ?_ (continuous_finsetSum _ fun i _ => ?_))
        · exact ((pCLM (m + 1) 0).continuous.comp hdc).pow 2
        · exact (continuous_exp.comp (continuous_const.mul ((W.smooth i).continuous.comp hc0))).mul
            (((pCLM (m + 1) i.succ).continuous.comp hdc).pow 2)
      have hpath : pathELength (𝓡 (m + 1)) γ 0 1 = ofReal (∫ t in Icc (0 : ℝ) 1, f t) := by
        rw [pathELength_eq_lintegral_mfderiv_Icc]
        have hlint : ∫⁻ t in Icc (0 : ℝ) 1, ofReal (f t) = ofReal (∫ t in Icc (0 : ℝ) 1, f t) :=
          (ofReal_integral_eq_lintegral_ofReal
            (hf_cont.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall hf_nn)).symm
        rw [← hlint]
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) γ t 1 : EuclideanSpace ℝ (Fin (m + 1))) =
            deriv c t := by
          have h := wMfd_one W (hc_orig.differentiable one_ne_zero t)
          exact h.trans (hd_eq t).symm
        rw [← ofReal_norm, wNorm W (γ t)]
        exact congrArg (fun r => ofReal (sqrt r))
          (congrArg₂ (· + ·) (congrArg (fun z => z.ofLp 0 ^ 2) hv)
            (sum_congr rfl fun i _ => by rw [hv, hu_eq t]))
      rw [hpath] at hlen
      have hint_lt : ∫ t in Icc (0 : ℝ) 1, f t < dist p q + ε :=
        (ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos dist_nonneg hε)).mp hlen
      exact lt_of_le_of_lt hle hint_lt
    refine Isometry.of_dist_eq fun p q => le_antisymm (hnonexp τ p q) ?_
    have hrev := hnonexp (-τ) ⟨p.coords + horoVec τ⟩ ⟨q.coords + horoVec τ⟩
    simpa [hV_neg] using hrev

/-- Horospherical translation `(u, v) ↦ (u, v + τ)` as an isometry of `WarpedSpace W`. -/
noncomputable def horoTranslate (τ : Fin m → ℝ) : WarpedSpace W ≃ᵢ WarpedSpace W where
  toFun p := ⟨p.coords + horoVec τ⟩
  invFun p := ⟨p.coords + horoVec (-τ)⟩
  left_inv := horoTr_inv W τ
  right_inv := horoTr_rinv W τ
  isometry_toFun := horoTr_isom W τ
@[simp] lemma hTr_c (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (horoTranslate W τ p).coords = p.coords + horoVec τ := by
  simp [horoTranslate]
@[simp] lemma hTr_0 (τ : Fin m → ℝ) (p : WarpedSpace W) :
    (horoTranslate W τ p).coords.ofLp 0 = p.coords.ofLp 0 := by
  simp [hTr_c]
@[simp] lemma hTr_s (τ : Fin m → ℝ) (p : WarpedSpace W) (i : Fin m) :
    (horoTranslate W τ p).coords.ofLp i.succ = p.coords.ofLp i.succ + τ i := by
  simp [hTr_c]
lemma horoLat_one : horoTranslate W (fun i : Fin m =>
    ((toAdd (1 : Multiplicative (Fin m → ℤ)) i : ℤ) : ℝ)) = 1 :=
  IsometryEquiv.ext fun p => by
    have hz : (fun i : Fin m => ((toAdd (1 : Multiplicative (Fin m → ℤ)) i : ℤ) : ℝ)) = 0 :=
      funext fun _ => Int.cast_zero
    rcases p with ⟨c⟩
    exact congrArg WarpedSpace.mk (by change c + horoVec _ = c; rw [hz, hV_0, add_zero])
lemma horoLat_mul (z₁ z₂ : Multiplicative (Fin m → ℤ)) :
    horoTranslate W (fun i => ((toAdd (z₁ * z₂) i : ℤ) : ℝ)) =
      horoTranslate W (fun i => ((toAdd z₁ i : ℤ) : ℝ)) *
        horoTranslate W (fun i => ((toAdd z₂ i : ℤ) : ℝ)) :=
  IsometryEquiv.ext fun p => by
    have ha : (fun i : Fin m => ((toAdd (z₁ * z₂) i : ℤ) : ℝ)) =
        (fun i => ((toAdd z₁ i : ℤ) : ℝ)) +
          (fun i => ((toAdd z₂ i : ℤ) : ℝ)) := by ext i; simp [toAdd_mul]
    have hc : (horoTranslate W (fun i => ((toAdd (z₁ * z₂) i : ℤ) : ℝ)) p).coords =
        (horoTranslate W (fun i => ((toAdd z₁ i : ℤ) : ℝ))
          (horoTranslate W (fun i => ((toAdd z₂ i : ℤ) : ℝ)) p)).coords := by
      rw [hTr_c, hTr_c, hTr_c, ha, hV_add, add_comm (horoVec _)]
      exact (add_assoc _ _ _).symm
    exact congrArg WarpedSpace.mk hc
/-- Horospherical `ℤ^m` lattice homomorphism into `Isom(WarpedSpace W)`. -/
noncomputable def hLatHom : Multiplicative (Fin m → ℤ) →* (WarpedSpace W ≃ᵢ WarpedSpace W) where
  toFun z := horoTranslate W (fun i => ((toAdd z i : ℤ) : ℝ))
  map_one' := horoLat_one W
  map_mul' := horoLat_mul W
@[simp] lemma hLat_0 (z : Multiplicative (Fin m → ℤ)) (p : WarpedSpace W) :
    (hLatHom W z p).coords.ofLp 0 = p.coords.ofLp 0 := by
  simp [hLatHom]
@[simp] lemma hLat_s (z : Multiplicative (Fin m → ℤ)) (p : WarpedSpace W) (i : Fin m) :
    (hLatHom W z p).coords.ofLp i.succ = p.coords.ofLp i.succ + ((toAdd z i : ℤ) : ℝ) := by
  simp [hLatHom]
lemma hLat_inj : Injective (hLatHom W) := by
  intro z₁ z₂ h
  apply toAdd.injective
  ext i
  have hp := congrArg (fun g : WarpedSpace W ≃ᵢ WarpedSpace W => (g ⟨0⟩).coords.ofLp i.succ) h
  simp only [hLat_s, PiLp.zero_apply, zero_add] at hp; exact Int.cast_injective hp

/-- Full horospherical lattice subgroup `Γ ≅ ℤ^m` of `Isom(WarpedSpace W)`. -/
noncomputable def warpedLatticeSubgroup : Subgroup (WarpedSpace W ≃ᵢ WarpedSpace W) :=
  (hLatHom W).range
lemma wLat_fg : Group.FG (warpedLatticeSubgroup W) := by
  have hfg_add : AddGroup.FG (Fin m → ℤ) := by
    rw [AddGroup.fg_iff]
    refine ⟨Set.range fun i : Fin m => Pi.single i (1 : ℤ), ?_, Set.finite_range _⟩
    rw [eq_top_iff]
    intro z _
    have hz : z = ∑ i : Fin m, z i • (Pi.single i (1 : ℤ) : Fin m → ℤ) := by
      ext j
      simp [Pi.single_apply]
    rw [hz]
    exact sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) (z i)
  have _ : Group.FG (Multiplicative (Fin m → ℤ)) := AddGroup.fg_iff_mul_fg.mp hfg_add
  exact Group.fg_of_surjective (hLatHom W).rangeRestrict_surjective

/-- `warpedLatticeSubgroup W` is isomorphic to `Multiplicative (Fin m → ℤ)`. -/
noncomputable def warpedLatticeSubgroupEquiv :
    warpedLatticeSubgroup W ≃* Multiplicative (Fin m → ℤ) :=
  (MulEquiv.ofBijective (hLatHom W).rangeRestrict
    ⟨fun _ _ h => hLat_inj W (congrArg Subtype.val h), (hLatHom W).rangeRestrict_surjective⟩).symm
lemma wLat_disc {b : ℝ} (hb : 0 < b) (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u) :
    IsDiscreteIsometrySubgroup (warpedLatticeSubgroup W) := by
  refine (isDiscreteIsometrySubgroup_iff_orbital_finite (warpedLatticeSubgroup W)).mpr ?_
  intro x ρ
  let u₀ : ℝ := x.coords.ofLp 0
  let R : Fin m → ℕ := fun i => Nat.ceil (layerConst b * exp (W.w i (u₀ + max ρ 0 / 2)))
  let box : Set (Fin m → ℤ) := Set.pi Set.univ fun i => Icc (-(R i : ℤ)) (R i : ℤ)
  have hbox_fin : box.Finite := Set.Finite.pi fun _ => finite_Icc _ _
  let lift : (Fin m → ℤ) → warpedLatticeSubgroup W := fun z => (hLatHom W).rangeRestrict (ofAdd z)
  have hsub : {γ : warpedLatticeSubgroup W | dist x ((γ : WarpedSpace W ≃ᵢ WarpedSpace W) x) ≤ ρ} ⊆
      lift '' box := by
    rintro ⟨_, ⟨z, rfl⟩⟩ hdist
    refine ⟨toAdd z, fun i _ => ?_, rfl⟩
    have hle := wCoord_le W hb hwb x (hLatHom W z x) i
    have h1 : (hLatHom W z x).coords.ofLp 0 = u₀ := hLat_0 W z x
    have hvi : (hLatHom W z x).coords.ofLp i.succ - x.coords.ofLp i.succ = (toAdd z i : ℝ) := by
      rw [hLat_s]; ring
    rw [h1, hvi] at hle
    have harg : (dist x (hLatHom W z x) + u₀ + u₀) / 2 ≤ u₀ + max ρ 0 / 2 := by
      have hd : dist x (hLatHom W z x) ≤ max ρ 0 := le_trans hdist (le_max_left ρ 0)
      linarith
    have hmono : W.w i ((dist x (hLatHom W z x) + u₀ + u₀) / 2) ≤ W.w i (u₀ + max ρ 0 / 2) := by
      have hm1 := wSub_ge (W.smooth i) (hwb i) harg
      linarith [mul_nonneg hb.le (sub_nonneg.mpr harg)]
    have habs : |(toAdd z i : ℝ)| ≤ (R i : ℝ) := (hle.trans (mul_le_l (exp_le_exp.mpr hmono)
        (lC_pos hb).le)).trans (le_ceil _)
    rw [abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  exact (hbox_fin.image lift).subset hsub
lemma horoCyc_one (hm : 0 < m) :
    (ofAdd (Pi.single (⟨0, hm⟩ : Fin m) (toAdd (1 : Multiplicative ℤ))) :
      Multiplicative (Fin m → ℤ)) = 1 := by simp
lemma horoCyc_mul (hm : 0 < m) (k₁ k₂ : Multiplicative ℤ) :
    (ofAdd (Pi.single (⟨0, hm⟩ : Fin m) (toAdd (k₁ * k₂))) : Multiplicative (Fin m → ℤ)) =
      ofAdd (Pi.single ⟨0, hm⟩ (toAdd k₁)) * ofAdd (Pi.single ⟨0, hm⟩ (toAdd k₂)) := by
  simp [Pi.single_add]
/-- Cyclic horospherical homomorphism into `Isom(WarpedSpace W)`. -/
noncomputable def hCycHom (hm : 0 < m) : Multiplicative ℤ →* (WarpedSpace W ≃ᵢ WarpedSpace W) :=
  (hLatHom W).comp
    { toFun := fun k => ofAdd (Pi.single ⟨0, hm⟩ (toAdd k))
      map_one' := horoCyc_one hm
      map_mul' := horoCyc_mul hm }
lemma hCyc_inj (hm : 0 < m) : Injective (hCycHom W hm) := by
  intro k₁ k₂ h
  have h' : hLatHom W (ofAdd (Pi.single ⟨0, hm⟩ (toAdd k₁))) =
      hLatHom W (ofAdd (Pi.single ⟨0, hm⟩ (toAdd k₂))) := h
  have hz := hLat_inj W h'
  apply toAdd.injective
  have h0 := congrArg (fun z : Multiplicative (Fin m → ℤ) => toAdd z ⟨0, hm⟩) hz
  simpa using h0

/-- Cyclic horospherical subgroup `Γ ≅ ℤ` of `Isom(WarpedSpace W)`. -/
noncomputable def warpedCyclicSubgroup (hm : 0 < m) : Subgroup (WarpedSpace W ≃ᵢ WarpedSpace W) :=
  (hCycHom W hm).range
lemma warpedCyclicSubgroup_le (hm : 0 < m) :
    warpedCyclicSubgroup W hm ≤ warpedLatticeSubgroup W := by
  rintro _ ⟨k, rfl⟩
  exact ⟨ofAdd (Pi.single ⟨0, hm⟩ (toAdd k)), rfl⟩
lemma warpedCyclicSubgroup_equiv (hm : 0 < m) :
    Nonempty (warpedCyclicSubgroup W hm ≃* Multiplicative ℤ) :=
  ⟨(MulEquiv.ofBijective (hCycHom W hm).rangeRestrict
    ⟨fun _ _ h => hCyc_inj W hm (congrArg Subtype.val h),
      (hCycHom W hm).rangeRestrict_surjective⟩).symm⟩
lemma wCyc_fg (hm : 0 < m) : Group.FG (warpedCyclicSubgroup W hm) := by
  have hfg : AddGroup.FG ℤ := AddGroup.fg_iff.mpr ⟨{1}, by
    rw [eq_top_iff]; intro k _
    have hk : k • (1 : ℤ) ∈ AddSubgroup.closure ({1} : Set ℤ) :=
      zsmul_mem (AddSubgroup.subset_closure (Set.mem_singleton (1 : ℤ))) k
    rwa [zsmul_eq_mul, mul_one] at hk,
    Set.finite_singleton 1⟩
  have _ : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp hfg
  exact Group.fg_of_surjective (hCycHom W hm).rangeRestrict_surjective
lemma wCyc_disc (hm : 0 < m) {b : ℝ} (hb : 0 < b)
    (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u) :
    IsDiscreteIsometrySubgroup (warpedCyclicSubgroup W hm) := by
  intro K L hK hL
  let incl : warpedCyclicSubgroup W hm → warpedLatticeSubgroup W :=
    fun γ => ⟨γ.1, warpedCyclicSubgroup_le W hm γ.2⟩
  have hinj : Injective incl := fun a b h =>
    Subtype.ext (congrArg (fun g : warpedLatticeSubgroup W => g.1) h)
  exact ((wLat_disc W hb hwb hK hL).preimage hinj.injOn).subset fun _ hγ => hγ

/-! #### Sharp two-sided orbital-counting and Riemannian ball-volume bounds on `WarpedSpace W` -/
private lemma int_abs_le_card_bounds {R : ℝ} (hR : 0 ≤ R) :
    let s : Finset ℤ := Finset.Icc (-(Nat.floor R : ℤ)) (Nat.floor R : ℤ)
    (∀ k : ℤ, k ∈ s ↔ |(k : ℝ)| ≤ R) ∧ R ≤ (s.card : ℝ) ∧ (s.card : ℝ) ≤ 2 * R + 1 := by
  intro s
  have hmem : ∀ k : ℤ, k ∈ s ↔ |(k : ℝ)| ≤ R := fun k => by
    rw [Finset.mem_Icc, abs_le]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have hfl : (Nat.floor R : ℝ) ≤ R := floor_le hR
      have hk1 : -(Nat.floor R : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
      have hk2 : (k : ℝ) ≤ (Nat.floor R : ℝ) := by exact_mod_cast h2
      exact ⟨by linarith, by linarith⟩
    · constructor
      · by_cases hk : 0 ≤ k
        · linarith [Int.natCast_nonneg (Nat.floor R)]
        · have hnk : 0 ≤ -k := by omega
          have hle : ((-k).toNat : ℝ) ≤ R := by
            have hc : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg hnk
            have hcr : ((-k).toNat : ℝ) = -(k : ℝ) := by exact_mod_cast hc
            linarith
          have hfl : ((-k).toNat : ℤ) ≤ (Nat.floor R : ℤ) := Int.ofNat_le.mpr (le_floor hle)
          omega
      · by_cases hk : k ≤ 0
        · linarith [Int.natCast_nonneg (Nat.floor R)]
        · have hpk : 0 ≤ k := by omega
          have hle : (k.toNat : ℝ) ≤ R := by
            have hc : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hpk
            have hcr : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hc
            linarith
          have hfl : (k.toNat : ℤ) ≤ (Nat.floor R : ℤ) := Int.ofNat_le.mpr (le_floor hle)
          omega
  have hcard : (s.card : ℝ) = 2 * (Nat.floor R : ℝ) + 1 := by
    have hc : s.card = 2 * Nat.floor R + 1 := by dsimp [s]; rw [Int.card_Icc]; omega
    rw [hc]; push_cast; ring
  have hlo : R ≤ (s.card : ℝ) := by
    rw [hcard]
    have hlt : R < (Nat.floor R : ℝ) + 1 := lt_floor_add_one R
    have hnn : (0 : ℝ) ≤ (Nat.floor R : ℝ) := Nat.cast_nonneg _
    by_cases h1 : R < 1
    · linarith
    · have hge1 : 1 ≤ Nat.floor R := le_floor (by exact_mod_cast le_of_not_gt h1)
      have hge1r : (1 : ℝ) ≤ (Nat.floor R : ℝ) := by exact_mod_cast hge1
      linarith
  have hhi : (s.card : ℝ) ≤ 2 * R + 1 := by rw [hcard]; linarith [floor_le hR]
  exact ⟨hmem, hlo, hhi⟩
lemma wLat_bds (hm : 0 < m) {b a : ℝ} (hb : 0 < b)
    (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u)
    (hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ a)
    (x : WarpedSpace W) {ρ : ℝ} (hρ : 2 ≤ ρ) :
    let u₀ : ℝ := x.coords.ofLp 0
    (exp (-a / 2) / sqrt (m : ℝ)) ^ m * exp (∑ i : Fin m, W.w i (u₀ + ρ / 2)) ≤
      (orbitalCount (warpedLatticeSubgroup W) x ρ : ℝ) ∧
    (orbitalCount (warpedLatticeSubgroup W) x ρ : ℝ) ≤
      ∏ i : Fin m, (2 * layerConst b * exp (W.w i (u₀ + ρ / 2)) + 1) := by
  intro u₀
  have hmrp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < sqrt (m : ℝ) := sqrt_pos.mpr hmrp
  let f : (Fin m → ℤ) → (WarpedSpace W ≃ᵢ WarpedSpace W) := fun z => hLatHom W (ofAdd z)
  have hf_inj : Injective f := (hLat_inj W).comp ofAdd.injective
  let Z : Set (Fin m → ℤ) := {z | dist x (f z x) ≤ ρ}
  have horb_eq : {γ : warpedLatticeSubgroup W |
      dist x ((γ : WarpedSpace W ≃ᵢ WarpedSpace W) x) ≤ ρ} =
      (fun z : Fin m → ℤ => (hLatHom W).rangeRestrict (ofAdd z)) '' Z := by
    ext ⟨γ, hγ⟩
    exact ⟨fun hd => by rcases hγ with ⟨z, rfl⟩; exact ⟨toAdd z, hd, rfl⟩,
      fun ⟨z, hd, hz⟩ => by
        have h1 : f z = γ := congrArg Subtype.val hz
        exact h1 ▸ hd⟩
  let Rhi : Fin m → ℝ := fun i => layerConst b * exp (W.w i (u₀ + ρ / 2))
  let Rlo : Fin m → ℝ := fun i => exp (W.w i (u₀ + ρ / 2 - 1 / 2)) / sqrt (m : ℝ)
  let Bhi : Finset (Fin m → ℤ) := piFinset fun i =>
    Finset.Icc (-(Nat.floor (Rhi i) : ℤ)) (Nat.floor (Rhi i) : ℤ)
  let Blo : Finset (Fin m → ℤ) := piFinset fun i =>
    Finset.Icc (-(Nat.floor (Rlo i) : ℤ)) (Nat.floor (Rlo i) : ℤ)
  have hZ_sub : Z ⊆ (Bhi : Set (Fin m → ℤ)) := fun z hz => by
    rw [Finset.mem_coe, mem_piFinset]
    intro i
    have hRnn : 0 ≤ Rhi i := mul_nonneg (lC_pos hb).le (exp_pos _).le
    rw [(int_abs_le_card_bounds hRnn).1]
    have hle := wCoord_le W hb hwb x (f z x) i
    have hfz0 : (f z x).coords.ofLp 0 = u₀ := hLat_0 W (ofAdd z) x
    have hfzi : (f z x).coords.ofLp i.succ - x.coords.ofLp i.succ = (z i : ℝ) := by simp [f]
    rw [hfz0, hfzi] at hle
    have harg : (dist x (f z x) + u₀ + u₀) / 2 ≤ u₀ + ρ / 2 := by
      linarith [show dist x (f z x) ≤ ρ from hz]
    have hwmono : W.w i ((dist x (f z x) + u₀ + u₀) / 2) ≤ W.w i (u₀ + ρ / 2) := by
      have hm1 := wSub_ge (W.smooth i) (hwb i) harg
      linarith [mul_nonneg hb.le (sub_nonneg.mpr harg)]
    exact hle.trans (mul_le_l (exp_le_exp.mpr hwmono) (lC_pos hb).le)
  have hlo_sub : (Blo : Set (Fin m → ℤ)) ⊆ Z := fun z hz => by
    rw [Finset.mem_coe, mem_piFinset] at hz
    let U : ℝ := u₀ + ρ / 2 - 1 / 2
    have hU : u₀ ≤ U := by dsimp [U]; linarith
    have hfz0 : (f z x).coords.ofLp 0 = u₀ := hLat_0 W (ofAdd z) x
    have hbr := wBridge W x (f z x) (U := U) hU (hfz0.symm ▸ hU)
    rw [hfz0] at hbr
    have hsum : ∑ i : Fin m, exp (-2 * W.w i U) *
        ((f z x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2 ≤ 1 := by
      have hterm : ∀ i : Fin m, exp (-2 * W.w i U) *
          ((f z x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2 ≤ 1 / (m : ℝ) := fun i => by
        have hRnn : 0 ≤ Rlo i := by positivity
        have hzi : |(z i : ℝ)| ≤ Rlo i := ((int_abs_le_card_bounds hRnn).1 (z i)).mp (hz i)
        have hfzi : (f z x).coords.ofLp i.succ - x.coords.ofLp i.succ = (z i : ℝ) := by simp [f]
        rw [hfzi, ← sq_abs]
        calc exp (-2 * W.w i U) * |(z i : ℝ)| ^ 2
            ≤ exp (-2 * W.w i U) * (Rlo i) ^ 2 :=
              mul_le_l (pow_le_pow_left₀ (abs_nonneg _) hzi 2) (exp_pos _).le
          _ = 1 / (m : ℝ) := by
              dsimp [Rlo, U]
              rw [div_pow, sq_sqrt hmrp.le, ← exp_nat_mul, mul_div_assoc', ← exp_add]
              have h0 : -2 * W.w i (u₀ + ρ / 2 - 1 / 2) +
                  (2 : ℕ) * W.w i (u₀ + ρ / 2 - 1 / 2) = 0 := by push_cast; ring
              rw [h0, exp_zero]
      calc ∑ i : Fin m, exp (-2 * W.w i U) *
              ((f z x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2
          ≤ ∑ _i : Fin m, (1 / (m : ℝ)) := sum_le_sum fun i _ => hterm i
        _ = 1 := by simp [hmrp.ne']
    have hsq1 : sqrt (∑ i : Fin m, exp (-2 * W.w i U) *
        ((f z x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.mpr hsum
    change dist x (f z x) ≤ ρ
    have h2U : 2 * U - u₀ - u₀ = ρ - 1 := by dsimp [U]; ring
    linarith
  have hZ_fin : Z.Finite := Bhi.finite_toSet.subset hZ_sub
  have hncard : orbitalCount (warpedLatticeSubgroup W) x ρ = Z.ncard := by
    have hinj : Injective (fun z : Fin m → ℤ => (hLatHom W).rangeRestrict (ofAdd z)) :=
      fun _ _ h => hf_inj (congrArg Subtype.val h)
    change ({γ : warpedLatticeSubgroup W |
      dist x ((γ : WarpedSpace W ≃ᵢ WarpedSpace W) x) ≤ ρ}).ncard = Z.ncard
    rw [horb_eq]; exact ncard_image_of_injective Z hinj
  constructor
  · have h1 : (Blo.card : ℝ) ≤ (Z.ncard : ℝ) := by
      exact_mod_cast (ncard_coe_finset Blo ▸ ncard_le_ncard hlo_sub hZ_fin)
    have h2 : (∏ i : Fin m, Rlo i) ≤ (Blo.card : ℝ) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      exact prod_le_prod (fun i _ => by positivity)
        fun i _ => (int_abs_le_card_bounds (by positivity : 0 ≤ Rlo i)).2.1
    have h3 : (exp (-a / 2) / sqrt (m : ℝ)) ^ m *
        exp (∑ i : Fin m, W.w i (u₀ + ρ / 2)) ≤ ∏ i : Fin m, Rlo i := by
      have hpow : (exp (-a / 2) / sqrt (m : ℝ)) ^ m =
          ∏ _i : Fin m, (exp (-a / 2) / sqrt (m : ℝ)) := by
        rw [prod_const, card_univ, card_fin]
      rw [hpow, Real.exp_sum, ← prod_mul_distrib]
      refine prod_le_prod (fun i _ => by positivity) fun i _ => ?_
      dsimp [Rlo]
      have hw : W.w i (u₀ + ρ / 2) - a / 2 ≤ W.w i (u₀ + ρ / 2 - 1 / 2) := by
        have hm1 := wSub_le (W.smooth i) (hwa i) (by linarith : u₀ + ρ / 2 - 1 / 2 ≤ u₀ + ρ / 2)
        linarith
      calc exp (-a / 2) / sqrt (m : ℝ) * exp (W.w i (u₀ + ρ / 2))
          = exp (W.w i (u₀ + ρ / 2) - a / 2) / sqrt (m : ℝ) := by
            rw [sub_eq_add_neg, exp_add]; ring
        _ ≤ exp (W.w i (u₀ + ρ / 2 - 1 / 2)) / sqrt (m : ℝ) :=
            div_le_r (exp_le_exp.mpr hw) hsqrt_pos.le
    rw [hncard]; exact h3.trans (h2.trans h1)
  · have h1 : (Z.ncard : ℝ) ≤ (Bhi.card : ℝ) := by
      exact_mod_cast (ncard_coe_finset Bhi ▸ ncard_le_ncard hZ_sub Bhi.finite_toSet)
    have h2 : (Bhi.card : ℝ) ≤ ∏ i : Fin m, (2 * Rhi i + 1) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      exact prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        fun i _ => (int_abs_le_card_bounds (mul_nonneg (lC_pos hb).le (exp_pos _).le)).2.2
    rw [hncard]
    refine h1.trans (h2.trans_eq ?_)
    exact Finset.prod_congr rfl fun i _ => by change 2 * (layerConst b * _) + 1 = _; ring
lemma wCyc_bds (hm : 0 < m) {b a : ℝ} (hb : 0 < b)
    (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u)
    (hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ a)
    (x : WarpedSpace W) {ρ : ℝ} (hρ : 2 ≤ ρ) :
    let u₀ : ℝ := x.coords.ofLp 0
    let i₀ : Fin m := ⟨0, hm⟩
    exp (-a / 2) * exp (W.w i₀ (u₀ + ρ / 2)) ≤ (orbitalCount (warpedCyclicSubgroup W hm) x ρ : ℝ) ∧
    (orbitalCount (warpedCyclicSubgroup W hm) x ρ : ℝ) ≤
      2 * layerConst b * exp (W.w i₀ (u₀ + ρ / 2)) + 1 := by
  intro u₀ i₀
  let f : ℤ → (WarpedSpace W ≃ᵢ WarpedSpace W) := fun k => hCycHom W hm (ofAdd k)
  have hf_inj : Injective f := (hCyc_inj W hm).comp ofAdd.injective
  let Z : Set ℤ := {k | dist x (f k x) ≤ ρ}
  have horb_eq : {γ : warpedCyclicSubgroup W hm |
      dist x ((γ : WarpedSpace W ≃ᵢ WarpedSpace W) x) ≤ ρ} =
      (fun k : ℤ => (hCycHom W hm).rangeRestrict (ofAdd k)) '' Z := by
    ext ⟨γ, hγ⟩
    exact ⟨fun hd => by rcases hγ with ⟨k, rfl⟩; exact ⟨toAdd k, hd, rfl⟩,
      fun ⟨k, hd, hk⟩ => by
        have h1 : f k = γ := congrArg Subtype.val hk
        exact h1 ▸ hd⟩
  have hfk_zero : ∀ k : ℤ, (f k x).coords.ofLp 0 = u₀ := fun k =>
    hLat_0 W (ofAdd (Pi.single i₀ k)) x
  have hfk_succ : ∀ (k : ℤ) (j : Fin m), (f k x).coords.ofLp j.succ - x.coords.ofLp j.succ =
        ((Pi.single (M := fun _ : Fin m => ℤ) i₀ k j : ℤ) : ℝ) :=
    fun k j => by
      have hs := hLat_s W (ofAdd (Pi.single (M := fun _ : Fin m => ℤ) i₀ k)) x j
      have hs' : (f k x).coords.ofLp j.succ =
        x.coords.ofLp j.succ + ((Pi.single (M := fun _ : Fin m => ℤ) i₀ k j : ℤ) : ℝ) := hs
      linarith
  let Rhi : ℝ := layerConst b * exp (W.w i₀ (u₀ + ρ / 2))
  let Rlo : ℝ := exp (W.w i₀ (u₀ + ρ / 2 - 1 / 2))
  let Bhi : Finset ℤ := Finset.Icc (-(Nat.floor Rhi : ℤ)) (Nat.floor Rhi : ℤ)
  let Blo : Finset ℤ := Finset.Icc (-(Nat.floor Rlo : ℤ)) (Nat.floor Rlo : ℤ)
  have hZ_sub : Z ⊆ (Bhi : Set ℤ) := fun k hk => by
    rw [Finset.mem_coe, (int_abs_le_card_bounds (mul_nonneg (lC_pos hb).le (exp_pos _).le)).1]
    have hle := wCoord_le W hb hwb x (f k x) i₀
    have hfki : (f k x).coords.ofLp i₀.succ - x.coords.ofLp i₀.succ = (k : ℝ) := by
      simpa using hfk_succ k i₀
    rw [hfk_zero k, hfki] at hle
    have harg : (dist x (f k x) + u₀ + u₀) / 2 ≤ u₀ + ρ / 2 := by
      linarith [show dist x (f k x) ≤ ρ from hk]
    have hwmono : W.w i₀ ((dist x (f k x) + u₀ + u₀) / 2) ≤ W.w i₀ (u₀ + ρ / 2) := by
      have hm1 := wSub_ge (W.smooth i₀) (hwb i₀) harg
      linarith [mul_nonneg hb.le (sub_nonneg.mpr harg)]
    exact hle.trans (mul_le_l (exp_le_exp.mpr hwmono) (lC_pos hb).le)
  have hlo_sub : (Blo : Set ℤ) ⊆ Z := fun k hk => by
    rw [Finset.mem_coe, (int_abs_le_card_bounds (exp_pos _).le).1] at hk
    let U : ℝ := u₀ + ρ / 2 - 1 / 2
    have hU : u₀ ≤ U := by dsimp [U]; linarith
    have hbr := wBridge W x (f k x) (U := U) hU ((hfk_zero k).symm ▸ hU)
    rw [hfk_zero k] at hbr
    have hsum : ∑ i : Fin m, exp (-2 * W.w i U) *
        ((f k x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2 ≤ 1 := by
      rw [sum_eq_single i₀]
      · have hfki : (f k x).coords.ofLp i₀.succ - x.coords.ofLp i₀.succ = (k : ℝ) := by
          simpa using hfk_succ k i₀
        rw [hfki, ← sq_abs]
        calc exp (-2 * W.w i₀ U) * |(k : ℝ)| ^ 2
            ≤ exp (-2 * W.w i₀ U) * Rlo ^ 2 :=
              mul_le_l (pow_le_pow_left₀ (abs_nonneg _) hk 2) (exp_pos _).le
          _ = 1 := by
              dsimp [Rlo, U]; rw [← exp_nat_mul, ← exp_add]
              have h0 : -2 * W.w i₀ (u₀ + ρ / 2 - 1 / 2) +
                  (2 : ℕ) * W.w i₀ (u₀ + ρ / 2 - 1 / 2) = 0 := by push_cast; ring
              rw [h0, exp_zero]
      · intro j _ hji
        have hfkj : (f k x).coords.ofLp j.succ - x.coords.ofLp j.succ = 0 := by
          simpa [Pi.single_eq_of_ne hji] using hfk_succ k j
        simp [hfkj]
      · intro hi; exact (hi (Finset.mem_univ i₀)).elim
    have hsq1 := Real.sqrt_le_one.mpr hsum
    change dist x (f k x) ≤ ρ
    linarith [show 2 * U - u₀ - u₀ = ρ - 1 by dsimp [U]; ring]
  have hZ_fin : Z.Finite := Bhi.finite_toSet.subset hZ_sub
  have hncard : orbitalCount (warpedCyclicSubgroup W hm) x ρ = Z.ncard := by
    have hinj : Injective (fun k : ℤ => (hCycHom W hm).rangeRestrict (ofAdd k)) :=
      fun _ _ h => hf_inj (congrArg Subtype.val h)
    change ({γ : warpedCyclicSubgroup W hm |
      dist x ((γ : WarpedSpace W ≃ᵢ WarpedSpace W) x) ≤ ρ}).ncard = Z.ncard
    rw [horb_eq]; exact ncard_image_of_injective Z hinj
  constructor
  · have h1 : (Blo.card : ℝ) ≤ (Z.ncard : ℝ) := by
      exact_mod_cast (ncard_coe_finset Blo ▸ ncard_le_ncard hlo_sub hZ_fin)
    have h2 : Rlo ≤ (Blo.card : ℝ) := (int_abs_le_card_bounds (exp_pos _).le).2.1
    have hw : W.w i₀ (u₀ + ρ / 2) - a / 2 ≤ W.w i₀ (u₀ + ρ / 2 - 1 / 2) := by
      have hm1 := wSub_le (W.smooth i₀) (hwa i₀)
        (by linarith : u₀ + ρ / 2 - 1 / 2 ≤ u₀ + ρ / 2)
      linarith
    have h3 : exp (-a / 2) * exp (W.w i₀ (u₀ + ρ / 2)) ≤ Rlo := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    rw [hncard]; exact h3.trans (h2.trans h1)
  · have h1 : (Z.ncard : ℝ) ≤ (Bhi.card : ℝ) := by
      exact_mod_cast (ncard_coe_finset Bhi ▸ ncard_le_ncard hZ_sub Bhi.finite_toSet)
    have h2 : (Bhi.card : ℝ) ≤ 2 * Rhi + 1 :=
      (int_abs_le_card_bounds (mul_nonneg (lC_pos hb).le (exp_pos _).le)).2.2
    rw [hncard]; exact h1.trans (h2.trans_eq (by dsimp [Rhi]; ring))
lemma wVol_box {a₀ b₀ : ℝ} (v₀ : Fin m → ℝ) {L : Fin m → ℝ → ℝ}
    (hL_nn : ∀ i u, 0 ≤ L i u) (hL_cont : ∀ i, Continuous (L i)) :
    warpedVolume W {q : WarpedSpace W |
      q.coords.ofLp 0 ∈ Icc a₀ b₀ ∧
        ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)} =
      ofReal (∫ u in Icc a₀ b₀, (∏ i : Fin m, (2 * L i u)) * exp (-∑ i : Fin m, W.w i u)) := by
  let S : Set (WarpedSpace W) := {q |
    q.coords.ofLp 0 ∈ Icc a₀ b₀ ∧
      ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)}
  have hS_closed : IsClosed S := by
    have h0 : Continuous (fun q : WarpedSpace W => q.coords.ofLp 0) :=
      (pCLM (m + 1) 0).continuous.comp continuous_induced_dom
    have h1 : IsClosed {q : WarpedSpace W | q.coords.ofLp 0 ∈ Icc a₀ b₀} :=
      isClosed_Icc.preimage h0
    have h2 : IsClosed {q : WarpedSpace W |
        ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)} := by
      have heq : {q : WarpedSpace W |
          ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)} =
          ⋂ i : Fin m, {q | |q.coords.ofLp i.succ - v₀ i| ≤ L i (q.coords.ofLp 0)} := by
        ext q; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_le
        (((pCLM (m + 1) i.succ).continuous.comp continuous_induced_dom).sub
          continuous_const).abs ((hL_cont i).comp h0)
    exact h1.inter h2
  rw [warpedVolume_apply W hS_closed.measurableSet]
  let e1 : Euc (m + 1) ≃ᵐ (Fin (m + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  let e2 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp1 : MeasurePreserving e1 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  have hmp2 : MeasurePreserving e2 volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  let e : Euc (m + 1) ≃ᵐ ℝ × (Fin m → ℝ) := e1.trans e2
  have hmp : MeasurePreserving e volume volume := hmp2.comp hmp1
  let P : Set (ℝ × (Fin m → ℝ)) :=
    {p | p.1 ∈ Icc a₀ b₀ ∧ ∀ i : Fin m, p.2 i ∈ Icc (v₀ i - L i p.1) (v₀ i + L i p.1)}
  have hP_meas : MeasurableSet P := by
    have hclosed : IsClosed P := by
      have h1 : IsClosed {p : ℝ × (Fin m → ℝ) | p.1 ∈ Icc a₀ b₀} :=
        isClosed_Icc.preimage continuous_fst
      have h2 : IsClosed {p : ℝ × (Fin m → ℝ) |
          ∀ i : Fin m, p.2 i ∈ Icc (v₀ i - L i p.1) (v₀ i + L i p.1)} := by
        have heq : {p : ℝ × (Fin m → ℝ) |
            ∀ i : Fin m, p.2 i ∈ Icc (v₀ i - L i p.1) (v₀ i + L i p.1)} =
            ⋂ i : Fin m, {p | v₀ i - L i p.1 ≤ p.2 i ∧ p.2 i ≤ v₀ i + L i p.1} := by
          ext p; simp [mem_Icc]
        rw [heq]
        exact isClosed_iInter fun i =>
          (isClosed_le (continuous_const.sub ((hL_cont i).comp continuous_fst))
            ((continuous_apply i).comp continuous_snd)).inter
          (isClosed_le ((continuous_apply i).comp continuous_snd)
            (continuous_const.add ((hL_cont i).comp continuous_fst)))
      exact h1.inter h2
    exact hclosed.measurableSet
  have hpre : e ⁻¹' P = WarpedSpace.coords '' S := by
    ext y
    have he1 : (e y).1 = y.ofLp 0 := rfl
    have he2 : ∀ i : Fin m, (e y).2 i = y.ofLp i.succ := fun _ => rfl
    refine ⟨fun ⟨h0, hs⟩ => ⟨⟨y⟩, ⟨h0, fun i => abs_sub_le_iff.mpr ?_⟩, rfl⟩,
      fun ⟨q, ⟨h0, hs⟩, hq⟩ => ?_⟩
    · have hsi : v₀ i - L i (y.ofLp 0) ≤ y.ofLp i.succ ∧
          y.ofLp i.succ ≤ v₀ i + L i (y.ofLp 0) := hs i
      exact ⟨by linarith [hsi.2], by linarith [hsi.1]⟩
    · subst hq
      refine ⟨h0, fun i => ?_⟩
      have hsi := abs_sub_le_iff.mp (hs i)
      change v₀ i - L i (q.coords.ofLp 0) ≤ q.coords.ofLp i.succ ∧
        q.coords.ofLp i.succ ≤ v₀ i + L i (q.coords.ofLp 0)
      exact ⟨by linarith [hsi.2], by linarith [hsi.1]⟩
  let g : ℝ → ℝ≥0∞ := fun u => ofReal (exp (-∑ i : Fin m, W.w i u))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp (continuous_exp.comp
      (continuous_finsetSum _ (fun i _ => (W.smooth i).continuous)).neg).measurable
  have htrans : ∫⁻ y in WarpedSpace.coords '' S, g (y.ofLp 0) =
      ∫⁻ p : ℝ × (Fin m → ℝ), P.indicator (fun p => g p.1) p := by
    rw [← lintegral_indicator (by rw [← hpre]; exact e.measurable hP_meas)]
    have hind : (WarpedSpace.coords '' S).indicator (fun y => g (y.ofLp 0)) =
        (P.indicator fun p => g p.1) ∘ e := by
      ext y
      have he1 : (e y).1 = y.ofLp 0 := rfl
      by_cases hy : e y ∈ P
      · have hy' : y ∈ WarpedSpace.coords '' S := by rw [← hpre]; exact hy
        simp [hy, hy', he1]
      · have hy' : y ∉ WarpedSpace.coords '' S := fun h => hy (by rw [← hpre] at h; exact h)
        simp [hy, hy']
    have hfn_meas : Measurable (P.indicator fun p : ℝ × (Fin m → ℝ) => g p.1) :=
      (hg_meas.comp measurable_fst).indicator hP_meas
    rw [hind]; exact hmp.lintegral_comp hfn_meas
  change ∫⁻ y in WarpedSpace.coords '' S, g (y.ofLp 0) = _
  have hprod_eq : ∫⁻ p : ℝ × (Fin m → ℝ), P.indicator (fun p => g p.1) p =
      ∫⁻ u : ℝ, ∫⁻ v : Fin m → ℝ, P.indicator (fun p => g p.1) (u, v) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod (P.indicator fun p : ℝ × (Fin m → ℝ) => g p.1)
      ((hg_meas.comp measurable_fst).indicator hP_meas).aemeasurable
  rw [htrans, hprod_eq]
  have hslice : ∀ u : ℝ, ∫⁻ v : Fin m → ℝ, P.indicator (fun p => g p.1) (u, v) =
      (Icc a₀ b₀).indicator (fun u =>
        ofReal ((∏ i : Fin m, (2 * L i u)) * exp (-∑ i : Fin m, W.w i u))) u := by
    intro u
    by_cases hu : u ∈ Icc a₀ b₀
    · let B : Set (Fin m → ℝ) := Set.pi Set.univ fun i => Icc (v₀ i - L i u) (v₀ i + L i u)
      have hind_eq : (fun v : Fin m → ℝ => P.indicator (fun p => g p.1) (u, v)) =
          B.indicator (fun _ => g u) := by
        ext v
        by_cases hv : v ∈ B
        · have hp : (u, v) ∈ P := ⟨hu, fun i => hv i (mem_univ i)⟩
          simp [hp, hv]
        · have hp : (u, v) ∉ P := fun h => hv fun i _ => h.2 i
          simp [hp, hv]
      have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_Icc
      have hB_vol : volume B = ofReal (∏ i : Fin m, (2 * L i u)) := by
        rw [volume_pi_pi, ofReal_prod_of_nonneg (fun i _ => mul_nonneg zero_le_two (hL_nn i u))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Real.volume_Icc]
        congr 1; ring
      rw [hind_eq, lintegral_indicator hB_meas, setLIntegral_const, hB_vol,
        Set.indicator_of_mem hu, mul_comm,
        ← ofReal_mul (Finset.prod_nonneg fun i _ => mul_nonneg zero_le_two (hL_nn i u))]
    · have hind_zero : ∀ v : Fin m → ℝ, P.indicator (fun p => g p.1) (u, v) = 0 := fun v =>
        Set.indicator_of_notMem (fun h => hu h.1) _
      simp [hind_zero, hu]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hfn_cont : Continuous (fun u : ℝ =>
      (∏ i : Fin m, (2 * L i u)) * exp (-∑ i : Fin m, W.w i u)) :=
    (continuous_finsetProd _ fun i _ => continuous_const.mul (hL_cont i)).mul
      (continuous_exp.comp (continuous_finsetSum _ fun i _ => (W.smooth i).continuous).neg)
  have hfn_nn : ∀ u, 0 ≤ (∏ i : Fin m, (2 * L i u)) * exp (-∑ i : Fin m, W.w i u) :=
    fun u => mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg zero_le_two (hL_nn i u))
      (exp_pos _).le
  exact (ofReal_integral_eq_lintegral_ofReal
    (hfn_cont.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall hfn_nn)).symm
lemma wVol_bpos (x : WarpedSpace W) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ballVolume (warpedVolume W) x ρ ∧ warpedVolume W (Metric.ball x ρ) < ⊤ := by
  have hfin : warpedVolume W (Metric.ball x ρ) < ⊤ := by
    have hK : IsCompact (WarpedSpace.coords '' closedBall x ρ) :=
      (isCompact_closedBall x ρ).image continuous_induced_dom
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    have hsub : WarpedSpace.coords '' Metric.ball x ρ ⊆ Metric.ball 0 (max R 1) :=
      (Set.image_mono Metric.ball_subset_closedBall).trans
        (hR.trans (Metric.ball_subset_ball (le_max_left R 1)))
    have hct : Continuous (fun y : Euc (m + 1) => exp (-∑ i : Fin m, W.w i (y.ofLp 0))) :=
      continuous_exp.comp (continuous_finsetSum _ fun i _ =>
        (W.smooth i).continuous.comp (pCLM (m + 1) 0).continuous).neg
    obtain ⟨yM, _, hyM⟩ := (isCompact_closedBall (0 : Euc (m + 1)) (max R 1)).exists_isMaxOn
      (Metric.nonempty_closedBall.mpr (by positivity)) hct.continuousOn
    rw [warpedVolume_apply W isOpen_ball.measurableSet]
    calc ∫⁻ y in WarpedSpace.coords '' Metric.ball x ρ,
            ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0)))
        ≤ ∫⁻ y in Metric.ball (0 : Euc (m + 1)) (max R 1),
            ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) :=
          lintegral_mono_set hsub
      _ ≤ ∫⁻ _y in Metric.ball (0 : Euc (m + 1)) (max R 1),
            ofReal (exp (-∑ i : Fin m, W.w i (yM.ofLp 0))) :=
          setLIntegral_mono' measurableSet_ball fun y hy =>
            ofReal_le_ofReal (hyM (Metric.ball_subset_closedBall hy))
      _ = ofReal (exp (-∑ i : Fin m, W.w i (yM.ofLp 0))) *
            volume (Metric.ball (0 : Euc (m + 1)) (max R 1)) := by
          rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hpos : 0 < warpedVolume W (Metric.ball x ρ) := by
    have hopen : IsOpen (WarpedSpace.coords '' Metric.ball x ρ) :=
      (wChart W).isOpenMap _ isOpen_ball
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x.coords ⟨x, Metric.mem_ball_self hρ, rfl⟩
    have hct : Continuous (fun y : Euc (m + 1) => exp (-∑ i : Fin m, W.w i (y.ofLp 0))) :=
      continuous_exp.comp (continuous_finsetSum _ fun i _ =>
        (W.smooth i).continuous.comp (pCLM (m + 1) 0).continuous).neg
    obtain ⟨ym, _, hym⟩ := (isCompact_closedBall x.coords δ).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hδ.le) hct.continuousOn
    rw [warpedVolume_apply W isOpen_ball.measurableSet]
    have hle : ofReal (exp (-∑ i : Fin m, W.w i (ym.ofLp 0))) * volume (Metric.ball x.coords δ) ≤
        ∫⁻ y in WarpedSpace.coords '' Metric.ball x ρ,
          ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) := by
      calc ofReal (exp (-∑ i : Fin m, W.w i (ym.ofLp 0))) *
              volume (Metric.ball x.coords δ)
          = ∫⁻ _y in Metric.ball x.coords δ, ofReal (exp (-∑ i : Fin m, W.w i (ym.ofLp 0))) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Metric.ball x.coords δ,
              ofReal (exp (-∑ i : Fin m, W.w i (y.ofLp 0))) :=
            setLIntegral_mono' measurableSet_ball fun y hy =>
              ofReal_le_ofReal (hym (Metric.ball_subset_closedBall hy))
        _ ≤ _ := lintegral_mono_set hball
    exact lt_of_lt_of_le (ENNReal.mul_pos (ofReal_pos.mpr (exp_pos _)).ne'
      (Metric.measure_ball_pos volume x.coords hδ).ne') hle
  exact ⟨ENNReal.toReal_pos hpos.ne' hfin.ne, hfin⟩
lemma wBall_bds (hm : 0 < m) {b a : ℝ} (hb : 0 < b)
    (hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u)
    (hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ a)
    (x : WarpedSpace W) {ρ : ℝ} (hρ : 2 < ρ) :
    let u₀ : ℝ := x.coords.ofLp 0
    (2 * exp (-a) / sqrt (m : ℝ)) ^ m * (∫ u in Icc (u₀ - ρ + 2) (u₀ + ρ - 2),
          exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u))) ≤
      ballVolume (warpedVolume W) x ρ ∧
    ballVolume (warpedVolume W) x ρ ≤ (2 * layerConst b) ^ m * (∫ u in Icc (u₀ - ρ) (u₀ + ρ),
          exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u))) := by
  intro u₀
  let v₀ : Fin m → ℝ := fun i => x.coords.ofLp i.succ
  have hρ0 : 0 < ρ := by linarith
  have hfin := (wVol_bpos W x hρ0).2
  have hmrp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < sqrt (m : ℝ) := sqrt_pos.mpr hmrp
  constructor
  · -- Lower fibered box inside `Metric.ball x ρ`.
    let Llo : Fin m → ℝ → ℝ := fun i u => exp (W.w i ((ρ + u₀ + u) / 2 - 1)) / sqrt (m : ℝ)
    have hL_nn : ∀ i u, 0 ≤ Llo i u := fun _ _ => by positivity
    have hL_cont : ∀ i, Continuous (Llo i) := fun i =>
      (continuous_exp.comp ((W.smooth i).continuous.comp
        ((((continuous_const.add continuous_const).add continuous_id).div_const 2).sub
          continuous_const))).div_const _
    have hsub : {q : WarpedSpace W | q.coords.ofLp 0 ∈ Icc (u₀ - ρ + 2) (u₀ + ρ - 2) ∧
        ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ Llo i (q.coords.ofLp 0)} ⊆
        Metric.ball x ρ := by
      rintro q ⟨⟨hu1, hu2⟩, hv⟩
      rw [mem_ball, dist_comm]
      let u : ℝ := q.coords.ofLp 0
      let U : ℝ := (ρ + u₀ + u) / 2 - 1
      have hxU : u₀ ≤ U := by dsimp [U, u] at *; linarith
      have hqU : u ≤ U := by dsimp [U, u] at *; linarith
      have hbr := wBridge W x q (U := U) hxU hqU
      have hsum : ∑ i : Fin m, exp (-2 * W.w i U) * (q.coords.ofLp i.succ - v₀ i) ^ 2 ≤ 1 := by
        calc ∑ i : Fin m, exp (-2 * W.w i U) * (q.coords.ofLp i.succ - v₀ i) ^ 2
            ≤ ∑ i : Fin m, exp (-2 * W.w i U) * (Llo i u) ^ 2 := sum_le_sum fun i _ => mul_le_l
                (sq_abs (q.coords.ofLp i.succ - v₀ i) ▸
                  pow_le_pow_left₀ (abs_nonneg _) (hv i) 2) (exp_pos _).le
          _ = ∑ _i : Fin m, (1 / (m : ℝ)) := sum_congr rfl fun i _ => by
              dsimp [Llo, U]
              rw [div_pow, sq_sqrt hmrp.le, ← exp_nat_mul, mul_div_assoc', ← exp_add]
              have h0 : -2 * W.w i ((ρ + u₀ + u) / 2 - 1) +
                  (2 : ℕ) * W.w i ((ρ + u₀ + u) / 2 - 1) = 0 := by push_cast; ring
              rw [h0, exp_zero]
          _ = 1 := by simp [hmrp.ne']
      have hsq1 := Real.sqrt_le_one.mpr hsum
      have h2U : 2 * U - u₀ - u = ρ - 2 := by dsimp [U]; ring
      linarith
    have hmeas_le := measure_mono (μ := warpedVolume W) hsub
    rw [wVol_box W v₀ hL_nn hL_cont] at hmeas_le
    have hreal : (∫ u in Icc (u₀ - ρ + 2) (u₀ + ρ - 2),
        (∏ i : Fin m, (2 * Llo i u)) * exp (-∑ i : Fin m, W.w i u)) ≤
        ballVolume (warpedVolume W) x ρ := by
      have hnn : 0 ≤ ∫ u in Icc (u₀ - ρ + 2) (u₀ + ρ - 2),
          (∏ i : Fin m, (2 * Llo i u)) * exp (-∑ i : Fin m, W.w i u) :=
        setIntegral_nonneg measurableSet_Icc fun u _ =>
          mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg zero_le_two (hL_nn i u))
            (exp_pos _).le
      simpa [ballVolume, toReal_ofReal hnn] using toReal_mono hfin.ne hmeas_le
    refine le_trans ?_ hreal
    rw [← integral_const_mul]
    have hct1 : Continuous (fun u : ℝ => (2 * exp (-a) / sqrt (m : ℝ)) ^ m *
        exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u))) :=
      continuous_const.mul (wKer_cont W _ _)
    have hct2 : Continuous (fun u : ℝ =>
        (∏ i : Fin m, (2 * Llo i u)) * exp (-∑ i : Fin m, W.w i u)) :=
      (continuous_finsetProd _ fun i _ => continuous_const.mul (hL_cont i)).mul
        (continuous_exp.comp (continuous_finsetSum _ fun i _ => (W.smooth i).continuous).neg)
    refine setIntegral_mono_on (hct1.continuousOn.integrableOn_compact isCompact_Icc)
      (hct2.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc fun u _ => ?_
    have hprod_le : (2 * exp (-a) / sqrt (m : ℝ)) ^ m *
        exp (∑ i : Fin m, W.w i ((ρ + u₀ + u) / 2)) ≤ ∏ i : Fin m, (2 * Llo i u) := by
      have hpow : (2 * exp (-a) / sqrt (m : ℝ)) ^ m =
          ∏ _i : Fin m, (2 * exp (-a) / sqrt (m : ℝ)) := by
        rw [prod_const, card_univ, card_fin]
      rw [hpow, Real.exp_sum, ← prod_mul_distrib]
      refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
      dsimp [Llo]
      have hw : W.w i ((ρ + u₀ + u) / 2) - a ≤ W.w i ((ρ + u₀ + u) / 2 - 1) := by
        have hm1 := wSub_le (W.smooth i) (hwa i)
          (by linarith : (ρ + u₀ + u) / 2 - 1 ≤ (ρ + u₀ + u) / 2)
        linarith
      calc 2 * exp (-a) / sqrt (m : ℝ) * exp (W.w i ((ρ + u₀ + u) / 2))
          = 2 * (exp (W.w i ((ρ + u₀ + u) / 2) - a) / sqrt (m : ℝ)) := by
            rw [sub_eq_add_neg, exp_add]; ring
        _ ≤ 2 * (exp (W.w i ((ρ + u₀ + u) / 2 - 1)) / sqrt (m : ℝ)) :=
            mul_le_l (div_le_r (exp_le_exp.mpr hw) hsqrt_pos.le) zero_le_two
    have hspl : exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u)) =
        exp (∑ i : Fin m, W.w i ((ρ + u₀ + u) / 2)) * exp (-∑ i : Fin m, W.w i u) := by
      rw [← exp_add, ← sub_eq_add_neg, ← sum_sub_distrib]
    rw [hspl, ← mul_assoc]; exact mul_le_r hprod_le (exp_pos _).le
  · -- Upper fibered box containing `Metric.ball x ρ`.
    let Lhi : Fin m → ℝ → ℝ := fun i u => layerConst b * exp (W.w i ((ρ + u₀ + u) / 2))
    have hL_nn : ∀ i u, 0 ≤ Lhi i u := fun _ _ => mul_nonneg (lC_pos hb).le (exp_pos _).le
    have hL_cont : ∀ i, Continuous (Lhi i) := fun i =>
      continuous_const.mul (continuous_exp.comp ((W.smooth i).continuous.comp
        (((continuous_const.add continuous_const).add continuous_id).div_const 2)))
    have hsub : Metric.ball x ρ ⊆ {q : WarpedSpace W | q.coords.ofLp 0 ∈ Icc (u₀ - ρ) (u₀ + ρ) ∧
        ∀ i : Fin m, |q.coords.ofLp i.succ - v₀ i| ≤ Lhi i (q.coords.ofLp 0)} := by
      intro q hq
      have hd : dist x q < ρ := mem_ball'.mp hq
      have hd0 : |q.coords.ofLp 0 - u₀| ≤ ρ := (wCoord0_le W x q).trans hd.le
      refine ⟨⟨by linarith [(abs_le.mp hd0).1], by linarith [(abs_le.mp hd0).2]⟩, fun i => ?_⟩
      have hle := wCoord_le W hb hwb x q i
      have harg : (dist x q + u₀ + q.coords.ofLp 0) / 2 ≤ (ρ + u₀ + q.coords.ofLp 0) / 2 := by
        linarith
      have hwmono : W.w i ((dist x q + u₀ + q.coords.ofLp 0) / 2) ≤
          W.w i ((ρ + u₀ + q.coords.ofLp 0) / 2) := by
        have hm1 := wSub_ge (W.smooth i) (hwb i) harg
        linarith [mul_nonneg hb.le (sub_nonneg.mpr harg)]
      exact hle.trans (mul_le_l (exp_le_exp.mpr hwmono) (lC_pos hb).le)
    have hmeas_le := measure_mono (μ := warpedVolume W) hsub
    rw [wVol_box W v₀ hL_nn hL_cont] at hmeas_le
    have hid : ∀ u : ℝ, (∏ i : Fin m, (2 * Lhi i u)) * exp (-∑ i : Fin m, W.w i u) =
        (2 * layerConst b) ^ m *
          exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u)) := fun u => by
      have hp : ∏ i : Fin m, (2 * Lhi i u) =
          (2 * layerConst b) ^ m * exp (∑ i : Fin m, W.w i ((ρ + u₀ + u) / 2)) := by
        dsimp [Lhi]
        simp_rw [← mul_assoc]
        rw [prod_mul_distrib, prod_const, card_univ, card_fin, Real.exp_sum]
      rw [hp, mul_assoc, ← exp_add, ← sub_eq_add_neg, ← sum_sub_distrib]
    simp_rw [hid, integral_const_mul] at hmeas_le
    have hnn : 0 ≤ (2 * layerConst b) ^ m * ∫ u in Icc (u₀ - ρ) (u₀ + ρ),
        exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u)) :=
      mul_nonneg (pow_nonneg (mul_nonneg zero_le_two (lC_pos hb).le) m)
        (setIntegral_nonneg measurableSet_Icc fun _ _ => (exp_pos _).le)
    exact (toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq (toReal_ofReal hnn)

end WarpedManifold

/-! ### Section 4: Sharp `1/4`-pinching dichotomy and finitely generated counterexamples -/

/-- Isotropic warping data `w_i = ψ` (`i : Fin m`) on `ℝ × ℝ^m`. -/
def isotropicWarping (m : ℕ) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) : WarpingData m where
  w _ := ψ
  smooth _ := hψ

/-- Positive `1/4`-pinching theorem for horospherical lattices (`n = m + 1 ≥ 2`). -/
theorem orbitalVolume_quasiDecreasing_of_quarterPinched {m : ℕ} (hm : 0 < m)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {b a : ℝ}
    (hb : 0 < b) (hba : a ≤ 2 * b)
    (hlo : ∀ u : ℝ, b ≤ deriv ψ u) (hhi : ∀ u : ℝ, deriv ψ u ≤ a)
    (x : WarpedSpace (isotropicWarping m ψ hψ)) :
    IsOrbitalVolumeQuasiDecreasing (warpedVolume (isotropicWarping m ψ hψ))
      (warpedLatticeSubgroup (isotropicWarping m ψ hψ)) x := by
  let W := isotropicWarping m ψ hψ
  have ha : 0 < a := lt_of_lt_of_le hb (hlo 0 |>.trans (hhi 0))
  have hwb : ∀ (i : Fin m) (u : ℝ), b ≤ deriv (W.w i) u := fun _ u => hlo u
  have hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ a := fun _ u => hhi u
  let u₀ : ℝ := x.coords.ofLp 0
  let ρ₀ : ℝ := max 6 (2 * (max (-ψ 0) 0 / b + max (-u₀) 0 + 1))
  have hρ₀ : 0 ≤ ρ₀ := le_trans (by norm_num) (le_max_left _ _)
  have hψ_nn : ∀ {ρ : ℝ}, ρ₀ ≤ ρ → 0 ≤ ψ (u₀ + ρ / 2) := fun {ρ} hρ => by
    have h2 : 2 * (max (-ψ 0) 0 / b + max (-u₀) 0 + 1) ≤ ρ := (le_max_right _ _).trans hρ
    have hnu : -u₀ ≤ max (-u₀) 0 := le_max_left _ _
    have hdiv_nn : 0 ≤ max (-ψ 0) 0 / b := div_nonneg (le_max_right _ _) hb.le
    have harg : max (-ψ 0) 0 / b ≤ u₀ + ρ / 2 := by linarith
    have harg_nn : 0 ≤ u₀ + ρ / 2 := hdiv_nn.trans harg
    have hmv := wSub_ge hψ hlo harg_nn
    have hbm : max (-ψ 0) 0 ≤ b * (u₀ + ρ / 2) := by
      calc max (-ψ 0) 0 = b * (max (-ψ 0) 0 / b) := (mul_div_cancel₀ _ hb.ne').symm
        _ ≤ b * (u₀ + ρ / 2) := mul_le_l harg hb.le
    have hnψ : -ψ 0 ≤ max (-ψ 0) 0 := le_max_left _ _
    linarith
  let cN : ℝ := (exp (-a / 2) / sqrt (m : ℝ)) ^ m
  let CN : ℝ := (2 * layerConst b + 1) ^ m
  let cV : ℝ := (2 * exp (-a) / sqrt (m : ℝ)) ^ m
  let CV : ℝ := (2 * layerConst b) ^ m
  let Kbd : ℝ := 1 + 4 * exp (5 * (m : ℝ) * a)
  have hcN : 0 < cN := by positivity
  have hCN : 0 < CN := by have := lC_pos hb; positivity
  have hcV : 0 < cV := by positivity
  have hCV : 0 < CV := by have := lC_pos hb; positivity
  have hKbd : 0 < Kbd := by positivity
  refine ⟨ρ₀, hρ₀, (CN / cN) * (CV * Kbd / cV), by positivity, ?_⟩
  intro ρ₁ ρ₂ _ hρ₁ hρ₁₂
  have hρ₁6 : 6 ≤ ρ₁ := (le_max_left _ _).trans hρ₁
  have hρ₂6 : 6 ≤ ρ₂ := hρ₁6.trans hρ₁₂
  let Δ : ℝ := ρ₂ - ρ₁
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hρ₁₂
  have hN1 := (wLat_bds W hm hb hwb hwa x (by linarith : 2 ≤ ρ₁)).1
  have hN2 := (wLat_bds W hm hb hwb hwa x (by linarith : 2 ≤ ρ₂)).2
  have hNst : (orbitalCount (warpedLatticeSubgroup W) x ρ₂ : ℝ) ≤
      (CN / cN) * exp ((m : ℝ) * a * Δ / 2) *
        (orbitalCount (warpedLatticeSubgroup W) x ρ₁ : ℝ) := by
    have h1le : 1 ≤ exp (ψ (u₀ + ρ₂ / 2)) := one_le_exp (hψ_nn (hρ₁.trans hρ₁₂))
    have hprod : ∏ _i : Fin m, (2 * layerConst b * exp (ψ (u₀ + ρ₂ / 2)) + 1) ≤
        CN * exp ((m : ℝ) * ψ (u₀ + ρ₂ / 2)) := by
      have hfac : 2 * layerConst b * exp (ψ (u₀ + ρ₂ / 2)) + 1 ≤
          (2 * layerConst b + 1) * exp (ψ (u₀ + ρ₂ / 2)) := by linarith
      calc ∏ _i : Fin m, (2 * layerConst b * exp (ψ (u₀ + ρ₂ / 2)) + 1)
          ≤ ∏ _i : Fin m, ((2 * layerConst b + 1) * exp (ψ (u₀ + ρ₂ / 2))) :=
            prod_le_prod (fun _ _ => by have := lC_pos hb; positivity)
              (fun _ _ => hfac)
        _ = CN * (exp (ψ (u₀ + ρ₂ / 2))) ^ m := by
            rw [prod_mul_distrib, prod_const, prod_const, card_univ, card_fin]
        _ = CN * exp ((m : ℝ) * ψ (u₀ + ρ₂ / 2)) := by rw [← exp_nat_mul]
    have hinc : ψ (u₀ + ρ₂ / 2) ≤ ψ (u₀ + ρ₁ / 2) + a * (Δ / 2) := by
      have hmv := wSub_le hψ hhi (by linarith : u₀ + ρ₁ / 2 ≤ u₀ + ρ₂ / 2)
      have hd : (u₀ + ρ₂ / 2) - (u₀ + ρ₁ / 2) = Δ / 2 := by dsimp [Δ]; ring
      rw [hd] at hmv; linarith
    have hexp_inc : exp ((m : ℝ) * ψ (u₀ + ρ₂ / 2)) ≤
        exp ((m : ℝ) * a * Δ / 2) * exp ((m : ℝ) * ψ (u₀ + ρ₁ / 2)) := by
      rw [← exp_add]
      refine exp_le_exp.mpr ?_
      have hm1 := mul_le_l hinc (Nat.cast_nonneg m)
      linarith
    have hsum1 : exp (∑ i : Fin m, W.w i (u₀ + ρ₁ / 2)) = exp ((m : ℝ) * ψ (u₀ + ρ₁ / 2)) := by
      change exp (∑ _i : Fin m, ψ (u₀ + ρ₁ / 2)) = _
      rw [sum_const, card_univ, card_fin, nsmul_eq_mul]
    have hN1' : cN * exp ((m : ℝ) * ψ (u₀ + ρ₁ / 2)) ≤
        (orbitalCount (warpedLatticeSubgroup W) x ρ₁ : ℝ) := by
      rw [← hsum1]; exact hN1
    calc (orbitalCount (warpedLatticeSubgroup W) x ρ₂ : ℝ)
        ≤ CN * exp ((m : ℝ) * ψ (u₀ + ρ₂ / 2)) := hN2.trans hprod
      _ ≤ CN * (exp ((m : ℝ) * a * Δ / 2) * exp ((m : ℝ) * ψ (u₀ + ρ₁ / 2))) :=
          mul_le_l hexp_inc hCN.le
      _ = (CN / cN) * exp ((m : ℝ) * a * Δ / 2) *
            (cN * exp ((m : ℝ) * ψ (u₀ + ρ₁ / 2))) := by
          field_simp [hcN.ne']
      _ ≤ (CN / cN) * exp ((m : ℝ) * a * Δ / 2) *
            (orbitalCount (warpedLatticeSubgroup W) x ρ₁ : ℝ) :=
          mul_le_l hN1' (by positivity)
  let ker : ℝ → ℝ → ℝ := fun ρ u => exp ((m : ℝ) * (ψ ((ρ + u₀ + u) / 2) - ψ u))
  have hk_e : ∀ ρ u, exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u)) =
      ker ρ u := fun ρ u => by
    change exp (∑ _i : Fin m, (ψ ((ρ + u₀ + u) / 2) - ψ u)) = _
    rw [sum_const, card_univ, card_fin, nsmul_eq_mul]
  have hk_c : ∀ ρ, Continuous (ker ρ) := fun ρ => continuous_exp.comp (continuous_const.mul
      ((hψ.continuous.comp
        (((continuous_const.add continuous_const).add continuous_id).div_const 2)).sub
        hψ.continuous))
  have hk_l : ∀ {s u : ℝ}, |u - s| ≤ 3 →
      ker ρ₁ u ≤ exp (5 * (m : ℝ) * a) * ker ρ₁ s := fun {s u} hsu => by
    have hψ_lip : ∀ p q : ℝ, |ψ p - ψ q| ≤ a * |p - q| := fun p q => by
      rcases le_total p q with hpq | hqp
      · have h1 := wSub_le hψ hhi hpq
        have h2 := wSub_ge hψ hlo hpq
        have hnn : 0 ≤ ψ q - ψ p := by linarith [mul_nonneg hb.le (sub_nonneg.mpr hpq)]
        rw [abs_sub_comm, abs_of_nonneg hnn, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpq)]
        exact h1
      · have h1 := wSub_le hψ hhi hqp
        have h2 := wSub_ge hψ hlo hqp
        have hnn : 0 ≤ ψ p - ψ q := by linarith [mul_nonneg hb.le (sub_nonneg.mpr hqp)]
        rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hqp)]; exact h1
    have hd1 : |ψ ((ρ₁ + u₀ + u) / 2) - ψ ((ρ₁ + u₀ + s) / 2)| ≤ 2 * a := by
      have h := hψ_lip ((ρ₁ + u₀ + u) / 2) ((ρ₁ + u₀ + s) / 2)
      have he : |(ρ₁ + u₀ + u) / 2 - (ρ₁ + u₀ + s) / 2| = |u - s| / 2 := by
        rw [show (ρ₁ + u₀ + u) / 2 - (ρ₁ + u₀ + s) / 2 = (u - s) / 2 by ring,
          abs_div, abs_of_pos (zero_lt_two' ℝ)]
      rw [he] at h; nlinarith
    have hd2 : |ψ s - ψ u| ≤ 3 * a := by
      have h := hψ_lip s u
      rw [abs_sub_comm s u] at h; nlinarith
    have hdiff : ψ ((ρ₁ + u₀ + u) / 2) - ψ u ≤ (ψ ((ρ₁ + u₀ + s) / 2) - ψ s) + 5 * a := by
      linarith [(abs_le.mp hd1).2, (abs_le.mp hd2).2]
    dsimp only [ker]; rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have hm1 := mul_le_l hdiff (Nat.cast_nonneg m)
    linarith
  let I_in : ℝ := ∫ u in Icc (u₀ - ρ₁ + 2) (u₀ + ρ₁ - 2), ker ρ₁ u
  have hI_in_nn : 0 ≤ I_in := setIntegral_nonneg measurableSet_Icc fun _ _ => (exp_pos _).le
  have hcol : ∫ u in Icc (u₀ - ρ₁) (u₀ + ρ₁), ker ρ₁ u ≤ Kbd * I_in := by
    have hspl : ∫ u in Icc (u₀ - ρ₁) (u₀ + ρ₁), ker ρ₁ u =
        (∫ u in Icc (u₀ - ρ₁) (u₀ - ρ₁ + 2), ker ρ₁ u) + I_in +
          (∫ u in Icc (u₀ + ρ₁ - 2) (u₀ + ρ₁), ker ρ₁ u) := by
      have ha1 : u₀ - ρ₁ ≤ u₀ - ρ₁ + 2 := by linarith
      have ha2 : u₀ - ρ₁ + 2 ≤ u₀ + ρ₁ - 2 := by linarith
      have ha3 : u₀ + ρ₁ - 2 ≤ u₀ + ρ₁ := by linarith
      have ha0 : u₀ - ρ₁ ≤ u₀ + ρ₁ := by linarith
      dsimp only [I_in]
      simp only [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le ha1,
        ← intervalIntegral.integral_of_le ha2, ← intervalIntegral.integral_of_le ha3,
        ← intervalIntegral.integral_of_le ha0]
      rw [intervalIntegral.integral_add_adjacent_intervals
          ((hk_c ρ₁).intervalIntegrable _ _) ((hk_c ρ₁).intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          ((hk_c ρ₁).intervalIntegrable _ _) ((hk_c ρ₁).intervalIntegrable _ _)]
    have hside : ∀ p q r t : ℝ, q = p + 2 → t = r + 1 →
        (∀ u ∈ Icc p q, ∀ z ∈ Icc r t, |u - z| ≤ 3) →
        Icc r t ⊆ Icc (u₀ - ρ₁ + 2) (u₀ + ρ₁ - 2) →
        ∫ u in Icc p q, ker ρ₁ u ≤ 2 * exp (5 * (m : ℝ) * a) * I_in := by
      intro p q r t hpq hrt hd hs
      obtain ⟨sm, hsm, hmin⟩ := (isCompact_Icc (a := r) (b := t)).exists_isMinOn
        (nonempty_Icc.mpr (by linarith)) (hk_c ρ₁).continuousOn
      have hci : ∀ {u v : ℝ}, IntegrableOn (ker ρ₁) (Icc u v) volume :=
        (hk_c ρ₁).continuousOn.integrableOn_compact isCompact_Icc
      have hub : ∫ u in Icc p q, ker ρ₁ u ≤ 2 * (exp (5 * (m : ℝ) * a) * ker ρ₁ sm) :=
        (setIntegral_mono_on (μ := volume) hci
          (integrableOn_const (C := exp (5 * (m : ℝ) * a) * ker ρ₁ sm)
            (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun u hu => hk_l (hd u hu sm hsm)).trans_eq (by
            rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (by linarith), hpq]
            ring)
      have hlb : ker ρ₁ sm ≤ I_in := by
        have hc : ∫ _u in Icc r t, ker ρ₁ sm = ker ρ₁ sm := by
          rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le (by linarith), hrt]; ring
        refine (le_trans (le_of_eq hc.symm) (setIntegral_mono_on (μ := volume)
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) hci measurableSet_Icc
          fun _ hu => hmin hu)).trans (setIntegral_mono_set hci
          (Eventually.of_forall fun _ => (exp_pos _).le) hs.eventuallyLE)
      exact (by linarith : _ ≤ 2 * exp (5 * (m : ℝ) * a) * ker ρ₁ sm).trans
        (mul_le_l hlb (by positivity))
    have hleft := hside (u₀ - ρ₁) (u₀ - ρ₁ + 2) (u₀ - ρ₁ + 2) (u₀ - ρ₁ + 3) (by ring) (by ring)
      (fun u hu z hz => abs_le.mpr ⟨by linarith [hu.1, hz.2], by linarith [hu.2, hz.1]⟩)
      (Icc_subset_Icc le_rfl (by linarith))
    have hright := hside (u₀ + ρ₁ - 2) (u₀ + ρ₁) (u₀ + ρ₁ - 3) (u₀ + ρ₁ - 2) (by ring) (by ring)
      (fun u hu z hz => abs_le.mpr ⟨by linarith [hu.1, hz.2], by linarith [hu.2, hz.1]⟩)
      (Icc_subset_Icc (by linarith) le_rfl)
    rw [hspl]; dsimp only [Kbd]; linarith
  have hshf : exp ((m : ℝ) * b * Δ) * I_in ≤
      ∫ u in Icc (u₀ - ρ₂ + 2) (u₀ + ρ₂ - 2), ker ρ₂ u := by
    have hsub : Icc (u₀ - ρ₁ + 2 - Δ) (u₀ + ρ₁ - 2 - Δ) ⊆ Icc (u₀ - ρ₂ + 2) (u₀ + ρ₂ - 2) :=
      Icc_subset_Icc (by dsimp [Δ]; linarith) (by dsimp [Δ]; linarith)
    have h1 : ∫ u in Icc (u₀ - ρ₁ + 2 - Δ) (u₀ + ρ₁ - 2 - Δ), ker ρ₂ u ≤
        ∫ u in Icc (u₀ - ρ₂ + 2) (u₀ + ρ₂ - 2), ker ρ₂ u :=
      setIntegral_mono_set ((hk_c ρ₂).continuousOn.integrableOn_compact isCompact_Icc)
        (Eventually.of_forall fun _ => (exp_pos _).le) hsub.eventuallyLE
    have hchg : ∫ u in Icc (u₀ - ρ₁ + 2 - Δ) (u₀ + ρ₁ - 2 - Δ), ker ρ₂ u =
        ∫ s in Icc (u₀ - ρ₁ + 2) (u₀ + ρ₁ - 2), ker ρ₂ (s - Δ) := by
      have ha1 : u₀ - ρ₁ + 2 - Δ ≤ u₀ + ρ₁ - 2 - Δ := by linarith
      have ha2 : u₀ - ρ₁ + 2 ≤ u₀ + ρ₁ - 2 := by linarith
      simp only [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le ha1,
        ← intervalIntegral.integral_of_le ha2]
      exact (intervalIntegral.integral_comp_sub_right (ker ρ₂) Δ).symm
    have hpt : ∀ s : ℝ, exp ((m : ℝ) * b * Δ) * ker ρ₁ s ≤ ker ρ₂ (s - Δ) := fun s => by
      have harg : (ρ₂ + u₀ + (s - Δ)) / 2 = (ρ₁ + u₀ + s) / 2 := by dsimp [Δ]; ring
      have hmv := wSub_ge hψ hlo (by linarith : s - Δ ≤ s)
      have hsd : s - (s - Δ) = Δ := by ring
      rw [hsd] at hmv; dsimp only [ker]; rw [harg, ← exp_add]
      refine exp_le_exp.mpr ?_
      have hle : b * Δ + (ψ ((ρ₁ + u₀ + s) / 2) - ψ s) ≤
          ψ ((ρ₁ + u₀ + s) / 2) - ψ (s - Δ) := by linarith
      have hm1 := mul_le_l hle (Nat.cast_nonneg m)
      linarith
    rw [hchg] at h1
    refine le_trans ?_ h1
    dsimp only [I_in]; rw [← integral_const_mul]
    exact setIntegral_mono_on
      (((hk_c ρ₁).const_mul _).continuousOn.integrableOn_compact isCompact_Icc)
      ((hk_c ρ₂ |>.comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
        isCompact_Icc)
      measurableSet_Icc fun s _ => hpt s
  have hV1 := (wBall_bds W hm hb hwb hwa x (by linarith : 2 < ρ₁)).2
  have hV2 := (wBall_bds W hm hb hwb hwa x (by linarith : 2 < ρ₂)).1
  have hV1' : ballVolume (warpedVolume W) x ρ₁ ≤
      CV * ∫ u in Icc (u₀ - ρ₁) (u₀ + ρ₁), ker ρ₁ u := by
    simpa only [← hk_e] using hV1
  have hV2' : cV * ∫ u in Icc (u₀ - ρ₂ + 2) (u₀ + ρ₂ - 2), ker ρ₂ u ≤
      ballVolume (warpedVolume W) x ρ₂ := by
    simpa only [← hk_e] using hV2
  have hVst : exp ((m : ℝ) * b * Δ) * ballVolume (warpedVolume W) x ρ₁ ≤
      (CV * Kbd / cV) * ballVolume (warpedVolume W) x ρ₂ := by
    calc exp ((m : ℝ) * b * Δ) * ballVolume (warpedVolume W) x ρ₁
        ≤ exp ((m : ℝ) * b * Δ) * (CV * (Kbd * I_in)) :=
          mul_le_l (hV1'.trans (mul_le_l hcol hCV.le)) (exp_pos _).le
      _ = (CV * Kbd / cV) * (cV * (exp ((m : ℝ) * b * Δ) * I_in)) := by
          field_simp [hcV.ne']
      _ ≤ (CV * Kbd / cV) * ballVolume (warpedVolume W) x ρ₂ :=
          mul_le_l ((mul_le_l hshf hcV.le).trans hV2')
            (by positivity)
  have hV1_pos := (wVol_bpos W x (by linarith : 0 < ρ₁)).1
  have hV2_pos := (wVol_bpos W x (by linarith : 0 < ρ₂)).1
  have hele : exp ((m : ℝ) * a * Δ / 2) ≤ exp ((m : ℝ) * b * Δ) :=
    exp_le_exp.mpr (by
      have h1 : a * Δ ≤ (2 * b) * Δ := mul_le_r hba hΔ
      have h2 := mul_le_l h1 (Nat.cast_nonneg m)
      linarith)
  change orbitalVolumeRatio (warpedVolume W) (warpedLatticeSubgroup W) x ρ₂ ≤
    CN / cN * (CV * Kbd / cV) * orbitalVolumeRatio (warpedVolume W) (warpedLatticeSubgroup W) x ρ₁
  unfold orbitalVolumeRatio
  rw [div_le_iff₀ hV2_pos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hV1_pos]
  calc (orbitalCount (warpedLatticeSubgroup W) x ρ₂ : ℝ) * ballVolume (warpedVolume W) x ρ₁
      ≤ ((CN / cN) * exp ((m : ℝ) * a * Δ / 2) *
          (orbitalCount (warpedLatticeSubgroup W) x ρ₁ : ℝ)) *
          ballVolume (warpedVolume W) x ρ₁ :=
        mul_le_r hNst hV1_pos.le
    _ ≤ ((CN / cN) * exp ((m : ℝ) * b * Δ) *
          (orbitalCount (warpedLatticeSubgroup W) x ρ₁ : ℝ)) *
          ballVolume (warpedVolume W) x ρ₁ :=
        mul_le_r (mul_le_r
            (mul_le_l hele (by positivity)) (Nat.cast_nonneg _))
          hV1_pos.le
    _ = (CN / cN) * (orbitalCount (warpedLatticeSubgroup W) x ρ₁ : ℝ) *
          (exp ((m : ℝ) * b * Δ) * ballVolume (warpedVolume W) x ρ₁) := by ring
    _ ≤ (CN / cN) * (orbitalCount (warpedLatticeSubgroup W) x ρ₁ : ℝ) *
          ((CV * Kbd / cV) * ballVolume (warpedVolume W) x ρ₂) :=
        mul_le_l hVst (by positivity)
    _ = (CN / cN) * (CV * Kbd / cV) * (orbitalCount (warpedLatticeSubgroup W) x ρ₁ : ℝ) *
          ballVolume (warpedVolume W) x ρ₂ := by ring

/-! #### Unified smooth multi-scale pinched warping profile via `Real.smoothTransition` -/
private lemma exists_smoothTransition_deriv_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ,
      0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ M := by
  have hct : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨tm, _, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hct.continuousOn
  refine ⟨max 1 (deriv Real.smoothTransition tm), le_max_left _ _, fun t => ?_⟩
  have hnn : 0 ≤ deriv Real.smoothTransition t := Real.smoothTransition.monotone.deriv_nonneg
  refine ⟨hnn, ?_⟩
  by_cases ht0 : t < 0
  · have hzero : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [hzero.deriv_eq, deriv_const]; exact le_trans zero_le_one (le_max_left _ _)
  · by_cases ht1 : 1 < t
    · have hone : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs =>
          Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [hone.deriv_eq, deriv_const]; exact le_trans zero_le_one (le_max_left _ _)
    · exact (hmax ⟨le_of_not_gt ht0, le_of_not_gt ht1⟩).trans (le_max_right _ _)
private noncomputable def msSlopeBound : ℝ := Classical.choose exists_smoothTransition_deriv_bound
private lemma msSlopeBound_ge_one : 1 ≤ msSlopeBound :=
  (Classical.choose_spec exists_smoothTransition_deriv_bound).1
private lemma smoothTransition_deriv_bounds (t : ℝ) :
    0 ≤ deriv Real.smoothTransition t ∧ deriv Real.smoothTransition t ≤ msSlopeBound :=
  (Classical.choose_spec exists_smoothTransition_deriv_bound).2 t
private structure MSParams where
  a : ℝ
  L : ℝ
  η : ℝ
  ha : 1 < a
  hL : 0 < L
  hη0 : 0 < η
  hη1 : η ≤ 1 / 2

namespace MSParams
private noncomputable def T (P : MSParams) : ℝ := (P.a - 1) * msSlopeBound / P.η
private noncomputable def c0 (P : MSParams) : ℝ := 1 / sqrt (1 - P.η)
private lemma T_pos (P : MSParams) : 0 < P.T := by
  have := sub_pos.mpr P.ha; have := P.hη0; have := msSlopeBound_ge_one
  unfold T; positivity
private lemma c0_sq (P : MSParams) : P.c0 ^ 2 = 1 / (1 - P.η) := by
  unfold c0
  rw [div_pow, one_pow, sq_sqrt (by linarith [P.hη1])]
private lemma one_le_c0 (P : MSParams) : 1 ≤ P.c0 := by
  unfold c0
  rw [one_le_div (sqrt_pos.mpr (by linarith [P.hη1]))]
  exact Real.sqrt_le_one.mpr (by linarith [P.hη0])
private lemma c0_le_sq (P : MSParams) : P.c0 ≤ P.c0 ^ 2 := by nlinarith [P.one_le_c0]
private noncomputable def R (P : MSParams) : ℕ → ℝ
  | 0 => max 100 (20 * P.T)
  | k + 1 => 20 * P.a * ((1 + P.L) * R P k + 2 * P.T)
private noncomputable def x0 (P : MSParams) (k : ℕ) : ℝ := P.R k
private noncomputable def x1 (P : MSParams) (k : ℕ) : ℝ := P.R k + P.T
private noncomputable def x2 (P : MSParams) (k : ℕ) : ℝ := (1 + P.L) * P.R k + P.T
private noncomputable def x3 (P : MSParams) (k : ℕ) : ℝ := (1 + P.L) * P.R k + 2 * P.T
private lemma R_pos (P : MSParams) : ∀ k : ℕ, 100 ≤ P.R k
  | 0 => le_max_left _ _
  | k + 1 => by
    have hk := R_pos P k
    have hT := P.T_pos
    have hL := P.hL
    have ha := P.ha
    have h1 : P.R k ≤ (1 + P.L) * P.R k + 2 * P.T := by nlinarith
    have h2 : 20 * P.R k ≤ 20 * P.a * ((1 + P.L) * P.R k + 2 * P.T) := by nlinarith
    change 100 ≤ 20 * P.a * ((1 + P.L) * P.R k + 2 * P.T); linarith
private lemma R_ge_pow (P : MSParams) : ∀ k : ℕ, 100 * (20 : ℝ) ^ k ≤ P.R k
  | 0 => by simpa using P.R_pos 0
  | k + 1 => by
    have hk := R_ge_pow P k
    have hRp : 0 < P.R k := lt_of_lt_of_le (by norm_num) (P.R_pos k)
    have h1 : P.R k ≤ (1 + P.L) * P.R k + 2 * P.T := by nlinarith [P.hL, P.T_pos]
    change 100 * (20 : ℝ) ^ (k + 1) ≤ 20 * P.a * ((1 + P.L) * P.R k + 2 * P.T); rw [pow_succ]
    nlinarith [P.ha]
private lemma R_tendsto (P : MSParams) : Tendsto P.R atTop atTop := tendsto_atTop_mono P.R_ge_pow
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 20)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 100))
private lemma stage_order (P : MSParams) (k : ℕ) :
    P.x0 k < P.x1 k ∧ P.x1 k < P.x2 k ∧ P.x2 k < P.x3 k ∧
      20 * P.a * P.x3 k = P.x0 (k + 1) ∧ P.x3 k < P.x0 (k + 1) := by
  have hR := P.R_pos k
  have hT := P.T_pos
  have hL := P.hL
  have ha := P.ha
  refine ⟨by dsimp [x0, x1]; linarith, by dsimp [x1, x2]; nlinarith,
    by dsimp [x2, x3]; linarith, rfl, ?_⟩
  have hx3 : 0 < P.x3 k := by dsimp [x3]; nlinarith
  change P.x3 k < 20 * P.a * P.x3 k; nlinarith
private lemma x0_strictMono (P : MSParams) : StrictMono P.x0 := strictMono_nat_of_lt_succ fun k =>
    ((P.stage_order k).1.trans (P.stage_order k).2.1).trans
      ((P.stage_order k).2.2.1.trans (P.stage_order k).2.2.2.2)
private lemma R_zero_ge_T (P : MSParams) : 20 * P.T ≤ P.R 0 := le_max_right _ _
private noncomputable def bump (P : MSParams) (k : ℕ) (u : ℝ) : ℝ :=
  (P.a - 1) * Real.smoothTransition ((u - P.x0 k) / P.T) *
    Real.smoothTransition ((P.x3 k - u) / P.T)
private lemma bump_contDiff (P : MSParams) (k : ℕ) : ContDiff ℝ ∞ (P.bump k) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const P.T))).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const P.T))
private lemma bump_zero_of_le (P : MSParams) (k : ℕ) {u : ℝ} (hu : u ≤ P.x0 k) :
    P.bump k u = 0 := by
  unfold bump
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) P.T_pos.le)]
  ring
private lemma bump_zero_of_ge (P : MSParams) (k : ℕ) {u : ℝ} (hu : P.x3 k ≤ u) :
    P.bump k u = 0 := by
  unfold bump
  have hz : Real.smoothTransition ((P.x3 k - u) / P.T) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) P.T_pos.le)
  rw [hz, mul_zero]
private lemma bump_eq_on_plateau (P : MSParams) (k : ℕ) {u : ℝ} (h1 : P.x1 k ≤ u)
    (h2 : u ≤ P.x2 k) :
    P.bump k u = P.a - 1 := by
  have hT := P.T_pos
  unfold bump
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hT).mpr (by dsimp [x0, x1] at *; linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hT).mpr (by dsimp [x2, x3] at *; linarith))]
  ring
private lemma bump_bounds (P : MSParams) (k : ℕ) (u : ℝ) :
    0 ≤ P.bump k u ∧ P.bump k u ≤ P.a - 1 := by
  have ha : 0 ≤ P.a - 1 := (sub_pos.mpr P.ha).le
  have hs1 := Real.smoothTransition.nonneg ((u - P.x0 k) / P.T)
  have hs2 := Real.smoothTransition.nonneg ((P.x3 k - u) / P.T)
  have hl1 := Real.smoothTransition.le_one ((u - P.x0 k) / P.T)
  have hl2 := Real.smoothTransition.le_one ((P.x3 k - u) / P.T)
  refine ⟨by unfold bump; positivity, ?_⟩
  unfold bump
  have hprod : Real.smoothTransition ((u - P.x0 k) / P.T) *
      Real.smoothTransition ((P.x3 k - u) / P.T) ≤ 1 :=
    mul_le_one₀ hl1 hs2 hl2
  calc (P.a - 1) * Real.smoothTransition ((u - P.x0 k) / P.T) *
          Real.smoothTransition ((P.x3 k - u) / P.T)
      = (P.a - 1) * (Real.smoothTransition ((u - P.x0 k) / P.T) *
          Real.smoothTransition ((P.x3 k - u) / P.T)) := mul_assoc _ _ _
    _ ≤ (P.a - 1) * 1 := mul_le_l hprod ha
    _ = P.a - 1 := mul_one _
private lemma bump_abs_deriv_le (P : MSParams) (k : ℕ) (u : ℝ) : |deriv (P.bump k) u| ≤ P.η := by
  have hT := P.T_pos
  have hord := P.stage_order k
  have ha : 0 < P.a - 1 := sub_pos.mpr P.ha
  have hratio : (P.a - 1) * msSlopeBound / P.T = P.η := by
    unfold T
    have hM : 0 < msSlopeBound := lt_of_lt_of_le zero_lt_one msSlopeBound_ge_one
    have hη := P.hη0
    field_simp [ha.ne', hM.ne', hη.ne']
  by_cases hu : u < P.x2 k
  · -- Near `u`, the second factor is identically `1`.
    have heq : P.bump k =ᶠ[𝓝 u] fun s => (P.a - 1) * Real.smoothTransition ((s - P.x0 k) / P.T) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun s hs => by
        unfold bump
        have hlt_s : s < P.x2 k := hs
        have h2s : Real.smoothTransition ((P.x3 k - s) / P.T) = 1 :=
          Real.smoothTransition.one_of_one_le
            ((one_le_div hT).mpr (by dsimp [x2, x3] at hlt_s ⊢; linarith))
        rw [h2s, mul_one]
    have hhd : HasDerivAt (fun s => (P.a - 1) * Real.smoothTransition ((s - P.x0 k) / P.T))
        ((P.a - 1) * (deriv Real.smoothTransition ((u - P.x0 k) / P.T) * (1 / P.T))) u := by
      have h1 : HasDerivAt (fun s => (s - P.x0 k) / P.T) (1 / P.T) u :=
        ((hasDerivAt_id u).sub_const (P.x0 k)).div_const P.T
      have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        ((u - P.x0 k) / P.T) |>.hasDerivAt
      exact (h2.comp u h1).const_mul (P.a - 1)
    rw [heq.deriv_eq, hhd.deriv]
    have hdb := smoothTransition_deriv_bounds ((u - P.x0 k) / P.T)
    rw [abs_of_nonneg (mul_nonneg ha.le (mul_nonneg hdb.1 (by positivity))), ← hratio]
    calc (P.a - 1) * (deriv Real.smoothTransition ((u - P.x0 k) / P.T) * (1 / P.T))
        = (P.a - 1) * deriv Real.smoothTransition ((u - P.x0 k) / P.T) / P.T := by ring
      _ ≤ (P.a - 1) * msSlopeBound / P.T :=
          div_le_r (mul_le_l hdb.2 ha.le) hT.le
  · -- Here `P.x1 k < P.x2 k ≤ u`, so near `u` the first factor is identically `1`.
    have hu' : P.x1 k < u := lt_of_lt_of_le hord.2.1 (le_of_not_gt hu)
    have heq : P.bump k =ᶠ[𝓝 u] fun s => (P.a - 1) * Real.smoothTransition ((P.x3 k - s) / P.T) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hu') fun s hs => by
        unfold bump
        have hgt_s : P.x1 k < s := hs
        have h1s : Real.smoothTransition ((s - P.x0 k) / P.T) = 1 :=
          Real.smoothTransition.one_of_one_le
            ((one_le_div hT).mpr (by dsimp [x0, x1] at hgt_s ⊢; linarith))
        rw [h1s, mul_one]
    have hhd : HasDerivAt (fun s => (P.a - 1) * Real.smoothTransition ((P.x3 k - s) / P.T))
        ((P.a - 1) * (deriv Real.smoothTransition ((P.x3 k - u) / P.T) * (-1 / P.T))) u := by
      have h1 : HasDerivAt (fun s => (P.x3 k - s) / P.T) (-1 / P.T) u := by
        have h0 := ((hasDerivAt_const u (P.x3 k)).sub (hasDerivAt_id u)).div_const P.T
        exact h0.congr_deriv (by ring)
      have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        ((P.x3 k - u) / P.T) |>.hasDerivAt
      exact (h2.comp u h1).const_mul (P.a - 1)
    rw [heq.deriv_eq, hhd.deriv]
    have hdb := smoothTransition_deriv_bounds ((P.x3 k - u) / P.T)
    have hval : |(P.a - 1) * (deriv Real.smoothTransition ((P.x3 k - u) / P.T) * (-1 / P.T))| =
        (P.a - 1) * deriv Real.smoothTransition ((P.x3 k - u) / P.T) / P.T := by
      rw [show (P.a - 1) * (deriv Real.smoothTransition ((P.x3 k - u) / P.T) * (-1 / P.T)) =
        -((P.a - 1) * deriv Real.smoothTransition ((P.x3 k - u) / P.T) / P.T) by ring,
        abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg ha.le hdb.1) hT.le)]
    rw [hval, ← hratio]; exact div_le_r (mul_le_l hdb.2 ha.le) hT.le
private noncomputable def Phi (P : MSParams) (u : ℝ) : ℝ := 1 + ∑' k : ℕ, P.bump k u
private lemma Phi_eq_sum_of_le (P : MSParams) (K : ℕ) {u : ℝ} (hu : u ≤ P.x0 K) :
    P.Phi u = 1 + ∑ k ∈ Finset.range K, P.bump k u := by
  unfold Phi
  congr 1
  refine tsum_eq_sum fun k hk => P.bump_zero_of_le k ?_
  have hge : K ≤ k := not_lt.mp (mem_range.not.mp hk)
  exact hu.trans (P.x0_strictMono.monotone hge)
private lemma Phi_eq_one_plus_bump (P : MSParams) (k : ℕ) {u : ℝ}
    (h1 : (if k = 0 then u ≤ P.x0 1 else P.x3 (k - 1) ≤ u ∧ u ≤ P.x0 (k + 1))) :
    P.Phi u = 1 + P.bump k u := by
  have hu_hi : u ≤ P.x0 (k + 1) := by
    by_cases hk : k = 0
    · subst hk; simpa using h1
    · simp only [hk, ↓reduceIte] at h1; exact h1.2
  rw [P.Phi_eq_sum_of_le (k + 1) hu_hi]
  congr 1
  refine sum_eq_single k (fun j hj hjk => ?_)
    (fun hk => (hk (mem_range.mpr (Nat.lt_succ_self k))).elim)
  have hlt : j < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hj)) hjk
  have hk_ne : k ≠ 0 := by omega
  simp only [hk_ne, ↓reduceIte] at h1
  have hjle : P.x3 j ≤ P.x3 (k - 1) := by
    have hle : j ≤ k - 1 := by omega
    rcases eq_or_lt_of_le hle with rfl | hlt'
    · exact le_rfl
    · have h1' : j + 1 ≤ k - 1 := hlt'
      exact (P.stage_order j).2.2.2.2.le.trans ((P.x0_strictMono.monotone h1').trans
          (((P.stage_order (k - 1)).1.trans (P.stage_order (k - 1)).2.1).trans
            (P.stage_order (k - 1)).2.2.1).le)
  exact P.bump_zero_of_ge j (hjle.trans h1.1)
private lemma Phi_contDiff (P : MSParams) : ContDiff ℝ ∞ P.Phi := by
  rw [contDiff_iff_contDiffAt]
  intro u
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp P.R_tendsto (u + 1)).exists
  have hlt : u < P.x0 K := by change u < P.R K; linarith
  have heq : P.Phi =ᶠ[𝓝 u] fun s => 1 + ∑ k ∈ Finset.range K, P.bump k s :=
    Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => P.Phi_eq_sum_of_le K hs.le
  have hsum : ContDiff ℝ ∞ (fun s => 1 + ∑ k ∈ Finset.range K, P.bump k s) :=
    contDiff_const.add (ContDiff.sum fun k _ => P.bump_contDiff k)
  exact hsum.contDiffAt.congr_of_eventuallyEq heq
private lemma Phi_of_le_x0_zero (P : MSParams) {u : ℝ} (hu : u ≤ P.x0 0) : P.Phi u = 1 := by
  simpa using P.Phi_eq_sum_of_le 0 hu
private lemma Phi_eq_one_between (P : MSParams) (k : ℕ) {u : ℝ} (h1 : P.x3 k ≤ u)
    (h2 : u ≤ P.x0 (k + 1)) :
    P.Phi u = 1 := by
  rw [P.Phi_eq_one_plus_bump k (by
    by_cases hk : k = 0
    · subst hk; simpa using h2
    · simp only [hk, ↓reduceIte]
      have hprev : P.x3 (k - 1) ≤ P.x3 k := by
        have hs : k - 1 + 1 = k := by omega
        have ho := P.stage_order (k - 1)
        have ho' := P.stage_order k
        rw [hs] at ho; linarith [ho.2.2.2.2, ho'.1, ho'.2.1, ho'.2.2.1]
      exact ⟨hprev.trans h1, h2⟩), P.bump_zero_of_ge k h1, add_zero]
private lemma Phi_eq_a_on_plateau (P : MSParams) (k : ℕ) {u : ℝ} (h1 : P.x1 k ≤ u)
    (h2 : u ≤ P.x2 k) :
    P.Phi u = P.a := by
  have ho := P.stage_order k
  rw [P.Phi_eq_one_plus_bump k (by
    by_cases hk : k = 0
    · subst hk; simp; linarith [ho.2.2.1, ho.2.2.2.2]
    · simp only [hk, ↓reduceIte]
      have hs : k - 1 + 1 = k := by omega
      have hop := P.stage_order (k - 1)
      rw [hs] at hop
      exact ⟨by linarith [hop.2.2.2.2, ho.1], by linarith [ho.2.2.1, ho.2.2.2.2]⟩),
    P.bump_eq_on_plateau k h1 h2]
  ring
private lemma Phi_local_single (P : MSParams) (u : ℝ) :
    ∃ k : ℕ, P.Phi =ᶠ[𝓝 u] fun s => 1 + P.bump k s := by
  by_cases h0 : u < P.x0 1
  · refine ⟨0, Filter.eventually_of_mem (Iio_mem_nhds h0) fun s hs => ?_⟩
    exact P.Phi_eq_one_plus_bump 0 (by simpa using hs.le)
  · obtain ⟨K, hK⟩ := (tendsto_atTop.mp P.R_tendsto (u + 1)).exists
    have hex : ∃ k : ℕ, u < P.x0 (k + 1) :=
      ⟨K, lt_of_lt_of_le (by change u < P.R K; linarith) (P.x0_strictMono (Nat.lt_succ_self K)).le⟩
    let k : ℕ := Nat.find hex
    have hk_hi : u < P.x0 (k + 1) := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz] at hk_hi; exact h0 hk_hi
    have hk_lo : P.x0 k ≤ u := le_of_not_gt fun hlt => by
      have hmin : ¬ u < P.x0 (k - 1 + 1) := Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)
      rw [Nat.sub_add_cancel hk_pos] at hmin
      exact hmin hlt
    have hprev : P.x3 (k - 1) < P.x0 k := by
      have ho := (P.stage_order (k - 1)).2.2.2.2
      rwa [Nat.sub_add_cancel hk_pos] at ho
    have hk_ne : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
    refine ⟨k, Filter.eventually_of_mem (Ioo_mem_nhds (lt_of_lt_of_le hprev hk_lo) hk_hi)
      fun s hs => P.Phi_eq_one_plus_bump k (by simp [hk_ne, hs.1.le, hs.2.le])⟩
private lemma Phi_bounds (P : MSParams) (u : ℝ) : 1 ≤ P.Phi u ∧ P.Phi u ≤ P.a := by
  obtain ⟨k, hk⟩ := P.Phi_local_single u
  have hb := P.bump_bounds k u
  rw [hk.self_of_nhds]
  exact ⟨by linarith, by linarith⟩
private lemma Phi_abs_deriv_le (P : MSParams) (u : ℝ) : |deriv P.Phi u| ≤ P.η := by
  obtain ⟨k, hk⟩ := P.Phi_local_single u
  have hd : deriv (fun s => 1 + P.bump k s) u = deriv (P.bump k) u :=
    (((P.bump_contDiff k).differentiable (by simp) u).hasDerivAt.const_add 1).deriv
  rw [hk.deriv_eq, hd]; exact P.bump_abs_deriv_le k u
private noncomputable def Psi (P : MSParams) (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, P.Phi t
private noncomputable def psi (P : MSParams) (u : ℝ) : ℝ := P.c0 * P.Psi u
private lemma Psi_hasDerivAt (P : MSParams) (u : ℝ) : HasDerivAt P.Psi (P.Phi u) u :=
  intervalIntegral.integral_hasDerivAt_right (P.Phi_contDiff.continuous.intervalIntegrable 0 u)
    (P.Phi_contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
    P.Phi_contDiff.continuous.continuousAt
private lemma Psi_deriv (P : MSParams) : deriv P.Psi = P.Phi :=
  funext fun u => (P.Psi_hasDerivAt u).deriv
private lemma Psi_contDiff (P : MSParams) : ContDiff ℝ ∞ P.Psi := by
  have hdiff : Differentiable ℝ P.Psi := fun u => (P.Psi_hasDerivAt u).differentiableAt
  refine contDiff_infty.mpr fun n => ?_
  induction n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n _ =>
    exact (contDiff_succ_iff_deriv (n := (n : ℕ∞))).mpr
      ⟨hdiff, by simp, P.Psi_deriv.symm ▸ P.Phi_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)⟩
private lemma psi_contDiff (P : MSParams) : ContDiff ℝ ∞ P.psi := contDiff_const.mul P.Psi_contDiff
private lemma psi_deriv (P : MSParams) (u : ℝ) : deriv P.psi u = P.c0 * P.Phi u :=
  ((P.Psi_hasDerivAt u).const_mul P.c0).deriv
private lemma psi_db (P : MSParams) (u : ℝ) :
    P.c0 ≤ deriv P.psi u ∧ deriv P.psi u ≤ P.c0 * P.a := by
  rw [P.psi_deriv]
  have hc0 : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  exact ⟨by nlinarith [(P.Phi_bounds u).1], by nlinarith [(P.Phi_bounds u).2]⟩
private lemma psi_rc (P : MSParams) (u : ℝ) :
    -(P.a ^ 2 + P.η) / (1 - P.η) ≤ deriv (deriv P.psi) u - deriv P.psi u ^ 2 ∧
      deriv (deriv P.psi) u - deriv P.psi u ^ 2 ≤ -1 := by
  have hd : deriv P.psi = fun s => P.c0 * P.Phi s := funext P.psi_deriv
  have hd2 : deriv (deriv P.psi) u = P.c0 * deriv P.Phi u := by
    rw [hd]
    exact (((P.Phi_contDiff.differentiable (by simp) u).hasDerivAt).const_mul P.c0).deriv
  rw [hd2, P.psi_deriv]
  have hc0 : 1 ≤ P.c0 := P.one_le_c0
  have hc0sq := P.c0_sq
  have hcsq := P.c0_le_sq
  have hpb := P.Phi_bounds u
  have hdb := abs_le.mp (P.Phi_abs_deriv_le u)
  have hη : 0 < 1 - P.η := by linarith [P.hη1]
  have hphi2_lo : 1 ≤ P.Phi u ^ 2 := by nlinarith [hpb.1]
  have hphi2_hi : P.Phi u ^ 2 ≤ P.a ^ 2 := by nlinarith [hpb.1, hpb.2]
  constructor
  · have h1 : -P.c0 ^ 2 * (P.a ^ 2 + P.η) ≤ P.c0 * deriv P.Phi u - (P.c0 * P.Phi u) ^ 2 := by
      have hA : -P.c0 ^ 2 * P.η ≤ P.c0 * deriv P.Phi u := by
        calc -P.c0 ^ 2 * P.η ≤ -P.c0 * P.η := by nlinarith [P.hη0]
          _ ≤ P.c0 * deriv P.Phi u := by nlinarith [hdb.1]
      have hB : (P.c0 * P.Phi u) ^ 2 ≤ P.c0 ^ 2 * P.a ^ 2 := by
        rw [mul_pow]; exact mul_le_l hphi2_hi (sq_nonneg _)
      linarith
    have heq : -P.c0 ^ 2 * (P.a ^ 2 + P.η) = -(P.a ^ 2 + P.η) / (1 - P.η) := by
      rw [neg_mul, hc0sq]; ring
    linarith
  · have h1 : P.c0 * deriv P.Phi u - (P.c0 * P.Phi u) ^ 2 ≤ P.c0 ^ 2 * (P.η - 1) := by
      have hA : P.c0 * deriv P.Phi u ≤ P.c0 ^ 2 * P.η := by nlinarith [hdb.2, P.hη0]
      have hB : P.c0 ^ 2 ≤ (P.c0 * P.Phi u) ^ 2 := by nlinarith [hphi2_lo]
      linarith
    have heq : P.c0 ^ 2 * (P.η - 1) = -1 := by rw [hc0sq]; field_simp [hη.ne']; ring
    linarith
private lemma Psi_sub (P : MSParams) (u v : ℝ) : P.Psi v - P.Psi u = ∫ t in u..v, P.Phi t := by
  unfold Psi
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (P.Phi_contDiff.continuous.intervalIntegrable 0 u)
    (P.Phi_contDiff.continuous.intervalIntegrable u v)]
  ring
private lemma Psi_sb (P : MSParams) {u v : ℝ} (huv : u ≤ v) :
    v - u ≤ P.Psi v - P.Psi u ∧ P.Psi v - P.Psi u ≤ P.a * (v - u) :=
  ⟨by
      have h := wSub_ge P.Psi_contDiff (fun t => by
        rw [P.Psi_deriv]; exact (P.Phi_bounds t).1) huv
      linarith,
   wSub_le P.Psi_contDiff (fun t => by
        rw [P.Psi_deriv]; exact (P.Phi_bounds t).2) huv⟩
private lemma Psi_of_nonpos (P : MSParams) {u : ℝ} (hu : u ≤ 0) : P.Psi u = u := by
  have hx0 : 0 ≤ P.x0 0 := le_trans (by norm_num) (P.R_pos 0)
  unfold Psi
  have hcon : ∫ t in u..(0 : ℝ), P.Phi t = ∫ _t in u..(0 : ℝ), (1 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hu] at ht; exact P.Phi_of_le_x0_zero (ht.2.trans hx0)
  rw [intervalIntegral.integral_symm, hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
private lemma Psi_ge_id (P : MSParams) (u : ℝ) : u ≤ P.Psi u := by
  rcases le_total u 0 with hu | hu
  · exact (P.Psi_of_nonpos hu).symm.le
  · have h := (P.Psi_sb hu).1
    have h0 : P.Psi 0 = 0 := P.Psi_of_nonpos le_rfl
    linarith
private lemma Psi_x0_le (P : MSParams) : ∀ k : ℕ, P.Psi (P.x0 k) ≤ (17 / 16 : ℝ) * P.x0 k
  | 0 => by
    have hx0 : 0 ≤ P.x0 0 := le_trans (by norm_num) (P.R_pos 0)
    have heq : P.Psi (P.x0 0) = P.x0 0 := by
      unfold Psi
      have hcon : ∫ t in (0 : ℝ)..P.x0 0, P.Phi t = ∫ _t in (0 : ℝ)..P.x0 0, (1 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le hx0] at ht; exact P.Phi_of_le_x0_zero ht.2
      rw [hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  | k + 1 => by
    have ih := Psi_x0_le P k
    have ho := P.stage_order k
    have hx0_pos : 0 < P.x0 k := lt_of_lt_of_le (by norm_num) (P.R_pos k)
    have hx0_x3 : P.x0 k ≤ P.x3 k := ((ho.1.trans ho.2.1).trans ho.2.2.1).le
    have h1 : P.Psi (P.x3 k) - P.Psi (P.x0 k) ≤ P.a * (P.x3 k - P.x0 k) := (P.Psi_sb hx0_x3).2
    have h2 : P.Psi (P.x0 (k + 1)) - P.Psi (P.x3 k) = P.x0 (k + 1) - P.x3 k := by
      have hcon : ∫ t in P.x3 k..P.x0 (k + 1), P.Phi t = ∫ _t in P.x3 k..P.x0 (k + 1), (1 : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le ho.2.2.2.2.le] at ht; exact P.Phi_eq_one_between k ht.1 ht.2
      rw [P.Psi_sub, hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hrel : 20 * P.a * P.x3 k = P.x0 (k + 1) := ho.2.2.2.1
    have ha := P.ha
    have hx3_pos : 0 < P.x3 k := lt_of_lt_of_le hx0_pos hx0_x3
    have hax : P.a * P.x3 k = P.x0 (k + 1) / 20 := by linarith
    have hx0_le : P.x0 k ≤ P.x3 k := hx0_x3
    nlinarith
private lemma Psi_plateau_sub (P : MSParams) (k : ℕ) {u v : ℝ}
    (h1 : P.x1 k ≤ u) (huv : u ≤ v) (h2 : v ≤ P.x2 k) :
    P.Psi v - P.Psi u = P.a * (v - u) := by
  have hcon : ∫ t in u..v, P.Phi t = ∫ _t in u..v, P.a :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le huv] at ht; exact P.Phi_eq_a_on_plateau k (h1.trans ht.1) (ht.2.trans h2)
  rw [P.Psi_sub, hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
private lemma Psi_pk (P : MSParams) (k : ℕ) {u : ℝ} (hu_top : u ≤ P.x0 (k + 1)) :
    let H : ℝ := P.Psi (P.x2 k + u / 2) - P.Psi (P.x2 k) - P.Psi u
    (0 ≤ u → H ≤ (P.a - 1) * P.T - u / 2) ∧
    (-2 * P.L * P.R k ≤ u → u ≤ 0 → H = (P.a / 2 - 1) * u) ∧
    (u ≤ -2 * P.L * P.R k → H ≤ -(P.a - 1) * P.L * P.R k - u / 2) := by
  intro H
  have ho := P.stage_order k
  have hT := P.T_pos
  have ha := P.ha
  have hL := P.hL
  have hR := P.R_pos k
  refine ⟨fun hu0 => ?_, fun hulo hu0 => ?_, fun hulo => ?_⟩
  · -- Case 1: `0 ≤ u ≤ x0 (k + 1)`.
    have hmid_hi : P.x2 k + u / 2 ≤ P.x0 (k + 1) := by
      have hrel := ho.2.2.2.1
      have hx23 : P.x2 k < P.x3 k := ho.2.2.1
      have hx3p : 0 < P.x3 k := by dsimp [x3]; nlinarith
      nlinarith
    have hinc : P.Psi (P.x2 k + u / 2) - P.Psi (P.x2 k) ≤ u / 2 + (P.a - 1) * P.T := by
      by_cases h3 : P.x2 k + u / 2 ≤ P.x3 k
      · have h := (P.Psi_sb (by linarith : P.x2 k ≤ P.x2 k + u / 2)).2
        have hlen : u / 2 ≤ P.T := by dsimp [x2, x3] at h3; linarith
        nlinarith
      · have h3' : P.x3 k ≤ P.x2 k + u / 2 := le_of_not_ge h3
        have hA := (P.Psi_sb ho.2.2.1.le).2
        have hB : P.Psi (P.x2 k + u / 2) - P.Psi (P.x3 k) = P.x2 k + u / 2 - P.x3 k := by
          have hcon : ∫ t in P.x3 k..(P.x2 k + u / 2), P.Phi t =
              ∫ _t in P.x3 k..(P.x2 k + u / 2), (1 : ℝ) :=
            intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le h3'] at ht; exact P.Phi_eq_one_between k ht.1 (ht.2.trans hmid_hi)
          rw [P.Psi_sub, hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
        have hd : P.x3 k - P.x2 k = P.T := by dsimp [x2, x3]; ring
        rw [hd] at hA; linarith
    have hpu : u ≤ P.Psi u := P.Psi_ge_id u
    dsimp [H]; linarith
  · -- Case 2: `-2 L R_k ≤ u ≤ 0`, so `x2_k + u / 2 ∈ [x1_k, x2_k]` lies on the `a`-plateau.
    have hx1 : P.x1 k ≤ P.x2 k + u / 2 := by dsimp [x1, x2]; linarith
    have hx2 : P.x2 k + u / 2 ≤ P.x2 k := by linarith
    have hp := P.Psi_plateau_sub k hx1 hx2 le_rfl
    have hpu : P.Psi u = u := P.Psi_of_nonpos hu0
    dsimp [H]; linarith
  · -- Case 3: `u ≤ -2 L R_k < 0`, so the entire plateau `[x1_k, x2_k]` is crossed.
    have hu0 : u ≤ 0 := by nlinarith
    have hx1 : P.x2 k + u / 2 ≤ P.x1 k := by dsimp [x1, x2]; linarith
    have hp1 : P.Psi (P.x2 k) - P.Psi (P.x1 k) = P.a * (P.L * P.R k) := by
      rw [P.Psi_plateau_sub k le_rfl ho.2.1.le le_rfl]
      congr 1; dsimp [x1, x2]; ring
    have hp2 : P.x1 k - (P.x2 k + u / 2) ≤ P.Psi (P.x1 k) - P.Psi (P.x2 k + u / 2) :=
      (P.Psi_sb hx1).1
    have hd : P.x2 k - P.x1 k = P.L * P.R k := by dsimp [x1, x2]; ring
    have hpu : P.Psi u = u := P.Psi_of_nonpos hu0
    dsimp [H]; linarith
private lemma int_eabs {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    ∫ u in Icc A B, exp (-c * |u|) ≤ 2 / c := by
  let R : ℝ := max (max (-A) B) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsub : Icc A B ⊆ Icc (-R) R := Icc_subset_Icc
    (by have : -A ≤ R := (le_max_left _ _).trans (le_max_left _ _); linarith)
    ((le_max_right _ _).trans (le_max_left _ _))
  have hct : Continuous (fun u : ℝ => exp (-c * |u|)) :=
    continuous_exp.comp (continuous_const.mul continuous_abs)
  have h1 : ∫ u in Icc A B, exp (-c * |u|) ≤ ∫ u in Icc (-R) R, exp (-c * |u|) :=
    setIntegral_mono_set (hct.continuousOn.integrableOn_compact isCompact_Icc)
      (Eventually.of_forall fun _ => (exp_pos _).le) hsub.eventuallyLE
  have hpos_int : ∫ u in (0 : ℝ)..R, exp (-c * u) = (1 - exp (-c * R)) / c := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => -exp (-c * u) / c) (f' := fun u => exp (-c * u))
      (fun u _ => by
        have h := (((hasDerivAt_id u).const_mul (-c)).exp).neg.div_const c
        refine h.congr_deriv ?_
        dsimp only [id]; field_simp [hc.ne'])
      ((continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 R)
    rw [hftc, mul_zero, exp_zero]; ring
  have hneg_int : ∫ u in (-R)..(0 : ℝ), exp (-c * |u|) = ∫ u in (0 : ℝ)..R, exp (-c * u) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun u : ℝ => exp (-c * |u|))
      (a := -R) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at hcomp; rw [hcomp]
    exact intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le hR.le] at hu; rw [abs_of_nonneg hu.1]
  have hpos_abs : ∫ u in (0 : ℝ)..R, exp (-c * |u|) = ∫ u in (0 : ℝ)..R, exp (-c * u) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [Set.uIcc_of_le hR.le] at hu; rw [abs_of_nonneg hu.1]
  have hspl : ∫ u in Icc (-R) R, exp (-c * |u|) = 2 * ((1 - exp (-c * R)) / c) := by
    rw [← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← intervalIntegral.integral_add_adjacent_intervals (hct.intervalIntegrable (-R) 0)
        (hct.intervalIntegrable 0 R), hneg_int, hpos_abs, hpos_int]
    ring
  refine h1.trans (hspl.trans_le ?_)
  have hle1 : 1 - exp (-c * R) ≤ 1 := sub_le_self 1 (exp_pos _).le
  calc 2 * ((1 - exp (-c * R)) / c) = 2 * (1 - exp (-c * R)) / c := by ring
    _ ≤ 2 * 1 / c := div_le_r (mul_le_l hle1 zero_le_two) hc.le
    _ = 2 / c := by ring

end MSParams
private lemma sQP_pk {m : ℕ} (hm : 0 < m) (P : MSParams)
    {a δ L : ℝ} (ha2 : 2 < a) (hδ : 0 < δ) (hL : 0 < L) (hδL : δ * L = 4)
    (hPa : P.a = 2 + δ) (hPa' : a = 2 + δ) (hPL : P.L = L)
    (x : WarpedSpace (isotropicWarping m P.psi P.psi_contDiff)) :
    let W := isotropicWarping m P.psi P.psi_contDiff
    let u₀ : ℝ := x.coords.ofLp 0
    ∃ (cpk : ℝ) (K₁ : ℕ), 0 < cpk ∧ ∀ k : ℕ, K₁ ≤ k → cpk ≤
        orbitalVolumeRatio (warpedVolume W) (warpedLatticeSubgroup W) x (2 * (P.x2 k - u₀)) := by
  have ha_eq : P.a = a := hPa.trans hPa'.symm
  have hc0p : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  have hmc0 : 0 < (m : ℝ) * P.c0 := mul_pos (Nat.cast_pos.mpr hm) hc0p
  let W := isotropicWarping m P.psi P.psi_contDiff
  have hwb : ∀ (i : Fin m) (u : ℝ), P.c0 ≤ deriv (W.w i) u := fun _ u => (P.psi_db u).1
  have hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ P.c0 * a := fun _ u => by
    have h := (P.psi_db u).2; rwa [ha_eq] at h
  let u₀ : ℝ := x.coords.ofLp 0
  let Γ := warpedLatticeSubgroup W
  let μ := warpedVolume W
  let ρ2 : ℕ → ℝ := fun k => 2 * (P.x2 k - u₀)
  let c_dec : ℝ := min (1 / (1 + L)) (min (δ / 2) (1 / 2))
  have hc_dec : 0 < c_dec := by dsimp [c_dec]; positivity
  let Mpk : ℝ := (a + 3) * P.T + (a + 5) * |u₀|
  let cpk : ℝ := (exp (-(P.c0 * a) / 2) / sqrt (m : ℝ)) ^ m /
    ((2 * layerConst P.c0) ^ m * exp ((m : ℝ) * P.c0 * Mpk) * (2 / ((m : ℝ) * P.c0 * c_dec)))
  have hcpk : 0 < cpk := by have := lC_pos hc0p; positivity
  obtain ⟨K₁, hK₁⟩ := (tendsto_atTop.mp P.R_tendsto (max 100 (10 * |u₀| + 10))).exists
  refine ⟨cpk, K₁, hcpk, fun k hk => ?_⟩
  have hRk : max 100 (10 * |u₀| + 10) ≤ P.R k := hK₁.trans (P.x0_strictMono.monotone hk)
  have hRk1 : 100 ≤ P.R k := (le_max_left _ _).trans hRk
  have hRku : 10 * |u₀| + 10 ≤ P.R k := (le_max_right _ _).trans hRk
  have hu_abs : -|u₀| ≤ u₀ ∧ u₀ ≤ |u₀| := abs_le.mp le_rfl
  have ho := P.stage_order k
  have hx2_ge : P.R k ≤ P.x2 k := by unfold MSParams.x2; rw [hPL]; nlinarith [P.T_pos, hL]
  have hρk : 6 ≤ ρ2 k := by dsimp [ρ2]; linarith
  have hmid : u₀ + ρ2 k / 2 = P.x2 k := by dsimp [ρ2]; ring
  have hN := (wLat_bds W hm hc0p hwb hwa x (by linarith : 2 ≤ ρ2 k)).1
  have hN_lb : (exp (-(P.c0 * a) / 2) / sqrt (m : ℝ)) ^ m *
      exp ((m : ℝ) * P.c0 * P.Psi (P.x2 k)) ≤ (orbitalCount Γ x (ρ2 k) : ℝ) := by
    have hs : ∑ i : Fin m, W.w i (u₀ + ρ2 k / 2) = (m : ℝ) * P.c0 * P.Psi (P.x2 k) := by
      rw [hmid]; change ∑ _i : Fin m, (P.c0 * P.Psi (P.x2 k)) = _
      rw [sum_const, card_univ, card_fin, nsmul_eq_mul, mul_assoc]
    rw [← hs]; exact hN
  have hpt : ∀ u ∈ Icc (u₀ - ρ2 k) (u₀ + ρ2 k),
      P.Psi ((ρ2 k + u₀ + u) / 2) - P.Psi (P.x2 k) - P.Psi u ≤ Mpk - c_dec * |u| :=
    fun u hu => by
    have harg : (ρ2 k + u₀ + u) / 2 = P.x2 k + u / 2 - u₀ / 2 := by dsimp [ρ2]; ring
    have hshf : P.Psi ((ρ2 k + u₀ + u) / 2) - P.Psi (P.x2 k + u / 2) ≤ a * |u₀| / 2 := by
      rw [harg]
      rcases le_total 0 u₀ with hu0 | hu0
      · have h := (P.Psi_sb (by linarith : P.x2 k + u / 2 - u₀ / 2 ≤ P.x2 k + u / 2)).1
        have hnn : 0 ≤ a * |u₀| / 2 := by positivity
        linarith
      · have h := (P.Psi_sb (by linarith : P.x2 k + u / 2 ≤ P.x2 k + u / 2 - u₀ / 2)).2
        rw [abs_of_nonpos hu0]; rw [ha_eq] at h; linarith
    have hu_top : u ≤ P.x0 (k + 1) := by
      have h1 : u ≤ 2 * P.x2 k + |u₀| := by dsimp [ρ2] at hu; linarith [hu.2, hu_abs.1]
      have hrel : 20 * a * P.x3 k = P.x0 (k + 1) := by rw [← ha_eq]; exact ho.2.2.2.1
      have hx23 : P.x2 k < P.x3 k := ho.2.2.1
      have hx3p : 0 < P.x3 k := lt_of_lt_of_le (by linarith) (hx2_ge.trans hx23.le)
      have h40 : 40 * P.x3 k ≤ 20 * a * P.x3 k := by have := mul_le_r ha2.le hx3p.le; linarith
      linarith
    obtain ⟨hc1, hc2, hc3⟩ := P.Psi_pk k hu_top
    have hT := P.T_pos
    rcases le_total 0 u with hu0 | hu0
    · have h1 := hc1 hu0; rw [ha_eq] at h1
      have hcd : c_dec ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      rw [abs_of_nonneg hu0]
      have hcm : c_dec * u ≤ u / 2 := (mul_le_r hcd hu0).trans_eq (by ring)
      have hM : (a - 1) * P.T + a * |u₀| / 2 ≤ Mpk := by
        dsimp [Mpk]
        have h1 : a * |u₀| / 2 ≤ (a + 5) * |u₀| := by
          have := mul_le_r (by linarith : a / 2 ≤ a + 5) (abs_nonneg u₀)
          linarith
        linarith
      linarith
    · by_cases hpl : -2 * L * P.R k ≤ u
      · have h2 := hc2 (by rwa [hPL]) hu0
        have hcd : c_dec ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        rw [abs_of_nonpos hu0]
        have ha_half : (P.a / 2 - 1) * u = -(δ / 2) * (-u) := by rw [hPa]; ring
        have hcm : c_dec * (-u) ≤ (δ / 2) * (-u) := mul_le_r hcd (neg_nonneg.mpr hu0)
        have hM : a * |u₀| / 2 ≤ Mpk := by
          dsimp [Mpk]
          have h1 : a * |u₀| / 2 ≤ (a + 5) * |u₀| := by
            have := mul_le_r (by linarith : a / 2 ≤ a + 5) (abs_nonneg u₀)
            linarith
          have h2' : 0 ≤ (a + 3) * P.T := by positivity
          linarith
        linarith
      · have h3 := hc3 (by rw [hPL]; linarith)
        have hcd : c_dec ≤ 1 / (1 + L) := min_le_left _ _
        have hu_lo : -(2 * (1 + L) * P.R k + 2 * P.T + 3 * |u₀|) ≤ u := by
          have h0 : u₀ - ρ2 k = 3 * u₀ - 2 * P.x2 k := by dsimp [ρ2]; ring
          unfold MSParams.x2 at h0; rw [hPL] at h0; linarith [hu.1, hu_abs.1]
        rw [abs_of_nonpos hu0]
        have h3' : -(P.a - 1) * P.L * P.R k - u / 2 ≤ -3 * P.R k + P.T + (3 / 2 : ℝ) * |u₀| := by
          have hal : (P.a - 1) * P.L = L + 4 := by rw [hPa, hPL]; linarith [hδL]
          rw [neg_mul, hal]; linarith
        have hcm : c_dec * (-u) ≤ 2 * P.R k + 2 * P.T + 3 * |u₀| := by
          have h1L : 0 < 1 + L := by positivity
          have hc1L : c_dec ≤ 1 := hcd.trans (div_le_one_of_le₀ (by linarith) h1L.le)
          calc c_dec * (-u)
              ≤ c_dec * (2 * (1 + L) * P.R k) + c_dec * (2 * P.T + 3 * |u₀|) := by
                have := mul_le_l
                  (by linarith : -u ≤ 2 * (1 + L) * P.R k + (2 * P.T + 3 * |u₀|)) hc_dec.le
                linarith
            _ ≤ (1 / (1 + L)) * (2 * (1 + L) * P.R k) + 1 * (2 * P.T + 3 * |u₀|) :=
                add_le_add (mul_le_r hcd (by positivity))
                  (mul_le_r hc1L (by positivity))
            _ = 2 * P.R k + 2 * P.T + 3 * |u₀| := by field_simp [h1L.ne']; ring
        have hM : 3 * P.T + (a / 2 + 9 / 2) * |u₀| ≤ Mpk := by
          dsimp [Mpk]
          have h1 := mul_le_r (by linarith : a / 2 + 9 / 2 ≤ a + 5) (abs_nonneg u₀)
          have h2 := mul_le_r (by linarith : (3 : ℝ) ≤ a + 3) hT.le
          linarith
        linarith
  have hV := (wBall_bds W hm hc0p hwb hwa x (by linarith : 2 < ρ2 k)).2
  have hV_ub : ballVolume μ x (ρ2 k) ≤ ((2 * layerConst P.c0) ^ m * exp ((m : ℝ) * P.c0 * Mpk) *
        (2 / ((m : ℝ) * P.c0 * c_dec))) *
        exp ((m : ℝ) * P.c0 * P.Psi (P.x2 k)) := by
    have hint : ∫ u in Icc (u₀ - ρ2 k) (u₀ + ρ2 k),
        exp (∑ i : Fin m, (W.w i ((ρ2 k + u₀ + u) / 2) - W.w i u)) ≤
        exp ((m : ℝ) * P.c0 * (P.Psi (P.x2 k) + Mpk)) * (2 / ((m : ℝ) * P.c0 * c_dec)) := by
      have hct1 : Continuous (fun u : ℝ =>
          exp (∑ i : Fin m, (W.w i ((ρ2 k + u₀ + u) / 2) - W.w i u))) :=
        wKer_cont W _ _
      have hct2 : Continuous (fun u : ℝ => exp ((m : ℝ) * P.c0 * (P.Psi (P.x2 k) + Mpk)) *
            exp (-((m : ℝ) * P.c0 * c_dec) * |u|)) :=
        continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_abs))
      have hle := setIntegral_mono_on (μ := volume)
        (hct1.continuousOn.integrableOn_compact isCompact_Icc)
        (hct2.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc fun u hu => by
          change exp (∑ _i : Fin m, (P.c0 * P.Psi ((ρ2 k + u₀ + u) / 2) - P.c0 * P.Psi u)) ≤ _
          rw [sum_const, card_univ, card_fin, nsmul_eq_mul, ← exp_add]
          exact exp_le_exp.mpr (by
            have hm1 := mul_le_l (hpt u hu) hmc0.le; linarith)
      rw [integral_const_mul] at hle
      exact hle.trans (mul_le_l (MSParams.int_eabs (mul_pos hmc0 hc_dec) _ _) (exp_pos _).le)
    refine hV.trans ((mul_le_l hint
      (by have := lC_pos hc0p; positivity)).trans_eq ?_)
    rw [mul_add ((m : ℝ) * P.c0), exp_add]; ring
  have hVpos := (wVol_bpos W x (by linarith : 0 < ρ2 k)).1
  unfold orbitalVolumeRatio; rw [le_div_iff₀ hVpos]
  calc cpk * ballVolume μ x (ρ2 k)
      ≤ cpk * (((2 * layerConst P.c0) ^ m * exp ((m : ℝ) * P.c0 * Mpk) *
          (2 / ((m : ℝ) * P.c0 * c_dec))) *
          exp ((m : ℝ) * P.c0 * P.Psi (P.x2 k))) :=
        mul_le_l hV_ub hcpk.le
    _ = (exp (-(P.c0 * a) / 2) / sqrt (m : ℝ)) ^ m *
          exp ((m : ℝ) * P.c0 * P.Psi (P.x2 k)) := by
        have hL0 : (2 * layerConst P.c0) ^ m ≠ 0 := by have := lC_pos hc0p; positivity
        dsimp only [cpk]; field_simp [hL0]
    _ ≤ (orbitalCount Γ x (ρ2 k) : ℝ) := hN_lb
private lemma sQP_pt {m : ℕ} (hm : 0 < m) (P : MSParams)
    {a δ L : ℝ} (ha2 : 2 < a) (hδ : 0 < δ) (hL : 0 < L) (hδL : δ * L = 4)
    (hPa : P.a = 2 + δ) (hPa' : a = 2 + δ) (hPL : P.L = L)
    (x : WarpedSpace (isotropicWarping m P.psi P.psi_contDiff)) :
    let μ := warpedVolume (isotropicWarping m P.psi P.psi_contDiff)
    let Γ := warpedLatticeSubgroup (isotropicWarping m P.psi P.psi_contDiff)
    Filter.liminf (orbitalVolumeRatio μ Γ x) atTop = 0 ∧
      IsBoundedUnder (· ≤ ·) atTop (orbitalVolumeRatio μ Γ x) ∧
      0 < Filter.limsup (orbitalVolumeRatio μ Γ x) atTop ∧
      ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x ∧
      ¬ IsAsymptoticallyDecreasing (orbitalVolumeRatio μ Γ x) := by
  have hmrp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have _ := ha2
  let W := isotropicWarping m P.psi P.psi_contDiff
  have hc0p : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  have hwb : ∀ (i : Fin m) (u : ℝ), P.c0 ≤ deriv (W.w i) u := fun _ u => (P.psi_db u).1
  have hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ P.c0 * a :=
    fun _ u => by
      have ha_eq : P.a = a := hPa.trans hPa'.symm
      have h := (P.psi_db u).2; rw [ha_eq] at h; exact h
  let u₀ : ℝ := x.coords.ofLp 0
  let Γ := warpedLatticeSubgroup W
  let μ := warpedVolume W
  have hmc0 : 0 < (m : ℝ) * P.c0 := mul_pos hmrp hc0p
  have hrat_nn : ∀ ρ : ℝ, 0 ≤ orbitalVolumeRatio μ Γ x ρ := fun ρ =>
    div_nonneg (Nat.cast_nonneg _) toReal_nonneg
  let ρb : ℝ := max 6 (2 * (|u₀| + 1))
  let Ctp : ℝ := (2 * layerConst P.c0 + 1) ^ m / ((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m *
      exp (-((m : ℝ) * P.c0 * a * (|u₀| + 1))))
  have hCtp : 0 < Ctp := by have := lC_pos hc0p; positivity
  have hev_le : ∀ᶠ ρ in atTop, orbitalVolumeRatio μ Γ x ρ ≤ Ctp := by
    refine eventually_atTop.mpr ⟨ρb, fun ρ hρ => ?_⟩
    have hρ6 : 6 ≤ ρ := (le_max_left _ _).trans hρ
    have hρu : 2 * (|u₀| + 1) ≤ ρ := (le_max_right _ _).trans hρ
    have hu_nn : 0 ≤ u₀ + ρ / 2 := by linarith [neg_abs_le u₀]
    have hpsi_nn : 0 ≤ P.psi (u₀ + ρ / 2) := mul_nonneg hc0p.le (hu_nn.trans (P.Psi_ge_id _))
    have hN := (wLat_bds W hm hc0p hwb hwa x (by linarith : 2 ≤ ρ)).2
    have hN_ub : (orbitalCount Γ x ρ : ℝ) ≤
        (2 * layerConst P.c0 + 1) ^ m * exp ((m : ℝ) * P.psi (u₀ + ρ / 2)) := by
      have h1 : 1 ≤ exp (P.psi (u₀ + ρ / 2)) := one_le_exp hpsi_nn
      refine hN.trans ?_
      calc ∏ _i : Fin m, (2 * layerConst P.c0 * exp (P.psi (u₀ + ρ / 2)) + 1)
          ≤ ∏ _i : Fin m, ((2 * layerConst P.c0 + 1) * exp (P.psi (u₀ + ρ / 2))) :=
            prod_le_prod (fun _ _ => by have := lC_pos hc0p; positivity)
              (fun _ _ => by linarith)
        _ = (2 * layerConst P.c0 + 1) ^ m * exp ((m : ℝ) * P.psi (u₀ + ρ / 2)) := by
            rw [prod_mul_distrib, prod_const, prod_const, card_univ, card_fin, ← exp_nat_mul]
    have hV := (wBall_bds W hm hc0p hwb hwa x (by linarith : 2 < ρ)).1
    have hsub : Icc u₀ (u₀ + 1) ⊆ Icc (u₀ - ρ + 2) (u₀ + ρ - 2) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hpt : ∀ u ∈ Icc u₀ (u₀ + 1), exp (-((m : ℝ) * P.c0 * a * (|u₀| + 1))) *
          exp ((m : ℝ) * P.psi (u₀ + ρ / 2)) ≤
        exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u)) := fun u hu => by
      have h1 : P.psi (u₀ + ρ / 2) ≤ P.psi ((ρ + u₀ + u) / 2) := by
        have hm1 := wSub_ge P.psi_contDiff (fun t => (P.psi_db t).1)
          (by linarith [hu.1] : u₀ + ρ / 2 ≤ (ρ + u₀ + u) / 2)
        linarith [mul_nonneg hc0p.le
          (show 0 ≤ (ρ + u₀ + u) / 2 - (u₀ + ρ / 2) by linarith [hu.1])]
      have h2 : P.psi u ≤ P.c0 * a * (|u₀| + 1) := by
        have hle : u ≤ |u₀| + 1 := by linarith [le_abs_self u₀, hu.2]
        have hm2 := wSub_le P.psi_contDiff (fun t => (P.psi_db t).2)
          (by positivity : (0 : ℝ) ≤ |u₀| + 1)
        have hm3 := wSub_ge P.psi_contDiff (fun t => (P.psi_db t).1) hle
        have hp0 : P.psi 0 = 0 := by unfold MSParams.psi; rw [P.Psi_of_nonpos le_rfl, mul_zero]
        have hnn : 0 ≤ P.c0 * (|u₀| + 1 - u) := mul_nonneg hc0p.le (by linarith)
        have ha_eq : P.a = a := hPa.trans hPa'.symm
        rw [ha_eq] at hm2; linarith
      change _ ≤ exp (∑ _i : Fin m, (P.psi ((ρ + u₀ + u) / 2) - P.psi u))
      rw [sum_const, card_univ, card_fin, nsmul_eq_mul, ← exp_add]
      refine exp_le_exp.mpr ?_
      have hdiff : -(P.c0 * a * (|u₀| + 1)) + P.psi (u₀ + ρ / 2) ≤
          P.psi ((ρ + u₀ + u) / 2) - P.psi u := by linarith
      have hm4 := mul_le_l hdiff hmrp.le
      linarith
    have hint_lo : exp (-((m : ℝ) * P.c0 * a * (|u₀| + 1))) * exp ((m : ℝ) * P.psi (u₀ + ρ / 2)) ≤
        ∫ u in Icc (u₀ - ρ + 2) (u₀ + ρ - 2),
          exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u)) := by
      have hct : Continuous (fun u : ℝ =>
          exp (∑ i : Fin m, (W.w i ((ρ + u₀ + u) / 2) - W.w i u))) :=
        wKer_cont W _ _
      have hmono := setIntegral_mono_set
        (hct.continuousOn.integrableOn_compact (μ := volume) isCompact_Icc)
        (Eventually.of_forall fun _ => (exp_pos _).le) hsub.eventuallyLE
      have hc : ∫ _u in Icc u₀ (u₀ + 1), exp (-((m : ℝ) * P.c0 * a * (|u₀| + 1))) *
            exp ((m : ℝ) * P.psi (u₀ + ρ / 2)) =
          exp (-((m : ℝ) * P.c0 * a * (|u₀| + 1))) * exp ((m : ℝ) * P.psi (u₀ + ρ / 2)) := by
        rw [setIntegral_const, smul_eq_mul,
          volume_real_Icc_of_le (by linarith : u₀ ≤ u₀ + 1)]
        ring
      rw [← hc]
      exact (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hct.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hpt).trans hmono
    have hV_lb : ((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m *
        exp (-((m : ℝ) * P.c0 * a * (|u₀| + 1)))) *
        exp ((m : ℝ) * P.psi (u₀ + ρ / 2)) ≤ ballVolume μ x ρ := by
      rw [mul_assoc]
      exact (mul_le_l hint_lo (by positivity)).trans hV
    have hVpos := (wVol_bpos W x (by linarith : 0 < ρ)).1
    unfold orbitalVolumeRatio; rw [div_le_iff₀ hVpos]
    calc (orbitalCount Γ x ρ : ℝ)
        ≤ (2 * layerConst P.c0 + 1) ^ m * exp ((m : ℝ) * P.psi (u₀ + ρ / 2)) := hN_ub
      _ = Ctp * (((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m *
            exp (-((m : ℝ) * P.c0 * a * (|u₀| + 1)))) *
            exp ((m : ℝ) * P.psi (u₀ + ρ / 2))) := by
          dsimp only [Ctp]; field_simp
      _ ≤ Ctp * ballVolume μ x ρ := mul_le_l hV_lb hCtp.le
  have hbddA : IsBoundedUnder (· ≤ ·) atTop (orbitalVolumeRatio μ Γ x) := ⟨Ctp, hev_le⟩
  have hcobB : IsCoboundedUnder (· ≥ ·) atTop (orbitalVolumeRatio μ Γ x) := hbddA.isCobounded_ge
  have hbddB : IsBoundedUnder (· ≥ ·) atTop (orbitalVolumeRatio μ Γ x) :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall hrat_nn)⟩
  have hcobA : IsCoboundedUnder (· ≤ ·) atTop (orbitalVolumeRatio μ Γ x) := hbddB.isCobounded_le
  let ρ1 : ℕ → ℝ := fun k => 2 * (P.x0 k - u₀)
  have hρ1t : Tendsto ρ1 atTop atTop := by
    have h1 : Tendsto (fun k => P.R k - u₀) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (-u₀) P.R_tendsto
    exact h1.const_mul_atTop zero_lt_two
  have hvalley : Tendsto (fun k => orbitalVolumeRatio μ Γ x (ρ1 k)) atTop (𝓝 0) := by
    obtain ⟨K₀, hK₀⟩ := (tendsto_atTop.mp P.R_tendsto (max 100 (10 * |u₀| + 10))).exists
    let C_val : ℝ := (2 * layerConst P.c0 + 1) ^ m /
      ((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m * exp (-((m : ℝ) * P.c0)))
    have hC_val : 0 < C_val := by have := lC_pos hc0p; positivity
    have hbd : ∀ k : ℕ, K₀ ≤ k → orbitalVolumeRatio μ Γ x (ρ1 k) ≤
          C_val * exp (-((3 / 10 : ℝ) * ((m : ℝ) * P.c0)) * P.R k) := by
      intro k hk
      have hRk : max 100 (10 * |u₀| + 10) ≤ P.R k := hK₀.trans (P.x0_strictMono.monotone hk)
      have hRk1 : 100 ≤ P.R k := (le_max_left _ _).trans hRk
      have hRku : 10 * |u₀| + 10 ≤ P.R k := (le_max_right _ _).trans hRk
      have hu_abs : -|u₀| ≤ u₀ ∧ u₀ ≤ |u₀| := abs_le.mp le_rfl
      have hρk : 6 ≤ ρ1 k := by dsimp [ρ1, MSParams.x0]; linarith
      have hmid : u₀ + ρ1 k / 2 = P.x0 k := by dsimp [ρ1]; ring
      have hN := (wLat_bds W hm hc0p hwb hwa x (by linarith : 2 ≤ ρ1 k)).2
      have hpsi_nn : 0 ≤ P.psi (P.x0 k) :=
        mul_nonneg hc0p.le ((le_trans (by norm_num) hRk1).trans (P.Psi_ge_id _))
      have hN_ub : (orbitalCount Γ x (ρ1 k) : ℝ) ≤ (2 * layerConst P.c0 + 1) ^ m *
            exp ((m : ℝ) * P.c0 * ((17 / 16 : ℝ) * P.R k)) := by
        have h1 : 1 ≤ exp (P.psi (P.x0 k)) := one_le_exp hpsi_nn
        have hp : ∏ _i : Fin m, (2 * layerConst P.c0 * exp (P.psi (u₀ + ρ1 k / 2)) + 1) ≤
            (2 * layerConst P.c0 + 1) ^ m * exp ((m : ℝ) * P.psi (P.x0 k)) := by
          rw [hmid]
          calc ∏ _i : Fin m, (2 * layerConst P.c0 * exp (P.psi (P.x0 k)) + 1)
              ≤ ∏ _i : Fin m, ((2 * layerConst P.c0 + 1) * exp (P.psi (P.x0 k))) :=
                prod_le_prod (fun _ _ => by have := lC_pos hc0p; positivity)
                  (fun _ _ => by linarith)
            _ = (2 * layerConst P.c0 + 1) ^ m * exp ((m : ℝ) * P.psi (P.x0 k)) := by
                rw [prod_mul_distrib, prod_const, prod_const, card_univ, card_fin, ← exp_nat_mul]
        refine (hN.trans hp).trans (mul_le_l (exp_le_exp.mpr ?_)
          (by have := lC_pos hc0p; positivity))
        unfold MSParams.psi
        have hx := P.Psi_x0_le k
        change (m : ℝ) * (P.c0 * P.Psi (P.x0 k)) ≤ (m : ℝ) * P.c0 * ((17 / 16 : ℝ) * P.x0 k)
        nlinarith
      have hV := (wBall_bds W hm hc0p hwb hwa x (by linarith : 2 < ρ1 k)).1
      have hsub : Icc (-P.R k) (-P.R k + 1) ⊆ Icc (u₀ - ρ1 k + 2) (u₀ + ρ1 k - 2) :=
        Icc_subset_Icc (by dsimp [ρ1, MSParams.x0]; linarith) (by dsimp [ρ1, MSParams.x0]; linarith)
      have hpt : ∀ u ∈ Icc (-P.R k) (-P.R k + 1), exp (-((m : ℝ) * P.c0)) *
            exp ((m : ℝ) * P.c0 * ((29 / 20 : ℝ) * P.R k)) ≤
          exp (∑ i : Fin m, (W.w i ((ρ1 k + u₀ + u) / 2) - W.w i u)) := fun u hu => by
        have hu_neg : u ≤ 0 := by linarith [hu.2]
        have hpu : P.Psi u = u := P.Psi_of_nonpos hu_neg
        have hpm := P.Psi_ge_id ((ρ1 k + u₀ + u) / 2)
        have hdiff : (29 / 20 : ℝ) * P.R k - 1 ≤ P.Psi ((ρ1 k + u₀ + u) / 2) - P.Psi u := by
          have he : (ρ1 k + u₀ + u) / 2 - u = P.R k - u / 2 - u₀ / 2 := by
            dsimp [ρ1, MSParams.x0]; ring
          linarith [hu.2, hu_abs.2]
        change _ ≤ exp (∑ _i : Fin m, (P.c0 * P.Psi ((ρ1 k + u₀ + u) / 2) - P.c0 * P.Psi u))
        rw [sum_const, card_univ, card_fin, nsmul_eq_mul, ← exp_add]
        exact exp_le_exp.mpr (by nlinarith)
      have hct : Continuous (fun u : ℝ =>
          exp (∑ i : Fin m, (W.w i ((ρ1 k + u₀ + u) / 2) - W.w i u))) :=
        wKer_cont W _ _
      have hint : exp (-((m : ℝ) * P.c0)) * exp ((m : ℝ) * P.c0 * ((29 / 20 : ℝ) * P.R k)) ≤
          ∫ u in Icc (u₀ - ρ1 k + 2) (u₀ + ρ1 k - 2),
            exp (∑ i : Fin m, (W.w i ((ρ1 k + u₀ + u) / 2) - W.w i u)) := by
        have hc : ∫ _u in Icc (-P.R k) (-P.R k + 1), exp (-((m : ℝ) * P.c0)) *
              exp ((m : ℝ) * P.c0 * ((29 / 20 : ℝ) * P.R k)) =
            exp (-((m : ℝ) * P.c0)) * exp ((m : ℝ) * P.c0 * ((29 / 20 : ℝ) * P.R k)) := by
          rw [setIntegral_const, smul_eq_mul,
            volume_real_Icc_of_le (by linarith : -P.R k ≤ -P.R k + 1)]
          ring
        rw [← hc]
        exact (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hct.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hpt).trans
          (setIntegral_mono_set (hct.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall fun _ => (exp_pos _).le) hsub.eventuallyLE)
      have hV_lb : ((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m * exp (-((m : ℝ) * P.c0))) *
          exp ((m : ℝ) * P.c0 * ((29 / 20 : ℝ) * P.R k)) ≤ ballVolume μ x (ρ1 k) := by
        rw [mul_assoc]
        exact (mul_le_l hint (by positivity)).trans hV
      have hVpos := (wVol_bpos W x (by linarith : 0 < ρ1 k)).1
      have hexp_gap : exp ((m : ℝ) * P.c0 * ((17 / 16 : ℝ) * P.R k)) ≤
          exp (-((3 / 10 : ℝ) * ((m : ℝ) * P.c0)) * P.R k) *
            exp ((m : ℝ) * P.c0 * ((29 / 20 : ℝ) * P.R k)) := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by nlinarith)
      unfold orbitalVolumeRatio; rw [div_le_iff₀ hVpos]
      calc (orbitalCount Γ x (ρ1 k) : ℝ)
          ≤ (2 * layerConst P.c0 + 1) ^ m * (exp (-((3 / 10 : ℝ) * ((m : ℝ) * P.c0)) * P.R k) *
                exp ((m : ℝ) * P.c0 * ((29 / 20 : ℝ) * P.R k))) :=
            hN_ub.trans (mul_le_l hexp_gap
              (by have := lC_pos hc0p; positivity))
        _ = C_val * exp (-((3 / 10 : ℝ) * ((m : ℝ) * P.c0)) * P.R k) *
              (((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m * exp (-((m : ℝ) * P.c0))) *
                exp ((m : ℝ) * P.c0 * ((29 / 20 : ℝ) * P.R k))) := by
            dsimp only [C_val]; field_simp
        _ ≤ C_val * exp (-((3 / 10 : ℝ) * ((m : ℝ) * P.c0)) * P.R k) *
              ballVolume μ x (ρ1 k) :=
            mul_le_l hV_lb (by positivity)
    have hzero : Tendsto (fun k =>
        C_val * exp (-((3 / 10 : ℝ) * ((m : ℝ) * P.c0)) * P.R k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => ((3 / 10 : ℝ) * ((m : ℝ) * P.c0)) * P.R k) atTop atTop :=
        P.R_tendsto.const_mul_atTop (by positivity)
      have h2 : Tendsto (fun k =>
          exp (-(((3 / 10 : ℝ) * ((m : ℝ) * P.c0)) * P.R k))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp h1
      simpa [neg_mul] using h2.const_mul C_val
    exact squeeze_zero' (Eventually.of_forall fun k => hrat_nn (ρ1 k))
      (eventually_atTop.mpr ⟨K₀, hbd⟩) hzero
  let ρ2 : ℕ → ℝ := fun k => 2 * (P.x2 k - u₀)
  have hρ2t : Tendsto ρ2 atTop atTop := by
    have hx2_ge : ∀ k, P.R k ≤ P.x2 k := fun k => by
      unfold MSParams.x2; rw [hPL]; nlinarith [P.R_pos k, P.T_pos, hL]
    exact (Filter.tendsto_atTop_add_const_right atTop (-u₀)
      (tendsto_atTop_mono hx2_ge P.R_tendsto)).const_mul_atTop zero_lt_two
  obtain ⟨cpk, K₁, hcpk, hpeak⟩ := sQP_pk hm P ha2 hδ hL hδL hPa hPa' hPL x
  have hli : Filter.liminf (orbitalVolumeRatio μ Γ x) atTop = 0 := by
    have _ := hcobA
    refine le_antisymm ?_ (le_liminf_of_le hbddA.isCobounded_ge (Eventually.of_forall hrat_nn))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hfreq : ∃ᶠ ρ in atTop, orbitalVolumeRatio μ Γ x ρ ≤ ε := by
      rw [frequently_atTop]
      intro R
      obtain ⟨k₁, hk₁⟩ := (eventually_atTop.mp (hρ1t.eventually_ge_atTop R))
      obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (hvalley.eventually (ge_mem_nhds hε))
      exact ⟨ρ1 (max k₁ k₂), hk₁ _ (le_max_left _ _), hk₂ _ (le_max_right _ _)⟩
    exact liminf_le_of_frequently_le hfreq hbddB
  have hls : 0 < Filter.limsup (orbitalVolumeRatio μ Γ x) atTop := by
    refine lt_of_lt_of_le hcpk ?_
    refine le_limsup_of_frequently_le ?_ hbddA
    rw [frequently_atTop]
    intro R
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hρ2t.eventually_ge_atTop R)
    exact ⟨ρ2 (max k₁ K₁), hk₁ _ (le_max_left _ _), hpeak _ (le_max_right _ _)⟩
  have hnqd : ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x := by
    rintro ⟨ρ₀, _, C, hC, hqd⟩
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hρ1t.eventually_ge_atTop (max ρ₀ 1))
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp
      (hvalley.eventually (gt_mem_nhds (div_pos hcpk (mul_pos zero_lt_two hC))))
    let k : ℕ := max (max k₁ k₂) K₁
    have hr1 : ρ₀ ≤ ρ1 k := (le_max_left _ _).trans
      (hk₁ k ((le_max_left _ _).trans (le_max_left _ _)))
    have hr12 : ρ1 k ≤ ρ2 k := by
      have ho := P.stage_order k
      dsimp [ρ1, ρ2]; linarith [ho.1, ho.2.1]
    have hv : orbitalVolumeRatio μ Γ x (ρ1 k) < cpk / (2 * C) :=
      hk₂ k ((le_max_right _ _).trans (le_max_left _ _))
    have hp : cpk ≤ orbitalVolumeRatio μ Γ x (ρ2 k) := hpeak k (le_max_right _ _)
    have hq := hqd _ _ (lt_of_lt_of_le zero_lt_one
      ((le_max_right _ _).trans (hk₁ k ((le_max_left _ _).trans (le_max_left _ _))))) hr1 hr12
    have hmul : C * orbitalVolumeRatio μ Γ x (ρ1 k) < cpk / 2 := by
      calc C * orbitalVolumeRatio μ Γ x (ρ1 k) < C * (cpk / (2 * C)) :=
            mul_lt_mul_of_pos_left hv hC
        _ = cpk / 2 := by field_simp [hC.ne']
    linarith
  exact ⟨hli, hbddA, hls, hnqd,
    fun had => hnqd (isOrbitalVolumeQuasiDecreasing_of_isAsymptoticallyDecreasing had)⟩

/-- Sharp super-`1/4`-pinched finitely generated counterexample (`κ > 4`, all `n ≥ 2`). -/
theorem superQuarterPinched_fg_counterexample (n : ℕ) (hn : 2 ≤ n) (κ : ℝ) (hκ : 4 < κ) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsRiemannianManifold (𝓡 n) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)),
      IsCartanHadamardManifold n M ∧
      HasPinchedSectionalCurvature n M (-κ) (-1) ∧
      IsRiemannianVolume n M μ ∧
      IsDiscreteIsometrySubgroup Γ ∧
      Group.FG Γ ∧
      Nonempty (Γ ≃* Multiplicative (Fin (n - 1) → ℤ)) ∧
      ∀ x : M, Filter.liminf (orbitalVolumeRatio μ Γ x) atTop = 0 ∧
        IsBoundedUnder (· ≤ ·) atTop (orbitalVolumeRatio μ Γ x) ∧
        0 < Filter.limsup (orbitalVolumeRatio μ Γ x) atTop ∧
        ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x ∧
        ¬ IsAsymptoticallyDecreasing (orbitalVolumeRatio μ Γ x) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 0 < m := by omega
  have hmrp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrtκ : 2 < sqrt κ := by
    have h4 : (2 : ℝ) = sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
    rw [h4]
    exact sqrt_lt_sqrt (by norm_num) hκ
  let a : ℝ := (2 + sqrt κ) / 2
  have ha2 : 2 < a := by dsimp [a]; linarith
  have ha_sq : a ^ 2 < κ := by
    have hlt : a < sqrt κ := by dsimp [a]; linarith
    calc a ^ 2 < (sqrt κ) ^ 2 := by nlinarith
      _ = κ := sq_sqrt (by linarith)
  let δ : ℝ := a - 2
  have hδ : 0 < δ := sub_pos.mpr ha2
  let L : ℝ := 4 / δ
  have hL : 0 < L := div_pos (by norm_num) hδ
  let η : ℝ := (1 / 2 : ℝ) * min (1 / 2) ((κ - a ^ 2) / (1 + κ))
  have hη0 : 0 < η := by
    have hgap : 0 < (κ - a ^ 2) / (1 + κ) := div_pos (sub_pos.mpr ha_sq) (by linarith)
    dsimp [η]; positivity
  have hη1 : η ≤ 1 / 2 := by
    have hm1 : min (1 / 2 : ℝ) ((κ - a ^ 2) / (1 + κ)) ≤ 1 / 2 := min_le_left _ _
    dsimp [η]; linarith
  have hpinch : (a ^ 2 + η) / (1 - η) ≤ κ := by
    have h1 : 0 < 1 - η := by linarith
    rw [div_le_iff₀ h1]
    have hle : η ≤ (κ - a ^ 2) / (1 + κ) := by
      have hm2 : min (1 / 2 : ℝ) ((κ - a ^ 2) / (1 + κ)) ≤ (κ - a ^ 2) / (1 + κ) :=
        min_le_right _ _
      have hpos : 0 < (κ - a ^ 2) / (1 + κ) := div_pos (sub_pos.mpr ha_sq) (by linarith)
      dsimp [η]; linarith
    have hmul : η * (1 + κ) ≤ κ - a ^ 2 := (le_div_iff₀ (by linarith : 0 < 1 + κ)).mp hle
    linarith
  let P : MSParams := ⟨a, L, η, by linarith, hL, hη0, hη1⟩
  let W : WarpingData m := isotropicWarping m P.psi P.psi_contDiff
  have hc0p : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  have hwb : ∀ (i : Fin m) (u : ℝ), P.c0 ≤ deriv (W.w i) u := fun _ u => (P.psi_db u).1
  have hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ P.c0 * P.a := fun _ u => (P.psi_db u).2
  have hcurv : HasPinchedSectionalCurvature (m + 1) (WarpedSpace W) (-κ) (-1) := by
    refine warped_hasPinchedSectionalCurvature W (fun _ u => ⟨?_, ?_⟩) (fun _ _ _ u => ⟨?_, ?_⟩)
    · have h1 := (P.psi_rc u).1
      change -κ ≤ deriv (deriv P.psi) u - deriv P.psi u ^ 2
      have he : -(P.a ^ 2 + P.η) / (1 - P.η) = -((a ^ 2 + η) / (1 - η)) := by
        change -(a ^ 2 + η) / (1 - η) = _; ring
      rw [he] at h1; linarith
    · exact (P.psi_rc u).2
    · have hhi := (P.psi_db u).2
      have hlo := (P.psi_db u).1
      have hprod : deriv P.psi u * deriv P.psi u ≤ P.c0 ^ 2 * a ^ 2 := by
        change deriv P.psi u * deriv P.psi u ≤ P.c0 ^ 2 * P.a ^ 2; nlinarith
      have hle : P.c0 ^ 2 * a ^ 2 ≤ κ := by
        rw [P.c0_sq]
        have h1 : 0 < 1 - η := by linarith
        calc 1 / (1 - P.η) * a ^ 2 = a ^ 2 / (1 - η) := by ring
          _ ≤ (a ^ 2 + η) / (1 - η) := div_le_r (by linarith) h1.le
          _ ≤ κ := hpinch
      change -κ ≤ -(deriv P.psi u * deriv P.psi u); linarith
    · have hlo := (P.psi_db u).1
      have h1 := P.one_le_c0
      change -(deriv P.psi u * deriv P.psi u) ≤ -1; nlinarith
  refine ⟨WarpedSpace W, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    warpedVolume W, warpedLatticeSubgroup W,
    warped_isCartanHadamardManifold W (fun _ u => hc0p.le.trans (P.psi_db u).1)
      (fun _ u => by
        change deriv (deriv P.psi) u ≤ deriv P.psi u ^ 2
        linarith [(P.psi_rc u).2]),
    hcurv, warpedVolume_isRiemannianVolume W,
    wLat_disc W hc0p hwb,
    wLat_fg W,
    ⟨warpedLatticeSubgroupEquiv W⟩, ?_⟩
  exact sQP_pt hm P ha2 hδ hL (mul_div_cancel₀ 4 hδ.ne')
    (by change a = 2 + δ; dsimp [δ]; ring) (by dsimp [δ]; ring) rfl
private lemma cPH_pk {m : ℕ} (hm : 0 < m)
    (P : MSParams) (W : WarpingData m) {a : ℝ} (ha_def : a = 2 * (m : ℝ) + 5)
    (hPa : P.a = a) (hPL : P.L = 1) (hwi0 : W.w ⟨0, hm⟩ = P.psi)
    (hwb : ∀ (i : Fin m) (u : ℝ), P.c0 ≤ deriv (W.w i) u)
    (hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ P.c0 * a)
    (hsw : ∀ v u : ℝ, ∑ i : Fin m, (W.w i v - W.w i u) =
      P.c0 * ((P.Psi v - P.Psi u) + ((m : ℝ) - 1) * (v - u)))
    (x : WarpedSpace W) (k : ℕ)
    (hRk_u : 10 * |x.coords.ofLp 0| + 10 * P.T + 10 ≤ P.R k) :
    let u₀ : ℝ := x.coords.ofLp 0
    let M_c : ℝ := (a + (m : ℝ)) * P.T + (a + 3 * (m : ℝ) + 2) * |u₀|
    let c_p : ℝ := exp (-(P.c0 * a) / 2) / ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c))
    c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) ≤
      orbitalVolumeRatio (warpedVolume W) (warpedCyclicSubgroup W hm) x (2 * (P.x2 k - u₀)) := by
  have ha1 : 1 < a := by rw [ha_def]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hc0p : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  let u₀ : ℝ := x.coords.ofLp 0
  let Γ := warpedCyclicSubgroup W hm
  let μ := warpedVolume W
  let ρ2 : ℝ := 2 * (P.x2 k - u₀)
  let M_c : ℝ := (a + (m : ℝ)) * P.T + (a + 3 * (m : ℝ) + 2) * |u₀|
  let c_p : ℝ := exp (-(P.c0 * a) / 2) / ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c))
  have hu_abs : -|u₀| ≤ u₀ ∧ u₀ ≤ |u₀| := abs_le.mp le_rfl
  have hT := P.T_pos
  have ho := P.stage_order k
  have hx2_eq : P.x2 k = 2 * P.R k + P.T := by unfold MSParams.x2; rw [hPL]; ring
  have hρ2_6 : 6 ≤ ρ2 := by dsimp [ρ2]; linarith
  have hN := (wCyc_bds W hm hc0p hwb hwa x (by linarith : 2 ≤ ρ2)).1
  have hmid : x.coords.ofLp 0 + ρ2 / 2 = P.x2 k := by change u₀ + ρ2 / 2 = _; dsimp [ρ2]; ring
  have hN_lb : exp (-(P.c0 * a) / 2) * exp (P.c0 * P.Psi (P.x2 k)) ≤
      (orbitalCount Γ x ρ2 : ℝ) := by rw [hwi0, hmid] at hN; exact hN
  have hpt : ∀ u ∈ Icc (u₀ - ρ2) (u₀ + ρ2),
      (P.Psi ((ρ2 + u₀ + u) / 2) - P.Psi u) + ((m : ℝ) - 1) * ((ρ2 + u₀ + u) / 2 - u) ≤
      P.Psi (P.x2 k) + 2 * ((m : ℝ) - 1) * P.R k + M_c := fun u hu => by
    have harg : (ρ2 + u₀ + u) / 2 = P.x2 k + u / 2 - u₀ / 2 := by dsimp [ρ2]; ring
    have hsh : P.Psi ((ρ2 + u₀ + u) / 2) - P.Psi (P.x2 k + u / 2) ≤ a * |u₀| / 2 := by
      rw [harg]
      rcases le_total 0 u₀ with hu0 | hu0
      · have h := (P.Psi_sb (by linarith : P.x2 k + u / 2 - u₀ / 2 ≤ P.x2 k + u / 2)).1
        have hnn : 0 ≤ a * |u₀| / 2 := by positivity
        linarith
      · have h := (P.Psi_sb (by linarith : P.x2 k + u / 2 ≤ P.x2 k + u / 2 - u₀ / 2)).2
        rw [abs_of_nonpos hu0]; rw [hPa] at h; linarith
    have hu_top : u ≤ P.x0 (k + 1) := by
      have h1 : u ≤ 2 * P.x2 k + |u₀| := by dsimp [ρ2] at hu; linarith [hu.2, hu_abs.1]
      have hrel : 20 * a * P.x3 k = P.x0 (k + 1) := by rw [← hPa]; exact ho.2.2.2.1
      have hx23 : P.x2 k < P.x3 k := ho.2.2.1
      have hx3p : 0 < P.x3 k := by linarith
      have h20 : 20 * P.x3 k ≤ 20 * a * P.x3 k := by have := mul_le_r ha1.le hx3p.le; linarith
      linarith
    obtain ⟨hc1, hc2, hc3⟩ := P.Psi_pk k hu_top
    have hlin : ((m : ℝ) - 1) * ((ρ2 + u₀ + u) / 2 - u) ≤
        ((m : ℝ) - 1) * (2 * P.R k + P.T - u / 2 + |u₀| / 2) :=
      mul_le_l (by rw [harg, hx2_eq]; linarith [hu_abs.1]) hm1_nn
    rcases le_total 0 u with hu0 | hu0
    · have h1 := hc1 hu0; rw [hPa] at h1
      have hlu : ((m : ℝ) - 1) * (-u / 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm1_nn (by linarith)
      have hM : (a - 1) * P.T + ((m : ℝ) - 1) * P.T +
          (a / 2 + ((m : ℝ) - 1) / 2) * |u₀| ≤ M_c := by
        dsimp [M_c]
        have h1' := mul_le_r
          (by linarith : a / 2 + ((m : ℝ) - 1) / 2 ≤ a + 3 * (m : ℝ) + 2) (abs_nonneg u₀)
        linarith
      linarith
    · by_cases hpl : -2 * P.R k ≤ u
      · have h2 := hc2 (by rw [hPL]; linarith) hu0
        have hcoef : (P.a / 2 - 1 - ((m : ℝ) - 1) / 2) * u ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by rw [hPa, ha_def]; linarith) hu0
        have hM : ((m : ℝ) - 1) * P.T + (a / 2 + ((m : ℝ) - 1) / 2) * |u₀| ≤ M_c := by
          dsimp [M_c]
          have h1' := mul_le_r
            (by linarith : a / 2 + ((m : ℝ) - 1) / 2 ≤ a + 3 * (m : ℝ) + 2) (abs_nonneg u₀)
          have h2' := mul_le_r
            (by linarith : (m : ℝ) - 1 ≤ a + (m : ℝ)) hT.le
          linarith
        linarith
      · have h3 := hc3 (by rw [hPL]; linarith)
        rw [hPL, mul_one] at h3
        have hu_lo : -(4 * P.R k + 2 * P.T + 3 * |u₀|) ≤ u := by
          dsimp [ρ2] at hu; linarith [hu.1, hx2_eq, hu_abs.1]
        have hmu : -(m : ℝ) * (u / 2) ≤ (m : ℝ) * (2 * P.R k + P.T + (3 / 2 : ℝ) * |u₀|) := by
          have hm0 := mul_le_l
            (by linarith : -u / 2 ≤ 2 * P.R k + P.T + (3 / 2 : ℝ) * |u₀|)
            (Nat.cast_nonneg (α := ℝ) m)
          linarith
        have hR_coef : -(P.a - 1) * P.R k + 2 * ((m : ℝ) - 1) * P.R k +
            2 * (m : ℝ) * P.R k ≤ 2 * ((m : ℝ) - 1) * P.R k := by
          rw [hPa, ha_def]
          have he : -(2 * (m : ℝ) + 5 - 1) * P.R k + 2 * ((m : ℝ) - 1) * P.R k +
              2 * (m : ℝ) * P.R k = -4 * P.R k + 2 * ((m : ℝ) - 1) * P.R k := by ring
          rw [he]; linarith
        have hM : ((m : ℝ) - 1) * P.T + (m : ℝ) * P.T +
            (a / 2 + ((m : ℝ) - 1) / 2 + (3 / 2 : ℝ) * (m : ℝ)) * |u₀| ≤ M_c := by
          dsimp [M_c]
          have h1' := mul_le_r
            (by linarith : a / 2 + ((m : ℝ) - 1) / 2 + (3 / 2 : ℝ) * (m : ℝ) ≤
              a + 3 * (m : ℝ) + 2) (abs_nonneg u₀)
          have h2' := mul_le_r
            (by rw [ha_def]; linarith : ((m : ℝ) - 1) + (m : ℝ) ≤ a + (m : ℝ)) hT.le
          linarith
        linarith
  have hV := (wBall_bds W hm hc0p hwb hwa x (by linarith : 2 < ρ2)).2
  have hlen : 2 * ρ2 ≤ 10 * P.R k := by dsimp [ρ2]; linarith [hu_abs.1]
  have hct : Continuous (fun u : ℝ =>
      exp (∑ i : Fin m, (W.w i ((ρ2 + u₀ + u) / 2) - W.w i u))) :=
    wKer_cont W _ _
  have hint : ∫ u in Icc (u₀ - ρ2) (u₀ + ρ2),
      exp (∑ i : Fin m, (W.w i ((ρ2 + u₀ + u) / 2) - W.w i u)) ≤
      10 * P.R k * exp (P.c0 * (P.Psi (P.x2 k) + 2 * ((m : ℝ) - 1) * P.R k + M_c)) := by
    have hle := setIntegral_mono_on (μ := volume)
      (hct.continuousOn.integrableOn_compact isCompact_Icc)
      (integrableOn_const (C := exp (P.c0 * (P.Psi (P.x2 k) + 2 * ((m : ℝ) - 1) * P.R k + M_c)))
        (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun u hu => by
        rw [hsw]; exact exp_le_exp.mpr (mul_le_l (hpt u hu) hc0p.le)
    rw [setIntegral_const, smul_eq_mul,
      volume_real_Icc_of_le (by linarith : u₀ - ρ2 ≤ u₀ + ρ2)] at hle
    have hsub : (u₀ + ρ2) - (u₀ - ρ2) = 2 * ρ2 := by ring
    rw [hsub] at hle; exact hle.trans (mul_le_r hlen (exp_pos _).le)
  have hV_ub : ballVolume μ x ρ2 ≤ ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c)) * P.R k *
        exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
        exp (P.c0 * P.Psi (P.x2 k)) := by
    refine hV.trans ((mul_le_l hint
      (by have := lC_pos hc0p; positivity)).trans_eq ?_)
    have hex : P.c0 * (P.Psi (P.x2 k) + 2 * ((m : ℝ) - 1) * P.R k + M_c) =
        P.c0 * P.Psi (P.x2 k) + P.c0 * (2 * ((m : ℝ) - 1)) * P.R k + P.c0 * M_c := by ring
    rw [hex, exp_add, exp_add]; ring
  have hVpos := (wVol_bpos W x (by linarith : 0 < ρ2)).1
  have hRp : 0 < P.R k := by linarith
  unfold orbitalVolumeRatio; rw [le_div_iff₀ hVpos]
  calc c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) * ballVolume μ x ρ2
      ≤ c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
          (((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c)) * P.R k *
            exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
            exp (P.c0 * P.Psi (P.x2 k))) :=
        mul_le_l hV_ub (by have := lC_pos hc0p; positivity)
    _ = exp (-(P.c0 * a) / 2) * exp (P.c0 * P.Psi (P.x2 k)) := by
        have hcan : exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
            exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) = 1 := by
          rw [← exp_add]
          have hz : -P.c0 * (2 * ((m : ℝ) - 1)) * P.R k +
              P.c0 * (2 * ((m : ℝ) - 1)) * P.R k = 0 := by ring
          rw [hz, exp_zero]
        dsimp only [c_p]
        have hD : (2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c) ≠ 0 := by
          have := lC_pos hc0p; positivity
        calc exp (-(P.c0 * a) / 2) /
                ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c)) *
                (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
                (((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c)) * P.R k *
                  exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
                  exp (P.c0 * P.Psi (P.x2 k)))
            = exp (-(P.c0 * a) / 2) * (exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) *
                  exp (P.c0 * (2 * ((m : ℝ) - 1)) * P.R k)) *
                exp (P.c0 * P.Psi (P.x2 k)) := by
              have hL0 : (2 * layerConst P.c0) ^ m ≠ 0 := by have := lC_pos hc0p; positivity
              field_simp [hD, hRp.ne', hL0]
          _ = exp (-(P.c0 * a) / 2) * exp (P.c0 * P.Psi (P.x2 k)) := by
              rw [hcan, mul_one]
    _ ≤ (orbitalCount Γ x ρ2 : ℝ) := hN_lb
private lemma cPH_pt {m : ℕ} (hm : 0 < m)
    (P : MSParams) (W : WarpingData m) {a : ℝ} (ha_def : a = 2 * (m : ℝ) + 5)
    (hPa : P.a = a) (hPL : P.L = 1) (hwi0 : W.w ⟨0, hm⟩ = P.psi)
    (hwb : ∀ (i : Fin m) (u : ℝ), P.c0 ≤ deriv (W.w i) u)
    (hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ P.c0 * a)
    (hsw : ∀ v u : ℝ, ∑ i : Fin m, (W.w i v - W.w i u) =
      P.c0 * ((P.Psi v - P.Psi u) + ((m : ℝ) - 1) * (v - u)))
    (x : WarpedSpace W) :
    ¬ IsOrbitalVolumeQuasiDecreasing (warpedVolume W) (warpedCyclicSubgroup W hm) x ∧
      ¬ IsAsymptoticallyDecreasing
          (orbitalVolumeRatio (warpedVolume W) (warpedCyclicSubgroup W hm) x) := by
  have ha1 : 1 < a := by rw [ha_def]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have _ := ha1
  have hc0p : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  let Γ := warpedCyclicSubgroup W hm
  let μ := warpedVolume W
  let u₀ : ℝ := x.coords.ofLp 0
  let ρ1 : ℕ → ℝ := fun k => 2 * (P.x0 k - u₀)
  let ρ2 : ℕ → ℝ := fun k => 2 * (P.x2 k - u₀)
  have hnqd : ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x := by
    refine not_qd_jmp ?_
    intro ρ₀ C _ hC
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    let C_v : ℝ := (2 * layerConst P.c0 + 1) / ((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m *
        exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))))
    have hC_v : 0 < C_v := by have := lC_pos hc0p; positivity
    let M_c : ℝ := (a + (m : ℝ)) * P.T + (a + 3 * (m : ℝ) + 2) * |u₀|
    let c_p : ℝ := exp (-(P.c0 * a) / 2) / ((2 * layerConst P.c0) ^ m * 10 * exp (P.c0 * M_c))
    have hc_p : 0 < c_p := by have := lC_pos hc0p; positivity
    have hrtop : Tendsto
        (fun k => (c_p / C_v) * (exp ((1 / 5 : ℝ) * P.c0 * P.R k))) atTop atTop :=
      (tendsto_exp_atTop.comp
        (P.R_tendsto.const_mul_atTop (by positivity))).const_mul_atTop (by positivity)
    have hthresh : max 100 (max (10 * |u₀| + 10 * P.T + 10) (|ρ₀| + |u₀| + 10)) ≤
        max 100 (max (10 * |u₀| + 10 * P.T + 10) (|ρ₀| + |u₀| + 10)) := le_rfl
    obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (P.R_tendsto.eventually_ge_atTop
      (max (100 / ((1 / 10 : ℝ) * P.c0) ^ 2 + 100)
        (max (10 * |u₀| + 10 * P.T + 10) (|ρ₀| + |u₀| + 10))))
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.mp (hrtop.eventually_gt_atTop C)
    let k : ℕ := max k₁ k₂
    have hRka := hk₁ k (le_max_left _ _)
    have hRke : 100 / ((1 / 10 : ℝ) * P.c0) ^ 2 + 100 ≤ P.R k := (le_max_left _ _).trans hRka
    have hRk_u : 10 * |u₀| + 10 * P.T + 10 ≤ P.R k :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hRka
    have hRk_ρ : |ρ₀| + |u₀| + 10 ≤ P.R k :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hRka
    have hu_abs : -|u₀| ≤ u₀ ∧ u₀ ≤ |u₀| := abs_le.mp le_rfl
    have hρ₀_abs : -|ρ₀| ≤ ρ₀ ∧ ρ₀ ≤ |ρ₀| := abs_le.mp le_rfl
    have hT := P.T_pos
    have ho := P.stage_order k
    have hρ1_ge : ρ₀ ≤ ρ1 k := by dsimp [ρ1, MSParams.x0]; linarith
    have hρ1_6 : 6 ≤ ρ1 k := by dsimp [ρ1, MSParams.x0]; linarith
    have hρ12 : ρ1 k ≤ ρ2 k := by dsimp [ρ1, ρ2]; linarith [ho.1, ho.2.1]
    have hρ2_6 : 6 ≤ ρ2 k := hρ1_6.trans hρ12
    have hvub : orbitalVolumeRatio μ Γ x (ρ1 k) ≤
        C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) := by
      have hN := (wCyc_bds W hm hc0p hwb hwa x
        (by linarith : 2 ≤ ρ1 k)).2
      have hmid : x.coords.ofLp 0 + ρ1 k / 2 = P.x0 k := by change u₀ + _ = _; dsimp [ρ1]; ring
      have hN_ub : (orbitalCount Γ x (ρ1 k) : ℝ) ≤
          (2 * layerConst P.c0 + 1) * exp (P.c0 * ((17 / 16 : ℝ) * P.R k)) := by
        have h1 : 1 ≤ exp (P.psi (P.x0 k)) := one_le_exp (mul_nonneg hc0p.le
            ((by change (0 : ℝ) ≤ P.R k; linarith : 0 ≤ P.x0 k).trans (P.Psi_ge_id _)))
        have hle1 : (orbitalCount Γ x (ρ1 k) : ℝ) ≤
            (2 * layerConst P.c0 + 1) * exp (P.psi (P.x0 k)) := by
          rw [hwi0, hmid] at hN; change (orbitalCount Γ x (ρ1 k) : ℝ) ≤ _ at hN; linarith
        refine hle1.trans (mul_le_l (exp_le_exp.mpr ?_)
          (by have := lC_pos hc0p; positivity))
        unfold MSParams.psi; exact mul_le_l (P.Psi_x0_le k) hc0p.le
      have hV := (wBall_bds W hm hc0p hwb hwa x (by linarith : 2 < ρ1 k)).1
      have hsub : Icc (u₀ - ρ1 k + 2) (u₀ - ρ1 k + 3) ⊆ Icc (u₀ - ρ1 k + 2) (u₀ + ρ1 k - 2) :=
        Icc_subset_Icc le_rfl (by linarith)
      let E_v : ℝ := (2 * (m : ℝ)) * P.R k
      have hpt : ∀ u ∈ Icc (u₀ - ρ1 k + 2) (u₀ - ρ1 k + 3),
          exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))) * exp (P.c0 * E_v) ≤
          exp (∑ i : Fin m, (W.w i ((ρ1 k + u₀ + u) / 2) - W.w i u)) := fun u hu => by
        rw [hsw, ← exp_add]
        refine exp_le_exp.mpr ?_
        have hpu : P.Psi u = u :=
          P.Psi_of_nonpos (by dsimp [ρ1, MSParams.x0] at hu; linarith [hu.2, hu_abs.2])
        have hpm := P.Psi_ge_id ((ρ1 k + u₀ + u) / 2)
        have h2 : 2 * P.R k - 2 * (|u₀| + 1) ≤ (ρ1 k + u₀ + u) / 2 - u := by
          have he : (ρ1 k + u₀ + u) / 2 - u = (ρ1 k + u₀ - u) / 2 := by ring
          rw [he]; dsimp [ρ1, MSParams.x0] at hu ⊢; linarith [hu.2, hu_abs.2]
        have h1 : 2 * P.R k - 2 * (|u₀| + 1) ≤ P.Psi ((ρ1 k + u₀ + u) / 2) - P.Psi u := by linarith
        have h3 : ((m : ℝ) - 1) * (2 * P.R k - 2 * (|u₀| + 1)) ≤
            ((m : ℝ) - 1) * ((ρ1 k + u₀ + u) / 2 - u) :=
          mul_le_l h2 hm1_nn
        have h4 : E_v - (m : ℝ) * (2 * (|u₀| + 1)) ≤ (P.Psi ((ρ1 k + u₀ + u) / 2) - P.Psi u) +
            ((m : ℝ) - 1) * ((ρ1 k + u₀ + u) / 2 - u) := by dsimp [E_v]; linarith
        nlinarith
      have hct : Continuous (fun u : ℝ =>
          exp (∑ i : Fin m, (W.w i ((ρ1 k + u₀ + u) / 2) - W.w i u))) :=
        wKer_cont W _ _
      have hint : exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))) * exp (P.c0 * E_v) ≤
          ∫ u in Icc (u₀ - ρ1 k + 2) (u₀ + ρ1 k - 2),
            exp (∑ i : Fin m, (W.w i ((ρ1 k + u₀ + u) / 2) - W.w i u)) := by
        have hc : ∫ _u in Icc (u₀ - ρ1 k + 2) (u₀ - ρ1 k + 3),
            exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))) * exp (P.c0 * E_v) =
            exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1)))) * exp (P.c0 * E_v) := by
          rw [setIntegral_const, smul_eq_mul,
            volume_real_Icc_of_le (by linarith : u₀ - ρ1 k + 2 ≤ u₀ - ρ1 k + 3)]
          ring
        rw [← hc]
        exact (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (hct.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc hpt).trans
          (setIntegral_mono_set (hct.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall fun _ => (exp_pos _).le) hsub.eventuallyLE)
      have hV_lb : ((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m *
          exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1))))) * exp (P.c0 * E_v) ≤
          ballVolume μ x (ρ1 k) := by
        rw [mul_assoc]; exact (mul_le_l hint (by positivity)).trans hV
      have hVpos := (wVol_bpos W x (by linarith : 0 < ρ1 k)).1
      have hgap : exp (P.c0 * ((17 / 16 : ℝ) * P.R k)) ≤
          exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) * exp (P.c0 * E_v) := by
        rw [← exp_add]
        refine exp_le_exp.mpr ?_
        have hcr : 0 ≤ P.c0 * P.R k := mul_nonneg hc0p.le (by linarith)
        have hcoef : (17 / 16 : ℝ) ≤ -((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) + 2 * (m : ℝ) := by
          linarith
        have hm1 := mul_le_l hcoef hcr
        dsimp [E_v]; linarith
      unfold orbitalVolumeRatio; rw [div_le_iff₀ hVpos]
      calc (orbitalCount Γ x (ρ1 k) : ℝ)
          ≤ (2 * layerConst P.c0 + 1) * (exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) *
                exp (P.c0 * E_v)) :=
            hN_ub.trans (mul_le_l hgap
              (by have := lC_pos hc0p; positivity))
        _ = C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) *
              (((2 * exp (-(P.c0 * a)) / sqrt (m : ℝ)) ^ m *
                exp (-(P.c0 * (m : ℝ) * (2 * (|u₀| + 1))))) * exp (P.c0 * E_v)) := by
            dsimp only [C_v]; field_simp
        _ ≤ _ := mul_le_l hV_lb (by positivity)
    have _ := hρ2_6
    have hpkl : c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) ≤
        orbitalVolumeRatio μ Γ x (ρ2 k) :=
      cPH_pk hm P W ha_def hPa hPL hwi0 hwb hwa hsw x k hRk_u
    have hRp : 0 < P.R k := by linarith
    have hRle : P.R k ≤ exp ((1 / 10 : ℝ) * P.c0 * P.R k) := by
      let t : ℝ := (1 / 10 : ℝ) * P.c0 * P.R k
      have ht_nn : 0 ≤ t := by positivity
      have hquad : t ^ 2 / 2 ≤ exp t := by
        have h := sum_le_exp_of_nonneg ht_nn 3
        simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
          Nat.mul_one, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h
        linarith
      have hlarge : P.R k ≤ t ^ 2 / 2 := by
        have hs : 0 < ((1 / 10 : ℝ) * P.c0) ^ 2 := by positivity
        have h1 : 2 ≤ ((1 / 10 : ℝ) * P.c0) ^ 2 * P.R k := by
          calc (2 : ℝ) ≤ 100 := by norm_num
            _ = ((1 / 10 : ℝ) * P.c0) ^ 2 * (100 / ((1 / 10 : ℝ) * P.c0) ^ 2) := by
                field_simp [hs.ne']
            _ ≤ ((1 / 10 : ℝ) * P.c0) ^ 2 * P.R k :=
                mul_le_l (by linarith [hRke]) hs.le
        dsimp [t]
        have he : ((1 / 10 : ℝ) * P.c0 * P.R k) ^ 2 / 2 =
            (((1 / 10 : ℝ) * P.c0) ^ 2 * P.R k / 2) * P.R k := by ring
        rw [he]; exact le_mul_of_one_le_left hRp.le (by linarith)
      exact hlarge.trans hquad
    have h1 : exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) ≤ 1 / P.R k := by
      rw [exp_neg]; exact (inv_anti₀ hRp hRle).trans_eq (one_div _).symm
    have hgt : C < (c_p / C_v) * exp ((1 / 5 : ℝ) * P.c0 * P.R k) := hk₂ k (le_max_right _ _)
    refine ⟨ρ1 k, ρ2 k, by linarith, hρ1_ge, hρ12, ?_⟩
    calc C * orbitalVolumeRatio μ Γ x (ρ1 k)
        ≤ C * (C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k)) :=
          mul_le_l hvub hC.le
      _ < ((c_p / C_v) * exp ((1 / 5 : ℝ) * P.c0 * P.R k)) *
            (C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k)) :=
          mul_lt_mul_of_pos_right hgt (by positivity)
      _ = c_p * (exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) *
            exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k)) := by
          have he : (1 / 5 : ℝ) * P.c0 * P.R k +
              (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) =
              -((1 / 10 : ℝ) * P.c0 * P.R k) + -P.c0 * (2 * ((m : ℝ) - 1)) * P.R k := by ring
          have hex : exp ((1 / 5 : ℝ) * P.c0 * P.R k) *
              exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k) =
              exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) *
                exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) := by
            rw [← exp_add, ← exp_add, he]
          calc ((c_p / C_v) * exp ((1 / 5 : ℝ) * P.c0 * P.R k)) *
                  (C_v * exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k))
              = (c_p / C_v * C_v) * (exp ((1 / 5 : ℝ) * P.c0 * P.R k) *
                  exp (-P.c0 * ((3 / 10 : ℝ) + 2 * ((m : ℝ) - 1)) * P.R k)) := by ring
            _ = _ := by rw [div_mul_cancel₀ _ hC_v.ne', hex]
      _ ≤ c_p * (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) := by
          have h1' : exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) *
              exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) ≤
              (1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k) :=
            mul_le_r h1 (exp_pos _).le
          calc c_p * (exp (-((1 / 10 : ℝ) * P.c0 * P.R k)) *
                  exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k))
              ≤ c_p * ((1 / P.R k) * exp (-P.c0 * (2 * ((m : ℝ) - 1)) * P.R k)) :=
                mul_le_l h1' hc_p.le
            _ = _ := by ring
      _ ≤ orbitalVolumeRatio μ Γ x (ρ2 k) := hpkl
  exact ⟨hnqd,
    fun had => hnqd (isOrbitalVolumeQuasiDecreasing_of_isAsymptoticallyDecreasing had)⟩

/-- Infinite cyclic finitely generated counterexample in every dimension `n ≥ 2`. -/
theorem cyclic_pinchedHadamard_counterexample (n : ℕ) (hn : 2 ≤ n) :
    ∃ (M : Type) (_ : MetricSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsRiemannianManifold (𝓡 n) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (μ : Measure M) (Γ : Subgroup (M ≃ᵢ M)) (κ : ℝ),
      1 < κ ∧
      IsCartanHadamardManifold n M ∧
      HasPinchedSectionalCurvature n M (-κ) (-1) ∧
      IsRiemannianVolume n M μ ∧
      IsDiscreteIsometrySubgroup Γ ∧
      Group.FG Γ ∧
      Nonempty (Γ ≃* Multiplicative ℤ) ∧
      ∀ x : M, ¬ IsOrbitalVolumeQuasiDecreasing μ Γ x ∧
        ¬ IsAsymptoticallyDecreasing (orbitalVolumeRatio μ Γ x) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 0 < m := by omega
  let i₀ : Fin m := ⟨0, hm⟩
  let a : ℝ := 2 * (m : ℝ) + 5
  have ha1 : 1 < a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let P : MSParams := ⟨a, 1, 1 / 2, ha1, zero_lt_one, by norm_num, le_rfl⟩
  let κ : ℝ := 2 * a ^ 2 + 1
  have hκ1 : 1 < κ := by dsimp [κ]; nlinarith
  have hpinch : (P.a ^ 2 + P.η) / (1 - P.η) = κ := by
    change (a ^ 2 + 1 / 2) / (1 - 1 / 2) = 2 * a ^ 2 + 1; ring
  have hc0p : 0 < P.c0 := lt_of_lt_of_le zero_lt_one P.one_le_c0
  have hc0_sq : P.c0 ^ 2 = 2 := by rw [P.c0_sq]; change 1 / (1 - (1 / 2 : ℝ)) = 2; norm_num
  let W : WarpingData m :=
    { w := fun i => if i = i₀ then P.psi else fun u => P.c0 * u
      smooth := fun i => by
        by_cases hi : i = i₀
        · rw [if_pos hi]; exact P.psi_contDiff
        · rw [if_neg hi]; exact contDiff_const.mul contDiff_id }
  have hdlin : deriv (fun u : ℝ => P.c0 * u) = fun _ => P.c0 :=
    funext fun u => (((hasDerivAt_id u).const_mul P.c0).deriv).trans (mul_one P.c0)
  have hwb : ∀ (i : Fin m) (u : ℝ), P.c0 ≤ deriv (W.w i) u := fun i u => by
    dsimp [W]
    split_ifs
    · exact (P.psi_db u).1
    · rw [hdlin]
  have hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ P.c0 * a := fun i u => by
    dsimp [W]
    split_ifs
    · exact (P.psi_db u).2
    · rw [hdlin]; nlinarith [ha1]
  have hcurv : HasPinchedSectionalCurvature (m + 1) (WarpedSpace W) (-κ) (-1) := by
    refine warped_hasPinchedSectionalCurvature W (fun i u => ⟨?_, ?_⟩) (fun i j _ u => ⟨?_, ?_⟩)
    · dsimp [W]; split_ifs
      · have h := (P.psi_rc u).1
        rw [neg_div, hpinch] at h; exact h
      · rw [hdlin, deriv_const, zero_sub, hc0_sq]; dsimp [κ]; nlinarith
    · dsimp [W]; split_ifs
      · exact (P.psi_rc u).2
      · rw [hdlin, deriv_const, zero_sub, hc0_sq]; norm_num
    · have hi := hwa i u; have hj := hwa j u
      have hi0 := hwb i u; have hj0 := hwb j u
      have hprod : deriv (W.w i) u * deriv (W.w j) u ≤ P.c0 ^ 2 * a ^ 2 := by nlinarith
      rw [hc0_sq] at hprod; dsimp [κ]; linarith
    · have hi := hwb i u; have hj := hwb j u
      have hprod : P.c0 ^ 2 ≤ deriv (W.w i) u * deriv (W.w j) u := by nlinarith
      rw [hc0_sq] at hprod; linarith
  have hsw : ∀ v u : ℝ, ∑ i : Fin m, (W.w i v - W.w i u) =
        P.c0 * ((P.Psi v - P.Psi u) + ((m : ℝ) - 1) * (v - u)) := fun v u => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : W.w i₀ v - W.w i₀ u = P.c0 * (P.Psi v - P.Psi u) := by simp [W, MSParams.psi]; ring
    have hrest : ∑ j ∈ Finset.univ.erase i₀, (W.w j v - W.w j u) =
        ((m : ℝ) - 1) * (P.c0 * (v - u)) := by
      have hcongr : ∑ j ∈ Finset.univ.erase i₀, (W.w j v - W.w j u) =
          ∑ _j ∈ Finset.univ.erase i₀, (P.c0 * (v - u)) :=
        sum_congr rfl fun j hj => by
          have hne : j ≠ i₀ := (mem_erase.mp hj).1
          simp [W, hne]; ring
      have hcard : ((Finset.univ.erase i₀ : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), card_univ, card_fin,
          Nat.cast_sub hm, Nat.cast_one]
      rw [hcongr, sum_const, nsmul_eq_mul, hcard]
    rw [h0, hrest]; ring
  let Γ := warpedCyclicSubgroup W hm
  let μ := warpedVolume W
  refine ⟨WarpedSpace W, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    μ, Γ, κ, hκ1,
    warped_isCartanHadamardManifold W (fun i u => hc0p.le.trans (hwb i u))
      (fun i u => by
        dsimp [W]; split_ifs
        · linarith [(P.psi_rc u).2]
        · rw [hdlin, deriv_const]; exact sq_nonneg _),
    hcurv, warpedVolume_isRiemannianVolume W,
    wCyc_disc W hm hc0p hwb,
    wCyc_fg W hm,
    warpedCyclicSubgroup_equiv W hm, ?_⟩
  exact cPH_pt hm P W rfl rfl rfl (by simp [W, i₀]) hwb hwa hsw

/-- Negative resolution of MathOverflow #291593 (`user50806`) on Cartan-Hadamard manifolds. -/
theorem mathoverflow_291593 : ¬ (∀ (n : ℕ), 1 ≤ n →
      ∀ (M : Type) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (TangentSpace (𝓡 n) : M → Type _)]
        [IsRiemannianManifold (𝓡 n) M]
        [MeasurableSpace M] [BorelSpace M],
        IsCartanHadamardManifold n M →
        ∀ (μ : Measure M), IsRiemannianVolume n M μ →
        ∀ (Γ : Subgroup (M ≃ᵢ M)), IsDiscreteIsometrySubgroup Γ → Group.FG Γ →
        ∀ x : M, IsOrbitalVolumeQuasiDecreasing μ Γ x) := by
  intro hall
  obtain ⟨M, h1, h2, h3, h4, h5, h6, h7, h8, μ, Γ, _, _, hCH, _, hvol, hdisc, hfg, _, hx⟩ :=
    cyclic_pinchedHadamard_counterexample 2 (by norm_num)
  have hne : Nonempty M := hCH.2.1.toNonempty
  obtain ⟨x₀⟩ := hne
  exact (hx x₀).1 (@hall 2 (by norm_num) M h1 h2 h3 h4 h5 h6 h7 h8 hCH μ hvol Γ hdisc hfg x₀)

/-! ### Section 5: Constant sectional curvature `K ≡ -1` (real hyperbolic space `H^n`, `n ≥ 2`) -/

/-- Linear warping data `w_i(u) = u` for real hyperbolic `(m + 1)`-space `H^{m + 1}`. -/
def hypW (m : ℕ) : WarpingData m where
  w _ := id
  smooth _ := contDiff_id

/-- Real hyperbolic `(m + 1)`-space `H^{m + 1} = WarpedSpace (hypW m)`. -/
abbrev HyperbolicSpace (m : ℕ) : Type := WarpedSpace (hypW m)

/-- The canonical Riemannian volume measure `e^{-m u} du dv` on `HyperbolicSpace m`. -/
noncomputable abbrev hyperbolicVolume (m : ℕ) : Measure (HyperbolicSpace m) :=
  warpedVolume (hypW m)

/-- Basepoint `o = (u = 0, v = 0)` (i.e. -/
noncomputable def hypOrigin (m : ℕ) : HyperbolicSpace m := wMk (hypW m) 0 0

/-- Real hyperbolic space `H^{m + 1}` is a smooth Cartan-Hadamard manifold of constant sectional
curvature `-1`. -/
theorem hyperbolic_isCartanHadamardManifold (m : ℕ) :
    IsCartanHadamardManifold (m + 1) (HyperbolicSpace m) ∧
      HasConstantSectionalCurvature (m + 1) (HyperbolicSpace m) (-1) ∧
      IsRiemannianVolume (m + 1) (HyperbolicSpace m) (hyperbolicVolume m) := by
  let W := hypW m
  have hd1 : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u = 1 := fun _ _ => deriv_id _
  have hd2 : ∀ (i : Fin m) (u : ℝ), deriv (deriv (W.w i)) u = 0 := fun _ u => by
    have heq : deriv (fun s : ℝ => s) = fun _ => (1 : ℝ) := funext deriv_id
    change deriv (deriv (fun s : ℝ => s)) u = 0; rw [heq, deriv_const]
  refine ⟨warped_isCartanHadamardManifold W (fun i u => by rw [hd1]; exact zero_le_one)
      (fun i u => by rw [hd1, hd2]; norm_num),
    ⟨warpedCovariantDerivative W, warpedCovariantDerivative_isLeviCivita W, fun X Y hX hY p => ?_⟩,
    warpedVolume_isRiemannianVolume W⟩
  rw [warped_sectionalCurvature_eq W X Y hX hY p, warped_planeAreaSq_eq W p (X p) (Y p)]
  simp only [hd1, hd2, one_pow, zero_sub, mul_one, neg_mul, one_mul, Finset.sum_neg_distrib]; ring

/-! #### Upper-half-space distance formula, transitive isometries, and sharp ball-volume scaling -/

/-- Upper-half-space vertical coordinate `y(p) = exp(p_0) > 0` on `HyperbolicSpace m`. -/
noncomputable def hypY {m : ℕ} (p : HyperbolicSpace m) : ℝ := exp (p.coords.ofLp 0)

/-- Upper-half-space horizontal coordinate `v(p) ∈ ℝ^m` on `HyperbolicSpace m`. -/
noncomputable def hypV {m : ℕ} (p : HyperbolicSpace m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => p.coords.ofLp i.succ)
lemma hypY_pos {m : ℕ} (p : HyperbolicSpace m) : 0 < hypY p := exp_pos _

/-- Construct a point of `HyperbolicSpace m` from `(y, v) ∈ (0, ∞) × ℝ^m`. -/
noncomputable def hypOfUHS {m : ℕ} (y : ℝ) (v : EuclideanSpace ℝ (Fin m)) : HyperbolicSpace m :=
  wMk (hypW m) (log y) v.ofLp
@[simp] lemma hypY_ofUHS {m : ℕ} {y : ℝ} (hy : 0 < y) (v : EuclideanSpace ℝ (Fin m)) :
    hypY (hypOfUHS y v) = y := exp_log hy
@[simp] lemma hypV_ofUHS {m : ℕ} (y : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    hypV (hypOfUHS y v) = v := rfl
lemma hypOfUHS_eta {m : ℕ} (p : HyperbolicSpace m) : hypOfUHS (hypY p) (hypV p) = p := by
  unfold hypOfUHS hypY hypV; rw [log_exp]; exact warpedMk_eta (hypW m) p
lemma hyp_ext {m : ℕ} {p q : HyperbolicSpace m} (hy : hypY p = hypY q) (hv : hypV p = hypV q) :
    p = q := by
  rw [← hypOfUHS_eta p, ← hypOfUHS_eta q, hy, hv]

/-- Inverse hyperbolic cosine `arccosh(x) = log(x + √(x^2 - 1))` on `[1, ∞)`. -/
noncomputable def hAcosh (x : ℝ) : ℝ := log (x + sqrt (x ^ 2 - 1))

/-- Hyperbolic cosine invariant `1 + ((y_p - y_q)^2 + ‖v_p - v_q‖^2) / (2 y_p y_q) ≥ 1`. -/
noncomputable def hypCosh {m : ℕ} (p q : HyperbolicSpace m) : ℝ :=
  1 + ((hypY p - hypY q) ^ 2 + ‖hypV p - hypV q‖ ^ 2) / (2 * hypY p * hypY q)
private lemma hypCosh_ge_one {m : ℕ} (p q : HyperbolicSpace m) : 1 ≤ hypCosh p q := by
  have := hypY_pos p; have := hypY_pos q
  unfold hypCosh; exact le_add_of_nonneg_right (by positivity)
private lemma hypArccosh_cosh {t : ℝ} (ht : 0 ≤ t) : hAcosh (cosh t) = t := by
  unfold hAcosh
  have h1 : cosh t ^ 2 - 1 = sinh t ^ 2 := by linarith [cosh_sq_sub_sinh_sq t]
  have hs : 0 ≤ sinh t := by
    rw [Real.sinh_eq]; linarith [exp_le_exp.mpr (by linarith : -t ≤ t)]
  rw [h1, sqrt_sq hs, Real.cosh_add_sinh, log_exp]
private lemma hyp_hasDerivAt_log {x : ℝ} (hx : 0 < x) : HasDerivAt log x⁻¹ x := by
  have h1 : HasStrictDerivAt exp x (log x) := by
    simpa [exp_log hx] using Real.hasStrictDerivAt_exp (log x)
  exact (h1.hasDerivAt.of_local_left_inverse (Real.continuousAt_log hx.ne') hx.ne'
    (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => exp_log hy))
private lemma d_cosh (s : ℝ) : HasDerivAt cosh (sinh s) s := by
  have h : cosh = fun t => (exp t + exp (-t)) / 2 := funext Real.cosh_eq
  rw [h, Real.sinh_eq]
  refine (((hasDerivAt_exp s).add
    ((hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg)).div_const 2).congr_deriv (by ring)
private lemma hyp_hasDerivAt_sinh (s : ℝ) : HasDerivAt sinh (cosh s) s := by
  have h : sinh = fun t => (exp t - exp (-t)) / 2 := funext Real.sinh_eq
  rw [h, Real.cosh_eq]
  refine (((hasDerivAt_exp s).sub
    ((hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg)).div_const 2).congr_deriv (by ring)
private lemma hypArccosh_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt hAcosh (1 / sqrt (x ^ 2 - 1)) x := by
  have hsq : 0 < x ^ 2 - 1 := by nlinarith
  have hsp : 0 < sqrt (x ^ 2 - 1) := sqrt_pos.mpr hsq
  have hsum : 0 < x + sqrt (x ^ 2 - 1) := by linarith
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - 1) (2 * x) x := by
    have h := ((hasDerivAt_pow 2 x).sub_const 1)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun s : ℝ => s + sqrt (s ^ 2 - 1))
      (1 + (2 * x) / (2 * sqrt (x ^ 2 - 1))) x :=
    (hasDerivAt_id x).add (h1.sqrt hsq.ne')
  refine ((hyp_hasDerivAt_log hsum).comp x h2).congr_deriv ?_
  field_simp [hsp.ne', hsum.ne']; ring
private lemma hyp_dle {m : ℕ} (p q : HyperbolicSpace m) : dist p q ≤ hAcosh (hypCosh p q) := by
  let W := hypW m
  let y₀ : ℝ := hypY p; let y₁ : ℝ := hypY q
  let v₀ : Euc m := hypV p; let v₁ : Euc m := hypV q
  have hy₀ : 0 < y₀ := hypY_pos p; have hy₁ : 0 < y₁ := hypY_pos q
  by_cases hv : v₀ = v₁
  · have hvpq : (fun i : Fin m => p.coords.ofLp i.succ) = fun i => q.coords.ofLp i.succ :=
      funext fun i => congrArg (fun z : Euc m => z.ofLp i) hv
    have hd : dist p q ≤ |q.coords.ofLp 0 - p.coords.ofLp 0| := by
      conv_lhs => rw [← warpedMk_eta W p, ← warpedMk_eta W q, ← hvpq]
      exact warped_dist_le_vertical W _ _ _
    have hc : hypCosh p q = cosh |q.coords.ofLp 0 - p.coords.ofLp 0| := by
      have hce : cosh |q.coords.ofLp 0 - p.coords.ofLp 0| =
          cosh (q.coords.ofLp 0 - p.coords.ofLp 0) := Real.cosh_abs _
      rw [hce, Real.cosh_eq]; unfold hypCosh
      change 1 + ((y₀ - y₁) ^ 2 + ‖v₀ - v₁‖ ^ 2) / (2 * y₀ * y₁) = _
      rw [hv, sub_self, norm_zero, exp_sub, exp_neg, exp_sub]
      change 1 + ((y₀ - y₁) ^ 2 + 0 ^ 2) / (2 * y₀ * y₁) = (y₁ / y₀ + (y₁ / y₀)⁻¹) / 2
      field_simp [hy₀.ne', hy₁.ne']; ring
    rw [hc, hypArccosh_cosh (abs_nonneg _)]; exact hd
  · let d : ℝ := ‖v₁ - v₀‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hv))
    let e : Euc m := d⁻¹ • (v₁ - v₀)
    have he_norm : ∑ i : Fin m, (e.ofLp i) ^ 2 = 1 := by
      have hn : ‖e‖ = 1 := by
        rw [norm_smul, norm_of_nonneg (inv_nonneg.mpr hd.le)]; exact inv_mul_cancel₀ hd.ne'
      have h2 := congrArg (· ^ 2) hn
      rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h2
      simpa only [norm_eq_abs, sq_abs] using h2
    let τ : ℝ := (y₁ ^ 2 - y₀ ^ 2 + d ^ 2) / (2 * d)
    let vc : Euc m := v₀ + τ • e
    let R : ℝ := sqrt (y₀ ^ 2 + τ ^ 2)
    have hR_sq0 : R ^ 2 = y₀ ^ 2 + τ ^ 2 := sq_sqrt (by positivity)
    have hR_sq1 : R ^ 2 = y₁ ^ 2 + (d - τ) ^ 2 := by
      rw [hR_sq0]; dsimp only [τ]; field_simp [hd.ne']; ring
    have hR : 0 < R := sqrt_pos.mpr (by positivity)
    have ha0 : 0 < (R - τ) / y₀ := div_pos (by nlinarith [hR_sq0, sq_pos_of_pos hy₀]) hy₀
    have ha1 : 0 < (R + (d - τ)) / y₁ := div_pos (by nlinarith [hR_sq1, sq_pos_of_pos hy₁]) hy₁
    let s₀ : ℝ := log ((R - τ) / y₀)
    let s₁ : ℝ := log ((R + (d - τ)) / y₁)
    have hexp0 : exp s₀ = (R - τ) / y₀ := exp_log ha0
    have hexp0_inv : exp (-s₀) = (R + τ) / y₀ := by
      have hRt : 0 < R - τ := by nlinarith [hR_sq0, sq_pos_of_pos hy₀]
      rw [exp_neg, hexp0, inv_div, div_eq_div_iff hRt.ne' hy₀.ne']; nlinarith [hR_sq0]
    have hexp1 : exp s₁ = (R + (d - τ)) / y₁ := exp_log ha1
    have hexp1_inv : exp (-s₁) = (R - (d - τ)) / y₁ := by
      rw [exp_neg, hexp1, inv_div,
        div_eq_div_iff (by nlinarith [hR_sq1, sq_pos_of_pos hy₁]) hy₁.ne']
      nlinarith [hR_sq1]
    have hcs0 : cosh s₀ = R / y₀ ∧ sinh s₀ = -τ / y₀ := by
      rw [Real.cosh_eq, Real.sinh_eq, hexp0, hexp0_inv]
      exact ⟨by ring, by ring⟩
    have hcs1 : cosh s₁ = R / y₁ ∧ sinh s₁ = (d - τ) / y₁ := by
      rw [Real.cosh_eq, Real.sinh_eq, hexp1, hexp1_inv]
      exact ⟨by ring, by ring⟩
    have hs01 : s₀ ≤ s₁ := by
      suffices h : sinh s₀ ≤ sinh s₁ by
        by_contra hlt
        have hlt' : s₁ < s₀ := lt_of_not_ge hlt
        have h1 : exp s₁ < exp s₀ := exp_lt_exp.mpr hlt'
        have h2 : exp (-s₀) < exp (-s₁) := exp_lt_exp.mpr (neg_lt_neg hlt')
        rw [Real.sinh_eq, Real.sinh_eq] at h; linarith
      rw [hcs0.2, hcs1.2, div_le_div_iff₀ hy₀ hy₁]
      have hpos : 0 < (d - τ) * y₀ + τ * y₁ := by
        by_cases hτ : 0 ≤ τ
        · by_cases hdτ : 0 ≤ d - τ
          · by_cases h0 : 0 < τ
            · nlinarith
            · have : 0 < d - τ := by linarith
              nlinarith
          · have hy10 : y₀ < y₁ := by
              have hdt : d < τ := by linarith
              dsimp only [τ] at hdt
              have h1 : d * (2 * d) < y₁ ^ 2 - y₀ ^ 2 + d ^ 2 :=
                (lt_div_iff₀ (by positivity)).mp hdt
              have h2 : y₀ ^ 2 < y₁ ^ 2 := by
                have := sq_pos_of_pos hd; linarith [show d * (2 * d) = 2 * d ^ 2 by ring]
              by_contra hle
              linarith [pow_le_pow_left₀ hy₁.le (le_of_not_gt hle) 2]
            have h1 : 0 < τ * (y₁ - y₀) := mul_pos (by linarith) (sub_pos.mpr hy10)
            have h2 : 0 < d * y₀ := mul_pos hd hy₀
            linarith
        · have hτn : τ < 0 := lt_of_not_ge hτ
          have hy01 : y₁ < y₀ := by
            have h1 : y₁ ^ 2 - y₀ ^ 2 + d ^ 2 < 0 := by
              dsimp only [τ] at hτn
              have := (div_lt_iff₀ (by positivity)).mp hτn; linarith
            have h2 : y₁ ^ 2 < y₀ ^ 2 := by linarith [sq_pos_of_pos hd]
            by_contra hle
            linarith [pow_le_pow_left₀ hy₀.le (le_of_not_gt hle) 2]
          have h1 : 0 < (-τ) * (y₀ - y₁) := mul_pos (neg_pos.mpr hτn) (sub_pos.mpr hy01)
          have h2 : 0 < d * y₀ := mul_pos hd hy₀
          linarith
      linarith
    have hcosh_diff : cosh (s₁ - s₀) = hypCosh p q := by
      rw [cosh_sub, hcs1.1, hcs0.1, hcs1.2, hcs0.2]; unfold hypCosh
      change _ = 1 + ((y₀ - y₁) ^ 2 + ‖v₀ - v₁‖ ^ 2) / (2 * y₀ * y₁); rw [norm_sub_rev]
      have hd_eq : ‖v₁ - v₀‖ = d := rfl
      rw [hd_eq]
      have hnum : R * R + (d - τ) * τ = (y₀ ^ 2 + y₁ ^ 2 + d ^ 2) / 2 := by
        have hRR : R * R = y₀ ^ 2 + τ ^ 2 := by rw [← sq, hR_sq0]
        rw [hRR]; dsimp only [τ]; field_simp [hd.ne']; ring
      have hlhs : R / y₁ * (R / y₀) - (d - τ) / y₁ * (-τ / y₀) =
          (R * R + (d - τ) * τ) / (y₀ * y₁) := by field_simp [hy₀.ne', hy₁.ne']; ring
      rw [hlhs, hnum]; field_simp [hy₀.ne', hy₁.ne']; ring
    let c : ℝ → Euc (m + 1) := fun s => WithLp.toLp 2 (Fin.cases (log (R / cosh s))
        fun i => vc.ofLp i + R * (sinh s / cosh s) * e.ofLp i)
    have hhd0 : ∀ s : ℝ, HasDerivAt (fun t => log (R / cosh t))
        (-(sinh s / cosh s)) s := fun s => by
      have hcp := cosh_pos s
      have hdiv : HasDerivAt (fun t => R / cosh t) (-(R * sinh s) / cosh s ^ 2) s :=
        (((hasDerivAt_const s R).div (d_cosh s) hcp.ne')).congr_deriv (by ring)
      refine ((hyp_hasDerivAt_log (div_pos hR hcp)).comp s hdiv).congr_deriv ?_
      field_simp [hR.ne', hcp.ne']
    have hhdi : ∀ (i : Fin m) (s : ℝ),
        HasDerivAt (fun t => vc.ofLp i + R * (sinh t / cosh t) * e.ofLp i)
          ((R / cosh s ^ 2) * e.ofLp i) s := fun i s => by
      have hcp := cosh_pos s
      have htanh : HasDerivAt (fun t => sinh t / cosh t) (1 / cosh s ^ 2) s := by
        refine ((hyp_hasDerivAt_sinh s).div (d_cosh s) hcp.ne').congr_deriv ?_
        have h1 := cosh_sq_sub_sinh_sq s
        field_simp [hcp.ne']; linarith
      refine (((htanh.const_mul R).mul_const (e.ofLp i)).const_add (vc.ofLp i)).congr_deriv ?_
      ring
    have hc : ContDiff ℝ 1 c := by
      rw [contDiff_piLp]
      intro k
      refine Fin.cases ?_ (fun i => ?_) k
      · change ContDiff ℝ 1 (fun t => log (R / cosh t))
        exact contDiff_one_iff_deriv.mpr ⟨fun s => (hhd0 s).differentiableAt, by
          have he : deriv (fun t => log (R / cosh t)) =
              fun s => -(sinh s / cosh s) := funext fun s => (hhd0 s).deriv
          rw [he]
          exact (continuous_sinh.div continuous_cosh fun s => (cosh_pos s).ne').neg⟩
      · change ContDiff ℝ 1 (fun t => vc.ofLp i + R * (sinh t / cosh t) * e.ofLp i)
        exact contDiff_one_iff_deriv.mpr ⟨fun s => (hhdi i s).differentiableAt, by
          have he : deriv (fun t => vc.ofLp i + R * (sinh t / cosh t) * e.ofLp i) =
              fun s => (R / cosh s ^ 2) * e.ofLp i := funext fun s => (hhdi i s).deriv
          rw [he]
          exact (continuous_const.div (continuous_cosh.pow 2)
            fun s => (pow_pos (cosh_pos s) 2).ne').mul continuous_const⟩
    have hc0 : c s₀ = p.coords := by
      refine PiLp.ext fun k => Fin.cases ?_ (fun i => ?_) k
      · change log (R / cosh s₀) = p.coords.ofLp 0
        rw [hcs0.1, show R / (R / y₀) = y₀ by field_simp [hR.ne', hy₀.ne']]
        exact log_exp _
      · change vc.ofLp i + R * (sinh s₀ / cosh s₀) * e.ofLp i = p.coords.ofLp i.succ
        rw [hcs0.1, hcs0.2]
        have h1 : R * (-τ / y₀ / (R / y₀)) = -τ := by field_simp [hR.ne', hy₀.ne']
        rw [h1]; change (v₀.ofLp i + τ * e.ofLp i) + -τ * e.ofLp i = v₀.ofLp i; ring
    have hc1 : c s₁ = q.coords := by
      refine PiLp.ext fun k => Fin.cases ?_ (fun i => ?_) k
      · change log (R / cosh s₁) = q.coords.ofLp 0
        rw [hcs1.1, show R / (R / y₁) = y₁ by field_simp [hR.ne', hy₁.ne']]
        exact log_exp _
      · change vc.ofLp i + R * (sinh s₁ / cosh s₁) * e.ofLp i = q.coords.ofLp i.succ
        rw [hcs1.1, hcs1.2]
        have h1 : R * ((d - τ) / y₁ / (R / y₁)) = d - τ := by field_simp [hR.ne', hy₁.ne']
        rw [h1]
        have hde : d * e.ofLp i = v₁.ofLp i - v₀.ofLp i := by
          change d * (d⁻¹ * (v₁.ofLp i - v₀.ofLp i)) = _; field_simp [hd.ne']
        change (v₀.ofLp i + τ * e.ofLp i) + (d - τ) * e.ofLp i = v₁.ofLp i; linarith
    have hunit : ∀ s : ℝ, sqrt
        ((deriv c s).ofLp 0 ^ 2 + ∑ i : Fin m, exp (-2 * W.w i ((c s).ofLp 0)) *
          (deriv c s).ofLp i.succ ^ 2) = 1 := fun s => by
      have hcd := (hc.differentiable one_ne_zero s).hasDerivAt
      have hd0 : (deriv c s).ofLp 0 = -(sinh s / cosh s) := by
        have h := ((pCLM (m + 1) 0).hasFDerivAt.comp_hasDerivAt s hcd).deriv
        exact h.symm.trans (hhd0 s).deriv
      have hdi : ∀ i : Fin m, (deriv c s).ofLp i.succ = (R / cosh s ^ 2) * e.ofLp i :=
        fun i => (((pCLM (m + 1) i.succ).hasFDerivAt.comp_hasDerivAt s hcd).deriv).symm.trans
          (hhdi i s).deriv
      have hcp := cosh_pos s
      have hexp : exp (-2 * W.w (⟨0, Nat.zero_lt_of_ne_zero fun hm0 => by
          subst hm0; exact hv (Subsingleton.elim _ _)⟩) ((c s).ofLp 0)) =
          cosh s ^ 2 / R ^ 2 := by
        change exp (-2 * log (R / cosh s)) = _
        have he : -2 * log (R / cosh s) = -((2 : ℕ) * log (R / cosh s)) := by push_cast; ring
        rw [he, exp_neg, exp_nat_mul, exp_log (div_pos hR hcp), div_pow, inv_div]
      have hexp_all : ∀ i : Fin m, exp (-2 * W.w i ((c s).ofLp 0)) =
          cosh s ^ 2 / R ^ 2 := fun _ => by
        change exp (-2 * log (R / cosh s)) = _; exact hexp
      simp only [hd0, hdi, hexp_all]
      have hsum : ∑ i : Fin m, cosh s ^ 2 / R ^ 2 * (R / cosh s ^ 2 * e.ofLp i) ^ 2 =
          1 / cosh s ^ 2 := by
        have hcongr : ∑ i : Fin m, cosh s ^ 2 / R ^ 2 * (R / cosh s ^ 2 * e.ofLp i) ^ 2 =
            ∑ i : Fin m, (1 / cosh s ^ 2) * e.ofLp i ^ 2 :=
          sum_congr rfl fun i _ => by field_simp [hR.ne', hcp.ne']
        rw [hcongr, ← mul_sum, he_norm, mul_one]
      rw [hsum]
      have h1 : (-(sinh s / cosh s)) ^ 2 + 1 / cosh s ^ 2 = 1 := by
        have hcs := cosh_sq_sub_sinh_sq s
        field_simp [hcp.ne']; linarith
      rw [h1, sqrt_one]
    have hle := wDist_int W hs01 hc hc0 hc1
    have hint : ∫ s in Icc s₀ s₁, (1 : ℝ) = s₁ - s₀ := by
      rw [setIntegral_const, smul_eq_mul, volume_real_Icc_of_le hs01, mul_one]
    rw [setIntegral_congr_fun measurableSet_Icc (fun s _ => hunit s), hint] at hle
    rw [← hcosh_diff, hypArccosh_cosh (sub_nonneg.mpr hs01)]; exact hle

/-- Exact Riemannian distance formula `arcosh (1 + ‖p - q‖² / (2 y(p) y(q)))` on `H^{m + 1}`. -/
theorem hyperbolic_dist_eq {m : ℕ} (p q : HyperbolicSpace m) :
    dist p q = hAcosh (hypCosh p q) := by
  refine le_antisymm (hyp_dle p q) ?_
  let W := hypW m
  · -- Lower bound: differentiate regularized `t ↦ hAcosh (hypCosh p ⟨c t⟩ + ε)` (`ε > 0`).
    have hreg : ∀ (ρ ε : ℝ), dist p q < ρ → 0 < ε →
        hAcosh (hypCosh p q + ε) - hAcosh (1 + ε) ≤ ρ := by
      intro ρ ε hρ hε
      obtain ⟨c, hc, hc0, hc1, hlen⟩ := wCurve_lt W hρ
      let y₀ : ℝ := hypY p; let v₀ : Euc m := hypV p
      have hy₀ : 0 < y₀ := hypY_pos p
      let X : ℝ → ℝ := fun t => hypCosh p ⟨c t⟩
      let g : ℝ → ℝ := fun t => hAcosh (X t + ε)
      let spd : ℝ → ℝ := fun t => sqrt ((derivWithin c (Icc 0 1) t).ofLp 0 ^ 2 +
          ∑ i : Fin m, exp (-2 * (c t).ofLp 0) * (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2)
      have hX_eq : ∀ t : ℝ, X t = (y₀ ^ 2 + exp ((c t).ofLp 0) ^ 2 +
            ∑ i : Fin m, ((c t).ofLp i.succ - v₀.ofLp i) ^ 2) /
          (2 * y₀ * exp ((c t).ofLp 0)) := fun t => by
        unfold X hypCosh hypY hypV
        have hnsq : ‖WithLp.toLp 2 (fun i : Fin m => p.coords.ofLp i.succ) -
            WithLp.toLp 2 (fun i : Fin m => (c t).ofLp i.succ)‖ ^ 2 =
            ∑ i : Fin m, ((c t).ofLp i.succ - v₀.ofLp i) ^ 2 := by
          rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
          refine sum_congr rfl fun i _ => ?_
          rw [norm_eq_abs, sq_abs]; change (v₀.ofLp i - (c t).ofLp i.succ) ^ 2 = _; ring
        rw [hnsq]
        have hy : 0 < exp ((c t).ofLp 0) := exp_pos _
        change 1 + ((y₀ - exp ((c t).ofLp 0)) ^ 2 + _) / (2 * y₀ * exp ((c t).ofLp 0)) = _
        field_simp [hy₀.ne', hy.ne']; ring
      have hX_cont : ContinuousOn X (Icc 0 1) := by
        have hX_fn : X = fun t => (y₀ ^ 2 + exp ((c t).ofLp 0) ^ 2 +
            ∑ i : Fin m, ((c t).ofLp i.succ - v₀.ofLp i) ^ 2) /
            (2 * y₀ * exp ((c t).ofLp 0)) := funext hX_eq
        rw [hX_fn]
        have hc0' := (pCLM (m + 1) 0).continuous.comp_continuousOn hc.continuousOn
        have hnum : ContinuousOn (fun t => y₀ ^ 2 + exp ((c t).ofLp 0) ^ 2 +
            ∑ i : Fin m, ((c t).ofLp i.succ - v₀.ofLp i) ^ 2) (Icc 0 1) :=
          (continuousOn_const.add ((continuous_exp.comp_continuousOn hc0').pow 2)).add
            (continuousOn_finsetSum _ fun i _ =>
              (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hc.continuousOn).sub
                continuousOn_const).pow 2)
        have hden : ContinuousOn (fun t => 2 * y₀ * exp ((c t).ofLp 0)) (Icc 0 1) :=
          continuousOn_const.mul (continuous_exp.comp_continuousOn hc0')
        exact hnum.div hden fun t _ => by positivity
      have hX_gt : ∀ t : ℝ, 1 < X t + ε := fun t => by linarith [hypCosh_ge_one p ⟨c t⟩]
      have hg_cont : ContinuousOn g (Icc 0 1) := by
        refine ContinuousOn.log ?_ fun t _ => by
          have h1 := hX_gt t
          have h2 : 0 ≤ sqrt ((X t + ε) ^ 2 - 1) := sqrt_nonneg _
          linarith
        exact (hX_cont.add continuousOn_const).add (continuous_sqrt.comp_continuousOn
            (((hX_cont.add continuousOn_const).pow 2).sub continuousOn_const))
      let X' : ℝ → ℝ := fun t =>
        let y := exp ((c t).ofLp 0)
        let S := ∑ i : Fin m, ((c t).ofLp i.succ - v₀.ofLp i) ^ 2
        ((y ^ 2 - y₀ ^ 2 - S) * (derivWithin c (Icc 0 1) t).ofLp 0 +
          2 * ∑ i : Fin m, ((c t).ofLp i.succ - v₀.ofLp i) *
            (derivWithin c (Icc 0 1) t).ofLp i.succ) / (2 * y₀ * y)
      let g' : ℝ → ℝ := fun t => (1 / sqrt ((X t + ε) ^ 2 - 1)) * X' t
      have hg_hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
        have hcd : DifferentiableAt ℝ c t :=
          (hc.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).differentiableAt
            (Icc_mem_nhds ht.1 ht.2)
        have hdw : deriv c t = derivWithin c (Icc 0 1) t :=
          (hcd.hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc zero_lt_one t ⟨ht.1.le, ht.2.le⟩)).symm
        have hcoord : ∀ k : Fin (m + 1),
            HasDerivAt (fun s => (c s).ofLp k) ((derivWithin c (Icc 0 1) t).ofLp k) t := fun k => by
          have h := (pCLM (m + 1) k).hasFDerivAt.comp_hasDerivAt t hcd.hasDerivAt
          rwa [hdw] at h
        let y := exp ((c t).ofLp 0)
        have hy : 0 < y := exp_pos _
        have hy_hd : HasDerivAt (fun s => exp ((c s).ofLp 0))
            (y * (derivWithin c (Icc 0 1) t).ofLp 0) t := (hcoord 0).exp
        have hS_hd : HasDerivAt (fun s => ∑ i : Fin m, ((c s).ofLp i.succ - v₀.ofLp i) ^ 2)
            (∑ i : Fin m, 2 * ((c t).ofLp i.succ - v₀.ofLp i) *
              (derivWithin c (Icc 0 1) t).ofLp i.succ) t := by
          have h := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
            (((hcoord i.succ).sub_const (v₀.ofLp i)).pow 2).congr_deriv
              (show (2 : ℕ) * ((c t).ofLp i.succ - v₀.ofLp i) ^ (2 - 1) *
                  (derivWithin c (Icc 0 1) t).ofLp i.succ =
                2 * ((c t).ofLp i.succ - v₀.ofLp i) * (derivWithin c (Icc 0 1) t).ofLp i.succ by
                push_cast; ring)
          exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
        have hy2_hd : HasDerivAt (fun s => y₀ ^ 2 + exp ((c s).ofLp 0) ^ 2)
            ((2 : ℕ) * y ^ (2 - 1) * (y * (derivWithin c (Icc 0 1) t).ofLp 0)) t :=
          (hy_hd.pow 2).const_add (y₀ ^ 2)
        have hnum_hd : HasDerivAt (fun s => (y₀ ^ 2 + exp ((c s).ofLp 0) ^ 2) +
            ∑ i : Fin m, ((c s).ofLp i.succ - v₀.ofLp i) ^ 2) _ t := hy2_hd.add hS_hd
        have hden_hd : HasDerivAt (fun s => 2 * y₀ * exp ((c s).ofLp 0)) _ t :=
          hy_hd.const_mul (2 * y₀)
        have hX_hd : HasDerivAt X (X' t) t := by
          have hq : HasDerivAt (fun s => ((y₀ ^ 2 + exp ((c s).ofLp 0) ^ 2) +
              ∑ i : Fin m, ((c s).ofLp i.succ - v₀.ofLp i) ^ 2) /
              (2 * y₀ * exp ((c s).ofLp 0))) _ t := hnum_hd.div hden_hd (by positivity)
          have hfx : X = fun s => ((y₀ ^ 2 + exp ((c s).ofLp 0) ^ 2) +
              ∑ i : Fin m, ((c s).ofLp i.succ - v₀.ofLp i) ^ 2) /
              (2 * y₀ * exp ((c s).ofLp 0)) := funext hX_eq
          rw [← hfx] at hq
          refine hq.congr_deriv ?_
          dsimp only [X', y]; rw [mul_sum]
          have hsum_rw : ∑ i : Fin m, 2 * ((c t).ofLp i.succ - v₀.ofLp i) *
              (derivWithin c (Icc 0 1) t).ofLp i.succ =
              ∑ i : Fin m, 2 * (((c t).ofLp i.succ - v₀.ofLp i) *
                (derivWithin c (Icc 0 1) t).ofLp i.succ) :=
            sum_congr rfl fun _ _ => by ring
          rw [hsum_rw]; push_cast; field_simp [hy₀.ne', hy.ne']; ring
        exact HasDerivAt.comp (h₂ := hAcosh) (h := fun s => X s + ε) t
          (hypArccosh_hasDerivAt (hX_gt t)) (hX_hd.add_const ε)
      have hg'_le : ∀ t : ℝ, |g' t| ≤ spd t := fun t => by
        let y := exp ((c t).ofLp 0)
        have hy : 0 < y := exp_pos _
        let u' := (derivWithin c (Icc 0 1) t).ofLp 0
        let dv : Fin m → ℝ := fun i => (c t).ofLp i.succ - v₀.ofLp i
        let w' : Fin m → ℝ := fun i => y⁻¹ * (derivWithin c (Icc 0 1) t).ofLp i.succ
        let S := ∑ i : Fin m, dv i ^ 2
        have hS_nn : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
        have hcs1 : (∑ i : Fin m, dv i * w' i) ^ 2 ≤ S * (∑ i : Fin m, w' i ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ dv w'
        have hcs : ((y ^ 2 - y₀ ^ 2 - S) * u' + 2 * y * (∑ i : Fin m, dv i * w' i)) ^ 2 ≤
            ((y ^ 2 - y₀ ^ 2 - S) ^ 2 + 4 * y ^ 2 * S) * (u' ^ 2 + ∑ i : Fin m, w' i ^ 2) := by
          have hsub : 0 ≤ ((y ^ 2 - y₀ ^ 2 - S) ^ 2) * (∑ i : Fin m, w' i ^ 2) -
              2 * ((y ^ 2 - y₀ ^ 2 - S) * u') * (2 * y * ∑ i : Fin m, dv i * w' i) +
              (4 * y ^ 2 * u' ^ 2) * S -
              (4 * y ^ 2 * (∑ i : Fin m, dv i * w' i) ^ 2 -
                4 * y ^ 2 * S * (∑ i : Fin m, w' i ^ 2)) := by
            have hsq : 0 ≤ ((y ^ 2 - y₀ ^ 2 - S) * (∑ i : Fin m, dv i * w' i) -
                2 * y * S * u') ^ 2 := sq_nonneg _
            by_cases hS0 : S = 0
            · have h0 : ∑ i : Fin m, dv i * w' i = 0 :=
                sq_eq_zero_iff.mp (le_antisymm (by simpa [hS0] using hcs1) (sq_nonneg _))
              rw [hS0, h0]
              have hw_nn : 0 ≤ ∑ i : Fin m, w' i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
              nlinarith [sq_nonneg (y ^ 2 - y₀ ^ 2)]
            · have hSp : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
              have hmul : 0 ≤ S * (((y ^ 2 - y₀ ^ 2 - S) ^ 2) * (∑ i : Fin m, w' i ^ 2) -
                  2 * ((y ^ 2 - y₀ ^ 2 - S) * u') * (2 * y * ∑ i : Fin m, dv i * w' i) +
                  (4 * y ^ 2 * u' ^ 2) * S) := by
                have hgap : 0 ≤ (y ^ 2 - y₀ ^ 2 - S) ^ 2 *
                    (S * (∑ i : Fin m, w' i ^ 2) - (∑ i : Fin m, dv i * w' i) ^ 2) :=
                  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hcs1)
                linarith
              have hpart1 : 0 ≤ ((y ^ 2 - y₀ ^ 2 - S) ^ 2) * (∑ i : Fin m, w' i ^ 2) -
                  2 * ((y ^ 2 - y₀ ^ 2 - S) * u') * (2 * y * ∑ i : Fin m, dv i * w' i) +
                  (4 * y ^ 2 * u' ^ 2) * S := nonneg_of_mul_nonneg_right hmul hSp
              nlinarith [hcs1, sq_nonneg y]
          nlinarith [hcs1, sq_nonneg y]
        have hspd_sq : u' ^ 2 + ∑ i : Fin m, w' i ^ 2 = spd t ^ 2 := by
          have hw_eq : ∑ i : Fin m, w' i ^ 2 = ∑ i : Fin m, exp (-2 * (c t).ofLp 0) *
                (derivWithin c (Icc 0 1) t).ofLp i.succ ^ 2 :=
            sum_congr rfl fun i _ => by
              dsimp only [w', y]; rw [mul_pow, ← exp_neg, ← exp_nat_mul]
              congr 2; push_cast; ring
          rw [hw_eq]
          exact (sq_sqrt (add_nonneg (sq_nonneg _)
            (sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (sq_nonneg _)))).symm
        have halg : ((y ^ 2 - y₀ ^ 2 - S) ^ 2 + 4 * y ^ 2 * S) / (2 * y₀ * y) ^ 2 =
            X t ^ 2 - 1 := by
          rw [hX_eq t]
          change ((y ^ 2 - y₀ ^ 2 - S) ^ 2 + 4 * y ^ 2 * S) / (2 * y₀ * y) ^ 2 =
            ((y₀ ^ 2 + y ^ 2 + S) / (2 * y₀ * y)) ^ 2 - 1
          field_simp [hy₀.ne', hy.ne']; ring
        have hX'_rw : X' t =
            ((y ^ 2 - y₀ ^ 2 - S) * u' + 2 * y * ∑ i : Fin m, dv i * w' i) / (2 * y₀ * y) := by
          dsimp only [X', y, u', dv, w', S]
          congr 2
          rw [mul_assoc, mul_sum (s := Finset.univ) (a := y)]
          refine congrArg (2 * ·) (sum_congr rfl fun i _ => ?_)
          have hy_eq : exp ((c t).ofLp 0) = y := rfl
          rw [hy_eq]; field_simp [hy.ne']
        have hX'_sq : X' t ^ 2 ≤ ((X t + ε) ^ 2 - 1) * spd t ^ 2 := by
          rw [hX'_rw, div_pow, div_le_iff₀ (by positivity : 0 < (2 * y₀ * y) ^ 2)]
          have h1 : X t ^ 2 - 1 ≤ (X t + ε) ^ 2 - 1 := by
            have := hypCosh_ge_one p ⟨c t⟩; change 1 ≤ X t at this; nlinarith
          calc ((y ^ 2 - y₀ ^ 2 - S) * u' + 2 * y * ∑ i : Fin m, dv i * w' i) ^ 2
              ≤ ((y ^ 2 - y₀ ^ 2 - S) ^ 2 + 4 * y ^ 2 * S) * spd t ^ 2 := by
                rwa [← hspd_sq]
            _ = (X t ^ 2 - 1) * spd t ^ 2 * (2 * y₀ * y) ^ 2 := by
                rw [← halg]; field_simp [hy₀.ne', hy.ne']
            _ ≤ ((X t + ε) ^ 2 - 1) * spd t ^ 2 * (2 * y₀ * y) ^ 2 :=
                mul_le_r (mul_le_r h1 (sq_nonneg _)) (sq_nonneg _)
        have hden_pos : 0 < (X t + ε) ^ 2 - 1 := by have h := hX_gt t; nlinarith
        have hg'_sq : g' t ^ 2 ≤ spd t ^ 2 := by
          dsimp only [g']
          rw [mul_pow, one_div_pow, sq_sqrt hden_pos.le, one_div, inv_mul_le_iff₀ hden_pos]
          exact hX'_sq
        rw [← sqrt_sq_eq_abs]; exact (sqrt_le_sqrt hg'_sq).trans_eq (sqrt_sq (sqrt_nonneg _))
      have hdc_cont := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      have hc0_cont := (pCLM (m + 1) 0).continuous.comp_continuousOn hc.continuousOn
      have hg'_cont : ContinuousOn g' (Icc 0 1) := by
        refine (continuousOn_const.div (continuous_sqrt.comp_continuousOn
          (((hX_cont.add continuousOn_const).pow 2).sub continuousOn_const))
          fun t _ => (sqrt_pos.mpr
            (show 0 < (X t + ε) ^ 2 - 1 by have h := hX_gt t; nlinarith)).ne').mul ?_
        refine ContinuousOn.div ?_
          (continuousOn_const.mul (continuous_exp.comp_continuousOn hc0_cont))
          fun t _ => by positivity
        refine ContinuousOn.add ?_ (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ?_))
        · exact ((((continuous_exp.comp_continuousOn hc0_cont).pow 2).sub continuousOn_const).sub
            (continuousOn_finsetSum _ fun i _ =>
              (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hc.continuousOn).sub
                continuousOn_const).pow 2)).mul
            ((pCLM (m + 1) 0).continuous.comp_continuousOn hdc_cont)
        · exact (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hc.continuousOn).sub
            continuousOn_const).mul
            ((pCLM (m + 1) i.succ).continuous.comp_continuousOn hdc_cont)
      have hspd_cont : ContinuousOn spd (Icc 0 1) := continuous_sqrt.comp_continuousOn
          ((((pCLM (m + 1) 0).continuous.comp_continuousOn hdc_cont).pow 2).add
            (continuousOn_finsetSum _ fun i _ =>
              (continuous_exp.comp_continuousOn (continuousOn_const.mul hc0_cont)).mul
                (((pCLM (m + 1) i.succ).continuous.comp_continuousOn hdc_cont).pow 2)))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one' ℝ)
        hg_cont hg_hd (hg'_cont.intervalIntegrable_of_Icc zero_le_one)
      have hg0 : g 0 = hAcosh (1 + ε) := by
        have hp0 : (⟨c 0⟩ : HyperbolicSpace m) = p := by rw [hc0]
        have hX0 : X 0 = 1 := by dsimp only [X]; rw [hp0]; unfold hypCosh; simp
        dsimp only [g]; rw [hX0]
      have hg1 : g 1 = hAcosh (hypCosh p q + ε) := by
        have hq1 : (⟨c 1⟩ : HyperbolicSpace m) = q := by rw [hc1]
        dsimp only [g, X]; rw [hq1]
      calc hAcosh (hypCosh p q + ε) - hAcosh (1 + ε)
          = ∫ t in (0 : ℝ)..1, g' t := by rw [hftc, hg1, hg0]
        _ ≤ |∫ t in (0 : ℝ)..1, g' t| := le_abs_self _
        _ = ‖∫ t in Icc (0 : ℝ) 1, g' t‖ := by
            rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc,
              norm_eq_abs]
        _ ≤ ∫ t in Icc (0 : ℝ) 1, |g' t| := norm_integral_le_integral_norm g'
        _ ≤ ∫ t in Icc (0 : ℝ) 1, spd t :=
            setIntegral_mono_on (hg'_cont.norm.integrableOn_compact isCompact_Icc)
              (hspd_cont.integrableOn_compact isCompact_Icc) measurableSet_Icc fun t _ => hg'_le t
        _ ≤ ρ := hlen.le
    have hac_cont : ∀ x : ℝ, 1 ≤ x → ContinuousAt hAcosh x := fun x hx => by
      unfold hAcosh
      refine ContinuousAt.log ?_ (by linarith [sqrt_nonneg (x ^ 2 - 1)])
      exact continuousAt_id.add (continuous_sqrt.continuousAt.comp
        ((continuousAt_id.pow 2).sub continuousAt_const))
    have hseq : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hleft : Tendsto (fun k : ℕ =>
        hAcosh (hypCosh p q + 1 / ((k : ℝ) + 1)) - hAcosh (1 + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (hAcosh (hypCosh p q))) := by
      have h1 : Tendsto (fun k : ℕ => hAcosh (hypCosh p q + 1 / ((k : ℝ) + 1))) atTop
          (𝓝 (hAcosh (hypCosh p q))) :=
        (hac_cont _ (hypCosh_ge_one p q)).tendsto.comp
          (by simpa using tendsto_const_nhds.add hseq)
      have h2 : Tendsto (fun k : ℕ => hAcosh (1 + 1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        have h0 : hAcosh 1 = 0 := by unfold hAcosh; simp
        rw [← h0]
        exact (hac_cont 1 le_rfl).tendsto.comp (by simpa using tendsto_const_nhds.add hseq)
      simpa using h1.sub h2
    have hright : Tendsto (fun k : ℕ => dist p q + 1 / ((k : ℝ) + 1)) atTop (𝓝 (dist p q)) := by
      simpa using tendsto_const_nhds.add hseq
    exact le_of_tendsto_of_tendsto' hleft hright fun k =>
      hreg _ _ (lt_add_of_pos_right _ (one_div_pos.mpr (Nat.cast_add_one_pos k)))
        (one_div_pos.mpr (Nat.cast_add_one_pos k))
private noncomputable def hypDilation (m : ℕ) (s : ℝ) : HyperbolicSpace m ≃ᵢ HyperbolicSpace m where
  toFun p := wMk (hypW m) (p.coords.ofLp 0 + s) (fun i => exp s * p.coords.ofLp i.succ)
  invFun p := wMk (hypW m) (p.coords.ofLp 0 - s) (fun i => exp (-s) * p.coords.ofLp i.succ)
  left_inv p := by
    refine (show ∀ q r : HyperbolicSpace m, q.coords = r.coords → q = r from
      fun ⟨_⟩ ⟨_⟩ h => congrArg WarpedSpace.mk h) _ _
      (PiLp.ext fun k => Fin.cases (by change (p.coords.ofLp 0 + s) - s = _; ring)
        (fun i => by
          change exp (-s) * (exp s * p.coords.ofLp i.succ) = p.coords.ofLp i.succ
          rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]) k)
  right_inv p := by
    refine (show ∀ q r : HyperbolicSpace m, q.coords = r.coords → q = r from
      fun ⟨_⟩ ⟨_⟩ h => congrArg WarpedSpace.mk h) _ _
      (PiLp.ext fun k => Fin.cases (by change (p.coords.ofLp 0 - s) + s = _; ring)
        (fun i => by
          change exp s * (exp (-s) * p.coords.ofLp i.succ) = p.coords.ofLp i.succ
          rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]) k)
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [hyperbolic_dist_eq, hyperbolic_dist_eq]
    refine congrArg hAcosh ?_
    unfold hypCosh hypY hypV; simp only [warpedMk_zero, warpedMk_succ, exp_add]
    have hsm : WithLp.toLp 2 (fun i : Fin m => exp s * p.coords.ofLp i.succ) -
        WithLp.toLp 2 (fun i : Fin m => exp s * q.coords.ofLp i.succ) =
        exp s • (WithLp.toLp 2 (fun i : Fin m => p.coords.ofLp i.succ) -
          WithLp.toLp 2 (fun i : Fin m => q.coords.ofLp i.succ)) :=
      PiLp.ext fun i => by
        change exp s * p.coords.ofLp i.succ - exp s * q.coords.ofLp i.succ =
          exp s * (p.coords.ofLp i.succ - q.coords.ofLp i.succ)
        ring
    rw [hsm, norm_smul, norm_of_nonneg (exp_pos s).le, mul_pow]
    have he := (exp_pos s).ne'
    have hp := (exp_pos (p.coords.ofLp 0)).ne'
    have hq := (exp_pos (q.coords.ofLp 0)).ne'
    field_simp [he, hp, hq]

/-- `hyperbolicVolume m` is invariant under `horoTranslate` and satisfies `HasHomogeneousBalls`. -/
theorem hyperbolic_hasHomogeneousBalls (m : ℕ) : HasHomogeneousBalls (hyperbolicVolume m) := by
  let W := hypW m
  have hball_eq : ∀ (x : HyperbolicSpace m) {r : ℝ}, 0 < r →
      hyperbolicVolume m (Metric.ball x r) = hyperbolicVolume m (Metric.ball (hypOrigin m) r) := by
    intro x r _
    let u₀ : ℝ := x.coords.ofLp 0
    let v₀ : Fin m → ℝ := fun i => x.coords.ofLp i.succ
    let g : HyperbolicSpace m ≃ᵢ HyperbolicSpace m := (hypDilation m u₀).trans (horoTranslate W v₀)
    have hgo : g (hypOrigin m) = x := by
      have hc : (g (hypOrigin m)).coords = x.coords := by
        refine PiLp.ext fun k => Fin.cases ?_ (fun i => ?_) k
        · change (0 + u₀) + 0 = u₀; ring
        · change exp u₀ * 0 + v₀ i = v₀ i; ring
      cases hx : g (hypOrigin m); cases x
      rw [hx] at hc; exact congrArg WarpedSpace.mk hc
    have himg : Metric.ball x r = g '' Metric.ball (hypOrigin m) r := by rw [← hgo, g.image_ball]
    let A : Set (Euc (m + 1)) := WarpedSpace.coords '' Metric.ball (hypOrigin m) r
    let B : Set (Euc (m + 1)) := WarpedSpace.coords '' Metric.ball x r
    have hA_meas : MeasurableSet A := ((wChart W).isOpenMap _ isOpen_ball).measurableSet
    have hB_meas : MeasurableSet B := ((wChart W).isOpenMap _ isOpen_ball).measurableSet
    let T : Euc (m + 1) → Euc (m + 1) := fun y =>
      WithLp.toLp 2 (Fin.cases (y.ofLp 0 + u₀) fun i => exp u₀ * y.ofLp i.succ + v₀ i)
    have hB_eq : B = T '' A := by
      dsimp only [B, A]; rw [himg]
      ext z
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨q.coords, ⟨q, hq, rfl⟩, PiLp.ext fun k => Fin.cases ?_ (fun i => rfl) k⟩
        change q.coords.ofLp 0 + u₀ = (q.coords.ofLp 0 + u₀) + 0; ring
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        refine ⟨g q, ⟨q, hq, rfl⟩, PiLp.ext fun k => Fin.cases ?_ (fun i => rfl) k⟩
        change (q.coords.ofLp 0 + u₀) + 0 = q.coords.ofLp 0 + u₀; ring
    let e : Euc (m + 1) ≃ᵐ ℝ × (Fin m → ℝ) := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
    let S : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' A
    have hS_meas : MeasurableSet S := e.symm.measurable hA_meas
    have hdens : ∀ u : ℝ, ofReal (exp (-∑ i : Fin m, W.w i u)) =
        ofReal (exp (-(m : ℝ) * u)) := fun u => by
      change ofReal (exp (-∑ _i : Fin m, u)) = _
      rw [sum_const, card_univ, card_fin, nsmul_eq_mul, neg_mul]
    rw [warpedVolume_apply W isOpen_ball.measurableSet,
      warpedVolume_apply W isOpen_ball.measurableSet]
    simp_rw [hdens]
    have hto_prod : ∀ (U : Set (Euc (m + 1))), MeasurableSet U →
        ∫⁻ y in U, ofReal (exp (-(m : ℝ) * y.ofLp 0)) = ∫⁻ u : ℝ, ofReal (exp (-(m : ℝ) * u)) *
            volume {v : Fin m → ℝ | e.symm (u, v) ∈ U} := fun U hU => by
      let f : ℝ × (Fin m → ℝ) → ℝ≥0∞ :=
        (e.symm ⁻¹' U).indicator fun p => ofReal (exp (-(m : ℝ) * p.1))
      have hf : Measurable f := (ENNReal.measurable_ofReal.comp
          (continuous_exp.comp (continuous_const.mul continuous_fst)).measurable).indicator
          (e.symm.measurable hU)
      rw [← lintegral_indicator hU]
      have hcomp : U.indicator (fun y : Euc (m + 1) =>
          ofReal (exp (-(m : ℝ) * y.ofLp 0))) = f ∘ e := by
        ext y
        have hmem : e.symm (e y) = y := e.symm_apply_apply y
        have h1 : (e y).1 = y.ofLp 0 := rfl
        by_cases hy : y ∈ U
        · have hy' : e y ∈ e.symm ⁻¹' U := by change e.symm (e y) ∈ U; rwa [hmem]
          simp [f, hy, hy', h1]
        · have hy' : e y ∉ e.symm ⁻¹' U := by change e.symm (e y) ∉ U; rwa [hmem]
          simp [f, hy, hy']
      have hmap_int : ∫⁻ a, (f ∘ e) a = ∫⁻ p, f p := by
        rw [← hmp.map_eq, lintegral_map hf e.measurable]; rfl
      rw [hcomp, hmap_int, Measure.volume_eq_prod ℝ (Fin m → ℝ), lintegral_prod f hf.aemeasurable]
      refine lintegral_congr fun u => ?_
      have hsl : (fun v : Fin m → ℝ => f (u, v)) = {v : Fin m → ℝ | e.symm (u, v) ∈ U}.indicator
            (fun _ => ofReal (exp (-(m : ℝ) * u))) := by
        ext v; by_cases hv : e.symm (u, v) ∈ U <;> simp [f, hv]
      have hvm : MeasurableSet {v : Fin m → ℝ | e.symm (u, v) ∈ U} :=
        (e.symm.measurable hU).preimage (Measurable.prodMk measurable_const measurable_id)
      rw [hsl, lintegral_indicator hvm, setLIntegral_const, mul_comm]
    change ∫⁻ y in B, _ = ∫⁻ y in A, _; rw [hto_prod B hB_meas, hto_prod A hA_meas]
    have hslB : ∀ u : ℝ, {v : Fin m → ℝ | e.symm (u + u₀, v) ∈ B} =
        (fun v : Fin m → ℝ => exp u₀ • v + v₀) ''
          {v : Fin m → ℝ | e.symm (u, v) ∈ A} := fun u => by
      rw [hB_eq]
      ext w
      constructor
      · rintro ⟨y, hyA, hyw⟩
        have h0 : y.ofLp 0 = u := by
          have h := congrArg (fun z : Euc (m + 1) => z.ofLp 0) hyw
          change y.ofLp 0 + u₀ = u + u₀ at h; linarith
        refine ⟨fun i => y.ofLp i.succ, ?_, ?_⟩
        · have heq : e.symm (u, fun i => y.ofLp i.succ) = y := by
            apply e.injective
            rw [e.apply_symm_apply]; exact Prod.ext h0.symm rfl
          change e.symm (u, fun i => y.ofLp i.succ) ∈ A; rwa [heq]
        · ext i
          have h := congrArg (fun z : Euc (m + 1) => z.ofLp i.succ) hyw
          exact h
      · rintro ⟨v, hvA, rfl⟩
        refine ⟨e.symm (u, v), hvA, PiLp.ext fun k => Fin.cases ?_ (fun i => ?_) k⟩
        · have h1 : (e (e.symm (u, v))).1 = u := congrArg Prod.fst (e.apply_symm_apply (u, v))
          exact congrArg (· + u₀) h1
        · have h2 : (e (e.symm (u, v))).2 i = v i :=
            congrArg (fun p => p.2 i) (e.apply_symm_apply (u, v))
          exact congrArg (fun t => exp u₀ * t + v₀ i) h2
    have hvsc : ∀ (F : Set (Fin m → ℝ)),
        volume ((fun v : Fin m → ℝ => exp u₀ • v + v₀) '' F) =
          ofReal (exp ((m : ℝ) * u₀)) * volume F := fun F => by
      have him : (fun v : Fin m → ℝ => exp u₀ • v + v₀) '' F =
          (fun v : Fin m → ℝ => v + -v₀) ⁻¹' ((fun v : Fin m → ℝ => exp u₀ • v) '' F) := by
        ext w; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp⟩
        · rintro ⟨x, hx, he⟩; exact ⟨x, hx, by dsimp at he ⊢; rw [he]; simp⟩
      open scoped Pointwise in
      have hsm_set : (fun v : Fin m → ℝ => exp u₀ • v) '' F = exp u₀ • F := rfl
      have htr := measure_preimage_add_right (μ := (volume : Measure (Fin m → ℝ)))
        (-v₀) ((fun v : Fin m → ℝ => exp u₀ • v) '' F)
      rw [him, htr, hsm_set,
        Measure.addHaar_smul_of_nonneg (volume : Measure (Fin m → ℝ)) (exp_pos u₀).le]
      simp only [Module.finrank_fin_fun, ← exp_nat_mul]
    have hshf := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => ofReal (exp (-(m : ℝ) * u)) * volume {v : Fin m → ℝ | e.symm (u, v) ∈ B}) u₀
    rw [← hshf]
    refine lintegral_congr fun u => ?_
    rw [hslB u, hvsc, ← mul_assoc, ← ofReal_mul (exp_pos _).le, ← exp_add]
    have hcancel : -(m : ℝ) * (u + u₀) + (m : ℝ) * u₀ = -(m : ℝ) * u := by ring
    rw [hcancel]
  exact ⟨fun x y r hr => (hball_eq x hr).trans (hball_eq y hr).symm,
    fun x r hr => by
      obtain ⟨hpos, hfin⟩ := wVol_bpos W x hr
      exact ⟨pos_iff_ne_zero.mpr fun hz => by
        change warpedVolume W (Metric.ball x r) = 0 at hz
        simp [ballVolume, hz] at hpos, hfin⟩⟩

/-- Sharp two-sided exponential ball-volume bounds `≍ exp (m * ρ)` on `HyperbolicSpace m`. -/
theorem hyperbolic_ballVolume_bounds {m : ℕ} (hm : 0 < m) :
    ∃ cV CV : ℝ, 0 < cV ∧ cV ≤ CV ∧ ∀ (x : HyperbolicSpace m) {ρ : ℝ}, 1 ≤ ρ →
      cV * exp ((m : ℝ) * ρ) ≤ ballVolume (hyperbolicVolume m) x ρ ∧
      ballVolume (hyperbolicVolume m) x ρ ≤ CV * exp ((m : ℝ) * ρ) := by
  let W := hypW m
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hhom := hyperbolic_hasHomogeneousBalls m
  have hwb : ∀ (i : Fin m) (u : ℝ), (1 : ℝ) ≤ deriv (W.w i) u := fun _ u => by
    change 1 ≤ deriv id u; rw [deriv_id]
  have hwa : ∀ (i : Fin m) (u : ℝ), deriv (W.w i) u ≤ (1 : ℝ) := fun _ u => by
    change deriv id u ≤ 1; rw [deriv_id]
  let o := hypOrigin m
  have ho0 : o.coords.ofLp 0 = 0 := rfl
  let c₃ : ℝ := (2 * exp (-1) / sqrt (m : ℝ)) ^ m * exp (-2 * (m : ℝ))
  let C₃ : ℝ := (2 * layerConst 1) ^ m * (2 / (m : ℝ))
  let cV : ℝ := min c₃ (ballVolume (hyperbolicVolume m) o 1 * exp (-3 * (m : ℝ)))
  let CV : ℝ := max C₃ (ballVolume (hyperbolicVolume m) o 3)
  have hV1_pos := hhom.ballVolume_pos o zero_lt_one
  have hV3_pos := hhom.ballVolume_pos o (by norm_num : (0 : ℝ) < 3)
  have hcV_pos : 0 < cV := by dsimp [cV, c₃]; positivity
  have hCV_pos : 0 < CV := lt_of_lt_of_le hV3_pos (le_max_right _ _)
  have hfor : ∀ (x : HyperbolicSpace m) {ρ : ℝ}, 1 ≤ ρ →
      cV * exp ((m : ℝ) * ρ) ≤ ballVolume (hyperbolicVolume m) x ρ ∧
      ballVolume (hyperbolicVolume m) x ρ ≤ CV * exp ((m : ℝ) * ρ) := by
    intro x ρ hρ
    have heq : ballVolume (hyperbolicVolume m) x ρ = ballVolume (hyperbolicVolume m) o ρ :=
      congrArg ENNReal.toReal (hhom.1 x o (by linarith))
    rw [heq]
    by_cases hρ3 : 3 < ρ
    · obtain ⟨hlo, hhi⟩ := wBall_bds W hm zero_lt_one hwb hwa o
        (by linarith : (2 : ℝ) < ρ)
      have hker : ∀ u : ℝ, exp (∑ i : Fin m, (W.w i ((ρ + o.coords.ofLp 0 + u) / 2) - W.w i u)) =
          exp ((m : ℝ) * (ρ - u) / 2) := fun u => by
        rw [ho0]; change exp (∑ _i : Fin m, ((ρ + 0 + u) / 2 - u)) = _
        rw [sum_const, card_univ, card_fin, nsmul_eq_mul]
        congr 1; ring
      constructor
      · have hsub : Icc (-ρ + 2) (-ρ + 3) ⊆
            Icc (o.coords.ofLp 0 - ρ + 2) (o.coords.ofLp 0 + ρ - 2) :=
          Icc_subset_Icc (by rw [ho0]; linarith) (by rw [ho0]; linarith)
        have hct : Continuous (fun u : ℝ => exp ((m : ℝ) * (ρ - u) / 2)) :=
          continuous_exp.comp
            ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 2)
        have hint : exp (-2 * (m : ℝ)) * exp ((m : ℝ) * ρ) ≤
            ∫ u in Icc (o.coords.ofLp 0 - ρ + 2) (o.coords.ofLp 0 + ρ - 2),
              exp (∑ i : Fin m, (W.w i ((ρ + o.coords.ofLp 0 + u) / 2) - W.w i u)) := by
          simp_rw [hker]
          have hc : ∫ _u in Icc (-ρ + 2) (-ρ + 3), exp (-2 * (m : ℝ)) * exp ((m : ℝ) * ρ) =
              exp (-2 * (m : ℝ)) * exp ((m : ℝ) * ρ) := by
            rw [setIntegral_const, smul_eq_mul,
              volume_real_Icc_of_le (by linarith : -ρ + 2 ≤ -ρ + 3)]; ring
          rw [← hc]
          refine (setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (hct.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
            fun u hu => ?_).trans
            (setIntegral_mono_set (hct.continuousOn.integrableOn_compact isCompact_Icc)
              (Eventually.of_forall fun _ => (exp_pos _).le) hsub.eventuallyLE)
          rw [← exp_add]
          exact exp_le_exp.mpr (by nlinarith [hu.2])
        calc cV * exp ((m : ℝ) * ρ)
            ≤ c₃ * exp ((m : ℝ) * ρ) := mul_le_r (min_le_left _ _) (exp_pos _).le
          _ = (2 * exp (-1) / sqrt (m : ℝ)) ^ m *
                (exp (-2 * (m : ℝ)) * exp ((m : ℝ) * ρ)) := by dsimp [c₃]; ring
          _ ≤ ballVolume (hyperbolicVolume m) o ρ :=
              (mul_le_l hint (by positivity)).trans hlo
      · have hint : ∫ u in Icc (o.coords.ofLp 0 - ρ) (o.coords.ofLp 0 + ρ),
            exp (∑ i : Fin m, (W.w i ((ρ + o.coords.ofLp 0 + u) / 2) - W.w i u)) ≤
            (2 / (m : ℝ)) * exp ((m : ℝ) * ρ) := by
          simp_rw [hker, ho0, zero_sub, zero_add]
          rw [← restrict_Ioc_eq_restrict_Icc,
            ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ)]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u => -(2 / (m : ℝ)) * exp ((m : ℝ) * (ρ - u) / 2))
            (f' := fun u => exp ((m : ℝ) * (ρ - u) / 2))
            (fun u _ => by
              have h1 : HasDerivAt (fun s => (m : ℝ) * (ρ - s) / 2) (-(m : ℝ) / 2) u := by
                have h := (((hasDerivAt_const u ρ).sub (hasDerivAt_id u)).const_mul
                  (m : ℝ)).div_const 2
                exact h.congr_deriv (by ring)
              refine (h1.exp.const_mul (-(2 / (m : ℝ)))).congr_deriv ?_
              field_simp [hmr.ne'])
            ((continuous_exp.comp
              ((continuous_const.mul
                (continuous_const.sub continuous_id)).div_const 2)).intervalIntegrable
              (-ρ) ρ)
          rw [hftc, show (m : ℝ) * (ρ - ρ) / 2 = 0 by ring,
            show (m : ℝ) * (ρ - -ρ) / 2 = (m : ℝ) * ρ by ring, exp_zero]
          have : 0 ≤ 2 / (m : ℝ) := by positivity
          linarith
        calc ballVolume (hyperbolicVolume m) o ρ
            ≤ C₃ * exp ((m : ℝ) * ρ) := (hhi.trans (mul_le_l hint
                (by have := lC_pos zero_lt_one; positivity))).trans_eq (by dsimp [C₃]; ring)
          _ ≤ CV * exp ((m : ℝ) * ρ) :=
              mul_le_r (le_max_left _ _) (exp_pos _).le
    · have hρ_le3 : ρ ≤ 3 := le_of_not_gt hρ3
      have hfin3 := (hhom.2 o (by norm_num : (0 : ℝ) < 3)).2.ne
      have hmono1 : ballVolume (hyperbolicVolume m) o 1 ≤ ballVolume (hyperbolicVolume m) o ρ :=
        toReal_mono (hhom.2 o (by linarith)).2.ne (measure_mono (Metric.ball_subset_ball hρ))
      have hmono3 : ballVolume (hyperbolicVolume m) o ρ ≤ ballVolume (hyperbolicVolume m) o 3 :=
        toReal_mono hfin3 (measure_mono (Metric.ball_subset_ball hρ_le3))
      constructor
      · calc cV * exp ((m : ℝ) * ρ)
            ≤ (ballVolume (hyperbolicVolume m) o 1 * exp (-3 * (m : ℝ))) * exp ((m : ℝ) * 3) :=
              mul_le_mul (min_le_right _ _)
                (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (by positivity)
          _ = ballVolume (hyperbolicVolume m) o 1 := by
              rw [mul_assoc, ← exp_add, show -3 * (m : ℝ) + (m : ℝ) * 3 = 0 by ring,
                exp_zero, mul_one]
          _ ≤ ballVolume (hyperbolicVolume m) o ρ := hmono1
      · calc ballVolume (hyperbolicVolume m) o ρ
            ≤ CV * 1 := (hmono3.trans (le_max_right _ _)).trans_eq (mul_one CV).symm
          _ ≤ CV * exp ((m : ℝ) * ρ) :=
              mul_le_l (one_le_exp (by positivity)) hCV_pos.le
  have hle : cV ≤ CV := by
    obtain ⟨h1, h2⟩ := hfor o (le_rfl : (1 : ℝ) ≤ 1)
    exact le_of_mul_le_mul_right (h1.trans h2) (exp_pos _)
  exact ⟨cV, CV, hcV_pos, hle, hfor⟩

/-- Positive hyperbolic theorem 1 (pure-exponential / convex-cocompact groups on `H^{m + 1}`). -/
theorem hyperbolic_pureExponential_quasiDecreasing {m : ℕ} (hm : 0 < m)
    {Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m)}
    (hΓ : IsDiscreteIsometrySubgroup Γ) (x : HyperbolicSpace m)
    {δ ρ₀ c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hN : ∀ ρ : ℝ, ρ₀ ≤ ρ → c₁ * exp (δ * ρ) ≤ (orbitalCount Γ x ρ : ℝ) ∧
      (orbitalCount Γ x ρ : ℝ) ≤ c₂ * exp (δ * ρ)) :
    δ ≤ (m : ℝ) ∧ IsOrbitalVolumeQuasiDecreasing (hyperbolicVolume m) Γ x := by
  obtain ⟨cV, CV, hcV, hcCV, hV⟩ := hyperbolic_ballVolume_bounds hm
  have hCV : 0 < CV := lt_of_lt_of_le hcV hcCV
  obtain ⟨M, _, hub⟩ := homogeneous_orbitalVolume_bddAbove (hyperbolic_hasHomogeneousBalls m) hΓ x
    (K := (CV / cV) * exp ((m : ℝ) / 4)) (by positivity) fun ρ hρ => by
      have h1 := (hV x hρ).1
      have h2 := (hV x (by linarith : 1 ≤ ρ + 1 / 4)).2
      calc ballVolume (hyperbolicVolume m) x (ρ + 1 / 4)
          ≤ CV * exp ((m : ℝ) * (ρ + 1 / 4)) := h2
        _ = (CV / cV) * exp ((m : ℝ) / 4) * (cV * exp ((m : ℝ) * ρ)) := by
            rw [show (m : ℝ) * (ρ + 1 / 4) = (m : ℝ) * ρ + (m : ℝ) / 4 by ring, exp_add]
            field_simp [hcV.ne']
        _ ≤ _ := mul_le_l h1 (by positivity)
  have hδ : δ ≤ (m : ℝ) := by
    by_contra hgt
    have hgap : 0 < δ - (m : ℝ) := sub_pos.mpr (lt_of_not_ge hgt)
    have htop : Tendsto (fun ρ : ℝ => (c₁ / CV) * exp ((δ - (m : ℝ)) * ρ)) atTop atTop :=
      (tendsto_exp_atTop.comp
        (tendsto_id.const_mul_atTop hgap)).const_mul_atTop (by positivity)
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually_gt_atTop M)
    let ρ : ℝ := max (max ρ₀ 2) R₁
    have hρ₀ : ρ₀ ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
    have hρ2 : 2 ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
    have hρR : R₁ ≤ ρ := le_max_right _ _
    have hrat_hi : orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ ≤ M := hub ρ (by linarith)
    have hV_hi := (hV x (by linarith : 1 ≤ ρ)).2
    have hV_pos := (hyperbolic_hasHomogeneousBalls m).ballVolume_pos x (by linarith : 0 < ρ)
    have hN_lo := (hN ρ hρ₀).1
    have hrat_lo : (c₁ / CV) * exp ((δ - (m : ℝ)) * ρ) ≤
        orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ := by
      unfold orbitalVolumeRatio; rw [le_div_iff₀ hV_pos]
      calc (c₁ / CV) * exp ((δ - (m : ℝ)) * ρ) * ballVolume (hyperbolicVolume m) x ρ
          ≤ (c₁ / CV) * exp ((δ - (m : ℝ)) * ρ) * (CV * exp ((m : ℝ) * ρ)) :=
            mul_le_l hV_hi (by positivity)
        _ = c₁ * exp (δ * ρ) := by
            have he : exp ((δ - (m : ℝ)) * ρ) * exp ((m : ℝ) * ρ) =
                exp (δ * ρ) := by rw [← exp_add]; congr 1; ring
            have hCV : 0 < CV := lt_of_lt_of_le hcV ‹cV ≤ CV›
            calc (c₁ / CV) * exp ((δ - (m : ℝ)) * ρ) * (CV * exp ((m : ℝ) * ρ))
                = c₁ * (exp ((δ - (m : ℝ)) * ρ) * exp ((m : ℝ) * ρ)) := by
                  field_simp [hCV.ne']
              _ = c₁ * exp (δ * ρ) := by rw [he]
        _ ≤ (orbitalCount Γ x ρ : ℝ) := hN_lo
    exact not_lt_of_ge (hrat_lo.trans hrat_hi) (hR₁ ρ hρR)
  refine ⟨hδ, max ρ₀ 1, le_trans zero_le_one (le_max_right _ _),
    (c₂ / c₁) * (CV / cV), by have := lt_of_lt_of_le hcV ‹cV ≤ CV›; positivity, ?_⟩
  intro ρ₁ ρ₂ _ hρ₁ hρ₁₂
  have h10 : ρ₀ ≤ ρ₁ := (le_max_left _ _).trans hρ₁
  have h11 : 1 ≤ ρ₁ := (le_max_right _ _).trans hρ₁
  have hV1 := (hV x h11).2
  have hV2 := (hV x (h11.trans hρ₁₂)).1
  have hN1 := (hN ρ₁ h10).1
  have hN2 := (hN ρ₂ (h10.trans hρ₁₂)).2
  have hCV : 0 < CV := lt_of_lt_of_le hcV ‹cV ≤ CV›
  have h1 : orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ₂ ≤
      (c₂ / cV) * exp ((δ - (m : ℝ)) * ρ₂) := by
    unfold orbitalVolumeRatio
    rw [div_le_iff₀ ((hyperbolic_hasHomogeneousBalls m).ballVolume_pos x (by linarith))]
    calc (orbitalCount Γ x ρ₂ : ℝ) ≤ c₂ * exp (δ * ρ₂) := hN2
      _ = (c₂ / cV) * exp ((δ - (m : ℝ)) * ρ₂) * (cV * exp ((m : ℝ) * ρ₂)) := by
          have he : exp ((δ - (m : ℝ)) * ρ₂) * exp ((m : ℝ) * ρ₂) =
              exp (δ * ρ₂) := by rw [← exp_add]; congr 1; ring
          rw [← he]; field_simp [hcV.ne']
      _ ≤ _ := mul_le_l hV2 (by positivity)
  have h2 : (c₁ / CV) * exp ((δ - (m : ℝ)) * ρ₁) ≤
      orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ₁ := by
    unfold orbitalVolumeRatio
    rw [le_div_iff₀ ((hyperbolic_hasHomogeneousBalls m).ballVolume_pos x (by linarith))]
    calc (c₁ / CV) * exp ((δ - (m : ℝ)) * ρ₁) * ballVolume (hyperbolicVolume m) x ρ₁
        ≤ (c₁ / CV) * exp ((δ - (m : ℝ)) * ρ₁) * (CV * exp ((m : ℝ) * ρ₁)) :=
          mul_le_l hV1 (by positivity)
      _ = c₁ * exp (δ * ρ₁) := by
          have he : exp ((δ - (m : ℝ)) * ρ₁) * exp ((m : ℝ) * ρ₁) =
              exp (δ * ρ₁) := by rw [← exp_add]; congr 1; ring
          rw [← he]; field_simp [hCV.ne']
      _ ≤ _ := hN1
  have hmono : exp ((δ - (m : ℝ)) * ρ₂) ≤ exp ((δ - (m : ℝ)) * ρ₁) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hρ₁₂ (sub_nonpos.mpr hδ))
  calc orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ₂
      ≤ (c₂ / cV) * exp ((δ - (m : ℝ)) * ρ₁) :=
        h1.trans (mul_le_l hmono (by positivity))
    _ = ((c₂ / c₁) * (CV / cV)) * ((c₁ / CV) * exp ((δ - (m : ℝ)) * ρ₁)) := by
        field_simp [hc₁.ne', hCV.ne']
    _ ≤ ((c₂ / c₁) * (CV / cV)) * orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ₁ :=
        mul_le_l h2 (by positivity)

/-- Positive hyperbolic theorem 2 (standard rank-`r` parabolic subgroups `ℤ^r` on `H^{m + 1}`). -/
theorem hyperbolic_parabolic_quasiDecreasing {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∃ Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m), IsDiscreteIsometrySubgroup Γ ∧
      Group.FG Γ ∧
      Nonempty (Γ ≃* Multiplicative (Fin r → ℤ)) ∧
      ∀ x : HyperbolicSpace m, IsOrbitalVolumeQuasiDecreasing (hyperbolicVolume m) Γ x := by
  have hm : 0 < m := lt_of_lt_of_le hr hrm
  let W := hypW m
  let emb : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin m → ℤ) :=
    { toFun := fun z => ofAdd fun i : Fin m => if h : i.1 < r then toAdd z ⟨i.1, h⟩ else 0
      map_one' := by
        apply toAdd.injective; ext i; by_cases h : i.1 < r <;> simp
      map_mul' := fun z₁ z₂ => by
        apply toAdd.injective; ext i
        by_cases h : i.1 < r <;> simp [h, toAdd_mul] }
  have hemb_inj : Injective emb := fun z₁ z₂ h => by
    apply toAdd.injective; ext j
    have hj := congrArg (fun w : Multiplicative (Fin m → ℤ) =>
      toAdd w ⟨j.1, lt_of_lt_of_le j.2 hrm⟩) h
    simpa [emb, j.2] using hj
  let φ : Multiplicative (Fin r → ℤ) →* (HyperbolicSpace m ≃ᵢ HyperbolicSpace m) :=
    (hLatHom W).comp emb
  have hφ_inj : Injective φ := (hLat_inj W).comp hemb_inj
  let Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m) := φ.range
  have hwb : ∀ (i : Fin m) (u : ℝ), (1 : ℝ) ≤ deriv (W.w i) u := fun _ _ => (deriv_id _).ge
  have hdisc : IsDiscreteIsometrySubgroup Γ := fun K L hK hL => by
    let incl : Γ → warpedLatticeSubgroup W := fun γ =>
      ⟨γ.1, by rcases γ.2 with ⟨z, hz⟩; exact ⟨emb z, hz⟩⟩
    have hinj : Injective incl := fun _ _ h =>
      Subtype.ext (congrArg (fun g : warpedLatticeSubgroup W => g.1) h)
    exact ((wLat_disc W zero_lt_one hwb hK hL).preimage hinj.injOn).subset fun _ h => h
  have hfg : Group.FG Γ := by
    have hfg_add : AddGroup.FG (Fin r → ℤ) := AddGroup.fg_iff.mpr
      ⟨Set.range fun j : Fin r => Pi.single j (1 : ℤ), by
        rw [eq_top_iff]; intro z _
        have hz : z = ∑ j : Fin r, z j • (Pi.single j (1 : ℤ) : Fin r → ℤ) := by
          ext j; simp [Pi.single_apply]
        rw [hz]
        exact sum_mem fun j _ =>
          zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self j)) (z j),
       Set.finite_range _⟩
    have _ : Group.FG (Multiplicative (Fin r → ℤ)) := AddGroup.fg_iff_mul_fg.mp hfg_add
    exact Group.fg_of_surjective φ.rangeRestrict_surjective
  refine ⟨Γ, hdisc, hfg, ⟨(MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun _ _ h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).symm⟩, ?_⟩
  intro x
  let u₀ : ℝ := x.coords.ofLp 0
  let ρ₀ : ℝ := max 2 (2 * |u₀| + 2)
  have hrr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let c₁ : ℝ := (exp (-1 / 2) / sqrt (r : ℝ)) ^ r * exp ((r : ℝ) * u₀)
  let c₂ : ℝ := (2 * layerConst 1 + 1) ^ r * exp ((r : ℝ) * u₀)
  refine (hyperbolic_pureExponential_quasiDecreasing hm hdisc x (δ := (r : ℝ) / 2) (ρ₀ := ρ₀)
    (c₁ := c₁) (c₂ := c₂) (by positivity)
    (by have := lC_pos zero_lt_one; positivity) fun ρ hρ => ?_).2
  have hρ2 : 2 ≤ ρ := (le_max_left _ _).trans hρ
  have hu_nn : 0 ≤ u₀ + ρ / 2 := by linarith [(le_max_right _ _).trans hρ, neg_abs_le u₀]
  let Z : Set (Fin r → ℤ) := {z | dist x (φ (ofAdd z) x) ≤ ρ}
  let Rhi : ℝ := layerConst 1 * exp (u₀ + ρ / 2)
  let Rlo : ℝ := exp (u₀ + ρ / 2 - 1 / 2) / sqrt (r : ℝ)
  let Bhi : Finset (Fin r → ℤ) := piFinset fun _ =>
    Finset.Icc (-(Nat.floor Rhi : ℤ)) (Nat.floor Rhi : ℤ)
  let Blo : Finset (Fin r → ℤ) := piFinset fun _ =>
    Finset.Icc (-(Nat.floor Rlo : ℤ)) (Nat.floor Rlo : ℤ)
  have hZ_sub : Z ⊆ (Bhi : Set (Fin r → ℤ)) := fun z hz => by
    rw [Finset.mem_coe, mem_piFinset]; intro j
    rw [(int_abs_le_card_bounds (by have := lC_pos zero_lt_one; positivity)).1]
    let i : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hrm⟩
    have hle := wCoord_le W zero_lt_one hwb x (φ (ofAdd z) x) i
    have h0 : (φ (ofAdd z) x).coords.ofLp 0 = u₀ := hLat_0 W (emb (ofAdd z)) x
    have hvi : (φ (ofAdd z) x).coords.ofLp i.succ - x.coords.ofLp i.succ = (z j : ℝ) := by
      have hs : (φ (ofAdd z) x).coords.ofLp i.succ =
          x.coords.ofLp i.succ + ((if h : i.1 < r then z ⟨i.1, h⟩ else 0 : ℤ) : ℝ) :=
        hLat_s W (emb (ofAdd z)) x i
      rw [hs, dif_pos j.2]; ring
    rw [h0, hvi] at hle
    have harg : (dist x (φ (ofAdd z) x) + u₀ + u₀) / 2 ≤ u₀ + ρ / 2 := by
      linarith [show dist x (φ (ofAdd z) x) ≤ ρ from hz]
    exact hle.trans (mul_le_l (exp_le_exp.mpr harg) (lC_pos zero_lt_one).le)
  have hlo_sub : (Blo : Set (Fin r → ℤ)) ⊆ Z := fun z hz => by
    rw [Finset.mem_coe, mem_piFinset] at hz
    let U : ℝ := u₀ + ρ / 2 - 1 / 2
    have hU : u₀ ≤ U := by dsimp [U]; linarith
    have h0 : (φ (ofAdd z) x).coords.ofLp 0 = u₀ := hLat_0 W (emb (ofAdd z)) x
    have hbr := wBridge W x (φ (ofAdd z) x) (U := U) hU (h0.symm ▸ hU)
    rw [h0] at hbr
    have hsum : ∑ i : Fin m, exp (-2 * U) *
        ((φ (ofAdd z) x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2 ≤ 1 := by
      have hterm : ∀ i : Fin m, exp (-2 * U) *
          ((φ (ofAdd z) x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2 ≤
          if i.1 < r then 1 / (r : ℝ) else 0 := fun i => by
        have hs : (φ (ofAdd z) x).coords.ofLp i.succ =
            x.coords.ofLp i.succ + ((if h : i.1 < r then z ⟨i.1, h⟩ else 0 : ℤ) : ℝ) :=
          hLat_s W (emb (ofAdd z)) x i
        by_cases hi : i.1 < r
        · have hvi : (φ (ofAdd z) x).coords.ofLp i.succ - x.coords.ofLp i.succ =
              (z ⟨i.1, hi⟩ : ℝ) := by rw [hs, dif_pos hi]; ring
          have hzi := ((int_abs_le_card_bounds (by positivity : 0 ≤ Rlo)).1 _).mp (hz ⟨i.1, hi⟩)
          rw [if_pos hi, hvi, ← sq_abs]
          calc exp (-2 * U) * |(z ⟨i.1, hi⟩ : ℝ)| ^ 2
              ≤ exp (-2 * U) * Rlo ^ 2 :=
                mul_le_l (pow_le_pow_left₀ (abs_nonneg _) hzi 2) (exp_pos _).le
            _ = 1 / (r : ℝ) := by
                dsimp [Rlo, U]
                rw [div_pow, sq_sqrt hrr.le, ← exp_nat_mul, mul_div_assoc', ← exp_add,
                  show -2 * (u₀ + ρ / 2 - 1 / 2) + (2 : ℕ) * (u₀ + ρ / 2 - 1 / 2) = 0 by
                    push_cast; ring, exp_zero]
        · have hvi : (φ (ofAdd z) x).coords.ofLp i.succ - x.coords.ofLp i.succ = 0 := by
            rw [hs, dif_neg hi]; simp
          simp [hi, hvi]
      have hcard_r : ((Finset.univ.filter fun i : Fin m => i.1 < r).card : ℝ) = (r : ℝ) := by
        have hbij : (Finset.univ.filter fun i : Fin m => i.1 < r).card = r := by
          have hsub : Finset.image Fin.val (Finset.univ.filter fun i : Fin m => i.1 < r) =
              Finset.range r := by
            ext j
            simp only [Finset.mem_image, mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact ⟨fun ⟨i, hi, hij⟩ => hij ▸ hi, fun hj => ⟨⟨j, lt_of_lt_of_le hj hrm⟩, hj, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hsub, Finset.card_range]
        exact_mod_cast hbij
      calc ∑ i : Fin m, exp (-2 * U) *
              ((φ (ofAdd z) x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2
          ≤ ∑ i : Fin m, (if i.1 < r then (1 / (r : ℝ)) else 0) := sum_le_sum fun i _ => hterm i
        _ = 1 := by rw [← sum_filter, sum_const, nsmul_eq_mul, hcard_r]; field_simp [hrr.ne']
    have hsq := Real.sqrt_le_one.mpr hsum
    change dist x (φ (ofAdd z) x) ≤ ρ
    have hbr' : dist x (φ (ofAdd z) x) ≤ (2 * U - u₀ - u₀) + sqrt (∑ i : Fin m, exp (-2 * U) *
          ((φ (ofAdd z) x).coords.ofLp i.succ - x.coords.ofLp i.succ) ^ 2) := hbr
    linarith [show 2 * U - u₀ - u₀ = ρ - 1 by dsimp [U]; ring]
  have horb : orbitalCount Γ x ρ = Z.ncard := by
    have heq : {γ : Γ | dist x (γ.1 x) ≤ ρ} =
        (fun z : Fin r → ℤ => φ.rangeRestrict (ofAdd z)) '' Z := by
      ext ⟨γ, hγ⟩
      refine ⟨fun hd => by rcases hγ with ⟨z, rfl⟩; exact ⟨toAdd z, hd, rfl⟩, ?_⟩
      rintro ⟨z, hd, hz⟩
      have hval : φ (ofAdd z) = γ := congrArg Subtype.val hz
      change dist x (γ x) ≤ ρ; rw [← hval]; exact hd
    change ({γ : Γ | dist x (γ.1 x) ≤ ρ}).ncard = Z.ncard; rw [heq]
    exact ncard_image_of_injective Z fun _ _ h => ofAdd.injective (hφ_inj (congrArg Subtype.val h))
  rw [horb]
  constructor
  · have h1 : (Blo.card : ℝ) ≤ (Z.ncard : ℝ) := by
      exact_mod_cast (ncard_coe_finset Blo ▸
        ncard_le_ncard hlo_sub (Bhi.finite_toSet.subset hZ_sub))
    have h2 : Rlo ^ r ≤ (Blo.card : ℝ) := by
      rw [Fintype.card_piFinset, prod_const, card_univ, card_fin, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (int_abs_le_card_bounds (by positivity)).2.1 r
    have h3 : c₁ * exp ((r : ℝ) / 2 * ρ) = Rlo ^ r := by
      dsimp [c₁, Rlo]
      rw [div_pow, div_pow, ← exp_nat_mul, ← exp_nat_mul, div_mul_eq_mul_div,
        div_mul_eq_mul_div, ← exp_add, ← exp_add]
      congr 2; ring
    exact h3.le.trans (h2.trans h1)
  · have h1 : (Z.ncard : ℝ) ≤ (Bhi.card : ℝ) := by
      exact_mod_cast (ncard_coe_finset Bhi ▸ ncard_le_ncard hZ_sub Bhi.finite_toSet)
    have h2 : (Bhi.card : ℝ) ≤ (2 * Rhi + 1) ^ r := by
      rw [Fintype.card_piFinset, prod_const, card_univ, card_fin, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _)
        (int_abs_le_card_bounds (by have := lC_pos zero_lt_one; positivity)).2.2 r
    have h3 : (2 * Rhi + 1) ^ r ≤ c₂ * exp ((r : ℝ) / 2 * ρ) := by
      have hfac : 2 * Rhi + 1 ≤ (2 * layerConst 1 + 1) * exp (u₀ + ρ / 2) := by
        dsimp [Rhi]; linarith [one_le_exp hu_nn]
      calc (2 * Rhi + 1) ^ r
          ≤ ((2 * layerConst 1 + 1) * exp (u₀ + ρ / 2)) ^ r :=
            pow_le_pow_left₀ (by have := lC_pos zero_lt_one; positivity) hfac r
        _ = c₂ * exp ((r : ℝ) / 2 * ρ) := by
            dsimp [c₂]; rw [mul_pow, ← exp_nat_mul, mul_assoc, ← exp_add]; congr 2; ring
    exact h1.trans (h2.trans h3)

/-! #### Multi-scale ultra-parallel free Schottky counterexamples in `H^n` (`n ≥ 2`) -/
private noncomputable def hSph {m : ℕ} (c : Euc m) (p : HyperbolicSpace m) : ℝ :=
  hypY p ^ 2 + ‖hypV p - c‖ ^ 2
private lemma hSph_p {m : ℕ} (c : Euc m) (p : HyperbolicSpace m) : 0 < hSph c p :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (hypY_pos p)) (sq_nonneg _)
private noncomputable def hSchM {m : ℕ} (cNeg cPos : Euc m)
    (t : ℝ) (p : HyperbolicSpace m) : HyperbolicSpace m :=
  let D := hSph cNeg p
  hypOfUHS (t ^ 2 * hypY p / D) (cPos - (t ^ 2 / D) • (hypV p - cNeg))
private lemma hSch_p {m : ℕ} (cNeg cPos : Euc m) {t : ℝ} (ht : 0 < t) (p : HyperbolicSpace m) :
    hypY (hSchM cNeg cPos t p) = t ^ 2 * hypY p / hSph cNeg p ∧
    hypV (hSchM cNeg cPos t p) = cPos - (t ^ 2 / hSph cNeg p) • (hypV p - cNeg) ∧
    hSph cPos (hSchM cNeg cPos t p) = t ^ 4 / hSph cNeg p ∧
    hSchM cPos cNeg t (hSchM cNeg cPos t p) = p := by
  have hD := hSph_p cNeg p
  have hy := hypY_pos p
  have hy' : hypY (hSchM cNeg cPos t p) = t ^ 2 * hypY p / hSph cNeg p :=
    hypY_ofUHS (by positivity) _
  have hv' : hypV (hSchM cNeg cPos t p) =
      cPos - (t ^ 2 / hSph cNeg p) • (hypV p - cNeg) := hypV_ofUHS _ _
  have hD' : hSph cPos (hSchM cNeg cPos t p) = t ^ 4 / hSph cNeg p := by
    unfold hSph
    rw [hy', hv', sub_sub_cancel_left, norm_neg, norm_smul,
      norm_of_nonneg (by positivity : 0 ≤ t ^ 2 / hSph cNeg p)]
    have hdef : hypY p ^ 2 + ‖hypV p - cNeg‖ ^ 2 = hSph cNeg p := rfl
    calc (t ^ 2 * hypY p / hSph cNeg p) ^ 2 +
            (t ^ 2 / hSph cNeg p * ‖hypV p - cNeg‖) ^ 2
        = t ^ 4 * (hypY p ^ 2 + ‖hypV p - cNeg‖ ^ 2) / hSph cNeg p ^ 2 := by ring
      _ = t ^ 4 / hSph cNeg p := by rw [hdef]; field_simp [hD.ne']
  refine ⟨hy', hv', hD', hyp_ext ?_ ?_⟩
  · have hD'p := hSph_p cPos (hSchM cNeg cPos t p)
    have hpos : 0 < t ^ 2 * hypY (hSchM cNeg cPos t p) / hSph cPos (hSchM cNeg cPos t p) := by
      have := hypY_pos (hSchM cNeg cPos t p); positivity
    change hypY (hypOfUHS _ _) = hypY p; rw [hypY_ofUHS hpos, hy', hD']
    field_simp [ht.ne', hD.ne']
  · change hypV (hypOfUHS _ _) = hypV p
    rw [hypV_ofUHS, hD', hv', sub_sub_cancel_left, smul_neg, sub_neg_eq_add, smul_smul]
    have h1 : t ^ 2 / (t ^ 4 / hSph cNeg p) * (t ^ 2 / hSph cNeg p) = 1 := by
      field_simp [ht.ne', hD.ne']
    rw [h1, one_smul, add_sub_cancel]
private noncomputable def hypSchottkyPair {m : ℕ} (cNeg cPos : Euc m)
    {t : ℝ} (ht : 0 < t) : HyperbolicSpace m ≃ᵢ HyperbolicSpace m where
  toFun := hSchM cNeg cPos t
  invFun := hSchM cPos cNeg t
  left_inv p := (hSch_p cNeg cPos ht p).2.2.2
  right_inv p := (hSch_p cPos cNeg ht p).2.2.2
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [hyperbolic_dist_eq, hyperbolic_dist_eq]
    refine congrArg hAcosh ?_
    obtain ⟨hyp, hvp, _, _⟩ := hSch_p cNeg cPos ht p
    obtain ⟨hyq, hvq, _, _⟩ := hSch_p cNeg cPos ht q
    let D₁ := hSph cNeg p; let D₂ := hSph cNeg q
    have hD₁ : 0 < D₁ := hSph_p cNeg p
    have hD₂ : 0 < D₂ := hSph_p cNeg q
    have hyp0 := hypY_pos p; have hyq0 := hypY_pos q
    let a := hypV p - cNeg; let b := hypV q - cNeg
    have hsub_v : (cPos - (t ^ 2 / D₁) • a) - (cPos - (t ^ 2 / D₂) • b) =
        (t ^ 2 / D₂) • b - (t ^ 2 / D₁) • a := by abel
    have hnorm_id : (t ^ 2 * hypY p / D₁ - t ^ 2 * hypY q / D₂) ^ 2 +
        ‖(t ^ 2 / D₂) • b - (t ^ 2 / D₁) • a‖ ^ 2 =
        (t ^ 4 / (D₁ * D₂)) * ((hypY p - hypY q) ^ 2 + ‖a - b‖ ^ 2) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        norm_of_nonneg (by positivity : 0 ≤ t ^ 2 / D₂),
        norm_of_nonneg (by positivity : 0 ≤ t ^ 2 / D₁),
        inner_smul_left, inner_smul_right, real_inner_comm b a]
      have h1 : hypY p ^ 2 + ‖a‖ ^ 2 = D₁ := rfl
      have h2 : hypY q ^ 2 + ‖b‖ ^ 2 = D₂ := rfl
      simp only [conj_trivial]; field_simp [hD₁.ne', hD₂.ne']; rw [← h1, ← h2]; ring
    have hab : a - b = hypV p - hypV q := by dsimp [a, b]; abel
    unfold hypCosh; rw [hyp, hyq, hvp, hvq, hsub_v, hnorm_id, hab]
    change 1 + t ^ 4 / (D₁ * D₂) * ((hypY p - hypY q) ^ 2 + ‖hypV p - hypV q‖ ^ 2) /
        (2 * (t ^ 2 * hypY p / D₁) * (t ^ 2 * hypY q / D₂)) = _
    field_simp [ht.ne', hD₁.ne', hD₂.ne', hyp0.ne', hyq0.ne']
private lemma harm_log : ∀ G : ℕ, 1 ≤ G → ∑ q ∈ Finset.Icc 1 G, ((q : ℝ))⁻¹ ≤ 1 + log (G : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | G + 2, _ => by
    have ih := harm_log (G + 1) (by omega)
    have heq : Finset.Icc 1 (G + 2) = insert (G + 2) (Finset.Icc 1 (G + 1)) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [heq, sum_insert (by simp)]
    have hstep : (((G + 2 : ℕ) : ℝ))⁻¹ ≤ log ((G + 2 : ℕ) : ℝ) - log ((G + 1 : ℕ) : ℝ) := by
      have hp1 : (0 : ℝ) < ((G + 1 : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < ((G + 2 : ℕ) : ℝ) := by positivity
      rw [← log_div hp2.ne' hp1.ne']
      have h := add_one_le_exp (-log (((G + 2 : ℕ) : ℝ) / ((G + 1 : ℕ) : ℝ)))
      rw [exp_neg, exp_log (div_pos hp2 hp1), inv_div] at h
      have hsub : 1 - ((G + 1 : ℕ) : ℝ) / ((G + 2 : ℕ) : ℝ) = (((G + 2 : ℕ) : ℝ))⁻¹ := by
        field_simp [hp2.ne']; push_cast; ring
      linarith
    linarith
private lemma grid_sum {m G : ℕ} (hm : 0 < m) (hG : 1 ≤ G)
    (g₀ : Fin m → Fin G) {s : ℝ} (_hs : 0 < s) :
    let dInf : (Fin m → Fin G) → ℕ := fun g =>
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i => natAbs ((g i : ℤ) - (g₀ i : ℤ))
    ∑ g ∈ Finset.univ.erase g₀, ((dInf g : ℝ)) ^ (-2 * s) ≤
      2 * (m : ℝ) * (3 : ℝ) ^ m * (1 + log (G : ℝ)) * (G : ℝ) ^ (max ((m : ℝ) - 2 * s) 0) := by
  intro dInf
  have hd_bounds : ∀ g ∈ Finset.univ.erase g₀, 1 ≤ dInf g ∧ dInf g ≤ G := fun g hg => by
    have hne : g ≠ g₀ := (mem_erase.mp hg).1
    have hex : ∃ i : Fin m, g i ≠ g₀ i := by
      by_contra hall; exact hne (funext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩)
    rcases hex with ⟨i, hi⟩
    have h1 : 1 ≤ natAbs ((g i : ℤ) - (g₀ i : ℤ)) :=
      Int.one_le_abs (sub_ne_zero.mpr fun h => hi (Fin.ext (Int.ofNat.inj h))) |> fun _ =>
        Nat.pos_of_ne_zero (natAbs_ne_zero.mpr
          (sub_ne_zero.mpr fun h => hi (Fin.ext (Int.ofNat.inj h))))
    refine ⟨h1.trans (Finset.le_sup' (fun j => natAbs ((g j : ℤ) - (g₀ j : ℤ)))
      (Finset.mem_univ i)), Finset.sup'_le _ _ fun j _ => by omega⟩
  have hfib : ∑ g ∈ Finset.univ.erase g₀, ((dInf g : ℝ)) ^ (-2 * s) = ∑ q ∈ Finset.Icc 1 G,
        (((Finset.univ.erase g₀).filter fun g => dInf g = q).card : ℝ) * (q : ℝ) ^ (-2 * s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun g hg => Finset.mem_Icc.mpr (hd_bounds g hg))]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2],
      sum_const, nsmul_eq_mul]
  have hshell : ∀ q ∈ Finset.Icc 1 G,
      (((Finset.univ.erase g₀).filter fun g => dInf g = q).card : ℝ) ≤
        2 * (m : ℝ) * (3 : ℝ) ^ m * (q : ℝ) ^ (m - 1) := fun q hq => by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    let Sh : Fin m → Finset (Fin m → Fin G) := fun i₀ => Finset.univ.filter fun g =>
        natAbs ((g i₀ : ℤ) - (g₀ i₀ : ℤ)) = q ∧ ∀ j : Fin m, natAbs ((g j : ℤ) - (g₀ j : ℤ)) ≤ q
    have hsub : ((Finset.univ.erase g₀).filter fun g => dInf g = q) ⊆
        Finset.univ.biUnion Sh := fun g hg => by
      have hdq : dInf g = q := (mem_filter.mp hg).2
      have hall : ∀ j : Fin m, natAbs ((g j : ℤ) - (g₀ j : ℤ)) ≤ q := fun j =>
        hdq ▸ Finset.le_sup' (fun k => natAbs ((g k : ℤ) - (g₀ k : ℤ))) (Finset.mem_univ j)
      have hex : ∃ i₀ : Fin m, natAbs ((g i₀ : ℤ) - (g₀ i₀ : ℤ)) = q := by
        by_contra hno
        have hlt : dInf g < q := (Finset.sup'_lt_iff _).mpr fun j _ =>
          lt_of_le_of_ne (hall j) fun he => hno ⟨j, he⟩
        omega
      rcases hex with ⟨i₀, hi₀⟩
      exact mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, mem_filter.mpr ⟨Finset.mem_univ g, hi₀, hall⟩⟩
    have hSh_card : ∀ i₀ : Fin m, (Sh i₀).card ≤ 2 * (3 * q) ^ (m - 1) := fun i₀ => by
      let pair : Fin m → Finset ℤ := fun j =>
        if j = i₀ then {(g₀ i₀ : ℤ) - (q : ℤ), (g₀ i₀ : ℤ) + (q : ℤ)}
        else Finset.Icc ((g₀ j : ℤ) - (q : ℤ)) ((g₀ j : ℤ) + (q : ℤ))
      have hinj : Set.InjOn (fun (g : Fin m → Fin G) (j : Fin m) => (g j : ℤ)) (Sh i₀) :=
        fun g₁ _ g₂ _ h => funext fun j => Fin.ext (Int.ofNat.inj (congrFun h j))
      have hmaps : Set.MapsTo (fun (g : Fin m → Fin G) (j : Fin m) => (g j : ℤ))
          (Sh i₀) (piFinset pair) := fun g hg => by
        have hgf := (mem_filter.mp hg).2
        change (fun j : Fin m => (g j : ℤ)) ∈ piFinset pair; rw [mem_piFinset]; intro j
        by_cases hj : j = i₀
        · subst hj; simp only [pair, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]; omega
        · simp only [pair, hj, ↓reduceIte, Finset.mem_Icc]; have := hgf.2 j; omega
      have hc := Finset.card_le_card_of_injOn _ hmaps hinj
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)] at hc
      have h1 : (pair i₀).card ≤ 2 := by simp only [pair, ↓reduceIte]; exact card_insert_le _ _
      have h2 : ∏ j ∈ Finset.univ.erase i₀, (pair j).card ≤ (3 * q) ^ (m - 1) := by
        have hle : ∀ j ∈ Finset.univ.erase i₀, (pair j).card ≤ 3 * q := fun j hj => by
          simp only [pair, (mem_erase.mp hj).1, ↓reduceIte, Int.card_Icc]; omega
        calc ∏ j ∈ Finset.univ.erase i₀, (pair j).card
            ≤ ∏ _j ∈ Finset.univ.erase i₀, (3 * q) := prod_le_prod (fun _ _ => Nat.zero_le _) hle
          _ = (3 * q) ^ (m - 1) := by
              rw [prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), card_univ, card_fin]
      exact hc.trans (Nat.mul_le_mul h1 h2)
    have hnat : ((Finset.univ.erase g₀).filter fun g => dInf g = q).card ≤
        m * (2 * (3 * q) ^ (m - 1)) := by
      calc ((Finset.univ.erase g₀).filter fun g => dInf g = q).card
          ≤ (Finset.univ.biUnion Sh).card := Finset.card_le_card hsub
        _ ≤ ∑ i₀ : Fin m, (Sh i₀).card := Finset.card_biUnion_le
        _ ≤ ∑ _i₀ : Fin m, (2 * (3 * q) ^ (m - 1)) := sum_le_sum fun i₀ _ => hSh_card i₀
        _ = m * (2 * (3 * q) ^ (m - 1)) := by simp
    have hcast : ((m * (2 * (3 * q) ^ (m - 1)) : ℕ) : ℝ) ≤
        2 * (m : ℝ) * (3 : ℝ) ^ m * (q : ℝ) ^ (m - 1) := by
      push_cast; rw [mul_pow]
      have h3 : (3 : ℝ) ^ (m - 1) ≤ (3 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1)
      have : 0 ≤ 2 * (m : ℝ) * (q : ℝ) ^ (m - 1) := by positivity
      nlinarith
    exact (Nat.cast_le.mpr hnat).trans hcast
  rw [hfib]
  have hterm : ∀ q ∈ Finset.Icc 1 G,
      (((Finset.univ.erase g₀).filter fun g => dInf g = q).card : ℝ) * (q : ℝ) ^ (-2 * s) ≤
        (2 * (m : ℝ) * (3 : ℝ) ^ m * (G : ℝ) ^ (max ((m : ℝ) - 2 * s) 0)) * ((q : ℝ))⁻¹ := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hqG : (q : ℝ) ≤ (G : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).2
    have hqp : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq1
    have hpow : (q : ℝ) ^ (m - 1) * (q : ℝ) ^ (-2 * s) ≤
        (G : ℝ) ^ (max ((m : ℝ) - 2 * s) 0) * ((q : ℝ))⁻¹ := by
      rw [← rpow_natCast (q : ℝ) (m - 1), ← rpow_add hqp, Nat.cast_sub hm, Nat.cast_one]
      have he : (m : ℝ) - 1 + -2 * s = ((m : ℝ) - 2 * s) + (-1 : ℝ) := by ring
      rw [he, rpow_add hqp, Real.rpow_neg_one]
      refine mul_le_r ?_ (inv_nonneg.mpr hqp.le)
      exact (rpow_le_rpow_of_exponent_le hq1 (le_max_left _ _)).trans
        (rpow_le_rpow hqp.le hqG (le_max_right _ _))
    calc (((Finset.univ.erase g₀).filter fun g => dInf g = q).card : ℝ) * (q : ℝ) ^ (-2 * s)
        ≤ (2 * (m : ℝ) * (3 : ℝ) ^ m * (q : ℝ) ^ (m - 1)) * (q : ℝ) ^ (-2 * s) :=
          mul_le_r (hshell q hq) (rpow_nonneg hqp.le _)
      _ = 2 * (m : ℝ) * (3 : ℝ) ^ m * ((q : ℝ) ^ (m - 1) * (q : ℝ) ^ (-2 * s)) := mul_assoc _ _ _
      _ ≤ 2 * (m : ℝ) * (3 : ℝ) ^ m * ((G : ℝ) ^ (max ((m : ℝ) - 2 * s) 0) * ((q : ℝ))⁻¹) :=
          mul_le_l hpow (by positivity)
      _ = _ := by ring
  calc ∑ q ∈ Finset.Icc 1 G,
          (((Finset.univ.erase g₀).filter fun g => dInf g = q).card : ℝ) * (q : ℝ) ^ (-2 * s)
      ≤ ∑ q ∈ Finset.Icc 1 G,
          (2 * (m : ℝ) * (3 : ℝ) ^ m * (G : ℝ) ^ (max ((m : ℝ) - 2 * s) 0)) * ((q : ℝ))⁻¹ :=
        sum_le_sum hterm
    _ = (2 * (m : ℝ) * (3 : ℝ) ^ m * (G : ℝ) ^ (max ((m : ℝ) - 2 * s) 0)) *
          ∑ q ∈ Finset.Icc 1 G, ((q : ℝ))⁻¹ := (mul_sum _ _ _).symm
    _ ≤ (2 * (m : ℝ) * (3 : ℝ) ^ m * (G : ℝ) ^ (max ((m : ℝ) - 2 * s) 0)) *
          (1 + log (G : ℝ)) :=
        mul_le_l (harm_log G hG) (by positivity)
    _ = _ := by ring
private lemma sch_poinc {M : ℕ → ℕ} {Γ : Type*} (lSet : ℕ → Finset ((Σ k : ℕ, Fin (M k)) × Bool))
    (hl_m : ∀ (j : ℕ) (a : (Σ k : ℕ, Fin (M k)) × Bool), a ∈ lSet j ↔ a.1.1 = j)
    (eSymm : Γ → FreeGroup (Σ k : ℕ, Fin (M k))) (heSymm : Injective eSymm)
    (t1 : ℕ → ℝ) (Kker : ((Σ k : ℕ, Fin (M k)) × Bool) → ((Σ k : ℕ, Fin (M k)) × Bool) → ℝ)
    (hK_nn : ∀ a b, 0 ≤ Kker a b)
    (wWt : List ((Σ k : ℕ, Fin (M k)) × Bool) → ℝ)
    (hwt_nil : wWt [] = 1)
    (hwt_single : ∀ a, wWt [a] = t1 a.1.1)
    (hwt_cons : ∀ a b tail, wWt (a :: b :: tail) = Kker a b * wWt (b :: tail))
    (hwt_pos : ∀ L, IsReduced L → 0 < wWt L)
    (d : Γ → ℝ) (hd_le : ∀ γ, exp (-d γ) ≤ wWt (eSymm γ).toWord)
    {s : ℝ} (hs0 : 0 < s) (F : Finset Γ) (K : ℕ)
    (hF_lvl : ∀ γ ∈ F, ∀ a ∈ (eSymm γ).toWord, a.1.1 < K)
    (hrow1 : ∀ j < K, ∑ a ∈ lSet j, (t1 a.1.1) ^ s ≤ (1 / 2 : ℝ) ^ (j + 3))
    (hrow2 : ∀ j < K, ∀ b, ∑ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ b), (Kker a b) ^ s ≤
        (1 / 2 : ℝ) ^ (j + 3)) :
    ∑ γ ∈ F, exp (-s * d γ) ≤ 2 := by
  classical
  let ι := Σ k : ℕ, Fin (M k)
  let AK : Finset (ι × Bool) := (Finset.range K).biUnion lSet
  let rLen : ℕ → Finset (List (ι × Bool)) := fun ℓ => Nat.recOn ℓ {[]} fun _ prev =>
      ((AK ×ˢ prev).filter fun p : (ι × Bool) × List (ι × Bool) => IsReduced (p.1 :: p.2)).image
        fun p : (ι × Bool) × List (ι × Bool) => p.1 :: p.2
  have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint lSet := fun j₁ _ j₂ _ hne =>
    Finset.disjoint_left.mpr fun a h1 h2 =>
      hne (((hl_m j₁ a).mp h1).symm.trans ((hl_m j₂ a).mp h2))
  have hgeom_q : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 3) ≤ 1 / 4 := by
    have hrw : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 3) =
        (1 / 8 : ℝ) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [hrw]
    linarith [(geom_ag (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) K).1]
  have hne_red : ∀ {a b : ι × Bool}, (a.1 = b.1 → a.2 = b.2) → (a.1, !a.2) ≠ b :=
    fun {a b} hab h => by
      have h1 : a.1 = b.1 := congrArg (a₁ := (a.1, !a.2)) (a₂ := b) Prod.fst h
      have h2 : (!a.2) = b.2 := congrArg (a₁ := (a.1, !a.2)) (a₂ := b) Prod.snd h
      rw [hab h1] at h2; rcases b with ⟨_, false | true⟩ <;> cases h2
  have hlen_sum : ∀ ℓ : ℕ, ∑ L ∈ rLen ℓ, (wWt L) ^ s ≤ (1 / 4 : ℝ) ^ ℓ := by
    intro ℓ; induction ℓ with
    | zero => simp [rLen, hwt_nil]
    | succ ℓ ih =>
      have hinj_c : Set.InjOn (fun p : (ι × Bool) × List (ι × Bool) => p.1 :: p.2)
          ((AK ×ˢ rLen ℓ).filter fun p => IsReduced (p.1 :: p.2)) :=
        fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by cases h; rfl
      change ∑ L ∈ ((AK ×ˢ rLen ℓ).filter (fun p : (ι × Bool) × List (ι × Bool) =>
        IsReduced (p.1 :: p.2))).image
        (fun p : (ι × Bool) × List (ι × Bool) => p.1 :: p.2), (wWt L) ^ s ≤ (1 / 4 : ℝ) ^ (ℓ + 1)
      rw [sum_image hinj_c]
      cases ℓ with
      | zero =>
        have heq : ∑ p ∈ (AK ×ˢ ({[]} : Finset (List (ι × Bool)))).filter
            (fun p => IsReduced (p.1 :: p.2)), (wWt (p.1 :: p.2)) ^ s =
            ∑ a ∈ AK, (t1 a.1.1) ^ s :=
          sum_bij (fun p _ => p.1) (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
            (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h
              ((Finset.mem_singleton.mp (mem_product.mp (mem_filter.mp hp₁).1).2).trans
                (Finset.mem_singleton.mp (mem_product.mp (mem_filter.mp hp₂).1).2).symm))
            (fun a ha => ⟨(a, []), mem_filter.mpr
              ⟨mem_product.mpr ⟨ha, Finset.mem_singleton_self _⟩, IsReduced.singleton⟩, rfl⟩)
            (fun p hp => by
              rw [Finset.mem_singleton.mp (mem_product.mp (mem_filter.mp hp).1).2, hwt_single])
        change ∑ p ∈ (AK ×ˢ ({[]} : Finset (List (ι × Bool)))).filter
          (fun p : (ι × Bool) × List (ι × Bool) => IsReduced (p.1 :: p.2)),
          (wWt (p.1 :: p.2)) ^ s ≤ (1 / 4 : ℝ) ^ 1
        rw [heq, sum_biUnion hdisj, pow_one]
        exact (sum_le_sum fun j hj => hrow1 j (mem_range.mp hj)).trans hgeom_q
      | succ ℓ' =>
        have hstep_s : ∑ p ∈ (AK ×ˢ rLen (ℓ' + 1)).filter
            (fun p => IsReduced (p.1 :: p.2)), (wWt (p.1 :: p.2)) ^ s ≤
            ∑ L ∈ rLen (ℓ' + 1), (1 / 4 : ℝ) * (wWt L) ^ s := by
          rw [sum_filter, sum_product_right]
          refine sum_le_sum fun L hL => ?_
          rcases Finset.mem_image.mp hL with ⟨⟨b, tail⟩, hbt, rfl⟩
          have hredL : IsReduced (b :: tail) := (mem_filter.mp hbt).2
          have hwp := (hwt_pos (b :: tail) hredL).le
          have hinner : ∑ a ∈ AK, (if IsReduced (a :: b :: tail) then
              (wWt (a :: b :: tail)) ^ s else 0) ≤
              (∑ a ∈ AK.filter (fun a => (a.1, !a.2) ≠ b), (Kker a b) ^ s) *
                (wWt (b :: tail)) ^ s := by
            rw [sum_mul, ← sum_filter]
            refine (sum_le_sum fun a _ => ?_).trans
              (sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
                (fun a _ _ => mul_nonneg (rpow_nonneg (hK_nn a b) s) (rpow_nonneg hwp s)))
            · rw [hwt_cons, mul_rpow (hK_nn a b) hwp]
            · obtain ⟨haA, hr⟩ := mem_filter.mp ha
              exact mem_filter.mpr ⟨haA, hne_red (isReduced_cons_cons.mp hr).1⟩
          have hAK : ∑ a ∈ AK.filter (fun a => (a.1, !a.2) ≠ b), (Kker a b) ^ s ≤ 1 / 4 := by
            rw [filter_biUnion, sum_biUnion (fun j₁ h1 j₂ h2 hne =>
              disjoint_filter_filter (hdisj h1 h2 hne))]
            exact (sum_le_sum fun j hj => hrow2 j (mem_range.mp hj) b).trans hgeom_q
          exact hinner.trans (mul_le_r hAK (rpow_nonneg hwp s))
        rw [← mul_sum] at hstep_s
        exact hstep_s.trans ((mul_le_l ih (by norm_num)).trans_eq (by ring))
  have hmem_red : ∀ L : List (ι × Bool), IsReduced L →
      (∀ a ∈ L, a.1.1 < K) → L ∈ rLen L.length := by
    intro L; induction L with
    | nil => intro _ _; exact Finset.mem_singleton_self []
    | cons a rest ih =>
      intro hred hlvl
      have hred' : IsReduced rest := match rest with
        | [] => IsReduced.nil
        | _ :: _ => (isReduced_cons_cons.mp hred).2
      have haA : a ∈ AK := mem_biUnion.mpr
        ⟨a.1.1, mem_range.mpr (hlvl a mem_cons_self), (hl_m a.1.1 a).mpr rfl⟩
      exact Finset.mem_image.mpr ⟨(a, rest), mem_filter.mpr
        ⟨mem_product.mpr ⟨haA, ih hred' fun x hx => hlvl x (mem_cons_of_mem a hx)⟩, hred⟩, rfl⟩
  let N : ℕ := F.sup (fun γ => (eSymm γ).toWord.length) + 1
  let Wall : Finset (List (ι × Bool)) := (Finset.range N).biUnion rLen
  have hinj : Set.InjOn (fun γ : Γ => (eSymm γ).toWord) F := fun γ₁ _ γ₂ _ h =>
    heSymm ((mk_toWord (x := eSymm γ₁)).symm.trans
      ((congrArg FreeGroup.mk h).trans (mk_toWord (x := eSymm γ₂))))
  have hmaps : ∀ γ ∈ F, (eSymm γ).toWord ∈ Wall := fun γ hγ =>
    mem_biUnion.mpr ⟨(eSymm γ).toWord.length, mem_range.mpr (lt_succ_of_le
      (Finset.le_sup (f := fun g => (eSymm g).toWord.length) hγ)),
      hmem_red _ isReduced_toWord (hF_lvl γ hγ)⟩
  have hlen_eq : ∀ ℓ (X : List (ι × Bool)), X ∈ rLen ℓ → X.length = ℓ := by
    intro ℓ; induction ℓ with
    | zero => intro X hX; simp [Finset.mem_singleton.mp hX]
    | succ ℓ' ihℓ =>
      intro X hX; rcases Finset.mem_image.mp hX with ⟨⟨_, r⟩, hr, rfl⟩
      simp [ihℓ r (mem_product.mp (mem_filter.mp hr).1).2]
  calc ∑ γ ∈ F, exp (-s * d γ)
      ≤ ∑ γ ∈ F, (wWt (eSymm γ).toWord) ^ s := sum_le_sum fun γ _ => by
        rw [show -s * d γ = (-d γ) * s by ring, exp_mul]
        exact rpow_le_rpow (exp_pos _).le (hd_le γ) hs0.le
    _ = ∑ L ∈ F.image (fun γ => (eSymm γ).toWord), (wWt L) ^ s :=
        (sum_image (f := fun L => (wWt L) ^ s) hinj).symm
    _ ≤ ∑ L ∈ Wall, (wWt L) ^ s :=
        sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun L hL _ => by
          rcases mem_biUnion.mp hL with ⟨ℓ, _, hLℓ⟩
          have hrL : IsReduced L := by
            cases ℓ with
            | zero => rw [Finset.mem_singleton.mp hLℓ]; exact IsReduced.nil
            | succ _ =>
              rcases Finset.mem_image.mp hLℓ with ⟨_, hp, rfl⟩; exact (mem_filter.mp hp).2
          exact rpow_nonneg (hwt_pos L hrL).le s
    _ = ∑ ℓ ∈ Finset.range N, ∑ L ∈ rLen ℓ, (wWt L) ^ s :=
        sum_biUnion fun ℓ₁ _ ℓ₂ _ hne => Finset.disjoint_left.mpr fun L h1 h2 =>
          hne ((hlen_eq ℓ₁ L h1).symm.trans (hlen_eq ℓ₂ L h2))
    _ ≤ ∑ ℓ ∈ Finset.range N, (1 / 4 : ℝ) ^ ℓ := sum_le_sum fun ℓ _ => hlen_sum ℓ
    _ ≤ 1 / (1 - 1 / 4) := (geom_ag (by norm_num) (by norm_num) N).1
    _ ≤ 2 := by norm_num
private lemma sch_rdiff {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδm : δ ≤ (m : ℝ) / 2)
    {α rad t : ℕ → ℝ} {M : ℕ → ℕ}
    (ht_def : ∀ k, t k = exp (-rad k))
    (hM_le : ∀ k, (M k : ℝ) ≤ exp (α k * rad k))
    (center : (Σ k : ℕ, Fin (M k)) × Bool → Euc m)
    (hdiff_lvl : ∀ {a b : (Σ k : ℕ, Fin (M k)) × Bool}, a.1.1 ≠ b.1.1 →
      (1 / 2 : ℝ) ^ (min a.1.1 b.1.1 + 3) ≤ ‖center a - center b‖)
    (lSet : ℕ → Finset ((Σ k : ℕ, Fin (M k)) × Bool))
    (hl_m : ∀ j (a : (Σ k, Fin (M k)) × Bool), a ∈ lSet j → a.1.1 = j)
    (hc_l : ∀ j, ((lSet j).card : ℝ) = 2 * (M j : ℝ))
    (j : ℕ) {s : ℝ} (hs0 : 0 < s) (hshi : s ≤ δ + 1 / 2)
    (hgap : 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2 ≤ (2 * s - α j) * rad j)
    (b : (Σ k, Fin (M k)) × Bool) (hbj : b.1.1 ≠ j) :
    ∑ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ b),
      (4 * (t a.1.1) ^ 2 / ‖center (a.1, !a.2) - center b‖ ^ 2) ^ s ≤
      (1 / 2 : ℝ) ^ (j + 3) := by
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hjk : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hs_m : 2 * s ≤ (m : ℝ) + 1 := by linarith [hδm, hshi]
  have ht_pos : 0 < t j := by rw [ht_def]; exact exp_pos _
  have _ := ht_pos
  have hpow2 : ∀ n : ℕ, (2 : ℝ) ^ n ≤ exp (n : ℝ) := fun n =>
    (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      ((by norm_num : (2 : ℝ) = 1 + 1).trans_le (add_one_le_exp 1)) n).trans_eq
      (by rw [← exp_nat_mul, mul_one])
  have hterm : ∀ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ b),
      (4 * (t a.1.1) ^ 2 / ‖center (a.1, !a.2) - center b‖ ^ 2) ^ s ≤
        ((2 : ℝ) ^ (j + 4)) ^ (2 * s) * exp (-2 * s * rad j) := fun a ha => by
    have haj : a.1.1 = j := hl_m j a (mem_filter.mp ha).1
    have hd : (1 / 2 : ℝ) ^ (j + 3) ≤ ‖center (a.1, !a.2) - center b‖ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.add_le_add_right (by rw [← haj]; exact min_le_left a.1.1 b.1.1) 3)).trans
        (hdiff_lvl (a := (a.1, !a.2)) (b := b) (by dsimp; rw [haj]; exact hbj.symm))
    rw [haj]
    have hK : 4 * t j ^ 2 / ‖center (a.1, !a.2) - center b‖ ^ 2 ≤ ((2 : ℝ) ^ (j + 4) * t j) ^ 2 :=
      (div_le_l (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hd 2)).trans_eq (by
          rw [one_div, inv_pow, inv_pow, div_inv_eq_mul, mul_pow,
            show (2 : ℝ) ^ (j + 4) = 2 * (2 : ℝ) ^ (j + 3) by ring]; ring)
    calc (4 * t j ^ 2 / ‖center (a.1, !a.2) - center b‖ ^ 2) ^ s
        ≤ (((2 : ℝ) ^ (j + 4) * t j) ^ 2) ^ s :=
          rpow_le_rpow (by positivity) hK hs0.le
      _ = ((2 : ℝ) ^ (j + 4) * t j) ^ (2 * s) := by
          rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]; push_cast; ring
      _ = ((2 : ℝ) ^ (j + 4)) ^ (2 * s) * exp (-2 * s * rad j) := by
          rw [mul_rpow (by positivity) (by positivity)]
          congr 1; rw [ht_def, ← exp_mul]; congr 1; ring
  have hcard : (((lSet j).filter fun a => (a.1, !a.2) ≠ b).card : ℝ) ≤ exp (1 + α j * rad j) :=
    ((Nat.cast_le.mpr (card_filter_le _ _)).trans_eq (hc_l j)).trans (by
      rw [exp_add]
      exact mul_le_mul (by linarith [add_one_le_exp (1 : ℝ)]) (hM_le j)
        (Nat.cast_nonneg _) (exp_pos _).le)
  have h2j : ((2 : ℝ) ^ (j + 4)) ^ (2 * s) ≤ exp (((m : ℝ) + 1) * ((j : ℝ) + 4)) :=
    ((rpow_le_rpow (by positivity) (hpow2 (j + 4)) (by positivity)).trans
      (rpow_le_rpow_of_exponent_le (one_le_exp (Nat.cast_nonneg _)) hs_m)).trans_eq
      (by rw [← exp_mul]; congr 1; push_cast; ring)
  calc ∑ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ b),
          (4 * (t a.1.1) ^ 2 / ‖center (a.1, !a.2) - center b‖ ^ 2) ^ s
      ≤ (((lSet j).filter fun a => (a.1, !a.2) ≠ b).card : ℝ) *
          (((2 : ℝ) ^ (j + 4)) ^ (2 * s) * exp (-2 * s * rad j)) := by
        simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm
    _ ≤ exp (1 + α j * rad j) *
          (exp (((m : ℝ) + 1) * ((j : ℝ) + 4)) * exp (-2 * s * rad j)) :=
        mul_le_mul hcard (mul_le_r h2j (exp_pos _).le)
          (by positivity) (exp_pos _).le
    _ ≤ (1 / 2 : ℝ) ^ (j + 3) := by
        simp only [← exp_add]
        rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
        refine (mul_le_l (hpow2 (j + 3)) (exp_pos _).le).trans ?_
        rw [← exp_add]; refine exp_le_one_iff.mpr ?_; push_cast
        have h2j' : 2 * ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) * ((j : ℝ) + 2) :=
          mul_le_r (by linarith) (by linarith)
        have h2 : 2 * (m : ℝ) * ((j : ℝ) + 2) ≤ (m : ℝ) * ((j : ℝ) + 2) ^ 2 := by
          have hm' := mul_le_l h2j' hmr.le
          linarith [show (m : ℝ) * (((j : ℝ) + 2) * ((j : ℝ) + 2)) =
            (m : ℝ) * ((j : ℝ) + 2) ^ 2 by ring]
        have h3 := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (j : ℝ) + 2) hm1
        have h4 := le_mul_of_one_le_right hmr.le (by linarith : (1 : ℝ) ≤ (j : ℝ) + 2)
        linarith
private lemma sch_disc {m : ℕ} {M : ℕ → ℕ} (Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m))
    (eFree : FreeGroup (Σ k : ℕ, Fin (M k)) ≃* Γ)
    (lSet : ℕ → Finset ((Σ k : ℕ, Fin (M k)) × Bool))
    (hl_m : ∀ j (a : (Σ k, Fin (M k)) × Bool), a.1.1 = j → a ∈ lSet j)
    (hlen_le : ∀ w : FreeGroup (Σ k, Fin (M k)),
      (w.toWord.length : ℝ) ≤ dist (hypOrigin m) ((eFree w).1 (hypOrigin m)))
    (hlvl_le : ∀ (w : FreeGroup (Σ k, Fin (M k))) a, a ∈ w.toWord →
      (a.1.1 : ℝ) ≤ dist (hypOrigin m) ((eFree w).1 (hypOrigin m))) :
    IsDiscreteIsometrySubgroup Γ := by
  classical
  let ι := Σ k : ℕ, Fin (M k)
  let o := hypOrigin m
  rw [isDiscreteIsometrySubgroup_iff_orbital_finite]
  intro x ρ
  have hfin_o : ∀ R : ℝ, {w : FreeGroup ι | dist o ((eFree w).1 o) ≤ R}.Finite := fun R => by
    let Rn : ℕ := Nat.floor (max R 0)
    let A : Finset (ι × Bool) := (Finset.range (Rn + 1)).biUnion lSet
    let Wfin : Finset (List (ι × Bool)) := (Finset.range (Rn + 1)).biUnion fun ℓ =>
      (piFinset fun _ : Fin ℓ => A).image List.ofFn
    have hmaps : ∀ w ∈ {w : FreeGroup ι | dist o ((eFree w).1 o) ≤ R},
        w.toWord ∈ (Wfin : Set _) := fun w hw => by
      have hR : dist o ((eFree w).1 o) ≤ max R 0 := le_trans hw (le_max_left R 0)
      have hl : w.toWord.length ≤ Rn := le_floor ((hlen_le w).trans hR)
      refine mem_biUnion.mpr ⟨w.toWord.length, mem_range.mpr (lt_succ_of_le hl),
        Finset.mem_image.mpr ⟨fun i => w.toWord.get i, mem_piFinset.mpr fun i => ?_,
          ofFn_get w.toWord⟩⟩
      have ha : (w.toWord.get i).1.1 ≤ Rn := le_floor ((hlvl_le w _ (get_mem _ _)).trans hR)
      exact mem_biUnion.mpr ⟨_, mem_range.mpr (lt_succ_of_le ha), hl_m _ _ rfl⟩
    have hinj : Injective (FreeGroup.toWord (α := ι)) := fun w₁ w₂ h =>
      (mk_toWord (x := w₁)).symm.trans ((congrArg FreeGroup.mk h).trans (mk_toWord (x := w₂)))
    exact (Wfin.finite_toSet.preimage hinj.injOn).subset hmaps
  refine ((hfin_o (ρ + 2 * dist o x)).image eFree).subset fun γ hγ =>
    ⟨eFree.symm γ, ?_, eFree.apply_symm_apply γ⟩
  change dist o ((eFree (eFree.symm γ)).1 o) ≤ ρ + 2 * dist o x; rw [eFree.apply_symm_apply γ]
  have h1 := dist_triangle4 o x (γ.1 x) (γ.1 o)
  rw [γ.1.dist_eq x o, dist_comm x o] at h1
  have h2 : dist x (γ.1 x) ≤ ρ := hγ
  linarith
private lemma sch_row {m : ℕ} (hm : 0 < m) {δ C₀ : ℝ}
    (hδ0 : 0 < δ) (hδm : δ ≤ (m : ℝ) / 2) (hC₀_eq : C₀ = max (200 * (m : ℝ)) (200 * (m : ℝ) / δ))
    {α rad t hstep : ℕ → ℝ} {M G : ℕ → ℕ}
    (hα_pos : ∀ k, δ ≤ α k ∧ α k < 2 * δ)
    (hr_d : ∀ k, rad k = C₀ * ((k : ℝ) + 2) ^ 4)
    (ht_def : ∀ k, t k = exp (-rad k))
    (hM_le : ∀ k, (M k : ℝ) ≤ exp (α k * rad k))
    (hG_bounds : ∀ k, 2 ≤ G k ∧ 2 * M k ≤ G k ^ m ∧ (G k : ℝ) ≤ 4 * exp ((α k / (m : ℝ)) * rad k))
    (hhs_d : ∀ k, hstep k = ((1 / 2 : ℝ) ^ (k + 2)) / (G k : ℝ))
    (hrem_rad : ∀ k : ℕ, 200 * ((k : ℝ) + 2) ^ 3 ≤ (1 - α k / (m : ℝ)) * rad k)
    (gOf : ∀ k : ℕ, Fin (M k) × Bool → (Fin m → Fin (G k)))
    (hg_inj : ∀ k, Injective (gOf k))
    (center : (Σ k : ℕ, Fin (M k)) × Bool → Euc m)
    (hdiff_lvl : ∀ {a b : (Σ k : ℕ, Fin (M k)) × Bool}, a.1.1 ≠ b.1.1 →
      (1 / 2 : ℝ) ^ (min a.1.1 b.1.1 + 3) ≤ ‖center a - center b‖)
    (hsame_center : ∀ (j : ℕ) (p₁ p₂ : Fin (M j) × Bool) (i : Fin m),
      hstep j * (natAbs ((gOf j p₁ i : ℤ) - (gOf j p₂ i : ℤ)) : ℝ) ≤
        ‖center (⟨j, p₁.1⟩, p₁.2) - center (⟨j, p₂.1⟩, p₂.2)‖)
    (lSet : ℕ → Finset ((Σ k : ℕ, Fin (M k)) × Bool))
    (hl_d : ∀ j, lSet j = Finset.univ.map
      ⟨fun p : Fin (M j) × Bool => ((⟨j, p.1⟩ : Σ k, Fin (M k)), p.2),
        fun ⟨_, _⟩ ⟨_, _⟩ h => by
          have h2 := congrArg Prod.snd h; have h1 := congrArg Prod.fst h
          cases h1; cases h2; rfl⟩)
    (j : ℕ) {s : ℝ} (hs0 : 0 < s) (hshi : s ≤ δ + 1 / 2)
    (hgap : 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2 ≤ (2 * s - α j) * rad j) :
    let Kker : ((Σ k, Fin (M k)) × Bool) → ((Σ k, Fin (M k)) × Bool) → ℝ :=
      fun a b => 4 * (t a.1.1) ^ 2 / ‖center (a.1, !a.2) - center b‖ ^ 2
    (∑ a ∈ lSet j, ((t a.1.1) ^ 2) ^ s ≤ (1 / 2 : ℝ) ^ (j + 3)) ∧
    ∀ b : (Σ k, Fin (M k)) × Bool,
      ∑ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ b), (Kker a b) ^ s ≤
        (1 / 2 : ℝ) ^ (j + 3) := by
  intro Kker
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let i₀ : Fin m := ⟨0, hm⟩
  have hjk : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hs_m : 2 * s ≤ (m : ℝ) + 1 := by linarith [hδm, hshi]
  have ht_pos : 0 < t j := by rw [ht_def]; exact exp_pos _
  have _ := ht_pos
  have hpow2 : ∀ n : ℕ, (2 : ℝ) ^ n ≤ exp (n : ℝ) := fun n => by
    calc (2 : ℝ) ^ n ≤ (exp 1) ^ n :=
          pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) n
      _ = exp (n : ℝ) := by rw [← exp_nat_mul, mul_one]
  have hexp_sm : ∀ E : ℝ, E ≤ -50 * ((j : ℝ) + 2) → exp E ≤ (1 / 2 : ℝ) ^ (j + 3) := by
    intro E hE
    rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    calc exp E * (2 : ℝ) ^ (j + 3)
        ≤ exp E * exp (((j + 3 : ℕ) : ℝ)) := mul_le_l (hpow2 (j + 3)) (exp_pos _).le
      _ = exp (E + ((j + 3 : ℕ) : ℝ)) := (exp_add _ _).symm
      _ ≤ 1 := exp_le_one_iff.mpr (by push_cast; linarith)
  have hc_l : ((lSet j).card : ℝ) = 2 * (M j : ℝ) := by
    rw [hl_d]; simp [card_prod, card_fin, card_bool]; ring
  have hfirst : ∑ a ∈ lSet j, ((t a.1.1) ^ 2) ^ s ≤ (1 / 2 : ℝ) ^ (j + 3) := by
    have hval : ∀ a ∈ lSet j, ((t a.1.1) ^ 2) ^ s = exp (-2 * s * rad j) := fun a ha => by
      rw [hl_d] at ha; rcases mem_map.mp ha with ⟨_, _, rfl⟩
      change ((t j) ^ 2) ^ s = exp (-2 * s * rad j)
      rw [ht_def, ← exp_nat_mul, ← exp_mul]; congr 1; push_cast; ring
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul, hc_l]
    calc 2 * (M j : ℝ) * exp (-2 * s * rad j)
        ≤ exp 1 * exp (α j * rad j) * exp (-2 * s * rad j) :=
          mul_le_r (mul_le_mul (by linarith [add_one_le_exp (1 : ℝ)])
            (hM_le j) (Nat.cast_nonneg _) (exp_pos _).le) (exp_pos _).le
      _ = exp (1 + (α j - 2 * s) * rad j) := by
          rw [mul_assoc, ← exp_add, ← exp_add]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) ^ (j + 3) := hexp_sm _ (by nlinarith)
  refine ⟨hfirst, fun b => ?_⟩
  by_cases hbj : b.1.1 = j
  · rcases b with ⟨⟨jb, ib⟩, bb⟩; dsimp at hbj; subst jb
    let g₀ : Fin m → Fin (G j) := gOf j (ib, bb)
    let dInf : (Fin m → Fin (G j)) → ℕ := fun g =>
      Finset.univ.sup' ⟨i₀, Finset.mem_univ _⟩ fun i => natAbs ((g i : ℤ) - (g₀ i : ℤ))
    have hsp : 0 < hstep j := by rw [hhs_d]; have := (hG_bounds j).1; positivity
    have hterm : ∀ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ (⟨j, ib⟩, bb)),
        (Kker a (⟨j, ib⟩, bb)) ^ s ≤ ((2 * t j / hstep j) ^ (2 * s)) *
          ((dInf (if h : a.1.1 = j then gOf j (h ▸ a.1.2, !a.2) else g₀) : ℝ)) ^ (-2 * s) := by
      intro a ha
      obtain ⟨hal, hne⟩ := mem_filter.mp ha
      rw [hl_d] at hal; rcases mem_map.mp hal with ⟨⟨ia, ba⟩, _, ha_eq⟩
      change (⟨j, ia⟩, ba) = a at ha_eq; subst ha_eq; rw [dif_pos rfl]
      let g := gOf j (ia, !ba)
      have hgn : g ≠ g₀ := fun h => hne
        (congrArg (fun p : Fin (M j) × Bool => ((⟨j, p.1⟩ : Σ k, Fin (M k)), p.2))
          (hg_inj j h))
      have hd_pos : 0 < dInf g := by
        have hex : ∃ i, g i ≠ g₀ i := by
          by_contra hall; exact hgn (funext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩)
        rcases hex with ⟨i, hi⟩
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero (natAbs_ne_zero.mpr
          (sub_ne_zero.mpr fun h => hi (Fin.ext (Int.ofNat.inj h)))))
          (Finset.le_sup' (fun l => natAbs ((g l : ℤ) - (g₀ l : ℤ))) (Finset.mem_univ i))
      have hdist : hstep j * (dInf g : ℝ) ≤ ‖center (⟨j, ia⟩, !ba) - center (⟨j, ib⟩, bb)‖ := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨i₀, Finset.mem_univ _⟩
          (fun l : Fin m => natAbs ((g l : ℤ) - (g₀ l : ℤ)))
        dsimp only [dInf]; rw [hi]; exact hsame_center j (ia, !ba) (ib, bb) i
      have hK_le : Kker (⟨j, ia⟩, ba) (⟨j, ib⟩, bb) ≤ (2 * t j / (hstep j * (dInf g : ℝ))) ^ 2 := by
        dsimp [Kker]; rw [div_pow, show (2 * t j) ^ 2 = 4 * t j ^ 2 by ring]
        exact div_le_l (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hdist 2)
      calc (Kker (⟨j, ia⟩, ba) (⟨j, ib⟩, bb)) ^ s
          ≤ ((2 * t j / (hstep j * (dInf g : ℝ))) ^ 2) ^ s :=
            rpow_le_rpow (by dsimp [Kker]; positivity) hK_le hs0.le
        _ = (2 * t j / (hstep j * (dInf g : ℝ))) ^ (2 * s) := by
            rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]; push_cast; ring
        _ = (2 * t j / hstep j) ^ (2 * s) * (dInf g : ℝ) ^ (-2 * s) := by
            rw [← div_div, div_eq_mul_inv, mul_rpow (by positivity) (by positivity),
              inv_rpow (by positivity), ← rpow_neg (by positivity), neg_mul]
    let toG : (Σ k, Fin (M k)) × Bool → (Fin m → Fin (G j)) := fun a =>
      if h : a.1.1 = j then gOf j (h ▸ a.1.2, !a.2) else g₀
    have hmaps : ∀ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ (⟨j, ib⟩, bb)),
        toG a ∈ Finset.univ.erase g₀ := fun a ha => by
      obtain ⟨hal, han⟩ := mem_filter.mp ha
      rw [hl_d] at hal; rcases mem_map.mp hal with ⟨⟨ia, ba⟩, _, ha_eq⟩
      change (⟨j, ia⟩, ba) = a at ha_eq; subst ha_eq
      refine mem_erase.mpr ⟨fun hg => han ?_, Finset.mem_univ _⟩
      have hg' : gOf j (ia, !ba) = g₀ := by dsimp [toG] at hg; rwa [if_pos rfl] at hg
      have hp : (ia, !ba) = (ib, bb) := hg_inj j hg'
      exact congrArg (fun p : Fin (M j) × Bool => ((⟨j, p.1⟩ : Σ k, Fin (M k)), p.2)) hp
    have hitg : Set.InjOn toG
        ((lSet j).filter fun a => (a.1, !a.2) ≠ (⟨j, ib⟩, bb)) := fun a₁ h1 a₂ h2 heq => by
      have hm1' := (mem_filter.mp h1).1; rw [hl_d] at hm1'
      have hm2' := (mem_filter.mp h2).1; rw [hl_d] at hm2'
      rcases mem_map.mp hm1' with ⟨⟨i₁, b₁⟩, _, he1⟩
      rcases mem_map.mp hm2' with ⟨⟨i₂, b₂⟩, _, he2⟩
      change (⟨j, i₁⟩, b₁) = a₁ at he1; subst he1; change (⟨j, i₂⟩, b₂) = a₂ at he2; subst he2
      have heq' : gOf j (i₁, !b₁) = gOf j (i₂, !b₂) := by
        dsimp [toG] at heq; rwa [if_pos rfl, if_pos rfl] at heq
      have hp : (i₁, !b₁) = (i₂, !b₂) := hg_inj j heq'
      have hpair : (i₁, b₁) = (i₂, b₂) :=
        Prod.ext (congrArg (a₁ := (i₁, !b₁)) (a₂ := (i₂, !b₂)) Prod.fst hp)
          (Bool.not_inj (congrArg (a₁ := (i₁, !b₁)) (a₂ := (i₂, !b₂)) Prod.snd hp))
      exact congrArg (fun p : Fin (M j) × Bool => ((⟨j, p.1⟩ : Σ k, Fin (M k)), p.2)) hpair
    have hsum_g : ∑ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ (⟨j, ib⟩, bb)),
        (Kker a (⟨j, ib⟩, bb)) ^ s ≤ (2 * t j / hstep j) ^ (2 * s) *
          (2 * (m : ℝ) * (3 : ℝ) ^ m * (1 + log (G j : ℝ)) *
            (G j : ℝ) ^ (max ((m : ℝ) - 2 * s) 0)) := by
      have h1 : ∑ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ (⟨j, ib⟩, bb)),
          (Kker a (⟨j, ib⟩, bb)) ^ s ≤ (2 * t j / hstep j) ^ (2 * s) *
            ∑ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ (⟨j, ib⟩, bb)),
              (dInf (toG a) : ℝ) ^ (-2 * s) := by
        rw [mul_sum]; exact sum_le_sum hterm
      have h2 : ∑ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ (⟨j, ib⟩, bb)),
          (dInf (toG a) : ℝ) ^ (-2 * s) ≤
          ∑ g ∈ Finset.univ.erase g₀, (dInf g : ℝ) ^ (-2 * s) := by
        rw [← sum_image (f := fun g => (dInf g : ℝ) ^ (-2 * s)) hitg]
        exact sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
      exact h1.trans (mul_le_l
        (h2.trans (grid_sum hm (le_trans one_le_two (hG_bounds j).1) g₀ hs0))
        (by positivity))
    refine hsum_g.trans ?_
    have hGp : (1 : ℝ) ≤ (G j : ℝ) := by exact_mod_cast le_trans one_le_two (hG_bounds j).1
    have hfrw : (2 * t j / hstep j) ^ (2 * s) * (G j : ℝ) ^ (max ((m : ℝ) - 2 * s) 0) =
        ((2 : ℝ) ^ (j + 3)) ^ (2 * s) * ((t j) ^ (2 * s) * (G j : ℝ) ^ (max (m : ℝ) (2 * s))) := by
      rw [hhs_d]
      have hrw : 2 * t j / ((1 / 2 : ℝ) ^ (j + 2) / (G j : ℝ)) =
          (2 : ℝ) ^ (j + 3) * t j * (G j : ℝ) := by
        rw [one_div, inv_pow, div_div_eq_mul_div, div_inv_eq_mul,
          show (2 : ℝ) ^ (j + 3) = 2 * (2 : ℝ) ^ (j + 2) by ring]; ring
      rw [hrw, mul_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (by positivity), mul_assoc, mul_assoc,
        ← rpow_add (by positivity)]
      congr 3
      rcases le_total (2 * s) (m : ℝ) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left h]; ring
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h, add_zero]
    have hcore : (t j) ^ (2 * s) * (G j : ℝ) ^ (max (m : ℝ) (2 * s)) ≤
        exp (2 * ((m : ℝ) + 1) - 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2) := by
      have hGhi : (G j : ℝ) ≤ exp (2 + (α j / (m : ℝ)) * rad j) :=
        (hG_bounds j).2.2.trans (by
          rw [exp_add]; refine mul_le_r ?_ (exp_pos _).le
          have he2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
          nlinarith [add_one_le_exp (1 : ℝ)])
      have ht1 : (t j) ^ (2 * s) = exp (-2 * s * rad j) := by rw [ht_def, ← exp_mul]; congr 1; ring
      rcases le_total (2 * s) (m : ℝ) with hsm | hms
      · rw [max_eq_left hsm, ht1]
        calc exp (-2 * s * rad j) * (G j : ℝ) ^ (m : ℝ)
            ≤ exp (-2 * s * rad j) * (exp (2 + (α j / (m : ℝ)) * rad j)) ^ (m : ℝ) :=
              mul_le_l (rpow_le_rpow (by positivity) hGhi hmr.le)
                (exp_pos _).le
          _ = exp (2 * (m : ℝ) + (α j - 2 * s) * rad j) := by
              rw [← exp_mul, ← exp_add]; congr 1; field_simp [hmr.ne']; ring
          _ ≤ _ := exp_le_exp.mpr (by linarith)
      · rw [max_eq_right hms, ht1]
        have hrem := hrem_rad j
        calc exp (-2 * s * rad j) * (G j : ℝ) ^ (2 * s)
            ≤ exp (-2 * s * rad j) * (exp (2 + (α j / (m : ℝ)) * rad j)) ^ (2 * s) :=
              mul_le_l (rpow_le_rpow (by positivity) hGhi (by positivity))
                (exp_pos _).le
          _ = exp (2 * (2 * s) - (2 * s) * ((1 - α j / (m : ℝ)) * rad j)) := by
              rw [← exp_mul, ← exp_add]; congr 1; ring
          _ ≤ _ := exp_le_exp.mpr (by
              have h1 := mul_le_mul hms hrem (by positivity) (by positivity)
              have h2 : 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2 ≤
                  (m : ℝ) * (200 * ((j : ℝ) + 2) ^ 3) := by
                have hc : ((j : ℝ) + 2) ^ 2 ≤ ((j : ℝ) + 2) ^ 3 := by
                  calc ((j : ℝ) + 2) ^ 2 = ((j : ℝ) + 2) ^ 2 * 1 := (mul_one _).symm
                    _ ≤ ((j : ℝ) + 2) ^ 2 * ((j : ℝ) + 2) :=
                        mul_le_l (by linarith) (sq_nonneg _)
                    _ = ((j : ℝ) + 2) ^ 3 := by ring
                have hmc := mul_le_l hc hmr.le
                have hnn : 0 ≤ (m : ℝ) * ((j : ℝ) + 2) ^ 2 := by positivity
                linarith
              linarith)
    have hlogG : 1 + log (G j : ℝ) ≤ exp (20 * (m : ℝ) * ((j : ℝ) + 2)) := by
      have hcoef : 2 * δ / (m : ℝ) * C₀ ≤ 400 * (m : ℝ) := by
        rw [hC₀_eq]
        rcases max_cases (200 * (m : ℝ)) (200 * (m : ℝ) / δ) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        · have hrw : 2 * δ / (m : ℝ) * (200 * (m : ℝ)) = 400 * δ := by field_simp [hmr.ne']; ring
          rw [hrw]; linarith
        · have hrw : 2 * δ / (m : ℝ) * (200 * (m : ℝ) / δ) = 400 := by
            field_simp [hδ0.ne', hmr.ne']; ring
          rw [hrw]; linarith
      have hal : (α j / (m : ℝ)) * rad j ≤ 400 * (m : ℝ) * ((j : ℝ) + 2) ^ 4 := by
        rw [hr_d]
        calc (α j / (m : ℝ)) * (C₀ * ((j : ℝ) + 2) ^ 4)
            ≤ (2 * δ / (m : ℝ)) * (C₀ * ((j : ℝ) + 2) ^ 4) :=
              mul_le_r (div_le_r (hα_pos j).2.le hmr.le)
                (by rw [hC₀_eq]; positivity)
          _ = (2 * δ / (m : ℝ) * C₀) * ((j : ℝ) + 2) ^ 4 := by ring
          _ ≤ _ := mul_le_r hcoef (by positivity)
      have hl1 : 1 + log (G j : ℝ) ≤ 3 + 400 * (m : ℝ) * ((j : ℝ) + 2) ^ 4 := by
        have hgl := log_le_log (by positivity) (hG_bounds j).2.2
        rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hgl
        have hl4 : log 4 ≤ 2 := (log_le_iff_le_exp (by norm_num)).mpr (by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
          nlinarith [add_one_le_exp (1 : ℝ)])
        linarith
      have hq := sum_le_exp_of_nonneg
        (x := 20 * (m : ℝ) * ((j : ℝ) + 2)) (by positivity) 5
      simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
        Nat.mul_one, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hq
      have hq4 : (20 * (m : ℝ) * ((j : ℝ) + 2)) ^ 4 / 24 ≤ exp (20 * (m : ℝ) * ((j : ℝ) + 2)) := by
        have hp1 : 0 ≤ 20 * (m : ℝ) * ((j : ℝ) + 2) := by positivity
        have hp2 : 0 ≤ (20 * (m : ℝ) * ((j : ℝ) + 2)) ^ 2 := by positivity
        have hp3 : 0 ≤ (20 * (m : ℝ) * ((j : ℝ) + 2)) ^ 3 := by positivity
        linarith
      have hm4 : (m : ℝ) ≤ (m : ℝ) ^ 4 := le_self_pow₀ hm1 (by omega)
      have hrw : (20 * (m : ℝ) * ((j : ℝ) + 2)) ^ 4 / 24 =
          (160000 / 24 : ℝ) * (m : ℝ) ^ 4 * ((j : ℝ) + 2) ^ 4 := by ring
      have hmul4 := mul_le_r hm4 (show (0 : ℝ) ≤ ((j : ℝ) + 2) ^ 4 by positivity)
      have h14 : (1 : ℝ) ≤ (m : ℝ) ^ 4 * ((j : ℝ) + 2) ^ 4 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ (by linarith))
      linarith
    have h2m3 : 2 * (m : ℝ) * (3 : ℝ) ^ m ≤ exp (4 * (m : ℝ)) := by
      have h3 : (3 : ℝ) ≤ exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
        nlinarith [add_one_le_exp (1 : ℝ)]
      have h3m : (3 : ℝ) ^ m ≤ exp (2 * (m : ℝ)) :=
        (pow_le_pow_left₀ (by norm_num) h3 m).trans_eq (by rw [← exp_nat_mul]; congr 1; ring)
      rw [show 4 * (m : ℝ) = 2 * (m : ℝ) + 2 * (m : ℝ) by ring, exp_add]
      exact mul_le_mul (by linarith [add_one_le_exp (2 * (m : ℝ))]) h3m
        (by positivity) (exp_pos _).le
    have h2j : ((2 : ℝ) ^ (j + 3)) ^ (2 * s) ≤ exp (((m : ℝ) + 1) * ((j : ℝ) + 3)) :=
      ((rpow_le_rpow (by positivity) (hpow2 (j + 3)) (by positivity)).trans
        (rpow_le_rpow_of_exponent_le (one_le_exp (Nat.cast_nonneg _)) hs_m)).trans_eq
        (by rw [← exp_mul]; congr 1; push_cast; ring)
    calc (2 * t j / hstep j) ^ (2 * s) * (2 * (m : ℝ) * (3 : ℝ) ^ m *
            (1 + log (G j : ℝ)) * (G j : ℝ) ^ (max ((m : ℝ) - 2 * s) 0))
        = (2 * (m : ℝ) * (3 : ℝ) ^ m) * (1 + log (G j : ℝ)) * (((2 : ℝ) ^ (j + 3)) ^ (2 * s) *
              ((t j) ^ (2 * s) * (G j : ℝ) ^ (max (m : ℝ) (2 * s)))) := by
          rw [← hfrw]; ring
      _ ≤ exp (4 * (m : ℝ)) * exp (20 * (m : ℝ) * ((j : ℝ) + 2)) *
            (exp (((m : ℝ) + 1) * ((j : ℝ) + 3)) *
              exp (2 * ((m : ℝ) + 1) - 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2)) :=
          mul_le_mul (mul_le_mul h2m3 hlogG (by linarith [log_nonneg hGp]) (exp_pos _).le)
            (mul_le_mul h2j hcore (by positivity) (exp_pos _).le)
            (by positivity) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ (j + 3) := by
          simp only [← exp_add]; refine hexp_sm _ ?_
          have hmj2 : 2 * (m : ℝ) * ((j : ℝ) + 2) ≤ (m : ℝ) * ((j : ℝ) + 2) ^ 2 := by
            have h2j' : 2 * ((j : ℝ) + 2) ≤ ((j : ℝ) + 2) * ((j : ℝ) + 2) :=
              mul_le_r (by linarith) (by linarith)
            have hm' := mul_le_l h2j' hmr.le
            linarith [show (m : ℝ) * (((j : ℝ) + 2) * ((j : ℝ) + 2)) =
              (m : ℝ) * ((j : ℝ) + 2) ^ 2 by ring]
          have hj1 : (j : ℝ) + 2 ≤ (m : ℝ) * ((j : ℝ) + 2) :=
            le_mul_of_one_le_left (by positivity) hm1
          have hm_le : (m : ℝ) ≤ (m : ℝ) * ((j : ℝ) + 2) :=
            le_mul_of_one_le_right hmr.le (by linarith)
          linarith
  · exact sch_rdiff hm hδm ht_def hM_le center hdiff_lvl lSet
      (fun k a ha => by
        rw [hl_d] at ha; rcases mem_map.mp ha with ⟨⟨_, _⟩, _, h⟩
        rw [← h]; rfl)
      (fun k => by rw [hl_d]; simp [card_prod, card_fin, card_bool]; ring)
      j hs0 hshi hgap b hbj
private lemma sch_crit {m : ℕ} {δ C₀ : ℝ}
    (hδ0 : 0 < δ) (hC₀_δm : 200 * (m : ℝ) ≤ C₀ * δ) (hC₀_200 : 200 ≤ C₀)
    {M : ℕ → ℕ} (Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m))
    (eFree : FreeGroup (Σ k : ℕ, Fin (M k)) ≃* Γ)
    (hM_lb : ∀ k : ℕ, (1 / 2 : ℝ) * exp
      ((2 * δ * (1 - 1 / ((k : ℝ) + 2))) * (C₀ * ((k : ℝ) + 2) ^ 4)) ≤ (M k : ℝ))
    (hg_d : ∀ (k : ℕ) (j : Fin (M k)),
      dist (hypOrigin m) ((eFree (FreeGroup.of ⟨k, j⟩)).1 (hypOrigin m)) ≤
        2 * (C₀ * ((k : ℝ) + 2) ^ 4) + 2 * (m : ℝ) + 3)
    (hfp : ∀ (F : Finset Γ) (K : ℕ) {s : ℝ}, 0 < s → s ≤ δ + 1 / 2 →
      (∀ γ ∈ F, ∀ a ∈ (eFree.symm γ).toWord, a.1.1 < K) →
      (∀ j < K, 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2 ≤
        (2 * s - 2 * δ * (1 - 1 / ((j : ℝ) + 2))) * (C₀ * ((j : ℝ) + 2) ^ 4)) →
      ∑ γ ∈ F, exp (-s * dist (hypOrigin m) (γ.1 (hypOrigin m))) ≤ 2)
    (x : HyperbolicSpace m) :
    criticalExponent Γ x = δ := by
  let o := hypOrigin m
  let α : ℕ → ℝ := fun k => 2 * δ * (1 - 1 / ((k : ℝ) + 2))
  let rad : ℕ → ℝ := fun k => C₀ * ((k : ℝ) + 2) ^ 4
  have hr_g : ∀ k : ℕ, 200 * ((k : ℝ) + 2) ^ 4 ≤ rad k := fun k =>
    mul_le_r hC₀_200 (by positivity)
  let mLvl : List ((Σ k, Fin (M k)) × Bool) → ℕ := fun L => L.foldr (fun a acc => max a.1.1 acc) 0
  have hmem_max : ∀ (L : List ((Σ k, Fin (M k)) × Bool)) a, a ∈ L → a.1.1 ≤ mLvl L := by
    intro L a ha; induction L with
    | nil => cases ha
    | cons c cs ih =>
      rcases mem_cons.mp ha with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  have hs_iff : ∀ s : ℝ, 0 ≤ s → (Summable (fun γ : Γ => exp (-s * dist x (γ.1 x))) ↔
        Summable (fun γ : Γ => exp (-s * dist o (γ.1 o)))) := fun s hs => by
    have hcmp : ∀ (p q : HyperbolicSpace m) (γ : Γ), exp (-s * dist p (γ.1 p)) ≤
          exp (2 * s * dist p q) * exp (-s * dist q (γ.1 q)) := fun p q γ => by
      rw [← exp_add]
      have h := dist_triangle4 q p (γ.1 p) (γ.1 q)
      rw [γ.1.dist_eq p q, dist_comm q p] at h
      exact exp_le_exp.mpr (by nlinarith)
    exact ⟨fun h => Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
        (fun γ => hcmp o x γ) (by rw [dist_comm]; exact h.mul_left _),
      fun h => Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
        (fun γ => hcmp x o γ) (h.mul_left _)⟩
  have hs_gt : ∀ s : ℝ, δ < s → Summable (fun γ : Γ => exp (-s * dist o (γ.1 o))) := by
    intro s hs
    let s' : ℝ := min s (δ + 1 / 2)
    have hs'0 : 0 < s' := lt_min (hδ0.trans hs) (by linarith)
    have hs'δ : δ < s' := lt_min hs (by linarith)
    have hs'hi : s' ≤ δ + 1 / 2 := min_le_right _ _
    have hs'le : s' ≤ s := min_le_left _ _
    refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
      (fun γ => exp_le_exp.mpr (by
        simp only [neg_mul]
        exact neg_le_neg (mul_le_r hs'le (dist_nonneg (x := o) (y := γ.1 o)))))
      (summable_of_sum_le (c := 2) (fun _ => (exp_pos _).le) fun F => ?_)
    let K : ℕ := F.sup (fun γ => mLvl (eFree.symm γ).toWord) + 1
    simp only [← neg_mul]
    refine hfp F K hs'0 hs'hi (fun γ hγ a ha =>
      lt_of_le_of_lt (hmem_max _ a ha) (lt_succ_of_le
        (Finset.le_sup (f := fun g => mLvl (eFree.symm g).toWord) hγ))) (fun j _ => ?_)
    have hjk : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have h2s : 2 * δ / ((j : ℝ) + 2) ≤ 2 * s' - α j := by
      dsimp [α]
      linarith [show 2 * δ - 2 * δ * (1 - 1 / ((j : ℝ) + 2)) = 2 * δ / ((j : ℝ) + 2) by ring]
    calc 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2
        ≤ (2 * (C₀ * δ)) * ((j : ℝ) + 2) ^ 3 :=
          mul_le_mul (by linarith [hC₀_δm])
            (by
              have hj1 : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
              simpa only [show ((j : ℝ) + 2) ^ 3 = ((j : ℝ) + 2) ^ 2 * ((j : ℝ) + 2) by ring]
                using le_mul_of_one_le_right (sq_nonneg ((j : ℝ) + 2)) hj1)
            (sq_nonneg _) (by positivity)
      _ = (2 * δ / ((j : ℝ) + 2)) * rad j := by dsimp [rad]; field_simp [hjk.ne']
      _ ≤ (2 * s' - α j) * rad j := mul_le_r h2s (by dsimp [rad]; positivity)
  have hns_lt : ∀ s : ℝ, 0 ≤ s → s < δ →
      ¬ Summable (fun γ : Γ => exp (-s * dist o (γ.1 o))) := by
    intro s hs0 hs hsum
    let Tsum : ℝ := ∑' γ : Γ, exp (-s * dist o (γ.1 o))
    have hgap : 0 < δ - s := sub_pos.mpr hs
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (2 * δ / (δ - s))
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((max Tsum 1 + 1 + s * (2 * (m : ℝ) + 3) + 2) / (δ - s))
    let k : ℕ := max k₁ k₂
    let emb : Fin (M k) → Γ := fun j => eFree (FreeGroup.of ⟨k, j⟩)
    have hinj : Injective emb := fun _ _ h => by
      have h2 := of_injective (eFree.injective h); cases h2; rfl
    have hts : ∑ j : Fin (M k), exp (-s * dist o ((emb j).1 o)) ≤ Tsum := by
      classical
      rw [← sum_image (f := fun γ : Γ => exp (-s * dist o (γ.1 o))) (fun _ _ _ _ h => hinj h)]
      exact hsum.sum_le_tsum _ fun _ _ => (exp_pos _).le
    have hα_gt : δ - s ≤ α k - 2 * s := by
      have hk_gt : 2 * δ / (δ - s) < (k : ℝ) + 2 :=
        lt_of_lt_of_le hk₁ (by exact_mod_cast (le_max_left k₁ k₂).trans (Nat.le_add_right k 2))
      have hdiv : 2 * δ / ((k : ℝ) + 2) ≤ δ - s := (div_le_iff₀ (by positivity)).mpr
        (((div_lt_iff₀ hgap).mp hk_gt).le.trans_eq (mul_comm _ _))
      dsimp [α]
      linarith [show 2 * δ * (1 - 1 / ((k : ℝ) + 2)) = 2 * δ - 2 * δ / ((k : ℝ) + 2) by ring]
    have hlb : (1 / 2 : ℝ) * exp ((δ - s) * rad k - s * (2 * (m : ℝ) + 3)) ≤ Tsum := by
      refine le_trans ?_ hts
      calc (1 / 2 : ℝ) * exp ((δ - s) * rad k - s * (2 * (m : ℝ) + 3))
          ≤ (1 / 2 : ℝ) * exp ((α k - 2 * s) * rad k - s * (2 * (m : ℝ) + 3)) :=
            mul_le_l (exp_le_exp.mpr
              (sub_le_sub_right (mul_le_r hα_gt (by dsimp [rad]; positivity)) _))
              (by norm_num)
        _ = ((1 / 2 : ℝ) * exp (α k * rad k)) *
              exp (-s * (2 * rad k + 2 * (m : ℝ) + 3)) := by
            rw [mul_assoc, ← exp_add]; congr 2; ring
        _ ≤ (M k : ℝ) * exp (-s * (2 * rad k + 2 * (m : ℝ) + 3)) :=
            mul_le_r (hM_lb k) (exp_pos _).le
        _ = ∑ _j : Fin (M k), exp (-s * (2 * rad k + 2 * (m : ℝ) + 3)) := by simp
        _ ≤ ∑ j : Fin (M k), exp (-s * dist o ((emb j).1 o)) :=
            sum_le_sum fun j _ =>
              exp_le_exp.mpr (by
                have := mul_le_l (hg_d k j) hs0; linarith)
    have hr_b : max Tsum 1 + 1 + s * (2 * (m : ℝ) + 3) + 2 < (δ - s) * rad k := by
      have hk_rad : (k : ℝ) ≤ rad k := by
        have hr := hr_g k
        have h1 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have h2 : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
        have h3 : (k : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ 4 := by nlinarith
        linarith
      have hk_gt : (max Tsum 1 + 1 + s * (2 * (m : ℝ) + 3) + 2) / (δ - s) < rad k :=
        lt_of_lt_of_le hk₂
          ((Nat.cast_le.mpr (le_max_right k₁ k₂) : (k₂ : ℝ) ≤ (k : ℝ)).trans hk_rad)
      linarith [(div_lt_iff₀ hgap).mp hk_gt]
    let E0 : ℝ := (δ - s) * rad k - s * (2 * (m : ℝ) + 3)
    have hE0 : max Tsum 1 + 3 < E0 := by dsimp [E0]; linarith
    have hT1 : 1 ≤ max Tsum 1 := le_max_right Tsum 1
    have hT0 : Tsum ≤ max Tsum 1 := le_max_left Tsum 1
    have h2 := sum_le_exp_of_nonneg (x := E0) (by linarith) 3
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one,
      Nat.mul_one, pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h2
    have hsqE : 4 * E0 ≤ E0 ^ 2 := by nlinarith
    linarith
  unfold criticalExponent
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ => exp (-s * dist x (γ.1 x)))}
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => csInf_le (s := S) ⟨0, fun _ hs => hs.1⟩
      ⟨by linarith, (hs_iff (δ + ε) (by linarith)).mpr (hs_gt (δ + ε) (by linarith))⟩)
    (le_csInf (s := S) ⟨δ + 1, by linarith,
      (hs_iff (δ + 1) (by linarith)).mpr (hs_gt (δ + 1) (by linarith))⟩ fun s hs => by
      by_contra hlt; exact hns_lt s hs.1 (lt_of_not_ge hlt) ((hs_iff s hs.1).mp hs.2))
private lemma sch_cj {m : ℕ} (hm : 0 < m) {δ C₀ : ℝ}
    (hδ0 : 0 < δ) (hC₀_pos : 0 < C₀) (hC₀_δm : 200 * (m : ℝ) ≤ C₀ * δ)
    (hC₀_200 : 200 ≤ C₀)
    {M : ℕ → ℕ} (Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m))
    (hdisc : IsDiscreteIsometrySubgroup Γ)
    (eFree : FreeGroup (Σ k : ℕ, Fin (M k)) ≃* Γ)
    (hM_lb : ∀ k : ℕ, (1 / 2 : ℝ) * exp
      ((2 * δ * (1 - 1 / ((k : ℝ) + 2))) * (C₀ * ((k : ℝ) + 2) ^ 4)) ≤ (M k : ℝ))
    (hg_d : ∀ (k : ℕ) (j : Fin (M k)),
      dist (hypOrigin m) ((eFree (FreeGroup.of ⟨k, j⟩)).1 (hypOrigin m)) ≤
        2 * (C₀ * ((k : ℝ) + 2) ^ 4) + 2 * (m : ℝ) + 3)
    (hl_ds : ∀ (γ : Γ) (a : (Σ k : ℕ, Fin (M k)) × Bool), a ∈ (eFree.symm γ).toWord →
        2 * (C₀ * ((a.1.1 : ℝ) + 2) ^ 4) ≤ dist (hypOrigin m) (γ.1 (hypOrigin m)))
    (hfp : ∀ (F : Finset Γ) (K : ℕ) {s : ℝ}, 0 < s → s ≤ δ + 1 / 2 →
      (∀ γ ∈ F, ∀ a ∈ (eFree.symm γ).toWord, a.1.1 < K) →
      (∀ j < K, 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2 ≤
        (2 * s - 2 * δ * (1 - 1 / ((j : ℝ) + 2))) * (C₀ * ((j : ℝ) + 2) ^ 4)) →
      ∑ γ ∈ F, exp (-s * dist (hypOrigin m) (γ.1 (hypOrigin m))) ≤ 2)
    (x : HyperbolicSpace m) :
    criticalExponent Γ x = δ ∧
    (∃ Δ : ℝ, 0 < Δ ∧ ∀ R C : ℝ, 0 < C → ∃ ρ : ℝ, R ≤ ρ ∧
        C * orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ <
          orbitalVolumeRatio (hyperbolicVolume m) Γ x (ρ + Δ)) ∧
    ¬ IsOrbitalVolumeQuasiDecreasing (hyperbolicVolume m) Γ x ∧
    ¬ IsAsymptoticallyDecreasing (orbitalVolumeRatio (hyperbolicVolume m) Γ x) := by
  let o := hypOrigin m
  let α : ℕ → ℝ := fun k => 2 * δ * (1 - 1 / ((k : ℝ) + 2))
  let rad : ℕ → ℝ := fun k => C₀ * ((k : ℝ) + 2) ^ 4
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hC₀_δ : 200 ≤ C₀ * δ := by nlinarith
  have hr_g : ∀ k : ℕ, 200 * ((k : ℝ) + 2) ^ 4 ≤ rad k := fun k =>
    mul_le_r hC₀_200 (by positivity)
  have hr_m : Monotone rad := fun a b hab => mul_le_l
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2) 4) hC₀_pos.le
  have hα_pos : ∀ k, δ ≤ α k ∧ α k < 2 * δ := fun k => by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have h2 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hk
    dsimp [α]; exact ⟨by nlinarith, by nlinarith⟩
  let D : ℝ := dist o x
  have hcrit : criticalExponent Γ x = δ :=
    sch_crit hδ0 hC₀_δm hC₀_200 Γ eFree hM_lb hg_d hfp x
  obtain ⟨cV, CV, hcV, hcCV, hV⟩ := hyperbolic_ballVolume_bounds hm
  have hCV : 0 < CV := lt_of_lt_of_le hcV hcCV
  let Δ : ℝ := 4 * D + 2 * (m : ℝ) + 4
  have hΔ : 0 < Δ := by positivity
  have hjump : ∀ R C : ℝ, 0 < C → ∃ ρ : ℝ, R ≤ ρ ∧
      C * orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ <
        orbitalVolumeRatio (hyperbolicVolume m) Γ x (ρ + Δ) := fun R C hC => by
    let c_fac : ℝ := cV / (4 * CV * exp ((m : ℝ) * Δ))
    have hc_fac : 0 < c_fac := by positivity
    obtain ⟨k₁, hk₁⟩ := exists_nat_gt (max R 1 + 2 * D + 2)
    obtain ⟨k₂, hk₂⟩ := exists_nat_gt (C / c_fac + 1)
    let k : ℕ := max (max k₁ k₂) 1
    have hk_pos : 1 ≤ k := le_max_right _ _
    let ρ : ℝ := 2 * rad k - 2 * D - 1
    have hρ_ge : max R 1 ≤ ρ := by
      have h1 : max R 1 + 2 * D + 2 < (k : ℝ) :=
        lt_of_lt_of_le hk₁ (by exact_mod_cast (le_max_left k₁ k₂).trans (le_max_left _ _))
      have hk1 : (k : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ 4 :=
        le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega)
      dsimp [ρ]; linarith [hr_g k]
    have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ_ge
    let sk : ℝ := (α (k - 1) + α k) / 4
    have hsk0 : 0 < sk := by dsimp [sk]; linarith [(hα_pos (k - 1)).1, (hα_pos k).1]
    have hsk_hi : sk ≤ δ + 1 / 2 := by dsimp [sk]; linarith [(hα_pos (k - 1)).2, (hα_pos k).2]
    have hfin : {γ : Γ | dist o (γ.1 o) ≤ 2 * rad k - 1}.Finite :=
      ((isDiscreteIsometrySubgroup_iff_orbital_finite Γ).mp hdisc) o (2 * rad k - 1)
    classical
    let F : Finset Γ := hfin.toFinset
    have hpoin : ∑ γ ∈ F, exp (-sk * dist o (γ.1 o)) ≤ 2 := by
      refine hfp F k hsk0 hsk_hi (fun γ hγ a ha => ?_) (fun j hj => ?_)
      · by_contra hge
        have h3 := (mul_le_l (hr_m (not_lt.mp hge)) zero_le_two).trans (hl_ds γ a ha)
        linarith [show dist o (γ.1 o) ≤ 2 * rad k - 1 from hfin.mem_toFinset.mp hγ]
      · have hα_mono : Monotone α := fun a b hab => by
          dsimp [α]
          have hle : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
            one_div_le_one_div_of_le (by positivity)
              (add_le_add_left (Nat.cast_le.mpr hab) 2)
          exact mul_le_l (sub_le_sub_left hle 1) (by positivity)
        have hj2p : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        have hj3p : (0 : ℝ) < (j : ℝ) + 3 := by positivity
        have h2sk : δ / (((j : ℝ) + 2) * ((j : ℝ) + 3)) ≤ 2 * sk - α j := by
          have ha1 := hα_mono (by omega : j ≤ k - 1); have ha2 := hα_mono (hj : j + 1 ≤ k)
          have hst : (α (j + 1) - α j) / 2 = δ / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
            dsimp [α]; push_cast; field_simp [hj2p.ne', hj3p.ne']; ring
          dsimp [sk]; linarith
        have hrat : (2 / 3 : ℝ) ≤ ((j : ℝ) + 2) / ((j : ℝ) + 3) := by
          rw [div_le_div_iff₀ (by norm_num) hj3p]; linarith [Nat.cast_nonneg (α := ℝ) j]
        calc 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2
            ≤ (C₀ * δ) * ((2 / 3 : ℝ) * ((j : ℝ) + 2) ^ 2) := by
              rw [← mul_assoc (C₀ * δ)]
              exact mul_le_r (by linarith [hC₀_δm]) (sq_nonneg _)
          _ ≤ (C₀ * δ) * ((((j : ℝ) + 2) / ((j : ℝ) + 3)) * ((j : ℝ) + 2) ^ 2) :=
              mul_le_l (mul_le_r hrat (sq_nonneg _)) (by positivity)
          _ = (δ / (((j : ℝ) + 2) * ((j : ℝ) + 3))) * rad j := by
              dsimp [rad]
              rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hj2p.ne' hj3p.ne'),
                show C₀ * δ * (((j : ℝ) + 2) / ((j : ℝ) + 3) * ((j : ℝ) + 2) ^ 2) *
                  (((j : ℝ) + 2) * ((j : ℝ) + 3)) =
                  C₀ * δ * ((j : ℝ) + 2) ^ 3 * (((j : ℝ) + 2) / ((j : ℝ) + 3) * ((j : ℝ) + 3))
                  by ring, div_mul_cancel₀ _ hj3p.ne']
              ring
          _ ≤ (2 * sk - α j) * rad j :=
              mul_le_r h2sk (by dsimp [rad]; positivity)
    have hNx_ub : (orbitalCount Γ x ρ : ℝ) ≤ 2 * exp (2 * sk * rad k) := by
      have h1 := orb_bp_le hdisc x o ρ
      rw [dist_comm x o, show ρ + 2 * D = 2 * rad k - 1 by dsimp [ρ]; ring] at h1
      have hnc : (orbitalCount Γ o (2 * rad k - 1) : ℝ) = (F.card : ℝ) := by
        unfold orbitalCount
        have he : ({γ : Γ | dist o (γ.1 o) ≤ 2 * rad k - 1}).ncard = F.card := by
          rw [← ncard_coe_finset F]; congr 1; ext γ; exact hfin.mem_toFinset.symm
        exact_mod_cast he
      refine (Nat.cast_le.mpr h1).trans ?_; rw [hnc]
      have hcl : (F.card : ℝ) * exp (-sk * (2 * rad k)) ≤ ∑ γ ∈ F, exp (-sk * dist o (γ.1 o)) := by
        calc (F.card : ℝ) * exp (-sk * (2 * rad k))
            = ∑ _γ ∈ F, exp (-sk * (2 * rad k)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ γ ∈ F, exp (-sk * dist o (γ.1 o)) :=
              sum_le_sum fun γ hγ => exp_le_exp.mpr (by
                have hd : dist o (γ.1 o) ≤ 2 * rad k - 1 := hfin.mem_toFinset.mp hγ
                have := mul_le_l (by linarith : dist o (γ.1 o) ≤ 2 * rad k) hsk0.le
                linarith)
      calc (F.card : ℝ)
          = ((F.card : ℝ) * exp (-sk * (2 * rad k))) * exp (2 * sk * rad k) := by
            rw [mul_assoc, ← exp_add,
              show -sk * (2 * rad k) + 2 * sk * rad k = 0 by ring, exp_zero, mul_one]
        _ ≤ 2 * exp (2 * sk * rad k) :=
            mul_le_r (hcl.trans hpoin) (exp_pos _).le
    have hNx_lb : (1 / 2 : ℝ) * exp (α k * rad k) ≤ (orbitalCount Γ x (ρ + Δ) : ℝ) := by
      have h1 := orb_bp_le hdisc o x (2 * rad k + 2 * (m : ℝ) + 3)
      rw [show (2 * rad k + 2 * (m : ℝ) + 3) + 2 * D = ρ + Δ by dsimp [ρ, Δ]; ring] at h1
      let emb : Fin (M k) → Γ := fun j => eFree (FreeGroup.of ⟨k, j⟩)
      have hinj : Injective emb := fun _ _ h => by
        have h2 := of_injective (eFree.injective h); cases h2; rfl
      have hMk_le : M k ≤ orbitalCount Γ o (2 * rad k + 2 * (m : ℝ) + 3) := by
        unfold orbitalCount
        have hc : (Set.range emb).ncard = M k := by
          rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]
        rw [← hc]
        exact ncard_le_ncard (by rintro _ ⟨j, rfl⟩; exact hg_d k j)
          (((isDiscreteIsometrySubgroup_iff_orbital_finite Γ).mp hdisc) o _)
      exact (hM_lb k).trans (Nat.cast_le.mpr (hMk_le.trans h1))
    have hV1 := (hV x hρ1).1
    have hV2 := (hV x (by linarith : 1 ≤ ρ + Δ)).2
    have hV1p := (hyperbolic_hasHomogeneousBalls m).ballVolume_pos x (by linarith : 0 < ρ)
    have hV2p := (hyperbolic_hasHomogeneousBalls m).ballVolume_pos x (by linarith : 0 < ρ + Δ)
    have hrat1 : orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ ≤
        (2 / cV) * exp (2 * sk * rad k - (m : ℝ) * ρ) := by
      unfold orbitalVolumeRatio; rw [div_le_iff₀ hV1p]
      refine hNx_ub.trans ?_
      have he : exp (2 * sk * rad k) = exp (2 * sk * rad k - (m : ℝ) * ρ) * exp ((m : ℝ) * ρ) := by
        rw [← exp_add]; congr 1; ring
      calc 2 * exp (2 * sk * rad k)
          = (2 / cV) * exp (2 * sk * rad k - (m : ℝ) * ρ) *
              (cV * exp ((m : ℝ) * ρ)) := by rw [he]; field_simp [hcV.ne']
        _ ≤ _ := mul_le_l hV1 (by positivity)
    have hrat2 : (1 / (2 * CV * exp ((m : ℝ) * Δ))) * exp (α k * rad k - (m : ℝ) * ρ) ≤
        orbitalVolumeRatio (hyperbolicVolume m) Γ x (ρ + Δ) := by
      unfold orbitalVolumeRatio; rw [le_div_iff₀ hV2p]
      refine (mul_le_l hV2 (by positivity)).trans (le_trans ?_ hNx_lb)
      rw [mul_add (m : ℝ) ρ Δ, exp_add]
      have he : exp (α k * rad k - (m : ℝ) * ρ) * exp ((m : ℝ) * ρ) =
          exp (α k * rad k) := by rw [← exp_add]; congr 1; ring
      have hD' : CV * exp ((m : ℝ) * Δ) ≠ 0 := mul_ne_zero hCV.ne' (exp_pos _).ne'
      have hinv : (1 / (2 * CV * exp ((m : ℝ) * Δ))) * (CV * exp ((m : ℝ) * Δ)) = 1 / 2 := by
        rw [show 2 * CV * exp ((m : ℝ) * Δ) = 2 * (CV * exp ((m : ℝ) * Δ)) by ring,
          one_div, mul_inv, mul_assoc, inv_mul_cancel₀ hD', mul_one, one_div]
      have hmul : (1 / (2 * CV * exp ((m : ℝ) * Δ))) * exp (α k * rad k - (m : ℝ) * ρ) *
          (CV * (exp ((m : ℝ) * ρ) * exp ((m : ℝ) * Δ))) =
          ((1 / (2 * CV * exp ((m : ℝ) * Δ))) * (CV * exp ((m : ℝ) * Δ))) *
            (exp (α k * rad k - (m : ℝ) * ρ) * exp ((m : ℝ) * ρ)) := by
        generalize (1 / (2 * CV * exp ((m : ℝ) * Δ))) = A
        generalize exp (α k * rad k - (m : ℝ) * ρ) = B
        generalize exp ((m : ℝ) * ρ) = E1; generalize exp ((m : ℝ) * Δ) = E2; ring
      rw [hmul, hinv, he]
    have he_j : C / c_fac < exp ((α k - 2 * sk) * rad k) := by
      have hp1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hp2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiff : α k - 2 * sk = δ / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        dsimp [sk, α]
        rw [show ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 by rw [Nat.cast_sub hk_pos]; push_cast; ring]
        field_simp [hp1.ne', hp2.ne']; ring
      have hge1 : 1 ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := (one_le_div hp1).mpr (by linarith)
      have h1 : 200 * ((k : ℝ) + 2) ^ 2 ≤ (α k - 2 * sk) * rad k := by
        rw [hdiff]; dsimp [rad]
        calc 200 * ((k : ℝ) + 2) ^ 2 ≤ (C₀ * δ) * (1 * ((k : ℝ) + 2) ^ 2) := by
              rw [one_mul]; exact mul_le_r hC₀_δ (sq_nonneg _)
          _ ≤ (C₀ * δ) * ((((k : ℝ) + 2) / ((k : ℝ) + 1)) * ((k : ℝ) + 2) ^ 2) :=
              mul_le_l (mul_le_r hge1 (sq_nonneg _)) (by positivity)
          _ = _ := by
              rw [div_eq_mul_inv ((k : ℝ) + 2), div_eq_mul_inv δ, mul_inv,
                show (C₀ * ((k : ℝ) + 2) ^ 4) = ((k : ℝ) + 2) * (C₀ * ((k : ℝ) + 2) ^ 3) by ring,
                show δ * (((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 2)⁻¹) *
                  (((k : ℝ) + 2) * (C₀ * ((k : ℝ) + 2) ^ 3)) =
                  (((k : ℝ) + 2)⁻¹ * ((k : ℝ) + 2)) *
                    (C₀ * δ * (((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 2) ^ 3)) by ring,
                inv_mul_cancel₀ hp2.ne', one_mul]; ring
      have hk_gt : C / c_fac + 1 < (k : ℝ) :=
        lt_of_lt_of_le hk₂ (by exact_mod_cast (le_max_right k₁ k₂).trans (le_max_left _ _))
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_sq : (k : ℝ) ≤ 200 * ((k : ℝ) + 2) ^ 2 := by
        have hsq0 : 0 ≤ ((k : ℝ) + 1) ^ 2 := sq_nonneg _
        linarith [show 200 * ((k : ℝ) + 2) ^ 2 =
          200 * ((k : ℝ) + 1) ^ 2 + 400 * (k : ℝ) + 600 by ring]
      linarith [add_one_le_exp ((α k - 2 * sk) * rad k)]
    refine ⟨ρ, (le_max_left _ _).trans hρ_ge, ?_⟩
    calc C * orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ
        ≤ C * ((2 / cV) * exp (2 * sk * rad k - (m : ℝ) * ρ)) := mul_le_l hrat1 hC.le
      _ = (C / c_fac) * ((1 / (2 * CV * exp ((m : ℝ) * Δ))) *
            exp (2 * sk * rad k - (m : ℝ) * ρ)) := by
          have hE : CV * exp ((m : ℝ) * Δ) ≠ 0 := mul_ne_zero hCV.ne' (exp_pos _).ne'
          dsimp [c_fac]; rw [div_div_eq_mul_div, div_eq_mul_inv (_ * _), one_div,
            show 4 * CV * exp ((m : ℝ) * Δ) = 4 * (CV * exp ((m : ℝ) * Δ)) by ring,
            show 2 * CV * exp ((m : ℝ) * Δ) = 2 * (CV * exp ((m : ℝ) * Δ)) by ring,
            mul_inv 2]; generalize CV * exp ((m : ℝ) * Δ) = E at hE ⊢
          rw [show C * (4 * E) * cV⁻¹ * (2⁻¹ * E⁻¹ * exp (2 * sk * rad k - (m : ℝ) * ρ)) =
            (E * E⁻¹) * (C * (2 * cV⁻¹ * exp (2 * sk * rad k - (m : ℝ) * ρ))) by ring,
            mul_inv_cancel₀ hE, one_mul, div_eq_mul_inv]
      _ < exp ((α k - 2 * sk) * rad k) *
            ((1 / (2 * CV * exp ((m : ℝ) * Δ))) * exp (2 * sk * rad k - (m : ℝ) * ρ)) :=
          mul_lt_mul_of_pos_right he_j (by positivity)
      _ = (1 / (2 * CV * exp ((m : ℝ) * Δ))) * exp (α k * rad k - (m : ℝ) * ρ) := by
          rw [mul_left_comm, ← exp_add]; congr 2; ring
      _ ≤ orbitalVolumeRatio (hyperbolicVolume m) Γ x (ρ + Δ) := hrat2
  have hnqd : ¬ IsOrbitalVolumeQuasiDecreasing (hyperbolicVolume m) Γ x :=
    not_qd_jmp fun R C _ hC => by
      obtain ⟨ρ, hρ, hlt⟩ := hjump (max R 1) C hC
      exact ⟨ρ, ρ + Δ, lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hρ),
        (le_max_left _ _).trans hρ, by linarith, hlt⟩
  exact ⟨hcrit, ⟨Δ, hΔ, hjump⟩, hnqd,
    fun had => hnqd (isOrbitalVolumeQuasiDecreasing_of_isAsymptoticallyDecreasing had)⟩

private lemma sch_gdist {m : ℕ} {C₀ : ℝ} (hC₀_m : 200 * (m : ℝ) ≤ C₀)
    {cN cP : Euc m} (hcN : ∀ i, 0 ≤ cN.ofLp i ∧ cN.ofLp i ≤ 1)
    (hcP : ∀ i, 0 ≤ cP.ofLp i ∧ cP.ofLp i ≤ 1) (k : ℕ) :
    let rad := C₀ * ((k : ℝ) + 2) ^ 4
    dist (hypOrigin m) (hypSchottkyPair cN cP (exp_pos (-rad)) (hypOrigin m)) ≤
      2 * rad + 2 * (m : ℝ) + 3 := by
  intro rad
  let o := hypOrigin m
  let tk := exp (-rad)
  have hyo : hypY o = 1 := by unfold hypY o hypOrigin; simp
  have hvo : hypV o = 0 := PiLp.ext fun _ => rfl
  have htp : 0 < tk := exp_pos _
  have hrad_nn : 0 ≤ rad := by
    have : 0 ≤ C₀ := le_trans (by positivity) hC₀_m; positivity
  obtain ⟨hy, hv, _, _⟩ := hSch_p cN cP htp o
  have hnsq : ∀ c : Euc m, (∀ i, 0 ≤ c.ofLp i ∧ c.ofLp i ≤ 1) → ‖c‖ ^ 2 ≤ (m : ℝ) := fun c hc => by
    rw [EuclideanSpace.norm_eq, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    refine (sum_le_sum fun i _ => ?_).trans_eq
      (by rw [sum_const, card_univ, card_fin, nsmul_eq_mul, mul_one])
    rw [norm_eq_abs, sq_abs, sq]
    exact (mul_le_mul (hc i).2 (hc i).2 (hc i).1 zero_le_one).trans_eq (mul_one 1)
  have hnle : ∀ c : Euc m, (∀ i, 0 ≤ c.ofLp i ∧ c.ofLp i ≤ 1) → ‖c‖ ≤ (m : ℝ) + 1 := fun c hc => by
    nlinarith [hnsq c hc, sq_nonneg (‖c‖ - 1), norm_nonneg c]
  have hDo : 1 ≤ hSph cN o ∧ hSph cN o ≤ 1 + (m : ℝ) := by
    unfold hSph; rw [hyo, hvo, zero_sub, norm_neg, one_pow]
    exact ⟨by linarith [sq_nonneg ‖cN‖], by linarith [hnsq cN hcN]⟩
  let q := hypSchottkyPair cN cP htp o
  have hqy : hypY q = tk ^ 2 / hSph cN o := by
    change hypY (hSchM cN cP tk o) = _; rw [hy, hyo, mul_one]
  have hts : tk ^ 2 = exp (-2 * rad) := by
    dsimp [tk]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hq0_le : q.coords.ofLp 0 ≤ 0 := exp_le_one_iff.mp (show hypY q ≤ 1 by
    rw [hqy]; exact (div_le_self (sq_nonneg _) hDo.1).trans
      (by rw [hts]; exact exp_le_one_iff.mpr (by linarith)))
  have hq0_ge : -(2 * rad + (m : ℝ)) ≤ q.coords.ofLp 0 := exp_le_exp.mp
    (show exp (-(2 * rad + (m : ℝ))) ≤ hypY q by
      rw [hqy, show -(2 * rad + (m : ℝ)) = -2 * rad + -(m : ℝ) by ring, exp_add, exp_neg,
        ← div_eq_mul_inv, hts]
      exact div_le_l (exp_pos _).le (by linarith [hDo.1])
        (hDo.2.trans (by linarith [add_one_le_exp (m : ℝ)])))
  have htsm : tk ^ 2 * ((m : ℝ) + 1) ≤ 1 := by
    have hr : 200 * (m : ℝ) ≤ rad := (by linarith : 200 * (m : ℝ) ≤ C₀ * 1).trans
      (mul_le_l (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
        (le_trans (by positivity) hC₀_m))
    calc tk ^ 2 * ((m : ℝ) + 1)
        ≤ tk ^ 2 * exp (2 * rad) := mul_le_l
          ((by linarith : (m : ℝ) + 1 ≤ 2 * rad + 1).trans (add_one_le_exp (2 * rad)))
          (sq_nonneg _)
      _ = 1 := by rw [hts, ← exp_add, show -2 * rad + 2 * rad = 0 by ring, exp_zero]
  have hqv : ‖hypV q‖ ≤ (m : ℝ) + 2 := by
    have hve : hypV q = cP + (tk ^ 2 / hSph cN o) • cN := by
      change hypV (hSchM cN cP tk o) = _; rw [hv, hvo, zero_sub, smul_neg, sub_neg_eq_add]
    calc ‖hypV q‖ = ‖cP + (tk ^ 2 / hSph cN o) • cN‖ := congrArg norm hve
      _ ≤ ‖cP‖ + ‖(tk ^ 2 / hSph cN o) • cN‖ := norm_add_le _ _
      _ = ‖cP‖ + (tk ^ 2 / hSph cN o) * ‖cN‖ := by
          rw [norm_smul, norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [hDo.1]))]
      _ ≤ (m : ℝ) + 2 := by
          have hm1 : (tk ^ 2 / hSph cN o) * ‖cN‖ ≤ tk ^ 2 * ((m : ℝ) + 1) :=
            mul_le_mul (div_le_self (sq_nonneg tk) hDo.1) (hnle cN hcN)
              (norm_nonneg cN) (sq_nonneg tk)
          linarith [hnle cP hcP]
  have hbr := wBridge (hypW m) o q (U := 0) le_rfl hq0_le
  have hhor : sqrt (∑ i : Fin m, exp (-2 * (0 : ℝ)) *
      (q.coords.ofLp i.succ - o.coords.ofLp i.succ) ^ 2) = ‖hypV q‖ := by
    rw [EuclideanSpace.norm_eq]; refine congrArg sqrt (sum_congr rfl fun i _ => ?_)
    have hoi : o.coords.ofLp i.succ = 0 := rfl
    rw [hoi, sub_zero, mul_zero, exp_zero, one_mul, norm_eq_abs, sq_abs]; rfl
  change dist o q ≤ (2 * 0 - 0 - q.coords.ofLp 0) + sqrt (∑ i : Fin m, exp (-2 * (0 : ℝ)) *
    (q.coords.ofLp i.succ - o.coords.ofLp i.succ) ^ 2) at hbr
  rw [hhor] at hbr; linarith
/-- Multi-scale free Schottky counterexample on real hyperbolic space `H^{m + 1}` (`K ≡ -1`). -/
theorem hyperbolic_schottky_counterexample {m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ0 : 0 < δ) (hδm : δ ≤ (m : ℝ) / 2) :
    ∃ (ι : Type) (Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m)), Infinite ι ∧
      IsDiscreteIsometrySubgroup Γ ∧
      Nonempty (Γ ≃* FreeGroup ι) ∧
      ∀ x : HyperbolicSpace m, criticalExponent Γ x = δ ∧ (∃ Δ : ℝ, 0 < Δ ∧ ∀ R C : ℝ, 0 < C →
          ∃ ρ : ℝ, R ≤ ρ ∧ C * orbitalVolumeRatio (hyperbolicVolume m) Γ x ρ <
              orbitalVolumeRatio (hyperbolicVolume m) Γ x (ρ + Δ)) ∧
        ¬ IsOrbitalVolumeQuasiDecreasing (hyperbolicVolume m) Γ x ∧
        ¬ IsAsymptoticallyDecreasing (orbitalVolumeRatio (hyperbolicVolume m) Γ x) := by
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let i₀ : Fin m := ⟨0, hm⟩
  let C₀ : ℝ := max (200 * (m : ℝ)) (200 * (m : ℝ) / δ)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hC₀_m : 200 * (m : ℝ) ≤ C₀ := le_max_left _ _
  have hC₀_δm : 200 * (m : ℝ) ≤ C₀ * δ := by
    calc 200 * (m : ℝ) = (200 * (m : ℝ) / δ) * δ := (div_mul_cancel₀ _ hδ0.ne').symm
      _ ≤ C₀ * δ := mul_le_r (le_max_right _ _) hδ0.le
  have hC₀_δ : 200 ≤ C₀ * δ := by nlinarith
  have hC₀_200 : 200 ≤ C₀ := by nlinarith
  let α : ℕ → ℝ := fun k => 2 * δ * (1 - 1 / ((k : ℝ) + 2))
  let rad : ℕ → ℝ := fun k => C₀ * ((k : ℝ) + 2) ^ 4
  let t : ℕ → ℝ := fun k => exp (-rad k)
  let M : ℕ → ℕ := fun k => Nat.floor (exp (α k * rad k))
  let G : ℕ → ℕ := fun k => max 2 (Nat.ceil (2 * exp ((α k / (m : ℝ)) * rad k)))
  let hstep : ℕ → ℝ := fun k => ((1 / 2 : ℝ) ^ (k + 2)) / (G k : ℝ)
  have hα_pos : ∀ k, δ ≤ α k ∧ α k < 2 * δ := fun k => by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have h2 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hk
    dsimp [α]; exact ⟨by nlinarith, by nlinarith⟩
  have hr_m : Monotone rad := fun k₁ k₂ hk => mul_le_l
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 2) 4)
      (by positivity)
  have hr_g : ∀ k : ℕ, 200 * ((k : ℝ) + 2) ^ 4 ≤ rad k := fun k =>
    mul_le_r hC₀_200 (by positivity)
  have ht_pos : ∀ k, 0 < t k := fun _ => exp_pos _
  have hM_pos : ∀ k, 1 ≤ M k := fun k => by
    have hnn : 0 ≤ α k * rad k :=
      mul_nonneg (hδ0.le.trans (hα_pos k).1) (le_trans (by positivity) (hr_g k))
    exact (one_le_floor_iff (exp (α k * rad k))).mpr (one_le_exp hnn)
  have hG_bounds : ∀ k, 2 ≤ G k ∧ 2 * M k ≤ G k ^ m ∧
      (G k : ℝ) ≤ 4 * exp ((α k / (m : ℝ)) * rad k) := fun k => by
    have hexp1 : 1 ≤ exp ((α k / (m : ℝ)) * rad k) :=
      one_le_exp (mul_nonneg (div_nonneg (hδ0.le.trans (hα_pos k).1) hmr.le)
        (le_trans (by positivity) (hr_g k)))
    refine ⟨le_max_left _ _, ?_, ?_⟩
    · have h1 : 2 * exp ((α k / (m : ℝ)) * rad k) ≤ (G k : ℝ) :=
        (le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
      have h2 : (2 * (M k : ℝ)) ≤ (G k : ℝ) ^ m := by
        have hm_fl : (M k : ℝ) ≤ exp (α k * rad k) := floor_le (exp_pos _).le
        have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
          simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hm
        calc 2 * (M k : ℝ) ≤ (2 : ℝ) ^ m * exp (α k * rad k) :=
              mul_le_mul h2m hm_fl (Nat.cast_nonneg _) (by positivity)
          _ = (2 * exp ((α k / (m : ℝ)) * rad k)) ^ m := by
              rw [mul_pow, ← exp_nat_mul]; congr 2; field_simp [hmr.ne']
          _ ≤ (G k : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      exact_mod_cast h2
    · have hc : (Nat.ceil (2 * exp ((α k / (m : ℝ)) * rad k)) : ℝ) ≤
          2 * exp ((α k / (m : ℝ)) * rad k) + 1 := (ceil_lt_add_one (by positivity)).le
      have h2 : (2 : ℝ) ≤ 4 * exp ((α k / (m : ℝ)) * rad k) := by linarith
      have hmx : (G k : ℝ) = max (2 : ℝ) (Nat.ceil (2 * exp ((α k / (m : ℝ)) * rad k)) : ℝ) := by
        exact_mod_cast rfl
      rw [hmx]; exact max_le h2 (by linarith)
  let gOf : ∀ k : ℕ, Fin (M k) × Bool → (Fin m → Fin (G k)) := fun k p =>
    let idx : ℕ := 2 * p.1.1 + cond p.2 1 0
    have hlt : idx < Fintype.card (Fin m → Fin (G k)) := by
      simp only [card_pi, card_fin, prod_const, card_univ]
      have h2M : 2 * M k ≤ G k ^ m := (hG_bounds k).2.1
      have hp : p.1.1 < M k := p.1.2
      have hcb : cond p.2 1 0 ≤ 1 := by cases p.2 <;> simp
      dsimp only [idx]; omega
    (equivFin (Fin m → Fin (G k))).symm ⟨idx, hlt⟩
  have hg_inj : ∀ k, Injective (gOf k) := fun k p₁ p₂ h => by
    have hfin := congrArg Fin.val ((equivFin (Fin m → Fin (G k))).symm.injective h)
    rcases p₁ with ⟨j₁, b₁⟩; rcases p₂ with ⟨j₂, b₂⟩
    cases b₁ <;> cases b₂ <;> simp at hfin
    · exact Prod.ext (Fin.ext (by omega)) rfl
    · omega
    · omega
    · exact Prod.ext (Fin.ext (by omega)) rfl
  let ι : Type := Σ k : ℕ, Fin (M k)
  have hι_inf : Infinite ι := Infinite.of_injective
    (fun k : ℕ => (⟨k, ⟨0, hM_pos k⟩⟩ : ι)) fun _ _ h => congrArg Sigma.fst h
  let gPt : ∀ k : ℕ, (Fin m → Fin (G k)) → Euc m := fun k g =>
    WithLp.toLp 2 fun i => (if i = i₀ then (1 / 2 : ℝ) ^ (k + 1) else 0) + hstep k * (g i : ℝ)
  let center : ι × Bool → Euc m := fun a => gPt a.1.1 (gOf a.1.1 (a.1.2, a.2))
  have hco_in : ∀ (a : ι × Bool) (i : Fin m),
      0 ≤ (center a).ofLp i ∧ (center a).ofLp i ≤ 1 := fun a i => by
    have hgi_lt : ((gOf a.1.1 (a.1.2, a.2) i : ℕ) : ℝ) < (G a.1.1 : ℝ) := by
      exact_mod_cast (gOf a.1.1 (a.1.2, a.2) i).2
    have hGp : (0 : ℝ) < (G a.1.1 : ℝ) := by have := (hG_bounds a.1.1).1; positivity
    have hmul : hstep a.1.1 * (gOf a.1.1 (a.1.2, a.2) i : ℝ) ≤ (1 / 2 : ℝ) ^ (a.1.1 + 2) := by
      dsimp [hstep]; rw [div_mul_eq_mul_div, div_le_iff₀ hGp]
      exact mul_le_l hgi_lt.le (by positivity)
    have hpow2 : (1 / 2 : ℝ) ^ (a.1.1 + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (a.1.1 + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    have hpow1 : (1 / 2 : ℝ) ^ (a.1.1 + 1) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (succ_le_succ (Nat.zero_le a.1.1))
    change 0 ≤ (if i = i₀ then _ else _) + _ ∧ (if i = i₀ then _ else _) + _ ≤ 1
    have hnn : 0 ≤ hstep a.1.1 * (gOf a.1.1 (a.1.2, a.2) i : ℝ) := by dsimp [hstep]; positivity
    split_ifs <;> exact ⟨by positivity, by linarith⟩
  have hdiff_lvl : ∀ {a b : ι × Bool}, a.1.1 ≠ b.1.1 →
      (1 / 2 : ℝ) ^ (min a.1.1 b.1.1 + 3) ≤ ‖center a - center b‖ := fun {a b} hne => by
    have haux : ∀ {x y : ι × Bool}, x.1.1 < y.1.1 →
        (1 / 2 : ℝ) ^ (x.1.1 + 3) ≤ ‖center x - center y‖ := fun {x y} hlt => by
      have hx0 : (1 / 2 : ℝ) ^ (x.1.1 + 1) ≤ (center x).ofLp i₀ := by
        change _ ≤ (if i₀ = i₀ then _ else _) + _
        rw [if_pos rfl]; exact le_add_of_nonneg_right (by dsimp [hstep]; positivity)
      have hy0 : (center y).ofLp i₀ ≤ 3 * (1 / 2 : ℝ) ^ (x.1.1 + 3) := by
        have hgi : ((gOf y.1.1 (y.1.2, y.2) i₀ : ℕ) : ℝ) ≤ (G y.1.1 : ℝ) := by
          exact_mod_cast (gOf y.1.1 (y.1.2, y.2) i₀).2.le
        have hGp : (0 : ℝ) < (G y.1.1 : ℝ) := by have := (hG_bounds y.1.1).1; positivity
        have hm1 : hstep y.1.1 * (gOf y.1.1 (y.1.2, y.2) i₀ : ℝ) ≤
            (1 / 2 : ℝ) ^ (y.1.1 + 2) := by
          dsimp [hstep]; rw [div_mul_eq_mul_div, div_le_iff₀ hGp]
          exact mul_le_l hgi (by positivity)
        have hp : (1 / 2 : ℝ) ^ (y.1.1 + 2) ≤ (1 / 2 : ℝ) ^ (x.1.1 + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h1 : (center y).ofLp i₀ ≤ 3 * (1 / 2 : ℝ) ^ (y.1.1 + 2) := by
          change (if i₀ = i₀ then (1 / 2 : ℝ) ^ (y.1.1 + 1) else 0) + _ ≤ _; rw [if_pos rfl]
          have h2 : (1 / 2 : ℝ) ^ (y.1.1 + 1) = 2 * (1 / 2 : ℝ) ^ (y.1.1 + 2) := by ring
          linarith
        linarith
      have hgap : (1 / 2 : ℝ) ^ (x.1.1 + 3) ≤ |(center x - center y).ofLp i₀| := by
        have he : (1 / 2 : ℝ) ^ (x.1.1 + 1) = 4 * (1 / 2 : ℝ) ^ (x.1.1 + 3) := by ring
        change _ ≤ |(center x).ofLp i₀ - (center y).ofLp i₀|
        exact (by linarith : _ ≤ (center x).ofLp i₀ - (center y).ofLp i₀).trans (le_abs_self _)
      exact hgap.trans (by simpa [norm_eq_abs] using PiLp.norm_apply_le (center x - center y) i₀)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le]; exact haux h
    · rw [min_eq_right h.le, norm_sub_rev]; exact haux h
  have hsg : ∀ (k : ℕ) (g₁ g₂ : Fin m → Fin (G k)) (i : Fin m),
      hstep k * (natAbs ((g₁ i : ℤ) - (g₂ i : ℤ)) : ℝ) ≤ ‖gPt k g₁ - gPt k g₂‖ := by
    intro k g₁ g₂ i
    have h1 : |(gPt k g₁ - gPt k g₂).ofLp i| =
        hstep k * (natAbs ((g₁ i : ℤ) - (g₂ i : ℤ)) : ℝ) := by
      change |((if i = i₀ then _ else _) + hstep k * (g₁ i : ℝ)) -
        ((if i = i₀ then _ else _) + hstep k * (g₂ i : ℝ))| = _
      have hs : ((if i = i₀ then (1 / 2 : ℝ) ^ (k + 1) else 0) + hstep k * (g₁ i : ℝ)) -
          ((if i = i₀ then (1 / 2 : ℝ) ^ (k + 1) else 0) + hstep k * (g₂ i : ℝ)) =
          hstep k * ((g₁ i : ℝ) - (g₂ i : ℝ)) := by ring
      have ha : |(g₁ i : ℝ) - (g₂ i : ℝ)| = (natAbs ((g₁ i : ℤ) - (g₂ i : ℤ)) : ℝ) := by
        have hc : (natAbs ((g₁ i : ℤ) - (g₂ i : ℤ)) : ℤ) = |(g₁ i : ℤ) - (g₂ i : ℤ)| :=
          natCast_natAbs _
        have hcr : ((natAbs ((g₁ i : ℤ) - (g₂ i : ℤ)) : ℤ) : ℝ) =
            (|(g₁ i : ℤ) - (g₂ i : ℤ)| : ℝ) := by exact_mod_cast hc
        simp only [Int.cast_natCast] at hcr; exact hcr.symm
      have hsp : 0 ≤ hstep k := by dsimp [hstep]; positivity
      rw [hs, abs_mul, abs_of_nonneg hsp, ha]
    rw [← h1]
    simpa [norm_eq_abs] using PiLp.norm_apply_le (gPt k g₁ - gPt k g₂) i
  have hrem_rad : ∀ k : ℕ, 200 * ((k : ℝ) + 2) ^ 3 ≤ (1 - α k / (m : ℝ)) * rad k := fun k => by
    have h1 : α k / (m : ℝ) ≤ 1 - 1 / ((k : ℝ) + 2) := by
      dsimp [α]
      have h2d : 2 * δ / (m : ℝ) ≤ 1 := (div_le_one hmr).mpr (by linarith)
      have hnn : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := sub_nonneg.mpr
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
      calc 2 * δ * (1 - 1 / ((k : ℝ) + 2)) / (m : ℝ)
          = (2 * δ / (m : ℝ)) * (1 - 1 / ((k : ℝ) + 2)) := by ring
        _ ≤ 1 * (1 - 1 / ((k : ℝ) + 2)) := mul_le_r h2d hnn
        _ = _ := one_mul _
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    calc 200 * ((k : ℝ) + 2) ^ 3
        ≤ C₀ * ((k : ℝ) + 2) ^ 3 := mul_le_r hC₀_200 (by positivity)
      _ = (1 / ((k : ℝ) + 2)) * rad k := by dsimp [rad]; field_simp [hk.ne']
      _ ≤ (1 - α k / (m : ℝ)) * rad k :=
          mul_le_r (by linarith) (by dsimp [rad]; positivity)
  have hp2_exp : ∀ n : ℕ, (2 : ℝ) ^ n ≤ exp (n : ℝ) := fun n => by
    calc (2 : ℝ) ^ n ≤ (exp 1) ^ n :=
          pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1 : ℝ)]) n
      _ = exp ((n : ℝ) * 1) := (exp_nat_mul 1 n).symm
      _ = exp (n : ℝ) := by rw [mul_one]
  have hhs_g : ∀ k : ℕ,
      ((1 / 2 : ℝ) ^ (k + 4)) * exp (-(α k / (m : ℝ)) * rad k) ≤ hstep k := fun k => by
    dsimp [hstep]
    have hGp : (0 : ℝ) < (G k : ℝ) := by have := (hG_bounds k).1; positivity
    rw [le_div_iff₀ hGp]
    calc (1 / 2 : ℝ) ^ (k + 4) * exp (-(α k / (m : ℝ)) * rad k) * (G k : ℝ)
        ≤ (1 / 2 : ℝ) ^ (k + 4) * exp (-(α k / (m : ℝ)) * rad k) *
            (4 * exp ((α k / (m : ℝ)) * rad k)) :=
          mul_le_l (hG_bounds k).2.2 (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 2) *
            (exp (-(α k / (m : ℝ)) * rad k) * exp ((α k / (m : ℝ)) * rad k)) := by ring
      _ = (1 / 2 : ℝ) ^ (k + 2) := by
          rw [← exp_add, show -(α k / (m : ℝ)) * rad k + α k / (m : ℝ) * rad k = 0 by ring,
            exp_zero, mul_one]
  have hsep : ∀ {u v : ι × Bool}, u ≠ v →
      2 * t u.1.1 ≤ ‖center u - center v‖ ∧ 2 * t v.1.1 ≤ ‖center u - center v‖ ∧
        4 * (t u.1.1) ^ 2 / ‖center u - center v‖ ^ 2 ≤ exp (-1) := fun {u v} hne => by
    have h4 : ∀ {x y : ι × Bool}, x ≠ y → 4 * t x.1.1 ≤ ‖center x - center y‖ := fun {x y} hxy => by
      by_cases hl : x.1.1 = y.1.1
      · rcases x with ⟨⟨k, jx⟩, bx⟩; rcases y with ⟨⟨ky, jy⟩, by_⟩
        dsimp at hl; subst hl
        have hgn : gOf k (jx, bx) ≠ gOf k (jy, by_) := fun h =>
          hxy (by
            have hp : (jx, bx) = (jy, by_) := hg_inj k h
            cases hp; rfl)
        have hex : ∃ i, gOf k (jx, bx) i ≠ gOf k (jy, by_) i := by
          by_contra ha; exact hgn (funext fun i => Classical.not_not.mp fun h => ha ⟨i, h⟩)
        rcases hex with ⟨i, hi⟩
        have h1 : (1 : ℝ) ≤
            (natAbs ((gOf k (jx, bx) i : ℤ) - (gOf k (jy, by_) i : ℤ)) : ℝ) := by
          have hp1 : 1 ≤ natAbs ((gOf k (jx, bx) i : ℤ) - (gOf k (jy, by_) i : ℤ)) :=
            one_le_iff_ne_zero.mpr (natAbs_ne_zero.mpr
              (sub_ne_zero.mpr fun h => hi (Fin.ext (Int.ofNat.inj h))))
          exact_mod_cast hp1
        have hst : hstep k ≤ ‖center (⟨k, jx⟩, bx) - center (⟨k, jy⟩, by_)‖ :=
          (le_mul_of_one_le_right (by dsimp [hstep]; positivity) h1).trans (hsg k _ _ i)
        refine le_trans ?_ ((hhs_g k).trans hst)
        have h2k : (2 : ℝ) ^ (k + 6) ≤ exp ((1 - α k / (m : ℝ)) * rad k) :=
          (hp2_exp (k + 6)).trans (exp_le_exp.mpr (by
            have hr := hrem_rad k
            have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hcube : (k : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ 3 := by nlinarith [sq_nonneg ((k : ℝ) + 2)]
            push_cast; linarith))
        calc 4 * exp (-rad k)
            = (1 / 2 : ℝ) ^ (k + 4) * ((2 : ℝ) ^ (k + 6) * exp (-rad k)) := by
              rw [one_div, inv_pow, show (2 : ℝ) ^ (k + 6) = (2 : ℝ) ^ (k + 4) * 4 by ring]
              field_simp
          _ ≤ (1 / 2 : ℝ) ^ (k + 4) *
                (exp ((1 - α k / (m : ℝ)) * rad k) * exp (-rad k)) :=
              mul_le_l (mul_le_r h2k (exp_pos _).le)
                (by positivity)
          _ = (1 / 2 : ℝ) ^ (k + 4) * exp (-(α k / (m : ℝ)) * rad k) := by
              rw [← exp_add]; congr 2; ring
      · have hd := hdiff_lvl hl
        let km := min x.1.1 y.1.1
        have hkm_le : km ≤ x.1.1 := min_le_left _ _
        refine le_trans ?_ hd
        have h2k : (2 : ℝ) ^ (x.1.1 + 5) ≤ exp (rad x.1.1) :=
          (hp2_exp (x.1.1 + 5)).trans (exp_le_exp.mpr (by
            have hr := hr_g x.1.1
            have hk : (2 : ℝ) ≤ (x.1.1 : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) x.1.1]
            have hq : (x.1.1 : ℝ) + 2 ≤ ((x.1.1 : ℝ) + 2) ^ 4 := by
              have hs : 4 ≤ ((x.1.1 : ℝ) + 2) ^ 2 := by nlinarith
              nlinarith
            push_cast; linarith))
        have hpow_le : (1 / 2 : ℝ) ^ (x.1.1 + 3) ≤ (1 / 2 : ℝ) ^ (km + 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        calc 4 * t x.1.1
            = (1 / 2 : ℝ) ^ (x.1.1 + 3) * ((2 : ℝ) ^ (x.1.1 + 5) * exp (-rad x.1.1)) := by
              dsimp [t]; rw [one_div, inv_pow,
                show (2 : ℝ) ^ (x.1.1 + 5) = (2 : ℝ) ^ (x.1.1 + 3) * 4 by ring]; field_simp
          _ ≤ (1 / 2 : ℝ) ^ (x.1.1 + 3) * (exp (rad x.1.1) * exp (-rad x.1.1)) :=
              mul_le_l (mul_le_r h2k (exp_pos _).le)
                (by positivity)
          _ = (1 / 2 : ℝ) ^ (x.1.1 + 3) := by rw [← exp_add, add_neg_cancel, exp_zero, mul_one]
          _ ≤ (1 / 2 : ℝ) ^ (km + 3) := hpow_le
    have hu4 := h4 hne
    have hv4 : 4 * t v.1.1 ≤ ‖center u - center v‖ := by rw [norm_sub_rev]; exact h4 hne.symm
    have htu := ht_pos u.1.1; have htv := ht_pos v.1.1
    have hdn : 0 < ‖center u - center v‖ := by linarith
    refine ⟨by linarith, by linarith, ?_⟩
    rw [div_le_iff₀ (sq_pos_of_pos hdn)]
    have he1 : (1 / 4 : ℝ) ≤ exp (-1) := by
      have h := add_one_le_exp (1 : ℝ)
      have h3 : exp 1 ≤ 4 := by
        have h' := exp_bound (x := 1) (by norm_num) (n := 3) (by omega)
        simp [sum_range_succ, Nat.factorial] at h'
        linarith [(abs_le.mp h').2]
      rw [exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (exp_pos 1) h3
    calc 4 * t u.1.1 ^ 2 = (1 / 4 : ℝ) * (4 * t u.1.1) ^ 2 := by ring
      _ ≤ exp (-1) * ‖center u - center v‖ ^ 2 :=
          mul_le_mul he1 (pow_le_pow_left₀ (by positivity) hu4 2) (by positivity) (exp_pos _).le
  let gen : ι → (HyperbolicSpace m ≃ᵢ HyperbolicSpace m) := fun idx =>
    hypSchottkyPair (center (idx, false)) (center (idx, true)) (ht_pos idx.1)
  let Φ : FreeGroup ι →* (HyperbolicSpace m ≃ᵢ HyperbolicSpace m) := FreeGroup.lift gen
  let Γ : Subgroup (HyperbolicSpace m ≃ᵢ HyperbolicSpace m) := Φ.range
  let src : ι × Bool → ι × Bool := fun a => (a.1, !a.2)
  let tgt : ι × Bool → ι × Bool := fun a => a
  let sAct : ι × Bool → (HyperbolicSpace m ≃ᵢ HyperbolicSpace m) := fun a =>
    cond a.2 (gen a.1) (gen a.1)⁻¹
  have hst_m : ∀ (a : ι × Bool) (p : HyperbolicSpace m),
      sAct a p = hSchM (center (src a)) (center (tgt a)) (t a.1.1) p := fun a p => by
    rcases a with ⟨idx, false | true⟩ <;> rfl
  have hne_r : ∀ {a b : ι × Bool}, (a.1 = b.1 → a.2 = b.2) → src a ≠ tgt b :=
    fun {a b} hab h => by
      have h1 : a.1 = b.1 := congrArg (a₁ := src a) (a₂ := tgt b) Prod.fst h
      have h2 : (!a.2) = b.2 := congrArg (a₁ := src a) (a₂ := tgt b) Prod.snd h
      have h3 : a.2 = b.2 := hab h1
      rw [h3] at h2
      rcases b with ⟨_, false | true⟩ <;> cases h2
  let Kker : (ι × Bool) → (ι × Bool) → ℝ := fun a b =>
    4 * (t a.1.1) ^ 2 / ‖center (src a) - center (tgt b)‖ ^ 2
  let wWt : List (ι × Bool) → ℝ := fun L => List.recOn L 1 fun a rest ih =>
      match rest with
      | [] => (t a.1.1) ^ 2
      | b :: _ => Kker a b * ih
  let wAct : List (ι × Bool) → (HyperbolicSpace m ≃ᵢ HyperbolicSpace m) := fun L =>
    (L.map sAct).prod
  let o := hypOrigin m
  have hyo : hypY o = 1 := by unfold hypY o hypOrigin; simp
  have hvo : hypV o = 0 := PiLp.ext fun _ => rfl
  have hping : ∀ (L : List (ι × Bool)), IsReduced L → 0 < wWt L ∧ ∀ a rest, L = a :: rest →
        hSph (center (tgt a)) (wAct L o) ≤ (t a.1.1) ^ 2 ∧
        hypY (wAct L o) ≤ wWt L := by
    intro L
    induction L with
    | nil => intro _; exact ⟨zero_lt_one, fun _ _ h => by cases h⟩
    | cons a rest ih =>
      cases rest with
      | nil =>
        intro _
        have hta := ht_pos a.1.1
        have hta_lt1 : t a.1.1 < 1 := exp_lt_one_iff.mpr
          (neg_lt_zero.mpr (lt_of_lt_of_le (by positivity) (hr_g a.1.1)))
        refine ⟨sq_pos_of_pos hta, fun a' r' heq => ?_⟩
        cases heq
        have hact : wAct [a] o = hSchM (center (src a)) (center (tgt a)) (t a.1.1) o := by
          simp [wAct, hst_m]
        obtain ⟨hy, _, hD, _⟩ := hSch_p (center (src a)) (center (tgt a)) hta o
        have hDo : 1 ≤ hSph (center (src a)) o := by
          unfold hSph; rw [hyo]; linarith [sq_nonneg ‖hypV o - center (src a)‖]
        rw [hact, hy, hD, hyo, mul_one]
        have hD_le : t a.1.1 ^ 4 / hSph (center (src a)) o ≤ t a.1.1 ^ 2 :=
          (div_le_self (by positivity) hDo).trans (by
            have hsq1 : t a.1.1 ^ 2 ≤ 1 := by nlinarith [hta, hta_lt1]
            calc t a.1.1 ^ 4 = t a.1.1 ^ 2 * t a.1.1 ^ 2 := by ring
              _ ≤ t a.1.1 ^ 2 * 1 := mul_le_l hsq1 (sq_nonneg _)
              _ = t a.1.1 ^ 2 := mul_one _)
        exact ⟨hD_le, div_le_self (sq_nonneg _) hDo⟩
      | cons b tail =>
        intro hred
        obtain ⟨hab, hred'⟩ := isReduced_cons_cons.mp hred
        have hne : src a ≠ tgt b := hne_r hab
        obtain ⟨hsa, htb, _⟩ := hsep hne
        have hta := ht_pos a.1.1
        have hd_pos : 0 < ‖center (src a) - center (tgt b)‖ := by linarith
        obtain ⟨hwt_pos, hih⟩ := ih hred'
        obtain ⟨hp_ball, hp_y⟩ := hih b tail rfl
        have hK_pos : 0 < Kker a b := by dsimp [Kker]; positivity
        refine ⟨mul_pos hK_pos hwt_pos, fun a' r' heq => ?_⟩
        cases heq
        let p := wAct (b :: tail) o
        have hact : wAct (a :: b :: tail) o =
            hSchM (center (src a)) (center (tgt a)) (t a.1.1) p := by
          change (sAct a * wAct (b :: tail)) o = _; exact hst_m a p
        have hvp_b : ‖hypV p - center (tgt b)‖ ≤ t b.1.1 := by
          have hsq : ‖hypV p - center (tgt b)‖ ^ 2 ≤ t b.1.1 ^ 2 := by
            unfold hSph at hp_ball; linarith [sq_nonneg (hypY p)]
          rw [← sqrt_sq (norm_nonneg (hypV p - center (tgt b))), ← sqrt_sq (ht_pos b.1.1).le]
          exact sqrt_le_sqrt hsq
        have hvp_a : ‖center (src a) - center (tgt b)‖ / 2 ≤ ‖hypV p - center (src a)‖ := by
          have htri : ‖center (src a) - center (tgt b)‖ ≤
              ‖hypV p - center (src a)‖ + ‖hypV p - center (tgt b)‖ := by
            have h0 := norm_sub_le (center (src a) - hypV p) (center (tgt b) - hypV p)
            rw [sub_sub_sub_cancel_right, norm_sub_rev (center (src a)) (hypV p),
              norm_sub_rev (center (tgt b)) (hypV p)] at h0
            exact h0
          linarith
        have hDp : (‖center (src a) - center (tgt b)‖ / 2) ^ 2 ≤ hSph (center (src a)) p := by
          unfold hSph
          exact (pow_le_pow_left₀ (by positivity) hvp_a 2).trans
            (le_add_of_nonneg_left (sq_nonneg _))
        have hDp_ta : t a.1.1 ^ 2 ≤ hSph (center (src a)) p :=
          (pow_le_pow_left₀ hta.le (by linarith) 2).trans hDp
        obtain ⟨hy, _, hD, _⟩ := hSch_p (center (src a)) (center (tgt a)) hta p
        rw [hact, hy, hD]
        refine ⟨(div_le_iff₀ (hSph_p _ p)).mpr (by
            calc t a.1.1 ^ 4 = t a.1.1 ^ 2 * t a.1.1 ^ 2 := by ring
              _ ≤ t a.1.1 ^ 2 * hSph (center (src a)) p :=
                  mul_le_l hDp_ta (sq_nonneg _)), ?_⟩
        calc t a.1.1 ^ 2 * hypY p / hSph (center (src a)) p
            ≤ t a.1.1 ^ 2 * hypY p / (‖center (src a) - center (tgt b)‖ / 2) ^ 2 :=
              div_le_l (mul_nonneg (sq_nonneg _) (hypY_pos p).le)
                (by positivity) hDp
          _ = Kker a b * hypY p := by dsimp [Kker]; field_simp [hd_pos.ne']; ring
          _ ≤ Kker a b * wWt (b :: tail) := mul_le_l hp_y hK_pos.le
  let mLvl : List (ι × Bool) → ℕ := fun L => L.foldr (fun a acc => max a.1.1 acc) 0
  have hmem_mL : ∀ (L : List (ι × Bool)) (a : ι × Bool), a ∈ L → a.1.1 ≤ mLvl L := by
    intro L a ha; induction L with
    | nil => cases ha
    | cons c cs ihc =>
      rcases mem_cons.mp ha with rfl | hcs
      · exact le_max_left _ _
      · exact (ihc hcs).trans (le_max_right _ _)
  have hr_nat : ∀ k : ℕ, (k : ℝ) + 2 ≤ rad k := fun k => by
    have hr := hr_g k
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hq : (k : ℝ) + 2 ≤ ((k : ℝ) + 2) ^ 4 := by
      have hs : 4 ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hwt_mL : ∀ (L : List (ι × Bool)), IsReduced L → L ≠ [] →
      wWt L ≤ exp (-2 * rad (mLvl L)) ∧ wWt L ≤ exp (-(L.length : ℝ)) := by
    intro L
    induction L with
    | nil => intro _ h; exact (h rfl).elim
    | cons a rest ih =>
      cases rest with
      | nil =>
        intro _ _
        have hr := hr_nat a.1.1
        have hk : (0 : ℝ) ≤ (a.1.1 : ℝ) := Nat.cast_nonneg _
        have hsq : (t a.1.1) ^ 2 = exp (-2 * rad a.1.1) := by
          dsimp [t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
        simp only [wWt, mLvl, List.foldr, Nat.max_zero, length_singleton, Nat.cast_one, hsq]
        exact ⟨le_rfl, exp_le_exp.mpr (by linarith)⟩
      | cons b tail =>
        intro hred _
        obtain ⟨hab, hred'⟩ := isReduced_cons_cons.mp hred
        have hne : src a ≠ tgt b := hne_r hab
        have hKe1 : Kker a b ≤ exp (-1) := (hsep hne).2.2
        obtain ⟨hih1, hih2⟩ := ih hred' (cons_ne_nil b tail)
        refine ⟨?_, ?_⟩
        · let M' := mLvl (b :: tail)
          change Kker a b * wWt (b :: tail) ≤ exp (-2 * rad (max a.1.1 M'))
          by_cases haM : a.1.1 ≤ M'
          · rw [max_eq_right haM]
            calc Kker a b * wWt (b :: tail)
                ≤ 1 * exp (-2 * rad M') := mul_le_mul
                    (hKe1.trans (exp_le_one_iff.mpr (by norm_num))) hih1
                    (hping (b :: tail) hred').1.le zero_le_one
              _ = exp (-2 * rad M') := one_mul _
          · have hgt : M' < a.1.1 := lt_of_not_ge haM
            have hbM : b.1.1 ≤ M' := le_max_left _ _
            have hba : b.1.1 < a.1.1 := lt_of_le_of_lt hbM hgt
            rw [max_eq_left hgt.le]
            have hd := hdiff_lvl (a := src a) (b := tgt b) (ne_of_gt hba)
            change (1 / 2 : ℝ) ^ (min a.1.1 b.1.1 + 3) ≤ _ at hd; rw [min_eq_right hba.le] at hd
            have hK_cross : Kker a b ≤ (2 : ℝ) ^ (2 * b.1.1 + 8) * exp (-2 * rad a.1.1) := by
              dsimp [Kker]
              have htsq : t a.1.1 ^ 2 = exp (-2 * rad a.1.1) := by
                dsimp [t]; rw [← exp_nat_mul]; congr 1; push_cast; ring
              rw [htsq]
              calc 4 * exp (-2 * rad a.1.1) / ‖center (src a) - center (tgt b)‖ ^ 2
                  ≤ 4 * exp (-2 * rad a.1.1) / ((1 / 2 : ℝ) ^ (b.1.1 + 3)) ^ 2 :=
                    div_le_l (by positivity) (by positivity)
                      (pow_le_pow_left₀ (by positivity) hd 2)
                _ = (2 : ℝ) ^ (2 * b.1.1 + 8) * exp (-2 * rad a.1.1) := by
                    have hp2 : (2 : ℝ) ^ (2 * b.1.1 + 8) = 4 * ((2 : ℝ) ^ (b.1.1 + 3)) ^ 2 := by
                      rw [← pow_mul, show 2 * b.1.1 + 8 = 2 + (b.1.1 + 3) * 2 by omega, pow_add]
                      norm_num
                    rw [one_div, inv_pow, inv_pow, div_inv_eq_mul, hp2]; ring
            have hcancel : (2 : ℝ) ^ (2 * b.1.1 + 8) * exp (-2 * rad M') ≤ 1 := by
              have h1 := hp2_exp (2 * b.1.1 + 8)
              have h2 := hr_m hbM
              have h3 : 200 * ((b.1.1 : ℝ) + 2) ≤ rad b.1.1 := by
                have hr := hr_g b.1.1
                have hk : (2 : ℝ) ≤ (b.1.1 : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) b.1.1]
                have hq : (b.1.1 : ℝ) + 2 ≤ ((b.1.1 : ℝ) + 2) ^ 4 := by
                  have hs : 4 ≤ ((b.1.1 : ℝ) + 2) ^ 2 := by nlinarith
                  nlinarith
                linarith
              calc (2 : ℝ) ^ (2 * b.1.1 + 8) * exp (-2 * rad M')
                  ≤ exp (((2 * b.1.1 + 8 : ℕ) : ℝ)) * exp (-2 * rad b.1.1) :=
                    mul_le_mul h1 (exp_le_exp.mpr (by linarith)) (exp_pos _).le
                      (exp_pos _).le
                _ = exp (((2 * b.1.1 + 8 : ℕ) : ℝ) + -2 * rad b.1.1) :=
                    (exp_add _ _).symm
                _ ≤ 1 := exp_le_one_iff.mpr (by push_cast; linarith)
            calc Kker a b * wWt (b :: tail)
                ≤ ((2 : ℝ) ^ (2 * b.1.1 + 8) * exp (-2 * rad a.1.1)) * exp (-2 * rad M') :=
                  mul_le_mul hK_cross hih1 (hping (b :: tail) hred').1.le (by positivity)
              _ = ((2 : ℝ) ^ (2 * b.1.1 + 8) * exp (-2 * rad M')) *
                    exp (-2 * rad a.1.1) := by ring
              _ ≤ 1 * exp (-2 * rad a.1.1) :=
                  mul_le_r hcancel (exp_pos _).le
              _ = exp (-2 * rad a.1.1) := one_mul _
        · calc Kker a b * wWt (b :: tail)
              ≤ exp (-1) * exp (-((b :: tail).length : ℝ)) :=
                mul_le_mul hKe1 hih2 (hping (b :: tail) hred').1.le (exp_pos _).le
            _ = exp (-(((a :: b :: tail).length : ℕ) : ℝ)) := by
                rw [← exp_add]; congr 1; simp only [length_cons]; push_cast; ring
  have hΦ_word : ∀ w : FreeGroup ι, Φ w = wAct w.toWord := fun w => by
    conv_lhs => rw [← mk_toWord (x := w)]
    change FreeGroup.lift gen (FreeGroup.mk w.toWord) = (w.toWord.map sAct).prod; exact lift_mk
  have hed_wt : ∀ (L : List (ι × Bool)), IsReduced L →
      exp (-dist o (wAct L o)) ≤ wWt L := fun L hred => by
    cases L with
    | nil =>
      have h1 : wAct [] o = o := rfl
      rw [h1, dist_self, neg_zero, exp_zero]
    | cons a rest =>
      have hy := (hping (a :: rest) hred).2 a rest rfl |>.2
      have hd : -(wAct (a :: rest) o).coords.ofLp 0 ≤ dist o (wAct (a :: rest) o) := by
        have h := wCoord0_le (hypW m) o (wAct (a :: rest) o)
        have ho0 : o.coords.ofLp 0 = 0 := rfl
        rw [ho0, sub_zero] at h; exact (neg_le_abs _).trans h
      calc exp (-dist o (wAct (a :: rest) o))
          ≤ exp ((wAct (a :: rest) o).coords.ofLp 0) := exp_le_exp.mpr (by linarith)
        _ = hypY (wAct (a :: rest) o) := rfl
        _ ≤ wWt (a :: rest) := hy
  have hΦ_inj : Injective Φ := by
    rw [injective_iff_map_eq_one]
    intro w hw
    by_contra hne
    have hL_ne : w.toWord ≠ [] := fun h => hne (by
      rw [← mk_toWord (x := w), h]; rfl)
    have h1 := hed_wt w.toWord isReduced_toWord
    have h2 := (hwt_mL w.toWord isReduced_toWord hL_ne).2
    rw [← hΦ_word w, hw] at h1
    have hone : (1 : HyperbolicSpace m ≃ᵢ HyperbolicSpace m) o = o := rfl
    rw [hone, dist_self, neg_zero, exp_zero] at h1
    have hlen_pos : (1 : ℝ) ≤ (w.toWord.length : ℝ) := by exact_mod_cast length_pos_iff.mpr hL_ne
    have hlt : exp (-(w.toWord.length : ℝ)) < 1 :=
      exp_lt_one_iff.mpr (by linarith)
    linarith
  let eFree : FreeGroup ι ≃* Γ := MulEquiv.ofBijective Φ.rangeRestrict
    ⟨fun _ _ h => hΦ_inj (congrArg Subtype.val h), Φ.rangeRestrict_surjective⟩
  let lSet : ∀ j : ℕ, Finset (ι × Bool) := fun j =>
    Finset.univ.map ⟨fun p : Fin (M j) × Bool => ((⟨j, p.1⟩ : ι), p.2),
      fun ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h => by
        have h2 : b₁ = b₂ := congrArg Prod.snd h
        have h1 : (⟨j, j₁⟩ : ι) = ⟨j, j₂⟩ := congrArg Prod.fst h
        cases h1; cases h2; rfl⟩
  have hl_m : ∀ (j : ℕ) (a : ι × Bool), a ∈ lSet j ↔ a.1.1 = j := fun j a =>
    ⟨fun ha => by rcases mem_map.mp ha with ⟨_, _, rfl⟩; rfl,
      fun hj => by
        rcases a with ⟨⟨k, ia⟩, ba⟩; dsimp at hj; subst hj
        exact mem_map.mpr ⟨(ia, ba), Finset.mem_univ _, rfl⟩⟩
  have hdisc : IsDiscreteIsometrySubgroup Γ :=
    sch_disc Γ eFree lSet (fun j a h => (hl_m j a).mpr h)
      (fun w => by
        by_cases hn : w.toWord = []
        · rw [hn]; simp
        · have he := hed_wt w.toWord isReduced_toWord
          have hl := (hwt_mL w.toWord isReduced_toWord hn).2
          have hc : (eFree w).1 = wAct w.toWord := hΦ_word w
          rw [hc]; linarith [exp_le_exp.mp (he.trans hl)])
      (fun w a ha => by
        have he := hed_wt w.toWord isReduced_toWord
        have hm' := (hwt_mL w.toWord isReduced_toWord (ne_nil_of_mem ha)).1
        have hr := (hr_nat a.1.1).trans (hr_m (hmem_mL _ a ha))
        have hc : (eFree w).1 = wAct w.toWord := hΦ_word w
        rw [hc]; linarith [exp_le_exp.mp (he.trans hm'), hr_nat (mLvl w.toWord),
          Nat.cast_nonneg (α := ℝ) (mLvl w.toWord)])
  have hg_d : ∀ (k : ℕ) (j : Fin (M k)),
      dist o (gen ⟨k, j⟩ o) ≤ 2 * rad k + 2 * (m : ℝ) + 3 := fun k j =>
    sch_gdist hC₀_m (hco_in (⟨k, j⟩, false)) (hco_in (⟨k, j⟩, true)) k
  have hM_lb : ∀ k, (1 / 2 : ℝ) * exp (α k * rad k) ≤ (M k : ℝ) := fun k => by
    have hfl := lt_floor_add_one (exp (α k * rad k))
    have h1 : 1 ≤ α k * rad k :=
      (by linarith : (1 : ℝ) ≤ C₀ * δ).trans
        ((show C₀ * δ ≤ δ * rad k by
            calc C₀ * δ = δ * (C₀ * 1) := by ring
              _ ≤ δ * rad k := mul_le_l (mul_le_l
                  (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
                  (by linarith)) hδ0.le).trans
          (mul_le_r (hα_pos k).1 (by dsimp [rad]; positivity)))
    have h2 := add_one_le_exp (α k * rad k)
    change (1 / 2 : ℝ) * exp (α k * rad k) ≤ (Nat.floor _ : ℝ); linarith
  have hfp : ∀ (F : Finset Γ) (K : ℕ) {s : ℝ}, 0 < s → s ≤ δ + 1 / 2 →
      (∀ γ ∈ F, ∀ a ∈ (eFree.symm γ).toWord, a.1.1 < K) →
      (∀ j < K, 100 * (m : ℝ) * ((j : ℝ) + 2) ^ 2 ≤ (2 * s - α j) * rad j) →
      ∑ γ ∈ F, exp (-s * dist o (γ.1 o)) ≤ 2 := fun F K s hs0 hshi hFl hgap => by
    have hrow : ∀ j < K, (∑ a ∈ lSet j, ((t a.1.1) ^ 2) ^ s ≤ (1 / 2 : ℝ) ^ (j + 3)) ∧
        ∀ b : ι × Bool, ∑ a ∈ (lSet j).filter (fun a => (a.1, !a.2) ≠ b), (Kker a b) ^ s ≤
            (1 / 2 : ℝ) ^ (j + 3) := fun j hj =>
      sch_row hm hδ0 hδm rfl hα_pos (fun _ => rfl) (fun _ => rfl)
        (fun _ => floor_le (exp_pos _).le) hG_bounds (fun _ => rfl) hrem_rad
        gOf hg_inj center hdiff_lvl (fun k p₁ p₂ i => hsg k _ _ i)
        lSet (fun _ => rfl) j hs0 hshi (hgap j hj)
    exact sch_poinc lSet hl_m eFree.symm eFree.symm.injective
      (fun k => (t k) ^ 2) Kker (fun a b => by dsimp [Kker]; positivity) wWt
      rfl (fun _ => rfl) (fun _ _ _ => rfl) (fun L hL => (hping L hL).1)
      (fun γ => dist o (γ.1 o)) (fun γ => by
        have hc : γ.1 = wAct (eFree.symm γ).toWord := by
          rw [← hΦ_word]; exact (congrArg Subtype.val (eFree.apply_symm_apply γ)).symm
        rw [hc]; exact hed_wt _ isReduced_toWord)
      hs0 F K hFl (fun j hj => (hrow j hj).1) (fun j hj => (hrow j hj).2)
  refine ⟨ι, Γ, hι_inf, hdisc, ⟨eFree.symm⟩, fun x =>
    sch_cj hm hδ0 (by linarith) hC₀_δm hC₀_200 Γ hdisc eFree hM_lb
      (fun k j => by
        have hv : Φ (FreeGroup.of ⟨k, j⟩) = gen ⟨k, j⟩ := by
          rw [hΦ_word, FreeGroup.toWord_of]; exact mul_one (gen ⟨k, j⟩)
        change dist o ((Φ (FreeGroup.of ⟨k, j⟩)) o) ≤ _
        rw [hv]; exact hg_d k j)
      (fun γ a ha => by
        have hc : γ.1 = wAct (eFree.symm γ).toWord := by
          rw [← hΦ_word]; exact (congrArg Subtype.val (eFree.apply_symm_apply γ)).symm
        have h1 := hed_wt (eFree.symm γ).toWord isReduced_toWord
        have h2 := (hwt_mL (eFree.symm γ).toWord isReduced_toWord (ne_nil_of_mem ha)).1
        have h3 := hr_m (hmem_mL _ a ha)
        rw [hc]; linarith [exp_le_exp.mp (h1.trans h2)])
      hfp x⟩

end Mathoverflow291593

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291593.main) :=
  fun h => Mathoverflow291593.mathoverflow_291593 fun n hn M _ _ _ _ _ _ _ _ hCH μ hμ Γ hΓ hfg x =>
    h n hn M ⟨hCH.2.1, hCH.2.2.1, hCH.1, hCH.2.2.2⟩ μ hμ Γ hΓ hfg x
