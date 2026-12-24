import OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1_H1_R1
import Mathlib
open ENNReal renaming ofReal → z0,ofReal_le_ofReal → z5,ofReal_mul → z8,ofReal_one → zl,ofReal_natCast → zn,ofReal_sum_of_nonneg → zr,ofReal_div_of_pos → zs,ofReal_prod_of_nonneg → zy,ofReal_add → x1,ofReal_ne_top → x3,ofReal_sub → xa,ofReal_pow → xb,natCast_ne_top → xh,mul_inv_cancel → xi,rpow_le_rpow → q2,mul_ne_top → q9,ofReal_rpow_of_nonneg → qk,mul_le_mul_iff_right → qm,add_le_add_iff_left → qn,mul_rpow_of_nonneg → qp,measurable_ofReal → qq,ofReal_pos → j9
open Filter.Eventually renaming of_forall → xo
open Finset renaming univ → z1,mem_filter → z7,sum_congr → z9,sum_le_sum → za,Icc → zc,sum_const → ze,mul_sum → zh,mem_Icc → zi,sum_le_sum_of_subset_of_nonneg → zj,card_univ → zm,measurable_sum → zo,sum_filter → zp,prod_mul_distrib → zq,mem_univ → zt,mem_powersetCard → zx,sum_subtype → zz,subset_univ → x0,prod_const → x5,sum_le_sum_of_subset → x6,prod_le_prod' → x7,sum_div → xd,sum_add_distrib → xf,mem_filter_univ → xg,sum_fiberwise_of_maps_to → xj,mem_compl → xl,disjoint_left → xm,sum_image → xs,sum_mul → xz,mem_powerset → q4,card_le_card → q5,sum_nonneg → qg,mem_image → qi,mem_map → qo,sum_erase_add → qx,prod_coe_sort → qy,card_union_le → qz,prod_le_prod → j2,prod_ite_mem → j3,card_le_univ → j4,card_biUnion → j5,prod_nonneg → j7,mem_biUnion → j8,univ_inter → jg
open Fintype renaming card → z2,card_fin → zd,card_coe → zw,card_perm → x4,card_subtype_le → xc,equivOfCardEq → xk,prod_equiv → xp,card_congr → xq,card_of_subtype → xu,card_ne_zero → q1,sum_subtype_add_sum_subtype → q7,sum_equiv → qf,card_le_of_injective → ql,card_sigma → j6,sum_sigma → je,card_prod → jf,prod_sum → jk
open Function renaming Injective → z4,comp_apply → q3,comp_def → qe
open Nat renaming factorial → zf,cast_nonneg → zg,card_eq_fintype_card → zk,factorial_ne_zero → xx,cast_le → xy,factorial_succ → q8,card → qb,card_le_card_of_injective → qj,cast_pos → qv,mul_le_mul_left → j1,succ_le_of_lt → jc,lt_succ_of_le → jd
open ProbabilityTheory renaming cond → qw
open Real renaming sqrt → z3,exp → z6,log → zb,add_one_le_exp → zv,sqrt_pos → x2,rpow_nonneg → x8,exp_nonneg → x9,sqrt_eq_rpow → xe,exp_le_exp → xn,exp_nat_mul → xr,sq_sqrt → xv,log_nonneg → xw,rpow_add → q6,rpow_one → qr,exp_sum → qu,sqrt_le_sqrt → jb,sqrt_nonneg → jj,volume_Ioo → jl,volume_Ico → jm
open Set renaming ofPred_forall → zu,indicator_of_notMem → xt,indicator_of_mem → q0,univ → qa,mem_ofPred_eq → qc,mem_compl_iff → qd,indicator_comp_right → qs,mem_prod → qt,indicator_apply → j0,disjoint_left → ja,range → jh,InjOn → ji,mem_iUnion → jn

/-! Port of part of the Lennon-Pittel lower-tail proof by Bo Cowgill,
https://github.com/bocowgill/lennon-pittel at commit cf950d0596591bba912b1568aa394f99986f8191,
Copyright 2026 Bo Cowgill, used under the Apache License 2.0.
Changes: modules flattened into one file, comments removed, declarations not needed here dropped,
names adapted to the pinned Mathlib, the marked model renamed and tied to the parent reduction's
definitions (after moon-4's port of the same model for the parent step).
This step is part of the abundance argument of the source. -/

section
open private DiagonalScorePairs ForwardActiveCellIndex ForwardInactiveCellIndex ForwardInactiveColumnIndex ForwardInactiveColumns ForwardRevealedMaleScores IsEligibleSuccessor IsExposedRotation IsLocallyEligiblePivot IsManOptimal IsScoreStable IsSuccessor LocalPivotGeometry OffDiagonalCellIndex OffDiagonalScorePairs PivotMaleRevealData RealizesDirectedCycle RealizesSuccessorPermutation Rotation RotationSequence ScoreProfile compatibleReversePermutations compatibleReverseSupportFamily continuousScoreLaw diagonalPairAt diagonalScoreLaw eligiblePivotRevealSet filteredReverseSupportFamily forwardEligibleScoreCell forwardInactiveColumnsEquiv forwardMaskForbiddenTargets forwardMaskOfScores forwardMaskOmittedMass forwardPivotIncrement forwardRevealExposureEvent forwardRevealWithColumns forwardScoreCellFlagEvent forwardScoreMaskEvent forwardScoreMaskRevealAndInactive goodReverseSupportPermutations iidLabelGood localFilteredDecorationCount localPivotConditionalMean localPivotIncrementCap localPivotMeanFloor maleSpouseScore maleSpouseTotal markedFilteredChoices measurable_scoreCoordinate nonblockingScoreCell offDiagonalNonblocking offDiagonalScoreLaw pivotBaseDiagonalBand pivotDiagonalFemaleTotal pivotMaleReveal pivotMaleRevealFromScores pivotMaleRevealSpace profileOfScores reverseCollectionIncrementGood reverseDiagonalMaleTotal reverseFilterSecondMomentConstant reverseIncrementCutoff reverseScoreIncrement reverseSpouseWeights rowNonblockingLaw scoreRowKernel scoreRowMass scoreSuccessorPairEvent shortCycleCapBad splitScorePairs stableMarkScoreLaw swapProfile undoReverseRotation unitScoreLaw unitScorePairLaw from OMAReductions.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1_H1_R1
section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal AbunLP
namespace AbunLP
variable {n : ℕ}
theorem measurable_maleSpouseScore (μ : Matching n) (i : Fin n) :
    Measurable (fun x : ScoreProfile n ↦ maleSpouseScore x μ i) :=
  measurable_scoreCoordinate (.inl i) (μ i)
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
theorem unitScoreLaw_Iio_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    unitScoreLaw (Set.Iio x) = z0 x := by
  rw [unitScoreLaw, Measure.restrict_apply measurableSet_Iio]
  rw [show Set.Iio x ∩ Set.Icc 0 1 = Set.Ico 0 x by
    ext t
    exact ⟨fun ⟨hlt, hlo, _⟩ ↦ ⟨hlo, hlt⟩,
      fun ⟨hlo, hlt⟩ ↦ ⟨hlt, hlo, hlt.le.trans hx.2⟩⟩]
  rw [jm, sub_zero]
end AbunLP
end

section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal Topology
namespace AbunLP
theorem measurable_maleSpouseTotal {n : ℕ} (μ : Matching n) :
    Measurable (fun x : ScoreProfile n ↦ maleSpouseTotal x μ) := zo _ fun i _ ↦ measurable_maleSpouseScore μ i
end AbunLP
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbunLP
theorem measurableSet_forwardEligibleScoreCell (x y : ℝ) :
    MeasurableSet (forwardEligibleScoreCell x y) :=
  measurableSet_Ioi.prod measurableSet_Iio
private noncomputable def stableScoreCellLaw (x y : ℝ) : Measure (ℝ × ℝ) :=
  unitScorePairLaw.restrict (nonblockingScoreCell x y)
theorem stableScoreCellLaw_restrict_forwardEligible (x y : ℝ) :
    (stableScoreCellLaw x y).restrict (forwardEligibleScoreCell x y) =
      (unitScoreLaw.restrict (Ioi x)).prod (unitScoreLaw.restrict (Iio y)) := by
  rw [stableScoreCellLaw, Measure.restrict_restrict_of_subset]
  · exact (Measure.prod_restrict (Ioi x) (Iio y)).symm
  · rintro z hz hblock
    have h₁ : x < z.1 := (mem_prod.mp hz).1
    have h₂ : z.1 < x := (mem_prod.mp hblock).1
    exact (not_lt_of_ge h₁.le) h₂
private theorem unitScorePairLaw_ae_fst_ne (x : ℝ) :
    ∀ᵐ z ∂unitScorePairLaw, z.1 ≠ x := by
  exact (Measure.quasiMeasurePreserving_fst (μ := unitScoreLaw) (ν := unitScoreLaw)).ae
    (unitScoreLaw.ae_ne x)
theorem stableScoreCellLaw_restrict_not_forwardEligible (x y : ℝ) :
    (stableScoreCellLaw x y).restrict (forwardEligibleScoreCell x y)ᶜ =
      unitScoreLaw.prod (unitScoreLaw.restrict (Ici y)) := by
  rw [stableScoreCellLaw,
    Measure.restrict_restrict (measurableSet_forwardEligibleScoreCell x y).compl]
  calc
    _ = unitScorePairLaw.restrict (univ ×ˢ Ici y) := by
      apply Measure.restrict_congr_set
      filter_upwards [unitScorePairLaw_ae_fst_ne x] with z hz
      apply propext
      change (¬ (x < z.1 ∧ z.2 < y)) ∧ (¬ (z.1 < x ∧ z.2 < y)) ↔ z ∈ univ ×ˢ Ici y
      simp only [mem_prod, mem_univ, true_and, mem_Ici]
      refine ⟨fun h ↦ le_of_not_gt ?_,
        fun hy ↦ ⟨fun h ↦ hy.not_gt h.2, fun h ↦ hy.not_gt h.2⟩⟩
      intro hy
      exact (lt_or_gt_of_ne hz).elim (fun hlt ↦ h.2 ⟨hlt, hy⟩) (fun hlt ↦ h.1 ⟨hlt, hy⟩)
    _ = _ := by rw [unitScorePairLaw, ← Measure.prod_restrict, Measure.restrict_univ]
private noncomputable def inactiveFemaleScoreLaw (y : ℝ) : Measure ℝ :=
  (unitScoreLaw (Ici y))⁻¹ • unitScoreLaw.restrict (Ici y)
theorem unitScoreLaw_Ici_of_mem_Icc {y : ℝ} (hy : y ∈ Icc 0 1) :
    unitScoreLaw (Ici y) = z0 (1 - y) := by
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _),
    measure_univ, unitScoreLaw_Iio_of_mem_Icc hy, xa _ hy.1, zl]
theorem inactiveFemaleScoreLaw_isProbabilityMeasure {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    IsProbabilityMeasure (inactiveFemaleScoreLaw y) := by
  have hm : unitScoreLaw (Ici y) ≠ 0 := by
    rw [unitScoreLaw_Ici_of_mem_Icc ⟨hy0, hy1.le⟩]
    exact (j9.mpr (sub_pos.mpr hy1)).ne'
  refine ⟨?_⟩
  rw [inactiveFemaleScoreLaw, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hm (measure_ne_top _ _)]
theorem measurableSet_forwardScoreCellFlagEvent (x y : ℝ) (b : Bool) :
    MeasurableSet (forwardScoreCellFlagEvent x y b) := by
  cases b
  · exact (measurableSet_forwardEligibleScoreCell x y).compl
  · exact measurableSet_forwardEligibleScoreCell x y
private noncomputable def forwardScoreCellFlagLaw (x y : ℝ) (b : Bool) : Measure (ℝ × ℝ) :=
  if b then (unitScoreLaw.restrict (Ioi x)).prod (unitScoreLaw.restrict (Iio y))
  else unitScoreLaw.prod (unitScoreLaw.restrict (Ici y))
private instance (x y : ℝ) (b : Bool) : IsFiniteMeasure (forwardScoreCellFlagLaw x y b) := by
  cases b
  · exact inferInstanceAs
      (IsFiniteMeasure (unitScoreLaw.prod (unitScoreLaw.restrict (Ici y))))
  · exact inferInstanceAs
      (IsFiniteMeasure ((unitScoreLaw.restrict (Ioi x)).prod (unitScoreLaw.restrict (Iio y))))
theorem stableScoreCellLaw_restrict_flag (x y : ℝ) (b : Bool) :
    (stableScoreCellLaw x y).restrict (forwardScoreCellFlagEvent x y b) =
      forwardScoreCellFlagLaw x y b := by
  cases b
  · exact stableScoreCellLaw_restrict_not_forwardEligible x y
  · exact stableScoreCellLaw_restrict_forwardEligible x y
theorem measurableSet_forwardScoreMaskEvent {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) : MeasurableSet (forwardScoreMaskEvent d flag) :=
  (measurableSet_pi countable_univ).2 (Or.inl fun _ _ ↦
    measurableSet_forwardScoreCellFlagEvent _ _ _)
theorem offDiagonalScoreLaw_restrict_nonblocking_mask {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) :
    ((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
        (forwardScoreMaskEvent d flag) =
      Measure.pi fun q : OffDiagonalCellIndex n ↦ forwardScoreCellFlagLaw
        (diagonalPairAt d q.val.1).1 (diagonalPairAt d q.val.2).2 (flag q) := by
  rw [offDiagonalScoreLaw_restrict_nonblocking, forwardScoreMaskEvent, Measure.restrict_pi_pi]
  congr 1
  funext q
  exact stableScoreCellLaw_restrict_flag _ _ _
theorem measurePreserving_offDiagonalScoreLaw_splitMask {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) :
    MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : OffDiagonalCellIndex n ↦ ℝ × ℝ)
        (fun q ↦ flag q = true))
      (((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
        (forwardScoreMaskEvent d flag))
      ((Measure.pi fun q : {q : OffDiagonalCellIndex n // flag q = true} ↦
        (unitScoreLaw.restrict (Ioi (diagonalPairAt d q.val.val.1).1)).prod
          (unitScoreLaw.restrict (Iio (diagonalPairAt d q.val.val.2).2))).prod
        (Measure.pi fun q : {q : OffDiagonalCellIndex n // flag q ≠ true} ↦
          unitScoreLaw.prod (unitScoreLaw.restrict (Ici (diagonalPairAt d q.val.val.2).2)))) := by
  rw [offDiagonalScoreLaw_restrict_nonblocking_mask]
  convert measurePreserving_piEquivPiSubtypeProd
    (fun q : OffDiagonalCellIndex n ↦ forwardScoreCellFlagLaw
      (diagonalPairAt d q.val.1).1 (diagonalPairAt d q.val.2).2 (flag q))
    (fun q ↦ flag q = true) using 2
  · congr 1
    funext q
    simp [forwardScoreCellFlagLaw, q.property]
  · congr 1
    funext q
    simp [forwardScoreCellFlagLaw, q.property]
private noncomputable def forwardScoreMaskInactiveLaw {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) :
    Measure (ForwardInactiveCellIndex flag → ℝ × ℝ) :=
  Measure.pi fun q ↦
    unitScoreLaw.prod (unitScoreLaw.restrict (Ici (diagonalPairAt d q.val.val.2).2))
private instance {n : ℕ} (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool) :
    IsFiniteMeasure (forwardScoreMaskInactiveLaw d flag) := by
  unfold forwardScoreMaskInactiveLaw
  infer_instance
private noncomputable def forwardScoreMaskActiveMaleLaw {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) : Measure (ForwardActiveCellIndex flag → ℝ) :=
  Measure.pi fun q ↦
    unitScoreLaw (Iio (diagonalPairAt d q.val.val.2).2) •
      unitScoreLaw.restrict (Ioi (diagonalPairAt d q.val.val.1).1)
private instance {n : ℕ} (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool) :
    IsFiniteMeasure (forwardScoreMaskActiveMaleLaw d flag) := by
  have (q : ForwardActiveCellIndex flag) : IsFiniteMeasure
      (unitScoreLaw (Iio (diagonalPairAt d q.val.val.2).2) •
        unitScoreLaw.restrict (Ioi (diagonalPairAt d q.val.val.1).1)) :=
    Measure.smul_finite _ (measure_ne_top _ _)
  unfold forwardScoreMaskActiveMaleLaw
  infer_instance
theorem map_forwardScoreMaskRevealAndInactive {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) :
    Measure.map (forwardScoreMaskRevealAndInactive flag)
      (((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
        (forwardScoreMaskEvent d flag)) =
      (forwardScoreMaskActiveMaleLaw d flag).prod (forwardScoreMaskInactiveLaw d flag) := by
  let μ (q : ForwardActiveCellIndex flag) :=
    (unitScoreLaw.restrict (Ioi (diagonalPairAt d q.val.val.1).1)).prod
      (unitScoreLaw.restrict (Iio (diagonalPairAt d q.val.val.2).2))
  have (q : ForwardActiveCellIndex flag) : IsFiniteMeasure (μ q) := by
    unfold μ
    infer_instance
  have hproj : MeasurePreserving
      (fun z : ForwardActiveCellIndex flag → ℝ × ℝ ↦ fun q ↦ (z q).1)
      (Measure.pi μ) (Measure.pi fun q ↦ (μ q).map Prod.fst) :=
    measurePreserving_pi μ _ (fun _ ↦ ⟨measurable_fst, rfl⟩)
  have hsplit := measurePreserving_offDiagonalScoreLaw_splitMask d flag
  have h := ((hproj.prod (MeasurePreserving.id (forwardScoreMaskInactiveLaw d flag))).comp
    hsplit).map_eq
  change Measure.map (forwardScoreMaskRevealAndInactive flag) _ =
    (Measure.pi fun q ↦ (μ q).map Prod.fst).prod (forwardScoreMaskInactiveLaw d flag) at h
  simpa only [μ, Measure.map_fst_prod, Measure.restrict_apply_univ,
    forwardScoreMaskActiveMaleLaw] using h
private theorem measurePreserving_forwardInactiveColumnsEquiv_pi {n : ℕ}
    (flag : OffDiagonalCellIndex n → Bool)
    (μ : ForwardInactiveCellIndex flag → Measure (ℝ × ℝ)) [∀ q, SigmaFinite (μ q)] :
    MeasurePreserving (forwardInactiveColumnsEquiv flag) (Measure.pi μ)
      (Measure.pi fun j : Fin n ↦
        Measure.pi fun q : ForwardInactiveColumnIndex flag j ↦ μ q.val) := by
  let e := (forwardInactiveColumnsEquiv flag).symm
  refine MeasurePreserving.symm e ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  rw [show e ⁻¹' (univ.pi s) = univ.pi
      (fun j : Fin n ↦ univ.pi fun q : ForwardInactiveColumnIndex flag j ↦ s q.val) by
    ext z
    simp only [mem_preimage, mem_pi, mem_univ, forall_true_left, e,
      forwardInactiveColumnsEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
      Equiv.symm, Equiv.coe_fn_mk]
    constructor
    · intro h j q
      obtain ⟨q, rfl⟩ := q
      exact h q
    · intro h q
      exact h q.val.val.2 ⟨q, rfl⟩]
  simp_rw [Measure.pi_pi]
  rw [← Fintype.prod_sigma']
  exact xp
    (Equiv.sigmaFiberEquiv (fun q : ForwardInactiveCellIndex flag ↦ q.val.val.2))
    (fun q : Σ j : Fin n, ForwardInactiveColumnIndex flag j ↦ μ q.2.val (s q.2.val))
    (fun q : ForwardInactiveCellIndex flag ↦ μ q (s q)) (fun _ ↦ rfl)
private noncomputable def forwardScoreMaskInactiveColumnLaw {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) :
    Measure ((j : Fin n) → ForwardInactiveColumnIndex flag j → ℝ × ℝ) :=
  Measure.pi fun j : Fin n ↦ Measure.pi fun _ : ForwardInactiveColumnIndex flag j ↦
    unitScoreLaw.prod (unitScoreLaw.restrict (Ici (diagonalPairAt d j).2))
private instance {n : ℕ} (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool) :
    IsFiniteMeasure (forwardScoreMaskInactiveColumnLaw d flag) := by
  unfold forwardScoreMaskInactiveColumnLaw
  infer_instance
theorem measurePreserving_forwardInactiveColumnsEquiv {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) :
    MeasurePreserving (forwardInactiveColumnsEquiv flag) (forwardScoreMaskInactiveLaw d flag)
      (forwardScoreMaskInactiveColumnLaw d flag) := by
  unfold forwardScoreMaskInactiveLaw forwardScoreMaskInactiveColumnLaw
  convert measurePreserving_forwardInactiveColumnsEquiv_pi flag
    (fun q ↦ unitScoreLaw.prod (unitScoreLaw.restrict (Ici (diagonalPairAt d q.val.val.2).2)))
    using 2
  funext j
  congr 1
  funext q
  rw [q.property]
theorem map_forwardScoreMaskRevealAndInactiveColumns {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) :
    Measure.map
      (Prod.map id (forwardInactiveColumnsEquiv flag) ∘ forwardScoreMaskRevealAndInactive flag)
      (((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
        (forwardScoreMaskEvent d flag)) =
      (forwardScoreMaskActiveMaleLaw d flag).prod (forwardScoreMaskInactiveColumnLaw d flag) := by
  rw [← Measure.map_map (measurable_id.prodMap (forwardInactiveColumnsEquiv flag).measurable)
    (measurable_forwardScoreMaskRevealAndInactive flag), map_forwardScoreMaskRevealAndInactive,
    ← Measure.map_prod_map _ _ measurable_id (forwardInactiveColumnsEquiv flag).measurable,
    Measure.map_id, (measurePreserving_forwardInactiveColumnsEquiv d flag).map_eq]
private noncomputable def normalizedForwardInactiveColumnLaw {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (j : Fin n) :
    Measure (ForwardInactiveColumnIndex flag j → ℝ × ℝ) :=
  Measure.pi fun _ : ForwardInactiveColumnIndex flag j ↦
    unitScoreLaw.prod (inactiveFemaleScoreLaw (diagonalPairAt d j).2)
theorem normalizedForwardInactiveColumnLaw_isProbabilityMeasure {n : ℕ}
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool) (j : Fin n)
    (hy0 : 0 ≤ (diagonalPairAt d j).2) (hy1 : (diagonalPairAt d j).2 < 1) :
    IsProbabilityMeasure (normalizedForwardInactiveColumnLaw d flag j) := by
  have := inactiveFemaleScoreLaw_isProbabilityMeasure hy0 hy1
  unfold normalizedForwardInactiveColumnLaw
  infer_instance
private theorem pi_smul_finite {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, IsFiniteMeasure (ν i)] (a : ι → ℝ≥0∞) (ha : ∀ i, a i ≠ ⊤) :
    (Measure.pi fun i ↦ a i • ν i) = (∏ i, a i) • Measure.pi ν := by
  have (i : ι) : IsFiniteMeasure (a i • ν i) := Measure.smul_finite (ν i) (ha i)
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, zq]
theorem forwardScoreMaskInactiveColumnLaw_eq_smul {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool)
    (hy0 : ∀ j, 0 ≤ (diagonalPairAt d j).2) (hy1 : ∀ j, (diagonalPairAt d j).2 < 1) :
    forwardScoreMaskInactiveColumnLaw d flag =
      (∏ j, (z0 (1 - (diagonalPairAt d j).2)) ^ z2 (ForwardInactiveColumnIndex flag j)) •
        Measure.pi (normalizedForwardInactiveColumnLaw d flag) := by
  let a (j : Fin n) := z0 (1 - (diagonalPairAt d j).2)
  have (j : Fin n) : IsProbabilityMeasure (normalizedForwardInactiveColumnLaw d flag j) :=
    normalizedForwardInactiveColumnLaw_isProbabilityMeasure d flag j (hy0 j) (hy1 j)
  have hcolumn (j : Fin n) :
      (Measure.pi fun _ : ForwardInactiveColumnIndex flag j ↦
        unitScoreLaw.prod (unitScoreLaw.restrict (Ici (diagonalPairAt d j).2))) =
        a j ^ z2 (ForwardInactiveColumnIndex flag j) •
          normalizedForwardInactiveColumnLaw d flag j := by
    let y := (diagonalPairAt d j).2
    have := inactiveFemaleScoreLaw_isProbabilityMeasure (hy0 j) (hy1 j)
    have hcell : unitScoreLaw.prod (unitScoreLaw.restrict (Ici y)) =
        a j • (unitScoreLaw.prod (inactiveFemaleScoreLaw y)) := by
      rw [inactiveFemaleScoreLaw, Measure.prod_smul_right, smul_smul,
        unitScoreLaw_Ici_of_mem_Icc ⟨hy0 j, (hy1 j).le⟩]
      change _ = (a j * (a j)⁻¹) • _
      rw [xi (j9.mpr (sub_pos.mpr (hy1 j))).ne' x3, one_smul]
    change (Measure.pi fun _ : ForwardInactiveColumnIndex flag j ↦
      unitScoreLaw.prod (unitScoreLaw.restrict (Ici y))) = _
    simp_rw [hcell]
    simpa only [x5, zm, normalizedForwardInactiveColumnLaw] using
      pi_smul_finite (fun _ : ForwardInactiveColumnIndex flag j ↦
        unitScoreLaw.prod (inactiveFemaleScoreLaw y)) (fun _ ↦ a j)
        (fun _ ↦ x3)
  unfold forwardScoreMaskInactiveColumnLaw
  simp_rw [hcolumn]
  exact pi_smul_finite (normalizedForwardInactiveColumnLaw d flag) _
    (fun j ↦ ENNReal.pow_ne_top x3)
end AbunLP
end

section
open MeasureTheory Set
open scoped ENNReal
namespace AbunLP
theorem measurePreserving_inactiveFemaleScoreLaw {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    MeasurePreserving (fun u : ℝ ↦ y + (1 - y) * u) unitScoreLaw
      (inactiveFemaleScoreLaw y) := by
  let a := 1 - y
  have ha : 0 < a := sub_pos.mpr hy1
  let f (u : ℝ) := y + a * u
  have hf : Measurable f := by unfold f; fun_prop
  have hpre : f ⁻¹' Icc y 1 = Icc 0 1 := by
    ext u
    change (y ≤ y + a * u ∧ y + a * u ≤ 1) ↔ (0 ≤ u ∧ u ≤ 1)
    have hae : y + a = 1 := by dsimp [a]; ring
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨nonneg_of_mul_nonneg_right (by linarith) ha, le_of_not_gt fun h ↦ ?_⟩
      linarith [mul_lt_mul_of_pos_left h ha]
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith [mul_nonneg ha.le h0],
        by linarith [mul_le_mul_of_nonneg_left h1 ha.le]⟩
  have hmap : Measure.map f (volume : Measure ℝ) = z0 a⁻¹ • volume := by
    change Measure.map ((y + ·) ∘ (a * ·)) volume = _
    rw [← Measure.map_map (measurable_const_add y) (measurable_const_mul a),
      Real.map_volume_mul_left ha.ne', abs_of_nonneg (inv_nonneg.mpr ha.le),
      Measure.map_smul, map_add_left_eq_self]
  have hs : Ici y ∩ Icc (0 : ℝ) 1 = Icc y 1 := by
    ext u
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hy0.trans h.1, h.2⟩⟩
  refine ⟨hf, ?_⟩
  change Measure.map f unitScoreLaw = _
  rw [unitScoreLaw, ← hpre, ← Measure.restrict_map hf measurableSet_Icc, hmap,
    inactiveFemaleScoreLaw, unitScoreLaw_Ici_of_mem_Icc ⟨hy0, hy1.le⟩,
    ← ENNReal.ofReal_inv_of_pos ha, Measure.restrict_smul, unitScoreLaw,
    Measure.restrict_restrict measurableSet_Ici, hs]
theorem inactiveCell_reverseEligible_increment_mass {x y t : ℝ} (hx : x ∈ Icc 0 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) (ht : t ∈ Icc 0 1) :
    (unitScoreLaw.prod (inactiveFemaleScoreLaw y))
      {z | z.1 < x ∧ y < z.2 ∧ z.2 < y + (1 - y) * t} = z0 x * z0 t := by
  let a := 1 - y
  have ha : 0 < a := sub_pos.mpr hy1
  let f (u : ℝ) := y + a * u
  have hpre : f ⁻¹' Ioo y (y + a * t) = Ioo 0 t := by
    ext u
    change (y < y + a * u ∧ y + a * u < y + a * t) ↔ (0 < u ∧ u < t)
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨pos_of_mul_pos_right (by linarith) ha.le, lt_of_not_ge fun h ↦ ?_⟩
      linarith [mul_le_mul_of_nonneg_left h ha.le]
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith [mul_pos ha h0], by linarith [mul_lt_mul_of_pos_left h1 ha]⟩
  have hI : unitScoreLaw (Ioo 0 t) = z0 t := by
    rw [unitScoreLaw, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo 0 t ⊆ Icc 0 1 from
        fun _ h ↦ ⟨h.1.le, h.2.le.trans ht.2⟩), jl, sub_zero]
  have hV : inactiveFemaleScoreLaw y (Ioo y (y + a * t)) = z0 t := by
    have hmp : MeasurePreserving f unitScoreLaw (inactiveFemaleScoreLaw y) :=
      measurePreserving_inactiveFemaleScoreLaw hy0 hy1
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable measurableSet_Ioo, hpre, hI]
  change (unitScoreLaw.prod (inactiveFemaleScoreLaw y)) (Iio x ×ˢ Ioo y (y + a * t)) = _
  let := inactiveFemaleScoreLaw_isProbabilityMeasure hy0 hy1
  rw [Measure.prod_prod, unitScoreLaw_Iio_of_mem_Icc hx, hV]
end AbunLP
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbunLP
variable {ι : Type*}
private def reverseSuccessorPairEvent (y x : ℝ) (v : ι → ℝ) :
    Set ((ℝ × ℝ) × (ι → ℝ × ℝ)) :=
  {z | y < z.1.2 ∧ z.1.1 < x ∧ ∀ j, ¬((z.2 j).2 < z.1.2 ∧ (z.2 j).1 < v j)}
theorem measurableSet_reverseSuccessorPairEvent [Fintype ι] (y x : ℝ) (v : ι → ℝ) :
    MeasurableSet (reverseSuccessorPairEvent y x v) := by
  unfold reverseSuccessorPairEvent
  simp only [ofPred_and, ofPred_forall]
  refine (measurableSet_lt measurable_const measurable_fst.snd).inter
    ((measurableSet_lt measurable_fst.fst measurable_const).inter
      (MeasurableSet.iInter fun j ↦ ?_))
  have h : Measurable (fun z : (ℝ × ℝ) × (ι → ℝ × ℝ) ↦ z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact ((measurableSet_lt h.snd measurable_fst.snd).inter
    (measurableSet_lt h.fst measurable_const)).compl
private theorem rowNonblockingLaw_zero_eq_unitScorePairLaw (v : ℝ) :
    rowNonblockingLaw 0 v = unitScorePairLaw := by
  unfold rowNonblockingLaw unitScorePairLaw
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simp only [mem_compl_iff, not_not, ofPred_mem_eq, Measure.prod_prod,
    unitScoreLaw_apply_Iio (show (0 : ℝ) ∈ Icc 0 1 by norm_num), ENNReal.ofReal_zero, zero_mul]
theorem reverseSuccessorPairEvent_mass [Fintype ι] {y x : ℝ} {v : ι → ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1) (hx : x ∈ Icc 0 1) (hv : ∀ j, v j ∈ Icc 0 1) :
    ((unitScoreLaw.prod (inactiveFemaleScoreLaw y)).prod
      (Measure.pi fun _ : ι ↦ unitScoreLaw.prod (inactiveFemaleScoreLaw y)))
        (reverseSuccessorPairEvent y x v) = z0 (x * scoreRowMass z1 v 0 1) := by
  let a := 1 - y
  have ha : 0 < a := sub_pos.mpr hy1
  let g (z : ℝ × ℝ) := (z.2, y + a * z.1)
  let inactive := unitScoreLaw.prod (inactiveFemaleScoreLaw y)
  let := inactiveFemaleScoreLaw_isProbabilityMeasure hy0 hy1
  have hg : MeasurePreserving g unitScorePairLaw inactive :=
    ((MeasurePreserving.id unitScoreLaw).prod
      (measurePreserving_inactiveFemaleScoreLaw hy0 hy1)).comp Measure.measurePreserving_swap
  have hπ : MeasurePreserving (fun z : ι → ℝ × ℝ ↦ fun j ↦ g (z j))
      (Measure.pi fun _ : ι ↦ unitScorePairLaw) (Measure.pi fun _ : ι ↦ inactive) :=
    measurePreserving_pi _ _ fun _ ↦ hg
  have h := hg.prod hπ
  have hlt (s t : ℝ) : y + a * s < y + a * t ↔ s < t :=
    (add_lt_add_iff_left y).trans (mul_lt_mul_iff_of_pos_left ha)
  have hzero (t : ℝ) : y < y + a * t ↔ 0 < t := by
    simpa only [mul_zero, add_zero] using hlt 0 t
  have he : Prod.map g (fun z : ι → ℝ × ℝ ↦ fun j ↦ g (z j)) ⁻¹'
      reverseSuccessorPairEvent y x v = scoreSuccessorPairEvent 0 x v := by
    ext z
    simp only [mem_preimage, reverseSuccessorPairEvent, scoreSuccessorPairEvent, mem_ofPred_eq,
      Prod.map_fst, Prod.map_snd, g, hzero, hlt]
  change (inactive.prod (Measure.pi fun _ : ι ↦ inactive))
    (reverseSuccessorPairEvent y x v) = _
  rw [← h.map_eq, Measure.map_apply h.measurable
    (measurableSet_reverseSuccessorPairEvent y x v), he]
  simpa only [rowNonblockingLaw_zero_eq_unitScorePairLaw] using
    scoreSuccessorPairEvent_mass (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hx hv
private def reverseSuccessorColumnEvent [DecidableEq ι] (y : ℝ) (v : ι → ℝ) (i : ι) :
    Set (ι → ℝ × ℝ) :=
  (fun z : ι → ℝ × ℝ ↦ (z i, fun j : {j : ι // j ≠ i} ↦ z j.val)) ⁻¹'
    reverseSuccessorPairEvent y (v i) (fun j : {j : ι // j ≠ i} ↦ v j.val)
theorem measurableSet_reverseSuccessorColumnEvent [Fintype ι] [DecidableEq ι]
    (y : ℝ) (v : ι → ℝ) (i : ι) : MeasurableSet (reverseSuccessorColumnEvent y v i) :=
  (measurableSet_reverseSuccessorPairEvent y (v i) (fun j : {j : ι // j ≠ i} ↦ v j.val)).preimage
    ((measurable_pi_apply i).prodMk (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.val))
theorem reverseSuccessorColumnEvent_mass [Fintype ι] [DecidableEq ι] {y : ℝ} {v : ι → ℝ}
    (i : ι) (hy0 : 0 ≤ y) (hy1 : y < 1) (hv : ∀ j, v j ∈ Icc 0 1) :
    (Measure.pi fun _ : ι ↦ unitScoreLaw.prod (inactiveFemaleScoreLaw y))
      (reverseSuccessorColumnEvent y v i) = z0 (v i * scoreRowMass z1 (fun j : {j : ι // j ≠ i} ↦ v j.val) 0 1) := by
  let := inactiveFemaleScoreLaw_isProbabilityMeasure hy0 hy1
  let ν := unitScoreLaw.prod (inactiveFemaleScoreLaw y)
  have h := measurePreserving_rowTargetAndCompetitors (fun _ : ι ↦ ν) i
  rw [reverseSuccessorColumnEvent, ← Measure.map_apply h.measurable
    (measurableSet_reverseSuccessorPairEvent y _ _), h.map_eq]
  exact reverseSuccessorPairEvent_mass hy0 hy1 (hv i) fun j ↦ hv j.val
theorem reverseSuccessorColumnEvent_mass_le [Fintype ι] [DecidableEq ι] {y X a : ℝ}
    {v : ι → ℝ} (i : ι) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hv : ∀ j, v j ∈ Icc 0 1) (hX : 0 < X) (ha : 0 < a)
    (hcomp : X / a ≤ ∑ j : {j : ι // j ≠ i}, v j.val) :
    (Measure.pi fun _ : ι ↦ unitScoreLaw.prod (inactiveFemaleScoreLaw y))
      (reverseSuccessorColumnEvent y v i) ≤ z0 a * z0 (v i / X) := by
  let S := ∑ j : {j : ι // j ≠ i}, v j.val
  have hS : 0 < S := (div_pos hX ha).trans_le hcomp
  rw [reverseSuccessorColumnEvent_mass i hy0 hy1 hv, ← z8 ha.le]
  apply z5
  have hrow : scoreRowMass z1 (fun j : {j : ι // j ≠ i} ↦ v j.val) 0 1 ≤ 1 / S := by
    simpa only [mul_zero, neg_zero, Real.exp_zero] using
      (scoreRowMass_le_exp_tail (J := z1) (y := fun j : {j : ι // j ≠ i} ↦ v j.val)
        (fun j _ ↦ (hv j.val).1) (fun j _ ↦ (hv j.val).2) hS le_rfl
        (a := 0) (b := 1) le_rfl zero_le_one le_rfl)
  calc
    _ ≤ v i * (1 / S) := mul_le_mul_of_nonneg_left hrow (hv i).1
    _ = v i / S := by ring
    _ ≤ v i / (X / a) := div_le_div_of_nonneg_left (hv i).1 (div_pos hX ha) hcomp
    _ = _ := by rw [div_div_eq_mul_div]; ring
end AbunLP
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbunLP
variable {ι : Type*}
private theorem integrableOn_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t * z6 (-(a * t))) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ ↦ t * z6 (-t)) (Ioi 0) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, qr, mul_comm] using
      (Real.GammaIntegral_convergent (s := 2) (by norm_num))
  have hscaled : IntegrableOn (fun t : ℝ ↦ (a * t) * z6 (-(a * t))) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff _ 0 ha).mpr (by simpa only [mul_zero] using h)
  unfold IntegrableOn
  simpa only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] using hscaled.const_mul a⁻¹
theorem scoreRowIncrement_le {J : Finset ι} {v : ι → ℝ}
    (hv : ∀ j ∈ J, v j ∈ Icc 0 1) (ha : 0 < ∑ j ∈ J, v j) :
    (∫ t in (0 : ℝ)..1, t * scoreRowKernel J v t) ≤ 1 / (∑ j ∈ J, v j) ^ 2 := by
  let a := ∑ j ∈ J, v j
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, t * z6 (-(a * t)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_id.mul (continuous_scoreRowKernel J v)).intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ ht.1
      simpa only [a, neg_mul] using scoreRowKernel_le_exp
        (fun j hj ↦ (hv j hj).1) (fun j hj ↦ (hv j hj).2) ht
    _ ≤ ∫ t : ℝ in Ioi 0, t * z6 (-(a * t)) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_set (integrableOn_mul_exp_neg_mul_Ioi ha) ?_
        (xo fun t ht ↦ ht.1)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
        with t ht
      exact mul_nonneg ht.le (x9 _)
    _ = 1 / a ^ 2 := by
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) ha
      have hΓ : Real.Gamma 2 = 1 := by
        simp
      simpa [show (2 : ℝ) - 1 = 1 by norm_num, qr, Real.rpow_two, hΓ,
        div_pow] using h
theorem scoreSuccessorPairEvent_zero_lintegral [Fintype ι] {x : ℝ} {v : ι → ℝ}
    (hx : x ∈ Icc 0 1) (hv : ∀ j, v j ∈ Icc 0 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, (scoreSuccessorPairEvent 0 x v).indicator (fun z ↦ f z.1.1) z
      ∂(unitScorePairLaw.prod (Measure.pi fun _ : ι ↦ unitScorePairLaw))) =
      (∫⁻ t in Ioc (0 : ℝ) 1, f t * z0 (scoreRowKernel z1 v t)) * z0 x := by
  let T : Set (ℝ × ℝ) := Ioi 0 ×ˢ Iio x
  let Q := Measure.pi fun _ : ι ↦ unitScorePairLaw
  let E := scoreSuccessorPairEvent 0 x v
  let G : ℝ → ℝ≥0∞ := fun t ↦ f t * z0 (scoreRowKernel z1 v t)
  have hT : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Iio
  have hE : MeasurableSet E := measurableSet_scoreSuccessorPairEvent _ _ _
  have hG : Measurable G := hf.mul (continuous_scoreRowKernel _ _).measurable.ennreal_ofReal
  have hsupp : ∀ᵐ uv ∂unitScorePairLaw, uv ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    unfold unitScorePairLaw unitScoreLaw
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  change (∫⁻ z, E.indicator (fun z ↦ f z.1.1) z ∂(unitScorePairLaw.prod Q)) = _
  rw [lintegral_prod (E.indicator (fun z ↦ f z.1.1))
    ((hf.comp measurable_fst.fst).indicator hE).aemeasurable]
  have hsection :
      (fun uv ↦ ∫⁻ z, E.indicator (fun z ↦ f z.1.1) (uv, z) ∂ Q) =ᵐ[unitScorePairLaw]
        T.indicator (fun uv ↦ G uv.1) := by
    filter_upwards [hsupp] with uv hu
    simp_rw [← qs (Prod.mk uv), qe,
      lintegral_indicator_const (measurable_prodMk_left hE)]
    by_cases ht : uv ∈ T
    · have hsec : Prod.mk uv ⁻¹' E = Set.pi univ (fun j ↦ (Iio uv.1 ×ˢ Iio (v j))ᶜ) := by
        ext z
        simp only [mem_preimage, E, scoreSuccessorPairEvent, mem_ofPred_eq, mem_pi, mem_univ,
          true_implies, mem_compl_iff, mem_prod, mem_Iio]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ht.1, ht.2, h⟩⟩
      have hK : ∀ j : ι, 0 ≤ 1 - uv.1 * v j := fun j ↦ sub_nonneg.mpr (calc
        uv.1 * v j ≤ 1 * v j := mul_le_mul_of_nonneg_right hu.1.2 (hv j).1
        _ ≤ 1 := by simpa using (hv j).2)
      have hmass (j : ι) :
          unitScorePairLaw (Iio uv.1 ×ˢ Iio (v j))ᶜ = z0 (1 - uv.1 * v j) := by
        rw [measure_compl (measurableSet_Iio.prod measurableSet_Iio) (measure_ne_top _ _),
          measure_univ, unitScorePairLaw, Measure.prod_prod, unitScoreLaw_apply_Iio hu.1,
          unitScoreLaw_apply_Iio (hv j), ← z8 hu.1.1, ← zl,
          ← xa _ (mul_nonneg hu.1.1 (hv j).1)]
      rw [hsec, q0 ht]
      change f uv.1 * (Measure.pi fun _ : ι ↦ unitScorePairLaw) _ =
        f uv.1 * z0 (∏ j, (1 - uv.1 * v j))
      rw [Measure.pi_pi, zy (fun j _ ↦ hK j)]
      simp only [hmass]
    · have hsec : Prod.mk uv ⁻¹' E = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun _ h ↦ ht ⟨h.1, h.2.1⟩
      rw [hsec, measure_empty, mul_zero, xt ht]
  rw [lintegral_congr_ae hsection, lintegral_indicator hT]
  have hleft : unitScoreLaw.restrict (Ioi (0 : ℝ)) = volume.restrict (Ioc 0 1) := by
    rw [unitScoreLaw, Measure.restrict_restrict measurableSet_Ioi]
    congr 1
    ext t
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.le, h.2⟩⟩
  have hrestrict : unitScorePairLaw.restrict T =
      (volume.restrict (Ioc (0 : ℝ) 1)).prod (unitScoreLaw.restrict (Iio x)) := by
    rw [← hleft, unitScorePairLaw]
    exact (Measure.prod_restrict _ _).symm
  rw [hrestrict]
  change (∫⁻ uv : ℝ × ℝ, G uv.1 ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod
    (unitScoreLaw.restrict (Iio x)))) = _
  have hfun : (fun uv : ℝ × ℝ ↦ G uv.1) = (fun uv : ℝ × ℝ ↦ G uv.1 * 1) := by simp
  rw [hfun, lintegral_prod_mul hG.aemeasurable measurable_const.aemeasurable, lintegral_const,
    one_mul, Measure.restrict_apply_univ, unitScoreLaw_apply_Iio hx]
theorem reverseSuccessorPairEvent_increment_lintegral [Fintype ι] {y x : ℝ} {v : ι → ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1) (hx : x ∈ Icc 0 1) (hv : ∀ j, v j ∈ Icc 0 1) :
    (∫⁻ z, (reverseSuccessorPairEvent y x v).indicator
      (fun z ↦ z0 (z.1.2 - y)) z
      ∂((unitScoreLaw.prod (inactiveFemaleScoreLaw y)).prod
        (Measure.pi fun _ : ι ↦ unitScoreLaw.prod (inactiveFemaleScoreLaw y)))) = z0
        ((1 - y) * x * (∫ t in (0 : ℝ)..1, t * scoreRowKernel z1 v t)) := by
  let a := 1 - y
  have ha : 0 < a := sub_pos.mpr hy1
  let g (z : ℝ × ℝ) := (z.2, y + a * z.1)
  let inactive := unitScoreLaw.prod (inactiveFemaleScoreLaw y)
  let := inactiveFemaleScoreLaw_isProbabilityMeasure hy0 hy1
  have hg : MeasurePreserving g unitScorePairLaw inactive :=
    ((MeasurePreserving.id unitScoreLaw).prod
      (measurePreserving_inactiveFemaleScoreLaw hy0 hy1)).comp Measure.measurePreserving_swap
  have hπ : MeasurePreserving (fun z : ι → ℝ × ℝ ↦ fun j ↦ g (z j))
      (Measure.pi fun _ : ι ↦ unitScorePairLaw) (Measure.pi fun _ : ι ↦ inactive) :=
    measurePreserving_pi _ _ fun _ ↦ hg
  let E := reverseSuccessorPairEvent y x v
  let E₀ := scoreSuccessorPairEvent 0 x v
  have hE : MeasurableSet E := by
    unfold E reverseSuccessorPairEvent
    simp only [ofPred_and, ofPred_forall]
    refine (measurableSet_lt measurable_const measurable_fst.snd).inter
      ((measurableSet_lt measurable_fst.fst measurable_const).inter
        (MeasurableSet.iInter fun j ↦ ?_))
    have h : Measurable (fun z : (ℝ × ℝ) × (ι → ℝ × ℝ) ↦ z.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    exact ((measurableSet_lt h.snd measurable_fst.snd).inter
      (measurableSet_lt h.fst measurable_const)).compl
  have hlt (s t : ℝ) : y + a * s < y + a * t ↔ s < t :=
    (add_lt_add_iff_left y).trans (mul_lt_mul_iff_of_pos_left ha)
  have hzero (t : ℝ) : y < y + a * t ↔ 0 < t := by
    simpa only [mul_zero, add_zero] using hlt 0 t
  have he : Prod.map g (fun z : ι → ℝ × ℝ ↦ fun j ↦ g (z j)) ⁻¹' E = E₀ := by
    ext z
    simp only [mem_preimage, E, E₀, reverseSuccessorPairEvent, scoreSuccessorPairEvent,
      mem_ofPred_eq, Prod.map_fst, Prod.map_snd, g, hzero, hlt]
  have hm : Measurable (E.indicator (fun z ↦ z0 (z.1.2 - y))) :=
    (measurable_fst.snd.sub_const _).ennreal_ofReal.indicator hE
  change (∫⁻ z, E.indicator (fun z ↦ z0 (z.1.2 - y)) z
    ∂(inactive.prod (Measure.pi fun _ : ι ↦ inactive))) = _
  rw [← (hg.prod hπ).map_eq, lintegral_map hm (hg.prod hπ).measurable]
  have hfun (z : (ℝ × ℝ) × (ι → ℝ × ℝ)) : z0 ((Prod.map g (fun w : ι → ℝ × ℝ ↦ fun j ↦ g (w j)) z).1.2 - y) = z0 (a * z.1.1) := by
    simp only [Prod.map_fst, g, add_sub_cancel_left]
  simp_rw [← qs, he, qe, hfun]
  change (∫⁻ z, (scoreSuccessorPairEvent 0 x v).indicator
    (fun z ↦ z0 (a * z.1.1)) z
    ∂(unitScorePairLaw.prod (Measure.pi fun _ : ι ↦ unitScorePairLaw))) = _
  rw [scoreSuccessorPairEvent_zero_lintegral hx hv
    ((measurable_const_mul a).ennreal_ofReal)]
  let K := scoreRowKernel z1 v
  have hK {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 ≤ K t := by
    exact j7 fun j _ ↦ sub_nonneg.mpr (calc
      t * v j ≤ 1 * v j := mul_le_mul_of_nonneg_right ht.2 (hv j).1
      _ ≤ 1 := by simpa using (hv j).2)
  have hI :
      (∫⁻ t in Ioc (0 : ℝ) 1, z0 (a * t) * z0 (K t)) = z0 (a * (∫ t in (0 : ℝ)..1, t * K t)) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
        with t ht
      rw [← mul_assoc, z8 (mul_nonneg ha.le ht.1.le)]
    · exact (Continuous.intervalIntegrable
        (show Continuous (fun t : ℝ ↦ a * (t * K t)) by
          exact continuous_const.mul (continuous_id.mul (continuous_scoreRowKernel _ _)))
        0 1).1
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
        with t ht
      exact mul_nonneg ha.le (mul_nonneg ht.1.le (hK ht))
  rw [hI, mul_comm _ (z0 x), ← z8 hx.1]
  congr 1
  change x * (a * _) = a * x * _
  ring
theorem reverseSuccessorPairEvent_increment_le [Fintype ι] {y x : ℝ} {v : ι → ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < 1) (hx : x ∈ Icc 0 1) (hv : ∀ j, v j ∈ Icc 0 1)
    (hsum : 0 < ∑ j, v j) :
    (∫⁻ z, (reverseSuccessorPairEvent y x v).indicator
      (fun z ↦ z0 (z.1.2 - y)) z
      ∂((unitScoreLaw.prod (inactiveFemaleScoreLaw y)).prod
        (Measure.pi fun _ : ι ↦ unitScoreLaw.prod (inactiveFemaleScoreLaw y)))) ≤ z0 ((1 - y) * x / (∑ j, v j) ^ 2) := by
  rw [reverseSuccessorPairEvent_increment_lintegral hy0 hy1 hx hv, ← mul_one_div]
  exact z5 (mul_le_mul_of_nonneg_left
    (scoreRowIncrement_le (fun j _ ↦ hv j) hsum) (mul_nonneg (sub_nonneg.mpr hy1.le) hx.1))
end AbunLP
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbunLP
theorem unitScoreLaw_Ioo_le (a b : ℝ) :
    unitScoreLaw (Ioo a b) ≤ z0 (b - a) := by
  exact (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Icc 0 1) (Ioo a b)).trans_eq jl
theorem inactiveFemaleScoreLaw_Ioo_le {y : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) (b : ℝ) :
    inactiveFemaleScoreLaw y (Ioo y b) ≤ z0 ((b - y) / (1 - y)) := by
  rw [inactiveFemaleScoreLaw, Measure.smul_apply, smul_eq_mul,
    unitScoreLaw_Ici_of_mem_Icc ⟨hy₀, hy₁.le⟩, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (fun _ hz ↦ hz.1.le), zs (sub_pos.mpr hy₁),
    div_eq_mul_inv, mul_comm (z0 (b - y))]
  exact mul_le_mul_right (unitScoreLaw_Ioo_le y b) _
private def reverseCompatibilityRectangle (x y dx dy : ℝ) : Set (ℝ × ℝ) :=
  Ioo x (x + dx) ×ˢ Ioo y (y + dy)
theorem inactiveCell_compatibilityRectangle_mass_le {x y dx dy : ℝ}
    (hy₀ : 0 ≤ y) (hy₁ : y < 1) :
    (unitScoreLaw.prod (inactiveFemaleScoreLaw y)) (reverseCompatibilityRectangle x y dx dy) ≤ z0 (dx / (1 - y)) * z0 dy := by
  let := inactiveFemaleScoreLaw_isProbabilityMeasure hy₀ hy₁
  unfold reverseCompatibilityRectangle
  rw [Measure.prod_prod]
  refine (mul_le_mul' (unitScoreLaw_Ioo_le x (x + dx))
    (inactiveFemaleScoreLaw_Ioo_le hy₀ hy₁ (y + dy))).trans_eq ?_
  rw [add_sub_cancel_left, add_sub_cancel_left, zs (sub_pos.mpr hy₁), zs (sub_pos.mpr hy₁)]
  simp only [div_eq_mul_inv]
  ac_rfl
theorem inactiveCell_compatibilityRectangle_prod_mass_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {E : Set Ω} (hE : MeasurableSet E) {dy : Ω → ℝ} (hdy : Measurable dy)
    {x y dx : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) :
    (μ.prod (unitScoreLaw.prod (inactiveFemaleScoreLaw y)))
      {z | z.1 ∈ E ∧ z.2 ∈ reverseCompatibilityRectangle x y dx (dy z.1)} ≤ z0 (dx / (1 - y)) * ∫⁻ t in E, z0 (dy t) ∂μ := by
  let := inactiveFemaleScoreLaw_isProbabilityMeasure hy₀ hy₁
  let ν := unitScoreLaw.prod (inactiveFemaleScoreLaw y)
  let S : Set (Ω × (ℝ × ℝ)) :=
    {z | z.1 ∈ E ∧ z.2 ∈ reverseCompatibilityRectangle x y dx (dy z.1)}
  have hS : MeasurableSet S := by
    change MeasurableSet ((Prod.fst ⁻¹' E) ∩
      {z : Ω × (ℝ × ℝ) | z.2 ∈ reverseCompatibilityRectangle x y dx (dy z.1)})
    refine (hE.preimage measurable_fst).inter ?_
    change MeasurableSet ((fun z : Ω × (ℝ × ℝ) ↦ z.2.1) ⁻¹' Ioo x (x + dx) ∩
      ({z | y < z.2.2} ∩ {z | z.2.2 < y + dy z.1}))
    exact (measurableSet_Ioo.preimage measurable_snd.fst).inter
      ((measurableSet_lt measurable_const measurable_snd.snd).inter
        (measurableSet_lt measurable_snd.snd (measurable_const.add (hdy.comp measurable_fst))))
  change (μ.prod ν) S ≤ _
  rw [Measure.prod_apply hS, ← lintegral_const_mul _ hdy.ennreal_ofReal, ← lintegral_indicator hE]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ E
  · have hsec : Prod.mk t ⁻¹' S = reverseCompatibilityRectangle x y dx (dy t) := by
      ext z
      simp [S, ht]
    rw [hsec, indicator_of_mem ht]
    exact inactiveCell_compatibilityRectangle_mass_le hy₀ hy₁
  · have hsec : Prod.mk t ⁻¹' S = ∅ := by
      ext z
      simp [S, ht]
    simp [hsec]
theorem inactiveCell_compatibilityRectangle_prod_mass_le_of_increment_bound {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {E : Set Ω} (hE : MeasurableSet E) {dy : Ω → ℝ}
    (hdy : Measurable dy) {x y dx K : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) (hdx : 0 ≤ dx)
    (hK : (∫⁻ t in E, z0 (dy t) ∂μ) ≤ z0 ((1 - y) * K)) :
    (μ.prod (unitScoreLaw.prod (inactiveFemaleScoreLaw y)))
      {z | z.1 ∈ E ∧ z.2 ∈ reverseCompatibilityRectangle x y dx (dy z.1)} ≤ z0 (dx * K) := by
  refine (inactiveCell_compatibilityRectangle_prod_mass_le μ hE hdy hy₀ hy₁).trans ?_
  refine (mul_le_mul_right hK _).trans_eq ?_
  rw [← z8 (div_nonneg hdx (sub_nonneg.mpr hy₁.le)), ← mul_assoc,
    div_mul_cancel₀ dx (sub_ne_zero.mpr hy₁.ne')]
theorem inactiveCell_reverseSuccessorCrossBlocker_mass_le {ι : Type*} [Fintype ι]
    {y x target dx : ℝ} {v : ι → ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) (hdx : 0 ≤ dx)
    (htarget : target ∈ Icc 0 1) (hv : ∀ j, v j ∈ Icc 0 1) (hS : 0 < ∑ j, v j) :
    let ν := unitScoreLaw.prod (inactiveFemaleScoreLaw y)
    let μ := ν.prod (Measure.pi fun _ : ι ↦ ν)
    (μ.prod ν) {z | z.1 ∈ reverseSuccessorPairEvent y target v ∧
      z.2 ∈ reverseCompatibilityRectangle x y dx (z.1.1.2 - y)} ≤ z0 (dx * (target / (∑ j, v j) ^ 2)) := by
  dsimp only
  have hE := measurableSet_reverseSuccessorPairEvent y target v
  refine inactiveCell_compatibilityRectangle_prod_mass_le_of_increment_bound _
    hE (measurable_fst.snd.sub_const y) hy₀ hy₁ hdx ?_
  simpa only [lintegral_indicator hE, mul_div_assoc] using
    reverseSuccessorPairEvent_increment_le hy₀ hy₁ htarget hv hS
end AbunLP
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbunLP
private def reverseRelaxedColumnCrossBlockerEvent {ι : Type*} [DecidableEq ι]
    (keep : ι → Prop) (target : {i // keep i}) (crossed : {i // ¬ keep i})
    (v : ι → ℝ) (x y dx : ℝ) : Set (ι → ℝ × ℝ) :=
  {z | (fun i : {i // keep i} ↦ z i.val) ∈
      reverseSuccessorColumnEvent y (fun i ↦ v i.val) target ∧
    z crossed.val ∈ reverseCompatibilityRectangle x y dx ((z target.val).2 - y)}
theorem reverseRelaxedColumnCrossBlocker_mass_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (keep : ι → Prop) [DecidablePred keep] (target : {i // keep i}) (crossed : {i // ¬ keep i})
    {v : ι → ℝ} {x y dx : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1) (hdx : 0 ≤ dx)
    (hv : ∀ i, v i ∈ Icc 0 1)
    (hS : 0 < ∑ j : {j : {i // keep i} // j ≠ target}, v j.val.val) :
    (Measure.pi fun _ : ι ↦ unitScoreLaw.prod (inactiveFemaleScoreLaw y))
      (reverseRelaxedColumnCrossBlockerEvent keep target crossed v x y dx) ≤ z0 (dx * (v target.val /
        (∑ j : {j : {i // keep i} // j ≠ target}, v j.val.val) ^ 2)) := by
  let := inactiveFemaleScoreLaw_isProbabilityMeasure hy₀ hy₁
  let ν := unitScoreLaw.prod (inactiveFemaleScoreLaw y)
  let p := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ ν) keep
  let ht := measurePreserving_rowTargetAndCompetitors (fun _ : {i // keep i} ↦ ν) target
  let hc := measurePreserving_eval (fun _ : {i // ¬ keep i} ↦ ν) crossed
  let hm := (ht.prod hc).comp p
  let J := {j : {i // keep i} // j ≠ target}
  let E : Set (((ℝ × ℝ) × (J → ℝ × ℝ)) × (ℝ × ℝ)) :=
    {z | z.1 ∈ reverseSuccessorPairEvent y (v target.val) (fun j ↦ v j.val.val) ∧
      z.2 ∈ reverseCompatibilityRectangle x y dx (z.1.1.2 - y)}
  have hE : MeasurableSet E := by
    change MeasurableSet ((Prod.fst ⁻¹' reverseSuccessorPairEvent y (v target.val)
      (fun j : J ↦ v j.val.val)) ∩
      {z : ((ℝ × ℝ) × (J → ℝ × ℝ)) × (ℝ × ℝ) |
        z.2 ∈ reverseCompatibilityRectangle x y dx (z.1.1.2 - y)})
    refine ((measurableSet_reverseSuccessorPairEvent _ _ _).preimage measurable_fst).inter ?_
    change MeasurableSet ((fun z : ((ℝ × ℝ) × (J → ℝ × ℝ)) × (ℝ × ℝ) ↦ z.2.1) ⁻¹'
      Ioo x (x + dx) ∩ ({z | y < z.2.2} ∩ {z | z.2.2 < y + (z.1.1.2 - y)}))
    exact (measurableSet_Ioo.preimage measurable_snd.fst).inter
      ((measurableSet_lt measurable_const measurable_snd.snd).inter
        (measurableSet_lt measurable_snd.snd
          (measurable_const.add (measurable_fst.fst.snd.sub_const y))))
  change (Measure.pi fun _ : ι ↦ ν)
    ((fun z : ι → ℝ × ℝ ↦ ((z target.val, fun j : J ↦ z j.val.val), z crossed.val)) ⁻¹' E) ≤ _
  exact (hm.measure_preimage hE.nullMeasurableSet).trans_le
    (inactiveCell_reverseSuccessorCrossBlocker_mass_le hy₀ hy₁ hdx
      (hv target.val) (fun j : J ↦ hv j.val.val) hS)
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
theorem exists_reverseSuccessorColumnEvent_of_isSuccessor {n : ℕ}
    (μ : Matching n) (x : ScoreProfile n) (flag : OffDiagonalCellIndex n → Bool)
    (hs : IsScoreStable x μ) (ht : ∀ r, z4 (x r))
    (hmask : (splitScorePairs μ x).2 ∈ forwardScoreMaskEvent (splitScorePairs μ x).1 flag)
    (i j : Fin n) (hji : j ≠ i)
    (hj : IsSuccessor (swapProfile (profileOfScores x)) μ.symm (μ i) j) :
    ∃ q : ForwardInactiveColumnIndex flag i, q.val.val.val.1 = j ∧
      (forwardInactiveColumnsEquiv flag (fun q ↦ (splitScorePairs μ x).2 q.val)) i ∈
        reverseSuccessorColumnEvent (diagonalPairAt (splitScorePairs μ x).1 i).2
          (fun k ↦ (diagonalPairAt (splitScorePairs μ x).1 k.val.val.val.1).1) q := by
  let d := (splitScorePairs μ x).1
  let z := (splitScorePairs μ x).2
  let a : OffDiagonalCellIndex n := ⟨(j, i), hji⟩
  have hmale (m : Fin n) (w w' : Fin n) :
      (profileOfScores x).manRank m w < (profileOfScores x).manRank m w' ↔
        x (.inl m) w < x (.inl m) w' := rankPermutation_lt_iff (ht (.inl m)) w w'
  have hfemale (m m' : Fin n) :
      (profileOfScores x).womanRank (μ i) m < (profileOfScores x).womanRank (μ i) m' ↔
        x (.inr (μ i)) m < x (.inr (μ i)) m' := rankPermutation_lt_iff (ht (.inr (μ i))) m m'
  have hmalej : x (.inl j) (μ i) < x (.inl j) (μ j) :=
    (hmale _ _ _).mp (by simpa only [swapProfile, Equiv.symm_symm] using (IsSuccessor.eligible hj).2)
  have hfemalej : x (.inr (μ i)) i < x (.inr (μ i)) j :=
    (hfemale _ _).mp (by simpa only [swapProfile, Equiv.symm_apply_apply] using (IsSuccessor.eligible hj).1)
  have ha : flag a ≠ true := by
    intro h
    have hh := mem_pi.mp hmask a (mem_univ _)
    change z a ∈ forwardScoreCellFlagEvent (diagonalPairAt d j).1
      (diagonalPairAt d i).2 (flag a) at hh
    dsimp only [z, d] at hh
    rw [h, forwardScoreCellFlagEvent, if_pos rfl, forwardEligibleScoreCell,
      splitScorePairs_offDiagonal_apply, diagonalPairAt_splitScorePairs] at hh
    exact hmalej.not_gt (mem_prod.mp hh).1
  let q : ForwardInactiveColumnIndex flag i := ⟨⟨a, ha⟩, rfl⟩
  let col := (forwardInactiveColumnsEquiv flag (fun k ↦ z k.val)) i
  have hcell (k : ForwardInactiveColumnIndex flag i) :
      col k = (x (.inl k.val.val.val.1) (μ i), x (.inr (μ i)) k.val.val.val.1) := by
    change (splitScorePairs μ x).2 k.val.val = _
    rw [splitScorePairs_offDiagonal_apply, k.property]
  refine ⟨q, rfl, ?_⟩
  change col ∈ reverseSuccessorColumnEvent (diagonalPairAt d i).2
    (fun k ↦ (diagonalPairAt d k.val.val.val.1).1) q
  change (diagonalPairAt d i).2 < (col q).2 ∧
    (col q).1 < (diagonalPairAt d j).1 ∧
    ∀ k : {k : ForwardInactiveColumnIndex flag i // k ≠ q},
      ¬ ((col k.val).2 < (col q).2 ∧
        (col k.val).1 < (diagonalPairAt d k.val.val.val.val.1).1)
  simp only [hcell, d, diagonalPairAt_splitScorePairs, q, a]
  refine ⟨hfemalej, hmalej, fun k h ↦ ?_⟩
  let m := k.val.val.val.val.1
  have hne : m ≠ i := fun hm ↦ k.val.val.val.property (hm.trans k.val.property.symm)
  have hbetter : x (.inl m) (μ i) < x (.inl m) (μ m) := h.2
  have hnotbetter : ¬ x (.inr (μ i)) m < x (.inr (μ i)) i :=
    fun hh ↦ hs m (μ i) ⟨μ.injective.ne hne, hbetter,
      by simpa only [Equiv.symm_apply_apply] using hh⟩
  have hww : x (.inr (μ i)) i < x (.inr (μ i)) m :=
    lt_of_le_of_ne (le_of_not_gt hnotbetter) ((ht (.inr (μ i))).ne hne.symm)
  have hel : IsEligibleSuccessor (swapProfile (profileOfScores x)) μ.symm (μ i) m := by
    simpa only [IsEligibleSuccessor, swapProfile, Equiv.symm_apply_apply, Equiv.symm_symm] using
      And.intro ((hfemale _ _).mpr hww) ((hmale _ _ _).mpr hbetter)
  exact (not_lt_of_ge ((IsSuccessor.min_rank hj) m hel)) ((hfemale _ _).mpr h.1)
private def forwardInactiveReverseArcEvent {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (i j : Fin n) :
    Set (ForwardInactiveColumnIndex flag i → ℝ × ℝ) :=
  ⋃ q : {q : ForwardInactiveColumnIndex flag i // q.val.val.val.1 = j},
    reverseSuccessorColumnEvent (diagonalPairAt d i).2
      (fun k ↦ (diagonalPairAt d k.val.val.val.1).1) q.val
theorem measurableSet_forwardInactiveReverseArcEvent {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (i j : Fin n) :
    MeasurableSet (forwardInactiveReverseArcEvent d flag i j) :=
  MeasurableSet.iUnion fun q ↦ measurableSet_reverseSuccessorColumnEvent _ _ q.val
theorem isSuccessor_swapProfile_iff_forwardInactiveReverseArcEvent {n : ℕ}
    (μ : Matching n) (x : ScoreProfile n) (flag : OffDiagonalCellIndex n → Bool)
    (hs : IsScoreStable x μ) (ht : ∀ r, z4 (x r))
    (hmask : (splitScorePairs μ x).2 ∈ forwardScoreMaskEvent (splitScorePairs μ x).1 flag)
    (i j : Fin n) (hji : j ≠ i) :
    IsSuccessor (swapProfile (profileOfScores x)) μ.symm (μ i) j ↔
      (forwardInactiveColumnsEquiv flag (fun q ↦ (splitScorePairs μ x).2 q.val)) i ∈
        forwardInactiveReverseArcEvent (splitScorePairs μ x).1 flag i j := by
  constructor
  · intro hj
    obtain ⟨q, hq, htest⟩ := exists_reverseSuccessorColumnEvent_of_isSuccessor
      μ x flag hs ht hmask i j hji hj
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, htest⟩
  · intro h
    obtain ⟨q, hq⟩ := mem_iUnion.mp h
    let d := (splitScorePairs μ x).1
    let z := (splitScorePairs μ x).2
    let col := (forwardInactiveColumnsEquiv flag (fun k ↦ z k.val)) i
    have hcell (k : ForwardInactiveColumnIndex flag i) :
        col k = (x (.inl k.val.val.val.1) (μ i), x (.inr (μ i)) k.val.val.val.1) := by
      change (splitScorePairs μ x).2 k.val.val = _
      rw [splitScorePairs_offDiagonal_apply, k.property]
    change (diagonalPairAt d i).2 < (col q.val).2 ∧
      (col q.val).1 < (diagonalPairAt d q.val.val.val.val.1).1 ∧
      ∀ k : {k : ForwardInactiveColumnIndex flag i // k ≠ q.val},
        ¬ ((col k.val).2 < (col q.val).2 ∧
          (col k.val).1 < (diagonalPairAt d k.val.val.val.val.1).1) at hq
    simp only [hcell, d, diagonalPairAt_splitScorePairs, q.property] at hq
    have hf (a b : Fin n) : (profileOfScores x).womanRank (μ i) a <
        (profileOfScores x).womanRank (μ i) b ↔ x (.inr (μ i)) a < x (.inr (μ i)) b :=
      rankPermutation_lt_iff (ht (.inr (μ i))) a b
    have hm (a : Fin n) : (profileOfScores x).manRank a (μ i) <
        (profileOfScores x).manRank a (μ a) ↔ x (.inl a) (μ i) < x (.inl a) (μ a) :=
      rankPermutation_lt_iff (ht (.inl a)) _ _
    refine (IsSuccessor.mk (?_) (?_))
    · simpa only [IsEligibleSuccessor, swapProfile, Equiv.symm_symm, Equiv.symm_apply_apply] using
        And.intro ((hf i j).mpr hq.1) ((hm j).mpr hq.2.1)
    · intro m hel
      change (profileOfScores x).womanRank (μ i) j ≤ (profileOfScores x).womanRank (μ i) m
      apply le_of_not_gt
      intro hlt
      have hsmall := (hf m j).mp hlt
      have hmale : x (.inl m) (μ i) < x (.inl m) (μ m) :=
        (hm m).mp (by simpa only [swapProfile, Equiv.symm_symm] using hel.2)
      have hmi : m ≠ i := fun e ↦ (lt_irrefl _ (e ▸ hmale))
      let a : OffDiagonalCellIndex n := ⟨(m, i), hmi⟩
      have ha : flag a ≠ true := by
        intro he
        have hh := mem_pi.mp hmask a (mem_univ _)
        change (splitScorePairs μ x).2 a ∈ forwardScoreCellFlagEvent
          (diagonalPairAt (splitScorePairs μ x).1 m).1
          (diagonalPairAt (splitScorePairs μ x).1 i).2 (flag a) at hh
        rw [he, forwardScoreCellFlagEvent, if_pos rfl, forwardEligibleScoreCell,
          splitScorePairs_offDiagonal_apply, diagonalPairAt_splitScorePairs] at hh
        exact hmale.not_gt (mem_prod.mp hh).1
      let k : ForwardInactiveColumnIndex flag i := ⟨⟨a, ha⟩, rfl⟩
      have hk : k ≠ q.val := fun he ↦ hsmall.ne
        (congrArg (fun b : ForwardInactiveColumnIndex flag i ↦
          x (.inr (μ i)) b.val.val.val.1) he |>.trans (congrArg (x (.inr (μ i))) q.property))
      exact hq.2.2 ⟨k, hk⟩ ⟨hsmall, hmale⟩
theorem normalizedForwardInactiveColumnLaw_reverseArc_le {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (i j : Fin n) {X a : ℝ}
    (hy0 : 0 ≤ (diagonalPairAt d i).2) (hy1 : (diagonalPairAt d i).2 < 1)
    (hx : ∀ k, (diagonalPairAt d k).1 ∈ Icc 0 1) (hX : 0 < X) (ha : 0 < a)
    (hcomp : ∀ q : ForwardInactiveColumnIndex flag i, q.val.val.val.1 = j →
      X / a ≤ ∑ k : {k : ForwardInactiveColumnIndex flag i // k ≠ q},
        (diagonalPairAt d k.val.val.val.val.1).1) :
    normalizedForwardInactiveColumnLaw d flag i (forwardInactiveReverseArcEvent d flag i j) ≤ z0 a * z0 ((diagonalPairAt d j).1 / X) := by
  by_cases h : ∃ q : ForwardInactiveColumnIndex flag i, q.val.val.val.1 = j
  · obtain ⟨q, hq⟩ := h
    have he : forwardInactiveReverseArcEvent d flag i j =
        reverseSuccessorColumnEvent (diagonalPairAt d i).2
          (fun k ↦ (diagonalPairAt d k.val.val.val.1).1) q := by
      ext z
      change (z ∈ ⋃ q' : {q' : ForwardInactiveColumnIndex flag i // q'.val.val.val.1 = j},
        reverseSuccessorColumnEvent (diagonalPairAt d i).2
          (fun k ↦ (diagonalPairAt d k.val.val.val.1).1) q'.val) ↔ _
      rw [mem_iUnion]
      refine ⟨?_, fun hz ↦ ⟨⟨q, hq⟩, hz⟩⟩
      rintro ⟨q', hz⟩
      have hq' : q'.val = q := Subtype.ext (Subtype.ext (Subtype.ext
        (Prod.ext (q'.property.trans hq.symm) (q'.val.property.trans q.property.symm))))
      simpa only [hq'] using hz
    rw [he, ← hq]
    exact reverseSuccessorColumnEvent_mass_le q hy0 hy1 (fun k ↦ hx k.val.val.val.1)
      hX ha (hcomp q hq)
  · have he : forwardInactiveReverseArcEvent d flag i j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨q, _⟩ := mem_iUnion.mp hz
      exact h ⟨q.val, q.property⟩
    simp only [he, measure_empty, zero_le]
end AbunLP
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbunLP
private abbrev forwardInactiveColumnMan {n : ℕ} {flag : OffDiagonalCellIndex n → Bool}
    {i : Fin n} (q : ForwardInactiveColumnIndex flag i) : Fin n :=
  q.val.val.val.1
theorem forwardInactiveColumnMan_injective {n : ℕ} (flag : OffDiagonalCellIndex n → Bool)
    (i : Fin n) : z4 (forwardInactiveColumnMan (flag := flag) (i := i)) := by
  intro q t h
  exact Subtype.ext (Subtype.ext (Subtype.ext
    (Prod.ext h (q.property.trans t.property.symm))))
private abbrev ForwardKeptColumnIndex {n : ℕ} (flag : OffDiagonalCellIndex n → Bool)
    (P : Finset (Fin n)) (i : Fin n) :=
  {q : ForwardInactiveColumnIndex flag i // forwardInactiveColumnMan q ∉ P}
private abbrev ForwardOmittedColumnIndex {n : ℕ} (flag : OffDiagonalCellIndex n → Bool)
    (P : Finset (Fin n)) (i : Fin n) :=
  {q : ForwardInactiveColumnIndex flag i // ¬ (forwardInactiveColumnMan q ∉ P)}
private abbrev forwardInactiveColumnThreshold {n : ℕ} (d : DiagonalScorePairs n)
    {flag : OffDiagonalCellIndex n → Bool} {i : Fin n}
    (q : ForwardInactiveColumnIndex flag i) : ℝ :=
  (diagonalPairAt d (forwardInactiveColumnMan q)).1
private noncomputable def forwardKeptCompetitorMass {n : ℕ} (d : DiagonalScorePairs n)
    {flag : OffDiagonalCellIndex n → Bool} {P : Finset (Fin n)} {i : Fin n}
    (t : ForwardKeptColumnIndex flag P i) : ℝ :=
  ∑ q : {q : ForwardKeptColumnIndex flag P i // q ≠ t},
    forwardInactiveColumnThreshold d q.val.val
private def forwardInactiveRelaxedReverseArcEvent {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (P : Finset (Fin n)) (i j : Fin n) :
    Set (ForwardInactiveColumnIndex flag i → ℝ × ℝ) :=
  ⋃ t : {t : ForwardKeptColumnIndex flag P i // forwardInactiveColumnMan t.val = j},
    (fun z : ForwardInactiveColumnIndex flag i → ℝ × ℝ ↦
      fun q : ForwardKeptColumnIndex flag P i ↦ z q.val) ⁻¹'
    reverseSuccessorColumnEvent (diagonalPairAt d i).2
      (fun q : ForwardKeptColumnIndex flag P i ↦ forwardInactiveColumnThreshold d q.val) t.val
private def forwardInactiveRelaxedCrossEvent {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (P : Finset (Fin n)) (i j m : Fin n)
    (dx : ℝ) : Set (ForwardInactiveColumnIndex flag i → ℝ × ℝ) :=
  ⋃ t : {t : ForwardKeptColumnIndex flag P i // forwardInactiveColumnMan t.val = j},
    ⋃ c : {c : ForwardOmittedColumnIndex flag P i // forwardInactiveColumnMan c.val = m},
      reverseRelaxedColumnCrossBlockerEvent (fun q ↦ forwardInactiveColumnMan q ∉ P)
        t.val c.val (forwardInactiveColumnThreshold d) (diagonalPairAt d m).1
        (diagonalPairAt d i).2 dx
private theorem reverseSuccessorColumnEvent_restrict {ι : Type*} [DecidableEq ι]
    {keep : ι → Prop} {y : ℝ} {v : ι → ℝ} (t : {q // keep q}) {z : ι → ℝ × ℝ}
    (h : z ∈ reverseSuccessorColumnEvent y v t.val) :
    (fun q : {q // keep q} ↦ z q.val) ∈
      reverseSuccessorColumnEvent y (fun q : {q // keep q} ↦ v q.val) t :=
  ⟨h.1, h.2.1, fun q ↦ h.2.2 ⟨q.val.val, fun he ↦ q.property (Subtype.ext he)⟩⟩
theorem forwardInactiveReverseArcEvent_subset_relaxed {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (P : Finset (Fin n)) (i j : Fin n) (hj : j ∉ P) :
    forwardInactiveReverseArcEvent d flag i j ⊆
      forwardInactiveRelaxedReverseArcEvent d flag P i j := by
  intro z hz
  obtain ⟨q, hq⟩ := mem_iUnion.mp hz
  let t : ForwardKeptColumnIndex flag P i := ⟨q.val, by
    rwa [show forwardInactiveColumnMan q.val = j from q.property]⟩
  exact mem_iUnion.mpr ⟨⟨t, q.property⟩, reverseSuccessorColumnEvent_restrict t hq⟩
theorem mem_forwardInactiveRelaxedCrossEvent_of_reverseArc {n : ℕ}
    {d : DiagonalScorePairs n} {flag : OffDiagonalCellIndex n → Bool}
    {P : Finset (Fin n)} {i j m : Fin n} {dx : ℝ}
    {z : ForwardInactiveColumnIndex flag i → ℝ × ℝ}
    (t c : ForwardInactiveColumnIndex flag i)
    (ht : forwardInactiveColumnMan t = j) (hc : forwardInactiveColumnMan c = m)
    (hj : j ∉ P) (hm : m ∈ P)
    (harc : z ∈ reverseSuccessorColumnEvent (diagonalPairAt d i).2
      (forwardInactiveColumnThreshold d) t)
    (hrect : z c ∈ reverseCompatibilityRectangle (diagonalPairAt d m).1
      (diagonalPairAt d i).2 dx ((z t).2 - (diagonalPairAt d i).2)) :
    z ∈ forwardInactiveRelaxedCrossEvent d flag P i j m dx := by
  let t' : ForwardKeptColumnIndex flag P i := ⟨t, ht ▸ hj⟩
  let c' : ForwardOmittedColumnIndex flag P i := ⟨c, fun h ↦ h (hc ▸ hm)⟩
  exact mem_iUnion.mpr ⟨⟨t', ht⟩,
    mem_iUnion.mpr ⟨⟨c', hc⟩, reverseSuccessorColumnEvent_restrict t' harc, hrect⟩⟩
theorem measurableSet_forwardInactiveRelaxedReverseArcEvent {n : ℕ}
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (P : Finset (Fin n)) (i j : Fin n) :
    MeasurableSet (forwardInactiveRelaxedReverseArcEvent d flag P i j) :=
  MeasurableSet.iUnion fun t ↦ (measurableSet_reverseSuccessorColumnEvent _ _ t.val).preimage
    (measurable_pi_iff.2 fun q ↦ measurable_pi_apply q.val)
theorem measurableSet_forwardInactiveRelaxedCrossEvent_varying {n : ℕ}
    {Y : Type*} [MeasurableSpace Y]
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (P : Finset (Fin n)) (i j m : Fin n) {dx : Y → ℝ} (hdx : Measurable dx) :
    MeasurableSet {z : Y × (ForwardInactiveColumnIndex flag i → ℝ × ℝ) |
      z.2 ∈ forwardInactiveRelaxedCrossEvent d flag P i j m (dx z.1)} := by
  classical
  let W := Y × (ForwardInactiveColumnIndex flag i → ℝ × ℝ)
  let x := (diagonalPairAt d m).1
  let y := (diagonalPairAt d i).2
  let S (t : {t : ForwardKeptColumnIndex flag P i // forwardInactiveColumnMan t.val = j})
      (c : {c : ForwardOmittedColumnIndex flag P i // forwardInactiveColumnMan c.val = m}) :
      Set W :=
    {z | z.2 ∈ reverseRelaxedColumnCrossBlockerEvent
      (fun q ↦ forwardInactiveColumnMan q ∉ P) t.val c.val
      (forwardInactiveColumnThreshold d) x y (dx z.1)}
  have he : {z : W | z.2 ∈ forwardInactiveRelaxedCrossEvent d flag P i j m (dx z.1)} =
      ⋃ t, ⋃ c, S t c := by
    ext z
    simp only [forwardInactiveRelaxedCrossEvent, mem_ofPred_eq, mem_iUnion, S, x, y]
  rw [he]
  refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun c ↦ ?_
  have hc : Measurable (fun z : W ↦ z.2 c.val.val) :=
    (measurable_pi_apply c.val.val).comp measurable_snd
  have ht : Measurable (fun z : W ↦ z.2 t.val.val) :=
    (measurable_pi_apply t.val.val).comp measurable_snd
  change MeasurableSet
    ((fun z : W ↦ fun q : ForwardKeptColumnIndex flag P i ↦ z.2 q.val) ⁻¹'
      reverseSuccessorColumnEvent y
        (fun q : ForwardKeptColumnIndex flag P i ↦ forwardInactiveColumnThreshold d q.val) t.val ∩
    {z : W | z.2 c.val.val ∈ reverseCompatibilityRectangle x y (dx z.1)
      ((z.2 t.val.val).2 - y)})
  refine ((measurableSet_reverseSuccessorColumnEvent _ _ t.val).preimage
    (measurable_pi_iff.2 fun q ↦ (measurable_pi_apply q.val).comp measurable_snd)).inter ?_
  change MeasurableSet
    ({z : W | x < (z.2 c.val.val).1} ∩
    ({z : W | (z.2 c.val.val).1 < x + dx z.1}) ∩
    ({z : W | y < (z.2 c.val.val).2} ∩
    {z : W | (z.2 c.val.val).2 < y + ((z.2 t.val.val).2 - y)}))
  exact ((measurableSet_lt measurable_const hc.fst).inter
    (measurableSet_lt hc.fst (measurable_const.add (hdx.comp measurable_fst)))).inter
    ((measurableSet_lt measurable_const hc.snd).inter
      (measurableSet_lt hc.snd (measurable_const.add (ht.snd.sub_const y))))
private theorem measure_iUnion_le_of_subsingleton {Ω ι : Type*} [MeasurableSpace Ω]
    [Subsingleton ι] (ν : Measure Ω) (S : ι → Set Ω) (C : ℝ≥0∞)
    (h : ∀ i, ν (S i) ≤ C) : ν (⋃ i, S i) ≤ C := by
  cases isEmpty_or_nonempty ι with
  | inl hi => simp
  | inr hi =>
    obtain ⟨i⟩ := hi
    exact (measure_mono (iUnion_subset fun j ↦ Subsingleton.elim j i ▸ subset_rfl)).trans (h i)
private theorem keptColumn_projection_preserving {n : ℕ}
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool) (P : Finset (Fin n))
    (i : Fin n) (hy0 : 0 ≤ (diagonalPairAt d i).2) (hy1 : (diagonalPairAt d i).2 < 1) :
    MeasurePreserving (fun z : ForwardInactiveColumnIndex flag i → ℝ × ℝ ↦
      fun q : ForwardKeptColumnIndex flag P i ↦ z q.val)
      (normalizedForwardInactiveColumnLaw d flag i)
      (Measure.pi fun _ : ForwardKeptColumnIndex flag P i ↦
        unitScoreLaw.prod (inactiveFemaleScoreLaw (diagonalPairAt d i).2)) := by
  let := inactiveFemaleScoreLaw_isProbabilityMeasure hy0 hy1
  let ν := unitScoreLaw.prod (inactiveFemaleScoreLaw (diagonalPairAt d i).2)
  exact measurePreserving_fst.comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : ForwardInactiveColumnIndex flag i ↦ ν)
      (fun q ↦ forwardInactiveColumnMan q ∉ P))
theorem normalizedForwardInactiveColumnLaw_relaxedReverseArc_le {n : ℕ}
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (P : Finset (Fin n)) (i j : Fin n) {X a : ℝ}
    (hy0 : 0 ≤ (diagonalPairAt d i).2) (hy1 : (diagonalPairAt d i).2 < 1)
    (hx : ∀ k, (diagonalPairAt d k).1 ∈ Icc 0 1) (hX : 0 < X) (ha : 0 < a)
    (hcomp : ∀ t : ForwardKeptColumnIndex flag P i, forwardInactiveColumnMan t.val = j →
      X / a ≤ forwardKeptCompetitorMass d t) :
    normalizedForwardInactiveColumnLaw d flag i
      (forwardInactiveRelaxedReverseArcEvent d flag P i j) ≤ z0 a * z0 ((diagonalPairAt d j).1 / X) := by
  have : Subsingleton {t : ForwardKeptColumnIndex flag P i //
      forwardInactiveColumnMan t.val = j} :=
    ⟨fun t q ↦ Subtype.ext (Subtype.ext
      (forwardInactiveColumnMan_injective flag i (t.property.trans q.property.symm)))⟩
  refine measure_iUnion_le_of_subsingleton _ _ _ fun t ↦ ?_
  rw [(keptColumn_projection_preserving d flag P i hy0 hy1).measure_preimage
    (measurableSet_reverseSuccessorColumnEvent _ _ t.val).nullMeasurableSet]
  have h := reverseSuccessorColumnEvent_mass_le t.val hy0 hy1
    (fun q : ForwardKeptColumnIndex flag P i ↦ hx (forwardInactiveColumnMan q.val))
    hX ha (hcomp t.val t.property)
  simpa only [forwardInactiveColumnThreshold, t.property] using h
theorem normalizedForwardInactiveColumnLaw_relaxedCross_le {n : ℕ}
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (P : Finset (Fin n)) (i j m : Fin n) {X a dx : ℝ}
    (hy0 : 0 ≤ (diagonalPairAt d i).2) (hy1 : (diagonalPairAt d i).2 < 1)
    (hx : ∀ k, (diagonalPairAt d k).1 ∈ Icc 0 1) (hX : 0 < X) (ha : 0 < a) (hdx : 0 ≤ dx)
    (hcomp : ∀ t : ForwardKeptColumnIndex flag P i, forwardInactiveColumnMan t.val = j →
      X / a ≤ forwardKeptCompetitorMass d t) :
    normalizedForwardInactiveColumnLaw d flag i
      (forwardInactiveRelaxedCrossEvent d flag P i j m dx) ≤
      (z0 a * z0 ((diagonalPairAt d j).1 / X)) * z0 (a * dx / X) := by
  have : Subsingleton {t : ForwardKeptColumnIndex flag P i //
      forwardInactiveColumnMan t.val = j} :=
    ⟨fun t q ↦ Subtype.ext (Subtype.ext
      (forwardInactiveColumnMan_injective flag i (t.property.trans q.property.symm)))⟩
  have : Subsingleton {c : ForwardOmittedColumnIndex flag P i //
      forwardInactiveColumnMan c.val = m} :=
    ⟨fun c q ↦ Subtype.ext (Subtype.ext
      (forwardInactiveColumnMan_injective flag i (c.property.trans q.property.symm)))⟩
  refine measure_iUnion_le_of_subsingleton _ _ _ fun t ↦
    measure_iUnion_le_of_subsingleton _ _ _ fun c ↦ ?_
  let S := forwardKeptCompetitorMass d t.val
  have hS : X / a ≤ S := hcomp t.val t.property
  have hpos : 0 < X / a := div_pos hX ha
  have h := reverseRelaxedColumnCrossBlocker_mass_le
    (fun q ↦ forwardInactiveColumnMan q ∉ P) t.val c.val hy0 hy1 hdx
    (v := forwardInactiveColumnThreshold d) (x := (diagonalPairAt d m).1)
    (fun q ↦ hx (forwardInactiveColumnMan q)) (hpos.trans_le hS)
  refine h.trans ?_
  change z0 (dx * ((diagonalPairAt d (forwardInactiveColumnMan t.val.val)).1 /
    S ^ 2)) ≤ _
  rw [t.property, ← z8 ha.le,
    ← z8 (mul_nonneg ha.le (div_nonneg (hx j).1 hX.le))]
  apply z5
  calc
    _ ≤ dx * ((diagonalPairAt d j).1 / (X / a) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hx j).1 (by positivity)
        (pow_le_pow_left₀ hpos.le hS _)) hdx
    _ = _ := by field_simp
end AbunLP
end

section
open StableMarriage
open scoped BigOperators
namespace AbunLP
variable {n : ℕ} {p : Profile n} {μ : Matching n}
private noncomputable def numExposedRotations (p : Profile n) (μ : Matching n) : ℕ := qb {ρ : Equiv.Perm (Fin n) // IsExposedRotation p μ ρ}
end AbunLP
end

section
open StableMarriage MeasureTheory
open scoped BigOperators ENNReal
namespace AbunLP
theorem realizesSuccessorPermutation_one {n : ℕ} (p : Profile n) (M : Matching n) :
    RealizesSuccessorPermutation p M 1 := by
  intro i hi
  simp at hi
theorem realizesSuccessorPermutation_iff_factors {n : ℕ}
    {p : Profile n} {M σ : Matching n} :
    RealizesSuccessorPermutation p M σ ↔
      ∀ ρ ∈ σ.cycleFactorsFinset, IsExposedRotation p M ρ := by
  constructor
  · intro h ρ hρ
    obtain ⟨hc, heq⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hρ
    refine (IsExposedRotation.mk (hc) (fun i hi ↦ ?_))
    have hmem := Equiv.Perm.mem_support.mpr hi
    rw [heq i hmem]
    exact h i (Equiv.Perm.mem_cycleFactorsFinset_support_le hρ hmem)
  · intro h i hi
    obtain ⟨ρ, hρ, hmem⟩ :=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hi
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hρ).2 i hmem]
    exact (IsExposedRotation.successor (h ρ hρ)) i (Equiv.Perm.mem_support.mp hmem)
private theorem exposedRotation_pairwise_disjoint {n : ℕ} {p : Profile n} {M : Matching n}
    {C : Finset (Matching n)} (hC : ∀ ρ ∈ C, IsExposedRotation p M ρ) :
    (C : Set (Matching n)).Pairwise Equiv.Perm.Disjoint := by
  intro ρ hρ σ hσ hne i
  by_cases hi : ρ i = i
  · exact Or.inl hi
  · exact Or.inr ((hC ρ hρ).disjoint_moved (hC σ hσ) hne i hi)
open scoped Classical in
private theorem sum_realized_cycleFactors {n : ℕ} {A : Type*} [AddCommMonoid A]
    (p : Profile n) (M : Matching n) (f : Finset (Matching n) → A) :
    (∑ σ ∈ z1.filter (RealizesSuccessorPermutation p M), f σ.cycleFactorsFinset) =
      ∑ S ∈ (z1.filter (IsExposedRotation p M)).powerset, f S := by
  let C := z1.filter (IsExposedRotation p M)
  let P := z1.filter (RealizesSuccessorPermutation p M)
  have hC : ∀ ρ, ρ ∈ C ↔ IsExposedRotation p M ρ := by simp [C]
  have hP : ∀ σ, σ ∈ P ↔ RealizesSuccessorPermutation p M σ := by simp [P]
  refine Finset.sum_bij (fun σ _ ↦ σ.cycleFactorsFinset) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro σ hσ
    exact q4.mpr fun ρ hρ ↦
      (hC ρ).mpr (realizesSuccessorPermutation_iff_factors.mp ((hP σ).mp hσ) ρ hρ)
  · intro σ _ τ _ h
    exact Equiv.Perm.cycleFactorsFinset_injective h
  · intro S hS
    have hrot : ∀ ρ ∈ S, IsExposedRotation p M ρ :=
      fun ρ hρ ↦ (hC ρ).mp (q4.mp hS hρ)
    have hd := exposedRotation_pairwise_disjoint hrot
    let σ := S.noncommProd id (hd.mono' fun _ _ ↦ Equiv.Perm.Disjoint.commute)
    have heq : σ.cycleFactorsFinset = S :=
      Equiv.Perm.cycleFactorsFinset_eq_finset.mpr
        ⟨fun ρ hρ ↦ (IsExposedRotation.isCycle (hrot ρ hρ)), hd, rfl⟩
    refine ⟨σ, (hP σ).mpr (realizesSuccessorPermutation_iff_factors.mpr ?_), heq⟩
    simpa only [heq] using hrot
theorem card_realizesSuccessorPermutation {n : ℕ} (p : Profile n) (M : Matching n) : qb {σ : Matching n // RealizesSuccessorPermutation p M σ} =
      2 ^ numExposedRotations p M := by
  classical
  let C := z1.filter (IsExposedRotation p M)
  let P := z1.filter (RealizesSuccessorPermutation p M)
  have hC : ∀ ρ, ρ ∈ C ↔ IsExposedRotation p M ρ := by simp [C]
  have hP : ∀ σ, σ ∈ P ↔ RealizesSuccessorPermutation p M σ := by simp [P]
  rw [numExposedRotations, zk, zk, xu P hP, xu C hC, ← Finset.card_powerset]
  simpa using (sum_realized_cycleFactors p M (fun _ ↦ (1 : ℕ)))
theorem sum_successorPermutation_cycleWeight_indicators {n : ℕ} {Ω : Type*}
    (P : Ω → Profile n) (M : Matching n) (x : Ω) (b : ℝ≥0∞) :
    (∑ σ : Matching n, ({y | RealizesSuccessorPermutation (P y) M σ} : Set Ω).indicator
      (fun _ ↦ b ^ σ.cycleFactorsFinset.card) x) = (b + 1) ^ numExposedRotations (P x) M := by
  classical
  let C := z1.filter (IsExposedRotation (P x) M)
  have hC : ∀ ρ, ρ ∈ C ↔ IsExposedRotation (P x) M ρ := by simp [C]
  have hcard : numExposedRotations (P x) M = C.card := by
    rw [numExposedRotations, zk, xu C hC]
  calc
    _ = ∑ σ ∈ z1.filter (RealizesSuccessorPermutation (P x) M),
        b ^ σ.cycleFactorsFinset.card := by
      simp only [j0, qc, zp]
    _ = ∑ S ∈ C.powerset, b ^ S.card :=
      sum_realized_cycleFactors (P x) M (fun S ↦ b ^ S.card)
    _ = (b + 1) ^ C.card := by simpa only [x5] using
      (Finset.prod_add_one (f := fun _ ↦ b) C).symm
    _ = _ := by rw [hcard]
theorem lintegral_cycleWeight_numExposedRotations_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (P : Ω → Profile n) (hP : Measurable P) (M : Matching n)
    (b : ℝ≥0∞) (bound : Matching n → ℝ≥0∞)
    (harc : ∀ σ, ν {x | RealizesSuccessorPermutation (P x) M σ} ≤ bound σ) :
    (∫⁻ x, (b + 1) ^ numExposedRotations (P x) M ∂ν) ≤
      ∑ σ : Matching n, b ^ σ.cycleFactorsFinset.card * bound σ := by
  have hm (σ : Matching n) : MeasurableSet {x | RealizesSuccessorPermutation (P x) M σ} :=
    hP (MeasurableSet.of_discrete : MeasurableSet {p : Profile n |
      RealizesSuccessorPermutation p M σ})
  simp_rw [← sum_successorPermutation_cycleWeight_indicators P M _ b]
  rw [lintegral_finsetSum _ (fun σ _ ↦ measurable_const.indicator (hm σ))]
  exact za fun σ _ ↦
    (lintegral_indicator_const (hm σ) _).le.trans (mul_le_mul_right (harc σ) _)
theorem sum_weighted_successorPermutation_product_by_support {n : ℕ}
    (f : Matching n → ℝ≥0∞) (a : ℝ≥0∞) (w : Fin n → ℝ≥0∞) :
    (∑ σ : Matching n, f σ * ∏ i ∈ σ.support, a * w (σ i)) =
      ∑ s ∈ (z1 : Finset (Fin n)).powerset,
        (∑ σ ∈ z1.filter (fun σ : Matching n ↦ σ.support = s), f σ) *
          (a ^ s.card * ∏ i ∈ s, w i) := by
  classical
  have hmem (σ : Matching n) (_ : σ ∈ (z1 : Finset (Matching n))) :
      σ.support ∈ (z1 : Finset (Fin n)).powerset := q4.mpr (x0 _)
  rw [← xj hmem (fun σ ↦ f σ * ∏ i ∈ σ.support, a * w (σ i))]
  refine z9 rfl fun s _ ↦ ?_
  rw [xz]
  refine z9 rfl fun σ hσ ↦ ?_
  rw [σ.prod_comp σ.support (fun j ↦ a * w j)
    (fun _ h ↦ Equiv.Perm.mem_support.mpr h), (z7.mp hσ).2, zq, x5]
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
private noncomputable def forwardMaskRevealLaw {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (A : Set (ForwardActiveCellIndex flag → ℝ)) :
    Measure (OffDiagonalScorePairs n) :=
  (((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
    (forwardScoreMaskEvent d flag)).restrict
      ((Prod.fst ∘ forwardScoreMaskRevealAndInactive flag) ⁻¹' A)
theorem measure_realizesReverseSuccessorPermutation_fixedMask {n : ℕ}
    (μ σ : Matching n) (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (A : Set (ForwardActiveCellIndex flag → ℝ)) (hA : MeasurableSet A)
    (hy0 : ∀ i, 0 ≤ (diagonalPairAt d i).2) (hy1 : ∀ i, (diagonalPairAt d i).2 < 1)
    (ht : ∀ᵐ z ∂(offDiagonalScoreLaw n),
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r)) :
    forwardMaskRevealLaw d flag A {z | RealizesSuccessorPermutation
      (swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))) μ.symm σ} =
      ((forwardScoreMaskActiveMaleLaw d flag) A *
        (forwardScoreMaskInactiveColumnLaw d flag) univ) *
      ∏ i ∈ σ.support,
        normalizedForwardInactiveColumnLaw d flag (μ.symm i)
          (forwardInactiveReverseArcEvent d flag (μ.symm i) (μ.symm (σ i))) := by
  let ν := ((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
    (forwardScoreMaskEvent d flag)
  let G := (Prod.fst ∘ forwardScoreMaskRevealAndInactive flag) ⁻¹' A
  let P (z : OffDiagonalScorePairs n) :=
    swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))
  let f := Prod.map id (forwardInactiveColumnsEquiv flag) ∘ forwardScoreMaskRevealAndInactive flag
  let L := forwardScoreMaskInactiveColumnLaw d flag
  let R := forwardScoreMaskActiveMaleLaw d flag
  let L₀ := normalizedForwardInactiveColumnLaw d flag
  let : ∀ i : Fin n, IsProbabilityMeasure (L₀ i) := fun i ↦
    normalizedForwardInactiveColumnLaw_isProbabilityMeasure d flag i (hy0 i) (hy1 i)
  have hf : Measurable f :=
    (measurable_id.prodMap (forwardInactiveColumnsEquiv flag).measurable).comp
      (measurable_forwardScoreMaskRevealAndInactive flag)
  let B (i : Fin n) : Set (ForwardInactiveColumnIndex flag i → ℝ × ℝ) :=
    if μ i ∈ σ.support then forwardInactiveReverseArcEvent d flag i (μ.symm (σ (μ i)))
    else univ
  have hB (i : Fin n) : MeasurableSet (B i) := by
    by_cases h : μ i ∈ σ.support
    · simpa only [B, if_pos h] using measurableSet_forwardInactiveReverseArcEvent d flag i _
    · simp only [B, if_neg h, MeasurableSet.univ]
  have hrect : MeasurableSet (A ×ˢ univ.pi B) := hA.prod (MeasurableSet.univ_pi hB)
  have hnon : MeasurableSet (offDiagonalNonblocking d) :=
    MeasurableSet.univ_pi fun _ ↦ (measurableSet_Iio.prod measurableSet_Iio).compl
  have hevent : {z | RealizesSuccessorPermutation (P z) μ.symm σ} =ᵐ[ν.restrict G]
      f ⁻¹' (A ×ˢ univ.pi B) := by
    filter_upwards [ae_restrict_mem (hA.preimage (measurable_fst.comp
        (measurable_forwardScoreMaskRevealAndInactive flag))),
      ae_restrict_of_ae (ae_restrict_mem (measurableSet_forwardScoreMaskEvent d flag)),
      ae_restrict_of_ae (ae_restrict_of_ae (ae_restrict_mem hnon)),
      ae_restrict_of_ae (ae_restrict_of_ae (ae_restrict_of_ae ht))]
      with z hzG hzmask hzstable hzt
    let x := (splitScorePairs μ).symm (d, z)
    have he : splitScorePairs μ x = (d, z) := (splitScorePairs μ).apply_symm_apply _
    have hxstable : IsScoreStable x μ := (isScoreStable_iff_splitScorePairs μ x).2
      (by simpa only [he] using hzstable)
    have hxmask : (splitScorePairs μ x).2 ∈ forwardScoreMaskEvent (splitScorePairs μ x).1 flag :=
      by simpa only [he] using hzmask
    have harc (i : Fin n) (hi : μ i ∈ σ.support) :
        IsSuccessor (P z) μ.symm (μ i) (μ.symm (σ (μ i))) ↔ (f z).2 i ∈ B i := by
      have hne : μ.symm (σ (μ i)) ≠ i := fun h ↦
        Equiv.Perm.mem_support.mp hi (by simpa only [Equiv.apply_symm_apply] using congrArg μ h)
      rw [show B i = forwardInactiveReverseArcEvent d flag i (μ.symm (σ (μ i))) by
        simp only [B, if_pos hi]]
      have h := isSuccessor_swapProfile_iff_forwardInactiveReverseArcEvent
        μ x flag hxstable hzt hxmask i _ hne
      rw [he] at h
      exact h
    apply propext
    constructor
    · intro h
      refine ⟨hzG, mem_pi.mpr fun i _ ↦ ?_⟩
      by_cases hi : μ i ∈ σ.support
      · exact (harc i hi).mp (h (μ i) hi)
      · simp only [B, if_neg hi, mem_univ]
    · intro h j hj
      have hi : μ (μ.symm j) ∈ σ.support := by simpa only [Equiv.apply_symm_apply] using hj
      have hB' := mem_pi.mp h.2 (μ.symm j) (mem_univ _)
      simpa only [Equiv.apply_symm_apply] using (harc _ hi).mpr hB'
  have hl : L (univ.pi B) = L univ * ∏ i, L₀ i (B i) := by
    change forwardScoreMaskInactiveColumnLaw d flag (univ.pi B) =
      forwardScoreMaskInactiveColumnLaw d flag univ * _
    rw [forwardScoreMaskInactiveColumnLaw_eq_smul d flag hy0 hy1, Measure.smul_apply,
      Measure.smul_apply, Measure.pi_pi, measure_univ, smul_eq_mul, smul_eq_mul, mul_one]
  have hp : (∏ i, L₀ i (B i)) =
      ∏ i ∈ σ.support, L₀ (μ.symm i) (forwardInactiveReverseArcEvent d flag
        (μ.symm i) (μ.symm (σ i))) := by
    let g (i : Fin n) := if i ∈ σ.support then
      L₀ (μ.symm i) (forwardInactiveReverseArcEvent d flag (μ.symm i) (μ.symm (σ i))) else 1
    calc
      _ = ∏ i, g (μ i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : μ i ∈ σ.support
        · simp only [B, g, if_pos hi]
          exact congrArg (fun j ↦ L₀ j (forwardInactiveReverseArcEvent d flag j (μ.symm (σ (μ i)))))
            (μ.symm_apply_apply i).symm
        · simp only [B, g, if_neg hi, measure_univ]
      _ = ∏ i, g i := xp μ _ _ (fun _ ↦ rfl)
      _ = _ := by simp only [g, j3, jg]
  calc
    _ = (ν.restrict G) (f ⁻¹' (A ×ˢ univ.pi B)) := measure_congr hevent
    _ = ν (f ⁻¹' (A ×ˢ univ.pi B)) := by
      rw [Measure.restrict_apply (hrect.preimage hf), inter_eq_left.mpr (fun _ hz ↦ hz.1)]
    _ = R A * L (univ.pi B) := by
      rw [← Measure.map_apply hf hrect, map_forwardScoreMaskRevealAndInactiveColumns d flag,
        Measure.prod_prod]
    _ = _ := by rw [hl, hp, mul_assoc]
theorem forwardMaskRevealLaw_univ {n : ℕ} (μ : Matching n) (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (A : Set (ForwardActiveCellIndex flag → ℝ))
    (hA : MeasurableSet A)
    (hy0 : ∀ i, 0 ≤ (diagonalPairAt d i).2) (hy1 : ∀ i, (diagonalPairAt d i).2 < 1)
    (ht : ∀ᵐ z ∂(offDiagonalScoreLaw n),
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r)) :
    forwardMaskRevealLaw d flag A univ =
      (forwardScoreMaskActiveMaleLaw d flag) A * (forwardScoreMaskInactiveColumnLaw d flag) univ := by
  simpa only [realizesSuccessorPermutation_one, Set.ofPred_true, Equiv.Perm.support_one,
    Finset.prod_empty, mul_one] using
    measure_realizesReverseSuccessorPermutation_fixedMask μ 1 d flag A hA hy0 hy1 ht
end AbunLP
end

section
open Set
open scoped BigOperators
namespace AbunLP
variable {ι : Type*} {J : Finset ι} {a : ι → ℝ} {A b : ℝ}
private theorem rowCompetition_integral_rpow (hb : 0 < b) (hA : 0 ≤ A) :
    (∫ z in (0 : ℝ)..1, (1 - b * z) ^ (A / b)) =
      (1 - (1 - b) ^ (1 + A / b)) / (A + b) := by
  have hr : 0 ≤ A / b := div_nonneg hA hb.le
  have h := intervalIntegral.mul_integral_comp_sub_mul (a := 0) (b := 1)
    (f := fun x : ℝ ↦ x ^ (A / b)) b 1
  simp only [mul_one, mul_zero, sub_zero] at h
  rw [integral_rpow (Or.inl (by linarith : -1 < A / b)), Real.one_rpow,
    add_comm (A / b) 1] at h
  apply (eq_div_iff (by positivity : A + b ≠ 0)).2
  have h' := (eq_div_iff (by positivity : 1 + A / b ≠ 0)).1 h
  rw [show A + b = b * (1 + A / b) by field_simp; ring]
  linear_combination h'
theorem scoreRowMass_lower_power (hb : 0 < b) (hb1 : b ≤ 1)
    (ha : ∀ j ∈ J, a j ∈ Icc 0 b) (hsum : ∑ j ∈ J, a j ≤ A) :
    (1 - (1 - b) ^ (1 + A / b)) / (A + b) ≤ scoreRowMass J a 0 1 := by
  have hA := (qg fun j hj ↦ (ha j hj).1).trans hsum
  have hcont : Continuous fun t : ℝ ↦ (1 - b * t) ^ (A / b) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inr (div_nonneg hA hb.le)
  rw [← rowCompetition_integral_rpow hb hA]
  refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
    ((continuous_scoreRowKernel J a).intervalIntegrable _ _) fun t ht ↦ ?_
  have hbt : b * t ≤ 1 := (mul_le_of_le_one_left ht.1 hb1).trans ht.2
  have hbase := sub_nonneg.mpr hbt
  have hweight (j) (hj : j ∈ J) : 0 ≤ a j / b := div_nonneg (ha j hj).1 hb.le
  calc
    (1 - b * t) ^ (A / b) ≤ (1 - b * t) ^ ((∑ j ∈ J, a j) / b) :=
      Real.rpow_le_rpow_of_exponent_ge' hbase (sub_le_self _ (mul_nonneg hb.le ht.1))
        (div_nonneg (qg fun j hj ↦ (ha j hj).1) hb.le)
        (div_le_div_of_nonneg_right hsum hb.le)
    _ = ∏ j ∈ J, (1 - b * t) ^ (a j / b) := by
      rw [xd, Real.rpow_sum_of_nonneg hbase hweight]
    _ ≤ scoreRowKernel J a t := by
      refine j2 (fun j _ ↦ x8 hbase _) fun j hj ↦ ?_
      have h := rpow_one_add_le_one_add_mul_self (s := -(b * t)) (by linarith only [hbt])
        (hweight j hj) ((div_le_one hb).mpr (ha j hj).2)
      rw [← sub_eq_add_neg] at h
      refine h.trans_eq ?_
      field_simp
      ring
theorem scoreRowMass_lower_reciprocal (ha : ∀ j ∈ J, a j ∈ Icc 0 1)
    (hsum : ∑ j ∈ J, a j ≤ A) :
    1 / (1 + A) ≤ scoreRowMass J a 0 1 := by
  have hA := (qg fun j hj ↦ (ha j hj).1).trans hsum
  simpa [Real.zero_rpow (by linarith only [hA] : 1 + A ≠ 0), add_comm A 1] using
    scoreRowMass_lower_power zero_lt_one le_rfl ha hsum
end AbunLP
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbunLP
theorem forwardInactiveCompetitor_sum_le_total {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (i : Fin n)
    (q : ForwardInactiveColumnIndex flag i) (hx : ∀ j, 0 ≤ (diagonalPairAt d j).1) :
    (∑ k : {k : ForwardInactiveColumnIndex flag i // k ≠ q},
      (diagonalPairAt d k.val.val.val.val.1).1) ≤ ∑ j, (diagonalPairAt d j).1 := by
  classical
  let label (k : {k : ForwardInactiveColumnIndex flag i // k ≠ q}) : Fin n :=
    k.val.val.val.val.1
  have hinj : z4 label := fun k l h ↦
    Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
      (Prod.ext h (k.val.property.trans l.val.property.symm)))))
  calc
    _ = ∑ j ∈ z1.image label, (diagonalPairAt d j).1 :=
      (xs fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ _ := zj (x0 _) (fun j _ _ ↦ hx j)
private noncomputable def reverseLowerArcError (X : ℝ) : ℝ := 1 / (1 + X)
theorem reverseLowerArcError_mem_Icc {X : ℝ} (hX : 0 ≤ X) :
    reverseLowerArcError X ∈ Icc 0 1 := by
  unfold reverseLowerArcError
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
theorem normalizedForwardInactiveColumnLaw_reverseArc_ge {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (i j : Fin n)
    (q : ForwardInactiveColumnIndex flag i) (hq : q.val.val.val.1 = j)
    (hy0 : 0 ≤ (diagonalPairAt d i).2) (hy1 : (diagonalPairAt d i).2 < 1)
    (hx : ∀ k, (diagonalPairAt d k).1 ∈ Icc 0 1) :
    let X := ∑ k, (diagonalPairAt d k).1
    0 < X → z0 (1 - reverseLowerArcError X) * z0 ((diagonalPairAt d j).1 / X) ≤
      normalizedForwardInactiveColumnLaw d flag i (forwardInactiveReverseArcEvent d flag i j) := by
  intro X hX
  let v (k : ForwardInactiveColumnIndex flag i) := (diagonalPairAt d k.val.val.val.1).1
  let y := (diagonalPairAt d i).2
  have hsub := forwardInactiveCompetitor_sum_le_total d flag i q (fun k ↦ (hx k).1)
  have hrow := scoreRowMass_lower_reciprocal (J := z1)
    (a := fun k : {k : ForwardInactiveColumnIndex flag i // k ≠ q} ↦ v k.val)
    (A := X) (fun k _ ↦ hx k.val.val.val.val.1) hsub
  have hv : v q = (diagonalPairAt d j).1 := by dsimp [v]; rw [hq]
  have hmass := reverseSuccessorColumnEvent_mass (v := v) q hy0 hy1 (fun k ↦ hx k.val.val.val.1)
  have hδ := (reverseLowerArcError_mem_Icc hX.le).2
  refine le_trans ?_ (measure_mono (subset_iUnion (fun s :
    {s : ForwardInactiveColumnIndex flag i // s.val.val.val.1 = j} ↦
      reverseSuccessorColumnEvent y v s.val) ⟨q, hq⟩))
  change _ ≤ (Measure.pi fun _ : ForwardInactiveColumnIndex flag i ↦
    unitScoreLaw.prod (inactiveFemaleScoreLaw y)) (reverseSuccessorColumnEvent y v q)
  rw [hmass, ← z8 (sub_nonneg.mpr hδ)]
  apply z5
  calc
    _ = v q * (1 / (1 + X)) := by
      rw [hv, reverseLowerArcError]
      field_simp [hX.ne', show 1 + X ≠ 0 by positivity]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrow (hx _).1
end AbunLP
end

section
open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal
namespace AbunLP
section Measures
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]
private theorem iid_two_marginal (μ : Measure α) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (Measure.pi (fun _ : ι ↦ μ)) {x | x i ∈ A ∧ x j ∈ B} = μ A * μ B := by
  have h : iIndepFun (fun i (x : ι → α) ↦ x i) (Measure.pi (fun _ : ι ↦ μ)) :=
    iIndepFun_pi (X := fun _ : ι ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have hp := (h.indepFun hij).measure_inter_preimage_eq_mul A B hA hB
  exact hp.trans (congrArg₂ (· * ·)
    ((measurePreserving_eval (fun _ : ι ↦ μ) i).measure_preimage hA.nullMeasurableSet)
    ((measurePreserving_eval (fun _ : ι ↦ μ) j).measure_preimage hB.nullMeasurableSet))
variable [Fintype α] [DiscreteMeasurableSpace α]
theorem iid_forbiddenArc_measure_le (μ : Measure α) [IsProbabilityMeasure μ]
    {i j : ι} (hij : i ≠ j) (F : α → Set α) :
    (Measure.pi (fun _ : ι ↦ μ)) {x | x j ∈ F (x i)} ≤
      ∑ a, μ {a} * μ (F a) := by
  have he : {x : ι → α | x j ∈ F (x i)} =
      ⋃ a : α, {x : ι → α | x i = a ∧ x j ∈ F a} := by
    ext x
    simp
  rw [he]
  refine (measure_iUnion_fintype_le _ _).trans (za fun a _ ↦ ?_)
  exact (iid_two_marginal μ hij (A := {a}) MeasurableSet.of_discrete
    (B := F a) MeasurableSet.of_discrete).le
theorem iid_labelCollision_measure_le (μ : Measure α) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : ι ↦ μ)) {x | ¬ z4 x} ≤
      ((z2 ι).choose 2 : ℝ≥0∞) * ∑ a, (μ {a}) ^ 2 := by
  classical
  let pairs := (z1 : Finset ι).powersetCard 2
  let C (s : ↥pairs) : Set (ι → α) := {x | ¬ ji x (s.val : Set ι)}
  have hsub : {x | ¬ z4 x} ⊆ ⋃ s, C s := by
    intro x hx
    obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hx
    have hm : {i, j} ∈ pairs := zx.mpr ⟨x0 _, Finset.card_pair hij⟩
    refine jn.mpr ⟨⟨{i, j}, hm⟩, ?_⟩
    change ¬ ji x (↑({i, j} : Finset ι))
    rw [Finset.coe_pair, Set.injOn_pair]
    exact fun h ↦ hij (h heq)
  calc
    _ ≤ ∑ s, (Measure.pi (fun _ : ι ↦ μ)) (C s) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : ↥pairs, ∑ a, (μ {a}) ^ 2 := by
      refine za fun s _ ↦ ?_
      obtain ⟨i, j, hij, hs⟩ :=
        Finset.card_eq_two.mp (zx.mp s.property).2
      have he : C s = {x : ι → α | x j ∈ ({x i} : Set α)} := by
        ext x
        simp [C, hs, hij, eq_comm]
      rw [he]
      simpa only [pow_two] using iid_forbiddenArc_measure_le μ hij (fun a ↦ {a})
    _ = _ := by simp [pairs, Finset.card_powersetCard, nsmul_eq_mul]
theorem iidLabelGood_measure_lower (μ : Measure α) [IsProbabilityMeasure μ]
    (A : Set α) (F : α → Set α) (e : ι → ι) (he : ∀ i, e i ≠ i)
    (η : ℝ≥0∞) (hη : ∀ a, μ (F a) ≤ η) :
    1 - (((z2 ι).choose 2 : ℝ≥0∞) * (∑ a, (μ {a}) ^ 2) +
        (z2 ι : ℝ≥0∞) * μ A + (z2 ι : ℝ≥0∞) * η) ≤
      (Measure.pi (fun _ : ι ↦ μ)) (iidLabelGood A F e) := by
  classical
  let ν := Measure.pi (fun _ : ι ↦ μ)
  let C : Set (ι → α) := {x | ¬ z4 x}
  let P : Set (ι → α) := ⋃ i, {x | x i ∈ A}
  let M : Set (ι → α) := ⋃ i, {x | x (e i) ∈ F (x i)}
  have hbad : (iidLabelGood A F e)ᶜ = C ∪ P ∪ M := by
    ext x
    simp only [iidLabelGood, qd, qc, Set.mem_union, C, P, M, jn, not_and_or, not_forall, not_not, or_assoc]
  have hP : ν P ≤ (z2 ι : ℝ≥0∞) * μ A := by
    calc
      _ ≤ ∑ i : ι, ν {x | x i ∈ A} := measure_iUnion_fintype_le _ _
      _ = ∑ _ : ι, μ A := z9 rfl fun i _ ↦
        (measurePreserving_eval (fun _ : ι ↦ μ) i).measure_preimage
          MeasurableSet.of_discrete.nullMeasurableSet
      _ = _ := by simp [nsmul_eq_mul]
  have hM : ν M ≤ (z2 ι : ℝ≥0∞) * η := by
    calc
      _ ≤ ∑ i : ι, ν {x | x (e i) ∈ F (x i)} := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _ : ι, η := by
        refine za fun i _ ↦
          (iid_forbiddenArc_measure_le μ (he i).symm F).trans ?_
        calc
          _ ≤ ∑ a, μ {a} * η := za fun a _ ↦ mul_le_mul_right (hη a) _
          _ = _ := by rw [← xz]; simp
      _ = _ := by simp [nsmul_eq_mul]
  have hcomp : ν (iidLabelGood A F e) = 1 - ν (iidLabelGood A F e)ᶜ := by
    rw [← (measure_univ : ν univ = 1), ← measure_compl
      MeasurableSet.of_discrete (measure_ne_top ν _), compl_compl]
  rw [← show ν (iidLabelGood A F e) = _ from rfl, hcomp, hbad]
  apply tsub_le_tsub_left
  exact (measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add (iid_labelCollision_measure_le μ) hP)) hM)
omit [Fintype α] in
private theorem iidLabelFinset_measure_eq_sum (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Finset (ι → α)) :
    (Measure.pi (fun _ : ι ↦ μ)) (S : Set (ι → α)) = ∑ x ∈ S, ∏ i, μ {x i} := by
  rw [← sum_measure_singleton]
  simp only [Measure.pi_singleton]
end Measures
open scoped Classical in
theorem iidLabelGood_sum_weights_lower {ι α : Type*} [Fintype ι] [Fintype α]
    (r : α → ℝ≥0∞) (hr : ∑ a, r a = 1) (A : Finset α) (F : α → Finset α)
    (e : ι → ι) (he : ∀ i, e i ≠ i) (η : ℝ≥0∞)
    (hη : ∀ a, ∑ b ∈ F a, r b ≤ η) :
    1 - (((z2 ι).choose 2 : ℝ≥0∞) * (∑ a, (r a) ^ 2) +
        (z2 ι : ℝ≥0∞) * (∑ a ∈ A, r a) + (z2 ι : ℝ≥0∞) * η) ≤
      ∑ x ∈ z1.filter (fun x ↦ x ∈ iidLabelGood (A : Set α) (fun a ↦ ↑(F a)) e),
        ∏ i, r (x i) := by
  classical
  let : MeasurableSpace α := ⊤
  let : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let μ := (PMF.ofFintype r hr).toMeasure
  let G := iidLabelGood (A : Set α) (fun a ↦ ↑(F a)) e
  let S := z1.filter (fun x ↦ x ∈ G)
  have hS : (S : Set (ι → α)) = G := by simp [S]
  have hmass (s : Finset α) : μ (s : Set α) = ∑ a ∈ s, r a :=
    (PMF.ofFintype r hr).toMeasure_apply_finset s
  have hatom (a : α) : μ {a} = r a :=
    (PMF.ofFintype r hr).toMeasure_apply_singleton a MeasurableSet.of_discrete
  have hg := iidLabelGood_measure_lower μ (A : Set α) (fun a ↦ ↑(F a)) e he η
    (fun a ↦ (hmass (F a)).symm ▸ hη a)
  change _ ≤ (Measure.pi (fun _ : ι ↦ μ)) G at hg
  rw [← hS, iidLabelFinset_measure_eq_sum μ S, hmass A] at hg
  simpa only [hatom] using hg
end AbunLP
end

section
open scoped ENNReal
namespace AbunLP
private theorem factorial_le_three_mul_numDerangements (k : ℕ) :
    2 ≤ k → k.factorial ≤ 3 * numDerangements k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hsmall : k < 4
    · rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl <;> decide
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
      have hn : 2 ≤ n := by omega
      have h₀ := ih n (by omega) hn
      have h₁ := ih (n + 1) (by omega) (by omega)
      rw [Nat.add_comm 2 n, numDerangements_add_two, q8, q8 n]
      calc
        (n + 2) * ((n + 1) * n.factorial) =
            (n + 1) * (n.factorial + (n + 1) * n.factorial) := by ring
        _ ≤ (n + 1) * (3 * numDerangements n + 3 * numDerangements (n + 1)) := j1 _ (add_le_add h₀ (q8 n ▸ h₁))
        _ = 3 * ((n + 1) * (numDerangements n + numDerangements (n + 1))) := by ring
theorem factorial_le_three_mul_card_derangements {k : ℕ} (hk : 2 ≤ k) :
    k.factorial ≤ 3 * z2 (derangements (Fin k)) := by
  rw [card_derangements_fin_eq_numDerangements]
  exact factorial_le_three_mul_numDerangements k hk
theorem factorial_div_three_le_card_derangements {k : ℕ} (hk : 2 ≤ k) :
    (k.factorial : ℝ≥0∞) / 3 ≤ z2 (derangements (Fin k)) := by
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm _ 3]
  exact_mod_cast factorial_le_three_mul_card_derangements hk
theorem div_three_le_of_derangement_mul_le_factorial_mul {k : ℕ} (hk : 2 ≤ k)
    {L W : ℝ≥0∞}
    (hm : (z2 (derangements (Fin k)) : ℝ≥0∞) * L ≤
      (k.factorial : ℝ≥0∞) * W) :
    L / 3 ≤ W := by
  have hfac : (k.factorial : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast xx k
  apply (qm hfac (xh _)).mp
  calc
    (k.factorial : ℝ≥0∞) * (L / 3) = ((k.factorial : ℝ≥0∞) / 3) * L := by
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ (z2 (derangements (Fin k)) : ℝ≥0∞) * L :=
      mul_le_mul_left (factorial_div_three_le_card_derangements hk) L
    _ ≤ (k.factorial : ℝ≥0∞) * W := hm
theorem ofReal_one_sub_nat_mul_le_pow_one_sub (k : ℕ) {δ : ℝ} (hδ : δ ≤ 1) : z0 (1 - (k : ℝ) * δ) ≤ z0 (1 - δ) ^ k := by
  rw [← xb (sub_nonneg.mpr hδ)]
  apply z5
  simpa only [sub_eq_add_neg, mul_neg] using
    one_add_mul_le_pow (a := -δ) (neg_le_neg (hδ.trans (by norm_num))) k
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
theorem mem_goodReverseSupportPermutations {n k : ℕ} {A : Finset (Fin n)}
    {F : Fin n → Finset (Fin n)} {σ : Matching n} :
    σ ∈ goodReverseSupportPermutations k A F ↔ σ.support.card = k ∧
      ∀ i ∈ σ.support, i ∉ A ∧ σ i ∉ F i := by
  classical
  simp [goodReverseSupportPermutations]
private noncomputable def reverseGoodLabelLoss {n : ℕ} (k : ℕ) (r : Fin n → ℝ≥0∞)
    (A : Finset (Fin n)) (η : ℝ≥0∞) : ℝ≥0∞ :=
  (k.choose 2 : ℝ≥0∞) * (∑ i, (r i) ^ 2) + (k : ℝ≥0∞) * (∑ i ∈ A, r i) + k * η
theorem goodReverseSupportPermutations_weight_ge {n k : ℕ} (hk : 2 ≤ k)
    (r : Fin n → ℝ≥0∞) (hr : ∑ i, r i = 1)
    (A : Finset (Fin n)) (F : Fin n → Finset (Fin n)) (η : ℝ≥0∞)
    (hη : ∀ i, ∑ j ∈ F i, r j ≤ η) :
    (1 - reverseGoodLabelLoss k r A η) / 3 ≤
      ∑ σ ∈ goodReverseSupportPermutations k A F, ∏ i ∈ σ.support, r i := by
  classical
  apply div_three_le_of_derangement_mul_le_factorial_mul hk
  calc
    _ = ∑ _e : derangements (Fin k), (1 - reverseGoodLabelLoss k r A η) := by
      simp only [ze, zm, nsmul_eq_mul]
    _ ≤ ∑ e : derangements (Fin k), ∑ x ∈ z1.filter
        (fun x ↦ x ∈ iidLabelGood (A : Set (Fin n)) (fun i ↦ ↑(F i)) e.val), ∏ i, r (x i) := by
      refine za fun e _ ↦ ?_
      have he := iidLabelGood_sum_weights_lower r hr A F (e.val : Fin k → Fin k)
        (fun i ↦ e.property i) η hη
      simp only [zd] at he
      unfold reverseGoodLabelLoss
      refine he.trans_eq (z9 ?_ fun _ _ ↦ rfl)
      ext x
      simp
    _ = _ := by
      unfold goodReverseSupportPermutations
      convert sum_iidLabelGood_eq_factorial_mul_sum_support k r A F using 2
      refine z9 ?_ fun _ _ ↦ rfl
      ext σ
      simp
theorem notMem_forwardMaskForbiddenTargets_iff {n : ℕ} (μ : Matching n)
    (flag : OffDiagonalCellIndex n → Bool) (i j : Fin n) :
    j ∉ forwardMaskForbiddenTargets μ flag i ↔
      ∃ q : ForwardInactiveColumnIndex flag (μ.symm i), q.val.val.val.1 = μ.symm j := by
  classical
  simp [forwardMaskForbiddenTargets]
private noncomputable def realizedReversePermutationCount {n : ℕ} (S : Finset (Matching n))
    (p : Profile n) (M : Matching n) : ℕ := by
  classical
  exact (S.filter (RealizesSuccessorPermutation p M)).card
theorem lintegral_realizedReversePermutationCount {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (P : Ω → Profile n) (hP : Measurable P) (M : Matching n)
    (S : Finset (Matching n)) :
    (∫⁻ z, (realizedReversePermutationCount S (P z) M : ℝ≥0∞) ∂ν) =
      ∑ σ ∈ S, ν {z | RealizesSuccessorPermutation (P z) M σ} := by
  classical
  let E (σ : Matching n) : Set Ω := {z | RealizesSuccessorPermutation (P z) M σ}
  have hm (σ : Matching n) : MeasurableSet (E σ) :=
    hP (MeasurableSet.of_discrete : MeasurableSet {p : Profile n |
      RealizesSuccessorPermutation p M σ})
  have hpoint (z : Ω) : (realizedReversePermutationCount S (P z) M : ℝ≥0∞) =
      ∑ σ ∈ S, (E σ).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
    calc
      _ = ∑ σ ∈ S.filter (RealizesSuccessorPermutation (P z) M), (1 : ℝ≥0∞) := by
        simp [realizedReversePermutationCount]
      _ = _ := by simp only [zp, j0, E, qc]
  simp_rw [hpoint]
  rw [lintegral_finsetSum _ (fun σ _ ↦ measurable_const.indicator (hm σ))]
  exact z9 rfl fun σ _ ↦ lintegral_indicator_one (hm σ)
theorem sum_reverseSpouseWeights {n : ℕ} (μ : Matching n) (d : DiagonalScorePairs n)
    (hx : ∀ i, 0 ≤ (diagonalPairAt d i).1) (hX : 0 < ∑ i, (diagonalPairAt d i).1) :
    ∑ i, reverseSpouseWeights μ d i = 1 := by
  let X := ∑ i, (diagonalPairAt d i).1
  let w (i : Fin n) := (diagonalPairAt d (μ.symm i)).1 / X
  change (∑ i, z0 (w i)) = 1
  rw [← zr (fun i _ ↦ div_nonneg (hx _) hX.le),
    ← qf μ (fun i ↦ (diagonalPairAt d i).1 / X) w
      (fun i ↦ by simp only [w, Equiv.symm_apply_apply]), ← xd,
    div_self hX.ne', zl]
theorem lintegral_realizedReverseSupportCount_fixedMask_ge {n k : ℕ}
    (μ : Matching n) (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardActiveCellIndex flag → ℝ)) (hU : MeasurableSet U)
    (A : Finset (Fin n)) (hk : 2 ≤ k) (η : ℝ≥0∞)
    (hη : ∀ i, ∑ j ∈ forwardMaskForbiddenTargets μ flag i, reverseSpouseWeights μ d j ≤ η)
    (hy0 : ∀ i, 0 ≤ (diagonalPairAt d i).2) (hy1 : ∀ i, (diagonalPairAt d i).2 < 1)
    (hx : ∀ i, (diagonalPairAt d i).1 ∈ Icc 0 1)
    (hX : 0 < ∑ i, (diagonalPairAt d i).1)
    (ht : ∀ᵐ z ∂(offDiagonalScoreLaw n),
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r)) :
    let δ := reverseLowerArcError (∑ i, (diagonalPairAt d i).1)
    let F := forwardMaskForbiddenTargets μ flag
    let r := reverseSpouseWeights μ d
    let c := (forwardScoreMaskActiveMaleLaw d flag) U *
      (forwardScoreMaskInactiveColumnLaw d flag) univ
    c * z0 (1 - δ) ^ k * ((1 - reverseGoodLabelLoss k r A η) / 3) ≤
      ∫⁻ z, (realizedReversePermutationCount (goodReverseSupportPermutations k A F)
        (swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))) μ.symm : ℝ≥0∞)
        ∂forwardMaskRevealLaw d flag U := by
  intro δ F r c
  let S := goodReverseSupportPermutations k A F
  let ν := forwardMaskRevealLaw d flag U
  let P (z : OffDiagonalScorePairs n) :=
    swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))
  have hP : Measurable P :=
    (show Measurable (swapProfile (n := n)) from fun _ _ ↦ MeasurableSet.of_discrete).comp
      ((measurable_profileOfScores n).comp
        ((splitScorePairs μ).symm.measurable.comp (measurable_const.prodMk measurable_id)))
  have hr : ∑ i, r i = 1 := sum_reverseSpouseWeights μ d (fun i ↦ (hx i).1) hX
  change _ ≤ ∫⁻ z, (realizedReversePermutationCount S (P z) μ.symm : ℝ≥0∞) ∂ν
  rw [lintegral_realizedReversePermutationCount ν P hP μ.symm S]
  calc
    _ ≤ c * z0 (1 - δ) ^ k * ∑ σ ∈ S, ∏ i ∈ σ.support, r i :=
      mul_le_mul_right (goodReverseSupportPermutations_weight_ge hk r hr A F η hη) _
    _ = ∑ σ ∈ S, c * (z0 (1 - δ) ^ k * ∏ i ∈ σ.support, r i) := by
      simp only [zh, mul_assoc]
    _ ≤ _ := by
      refine za fun σ hσ ↦ ?_
      have hmem := mem_goodReverseSupportPermutations.mp hσ
      rw [show ν {z | RealizesSuccessorPermutation (P z) μ.symm σ} = _ from
        measure_realizesReverseSuccessorPermutation_fixedMask μ σ d flag U hU hy0 hy1 ht]
      refine mul_le_mul_right ?_ c
      calc
        _ = ∏ i ∈ σ.support, z0 (1 - δ) * r (σ i) := by
          rw [σ.prod_comp σ.support (fun j ↦ z0 (1 - δ) * r j)
            (fun _ h ↦ Equiv.Perm.mem_support.mpr h), zq, x5, hmem.1]
        _ ≤ _ := by
          refine x7 fun i hi ↦ ?_
          obtain ⟨q, hq⟩ := (notMem_forwardMaskForbiddenTargets_iff μ flag i (σ i)).mp
            (hmem.2 i hi).2
          exact normalizedForwardInactiveColumnLaw_reverseArc_ge d flag (μ.symm i)
            (μ.symm (σ i)) q hq (hy0 _) (hy1 _) hx hX
theorem reverseSupportCoefficient_ge {k : ℕ} {δ : ℝ} {L : ℝ≥0∞}
    (hδ : δ ≤ 1) (hkδ : (k : ℝ) * δ ≤ 1 / 4) (hL : L ≤ z0 (1 / 4)) : z0 (3 / 16) ≤ z0 (1 - δ) ^ k * ((1 - L) / 3) := by
  have harc : z0 (3 / 4) ≤ z0 (1 - δ) ^ k :=
    (z5 (by linarith)).trans (ofReal_one_sub_nat_mul_le_pow_one_sub k hδ)
  have hsurvive : z0 (3 / 4) ≤ 1 - L := by
    calc
      _ = 1 - z0 (1 / 4) := by
        rw [← zl, ← xa _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        norm_num
      _ ≤ _ := tsub_le_tsub_left hL _
  have hfrac : z0 (1 / 4) ≤ (1 - L) / 3 := by
    calc
      _ = z0 (3 / 4) / 3 := by
        rw [← ENNReal.ofReal_ofNat 3, ← zs (by norm_num : (0 : ℝ) < 3)]
        norm_num
      _ ≤ _ := ENNReal.div_le_div_right hsurvive _
  calc
    _ = z0 (3 / 4) * z0 (1 / 4) := by
      rw [← z8 (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      norm_num
    _ ≤ _ := mul_le_mul' harc hfrac
end AbunLP
end

section
open StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
private theorem sum_subtype_ne_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (j : α) :
    (∑ i : {i // i ≠ j}, f i.val) = (∑ i, f i) - f j := by
  have h := qx (z1 : Finset α) f (zt j)
  rw [zz (p := fun x ↦ x ≠ j) _ (by simp) f] at h
  exact eq_sub_of_add_eq h
private theorem sum_subtype_bool_eq {α : Type*} [Fintype α] (b : α → Bool)
    (f : α → ℝ) :
    (∑ i : {i // b i = true}, f i.val) = (∑ i, if b i then f i else 0) := by
  rw [← zp]
  exact (zz _ (by simp) f).symm
private def inactiveColumnEquiv {n : ℕ} (flag : OffDiagonalCellIndex n → Bool) (j : Fin n) :
    ForwardInactiveColumnIndex flag j ≃
      {i : {i : Fin n // i ≠ j} // flag ⟨(i.val, j), i.property⟩ ≠ true} where
  toFun q := by
    let i : {i : Fin n // i ≠ j} := ⟨forwardInactiveColumnMan q, fun h ↦
      q.val.val.property (h.trans q.property.symm)⟩
    have hcell : (⟨(i.val, j), i.property⟩ : OffDiagonalCellIndex n) = q.val.val :=
      Subtype.ext (Prod.ext rfl q.property.symm)
    exact ⟨i, by rw [hcell]; exact q.val.property⟩
  invFun i := ⟨⟨⟨(i.val.val, j), i.val.property⟩, i.property⟩, rfl⟩
  left_inv q := forwardInactiveColumnMan_injective flag j rfl
  right_inv i := Subtype.ext (Subtype.ext rfl)
theorem sum_forwardInactiveColumn_eq {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (j : Fin n) :
    (∑ q : ForwardInactiveColumnIndex flag j, forwardInactiveColumnThreshold d q) =
      (∑ i, (diagonalPairAt d i).1) - (diagonalPairAt d j).1 -
        forwardMaskOmittedMass d flag j := by
  classical
  let b (i : {i : Fin n // i ≠ j}) := flag ⟨(i.val, j), i.property⟩
  let f (i : Fin n) := (diagonalPairAt d i).1
  have ha : (∑ i : {i // b i = true}, f i.val.val) = forwardMaskOmittedMass d flag j :=
    sum_subtype_bool_eq b (fun i ↦ f i.val)
  have hi :
      (∑ q : ForwardInactiveColumnIndex flag j, forwardInactiveColumnThreshold d q) =
        ∑ i : {i // ¬ b i = true}, f i.val.val :=
    (inactiveColumnEquiv flag j).sum_comp (fun i ↦ f i.val.val)
  have h := q7 (fun i ↦ b i = true) (fun i ↦ f i.val)
  rw [ha, ← hi, sum_subtype_ne_eq] at h
  linarith only [h]
theorem sum_forwardInactiveCompetitor_eq {n : ℕ} (d : DiagonalScorePairs n)
    {flag : OffDiagonalCellIndex n → Bool} {j : Fin n}
    (q : ForwardInactiveColumnIndex flag j) :
    (∑ t : {t : ForwardInactiveColumnIndex flag j // t ≠ q},
      forwardInactiveColumnThreshold d t.val) =
      (∑ i, (diagonalPairAt d i).1) - (diagonalPairAt d j).1 -
        forwardMaskOmittedMass d flag j - forwardInactiveColumnThreshold d q := by
  rw [sum_subtype_ne_eq, sum_forwardInactiveColumn_eq]
theorem forwardKeptCompetitorMass_ge {n : ℕ} (d : DiagonalScorePairs n)
    {flag : OffDiagonalCellIndex n → Bool} {P : Finset (Fin n)} {j : Fin n}
    (t : ForwardKeptColumnIndex flag P j) (hx : ∀ i, 0 ≤ (diagonalPairAt d i).1) :
    (∑ i, (diagonalPairAt d i).1) - (diagonalPairAt d j).1 -
        forwardMaskOmittedMass d flag j - (∑ i ∈ P, (diagonalPairAt d i).1) -
        forwardInactiveColumnThreshold d t.val ≤ forwardKeptCompetitorMass d t := by
  classical
  let f (i : Fin n) := (diagonalPairAt d i).1
  let g (q : ForwardInactiveColumnIndex flag j) := forwardInactiveColumnThreshold d q
  let p (q : ForwardInactiveColumnIndex flag j) := forwardInactiveColumnMan q ∉ P
  let e (q : {q // ¬ p q}) := forwardInactiveColumnMan q.val
  have hinj : z4 e := fun _ _ h ↦
    Subtype.ext (forwardInactiveColumnMan_injective flag j h)
  have hsubset : z1.image e ⊆ P := by
    intro i hi
    obtain ⟨q, _, rfl⟩ := qi.mp hi
    exact not_not.mp q.property
  have homit : (∑ q : {q // ¬ p q}, g q.val) ≤ ∑ i ∈ P, f i := calc
    _ = ∑ i ∈ z1.image e, f i :=
      (xs fun _ _ _ _ h ↦ hinj h).symm
    _ ≤ _ := zj hsubset (fun i _ _ ↦ hx i)
  have hsplit := q7 p g
  change (∑ q : {q // p q}, g q.val) + (∑ q : {q // ¬ p q}, g q.val) =
    (∑ q : ForwardInactiveColumnIndex flag j, forwardInactiveColumnThreshold d q) at hsplit
  rw [sum_forwardInactiveColumn_eq] at hsplit
  have htarget := sum_subtype_ne_eq (fun q : {q // p q} ↦ g q.val) t
  change _ ≤ ∑ q : {q : {q // p q} // q ≠ t}, g q.val.val
  linarith only [homit, hsplit, htarget]
theorem sum_forwardMaskForbiddenTargets_reverseSpouseWeights {n : ℕ} (μ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool) (w : Fin n)
    (hx : ∀ i, 0 ≤ (diagonalPairAt d i).1) (hX : 0 < ∑ i, (diagonalPairAt d i).1) :
    (∑ i ∈ forwardMaskForbiddenTargets μ flag w, reverseSpouseWeights μ d i) = z0 (((diagonalPairAt d (μ.symm w)).1 +
        forwardMaskOmittedMass d flag (μ.symm w)) / (∑ i, (diagonalPairAt d i).1)) := by
  classical
  let F := forwardMaskForbiddenTargets μ flag w
  let f (i : Fin n) := (diagonalPairAt d i).1
  let X := ∑ i, f i
  let j := μ.symm w
  let a (q : ForwardInactiveColumnIndex flag j) := μ (forwardInactiveColumnMan q)
  have hinj : z4 a := fun _ _ h ↦
    forwardInactiveColumnMan_injective flag j (μ.injective h)
  have himage : z1.image a = Fᶜ := by
    ext i
    rw [qi, xl]
    constructor
    · rintro ⟨q, _, rfl⟩
      exact (notMem_forwardMaskForbiddenTargets_iff μ flag w _).mpr
        ⟨q, (μ.symm_apply_apply _).symm⟩
    · intro hi
      obtain ⟨q, hq⟩ := (notMem_forwardMaskForbiddenTargets_iff μ flag w i).mp hi
      exact ⟨q, zt _, (congrArg μ hq).trans (μ.apply_symm_apply i)⟩
  have hinactive : (∑ i ∈ Fᶜ, f (μ.symm i)) =
      ∑ q : ForwardInactiveColumnIndex flag j, forwardInactiveColumnThreshold d q := calc
    _ = ∑ i ∈ z1.image a, f (μ.symm i) := by rw [himage]
    _ = _ := by
      rw [xs fun _ _ _ _ h ↦ hinj h]
      simp only [a, Equiv.symm_apply_apply, f, forwardInactiveColumnThreshold]
  have htotal : (∑ i, f (μ.symm i)) = X := μ.symm.sum_comp f
  have hsplit := Finset.sum_add_sum_compl F (fun i ↦ f (μ.symm i))
  rw [hinactive, htotal, sum_forwardInactiveColumn_eq] at hsplit
  have hF : (∑ i ∈ F, f (μ.symm i)) = f j + forwardMaskOmittedMass d flag j := by
    linarith only [hsplit]
  change (∑ i ∈ F, z0 (f (μ.symm i) / X)) = z0 ((f j + forwardMaskOmittedMass d flag j) / X)
  rw [← zr (fun i _ ↦ div_nonneg (hx (μ.symm i)) hX.le),
    ← xd, hF]
end AbunLP
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbunLP
theorem map_forwardMaskRevealLaw {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (U : Set (ForwardRevealedMaleScores flag))
    (hU : MeasurableSet U) :
    Measure.map (forwardRevealWithColumns flag) (forwardMaskRevealLaw d flag U) =
      ((forwardScoreMaskActiveMaleLaw d flag).restrict U).prod
        (forwardScoreMaskInactiveColumnLaw d flag) := by
  let V : Set (ForwardRevealedMaleScores flag × ForwardInactiveColumns flag) := U ×ˢ univ
  have hpre : forwardRevealWithColumns flag ⁻¹' V =
      (Prod.fst ∘ forwardScoreMaskRevealAndInactive flag) ⁻¹' U := by
    ext z
    simp [V, forwardRevealWithColumns]
  unfold forwardMaskRevealLaw
  rw [← hpre, ← Measure.restrict_map (measurable_forwardRevealWithColumns flag)
    (hU.prod MeasurableSet.univ)]
  change (Measure.map _ _).restrict V = _
  rw [show Measure.map (forwardRevealWithColumns flag)
      (((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
        (forwardScoreMaskEvent d flag)) = _ from
    map_forwardScoreMaskRevealAndInactiveColumns d flag]
  dsimp only [V]
  rw [← Measure.prod_restrict, Measure.restrict_univ]
theorem forwardMaskRevealLaw_measure_le_of_column_sections {n : ℕ}
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (hU : MeasurableSet U)
    (hy0 : ∀ i, 0 ≤ (diagonalPairAt d i).2) (hy1 : ∀ i, (diagonalPairAt d i).2 < 1)
    {E : Set (OffDiagonalScorePairs n)}
    (V : Set (ForwardRevealedMaleScores flag × ForwardInactiveColumns flag))
    (hV : MeasurableSet V) {b : ℝ≥0∞}
    (hsub : E ≤ᵐ[forwardMaskRevealLaw d flag U] forwardRevealWithColumns flag ⁻¹' V)
    (hb : ∀ a ∈ U, (Measure.pi (normalizedForwardInactiveColumnLaw d flag))
      (Prod.mk a ⁻¹' V) ≤ b) :
    forwardMaskRevealLaw d flag U E ≤
      ((forwardScoreMaskActiveMaleLaw d flag) U * (forwardScoreMaskInactiveColumnLaw d flag) univ) *
        b := by
  let R := forwardScoreMaskActiveMaleLaw d flag
  let L := forwardScoreMaskInactiveColumnLaw d flag
  have (i : Fin n) : IsProbabilityMeasure (normalizedForwardInactiveColumnLaw d flag i) :=
    normalizedForwardInactiveColumnLaw_isProbabilityMeasure d flag i (hy0 i) (hy1 i)
  calc
    _ ≤ forwardMaskRevealLaw d flag U (forwardRevealWithColumns flag ⁻¹' V) :=
      measure_mono_ae hsub
    _ = ((R.restrict U).prod L) V := by
      rw [← Measure.map_apply (measurable_forwardRevealWithColumns flag) hV,
        map_forwardMaskRevealLaw d flag U hU]
    _ = ∫⁻ a in U, L (Prod.mk a ⁻¹' V) ∂ R := Measure.prod_apply hV
    _ ≤ ∫⁻ _ in U, L univ * b ∂ R := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with a ha
      change forwardScoreMaskInactiveColumnLaw d flag _ ≤
        forwardScoreMaskInactiveColumnLaw d flag univ * b
      rw [forwardScoreMaskInactiveColumnLaw_eq_smul d flag hy0 hy1, Measure.smul_apply,
        Measure.smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, mul_one]
      exact mul_le_mul_right (hb a ha) _
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]; ac_rfl
theorem measure_pi_markedColumn_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (ν i)] (S : Finset ι) (B : ∀ i, Set (β i))
    (p : ι → ℝ≥0∞) (w : ι) (hw : w ∈ S) (cross : Set (β w)) (a : ℝ≥0∞)
    (hB : ∀ i ∈ S, ν i (B i) ≤ p i) (hcross : ν w cross ≤ p w * a) :
    (Measure.pi ν) {z | (∀ i ∈ S, z i ∈ B i) ∧ z w ∈ cross} ≤
      (∏ i ∈ S, p i) * a := by
  let C (i : ι) : Set (β i) :=
    if h : i = w then h.symm ▸ cross else if i ∈ S then B i else univ
  have hsub : {z | (∀ i ∈ S, z i ∈ B i) ∧ z w ∈ cross} ⊆ univ.pi C := by
    intro z hz
    refine mem_pi.mpr fun i _ ↦ ?_
    by_cases h : i = w
    · subst i
      simpa only [C, dif_pos rfl] using hz.2
    · by_cases hi : i ∈ S
      · simpa only [C, dif_neg h, if_pos hi] using hz.1 i hi
      · simp only [C, dif_neg h, if_neg hi, mem_univ]
  calc
    _ ≤ (Measure.pi ν) (univ.pi C) := measure_mono hsub
    _ = ∏ i, ν i (C i) := Measure.pi_pi ν C
    _ ≤ ∏ i, if i ∈ S then p i * (if i = w then a else 1) else 1 := by
      refine x7 fun i _ ↦ ?_
      by_cases h : i = w
      · subst i
        simpa only [C, dif_pos rfl, if_pos rfl, if_pos hw, ite_true] using hcross
      · by_cases hi : i ∈ S
        · simpa only [C, dif_neg h, if_pos hi, if_neg h, mul_one] using hB i hi
        · simp only [C, dif_neg h, if_neg hi, measure_univ, le_refl]
    _ = _ := by
      rw [j3, jg, zq,
        Finset.prod_ite_eq_of_mem' S w _ hw]
theorem measure_pi_exists_markedColumn_le {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (ν i)] (S : Finset ι) (P : Finset τ)
    (B : ∀ i, Set (β i)) (cross : ∀ (_ : τ) i, Set (β i)) (p : ι → ℝ≥0∞) (a : τ → ℝ≥0∞)
    (hB : ∀ i ∈ S, ν i (B i) ≤ p i)
    (hcross : ∀ m ∈ P, ∀ i ∈ S, ν i (cross m i) ≤ p i * a m) :
    (Measure.pi ν) {z | (∀ i ∈ S, z i ∈ B i) ∧ ∃ m ∈ P, ∃ i ∈ S, z i ∈ cross m i} ≤
      (∏ i ∈ S, p i) * (S.card : ℝ≥0∞) * ∑ m ∈ P, a m := by
  classical
  let E (q : P × S) : Set ((i : ι) → β i) :=
    {z | (∀ i ∈ S, z i ∈ B i) ∧ z q.2.val ∈ cross q.1.val q.2.val}
  have hsub : {z | (∀ i ∈ S, z i ∈ B i) ∧ ∃ m ∈ P, ∃ i ∈ S, z i ∈ cross m i} ⊆
      ⋃ q, E q := by
    rintro z ⟨h, m, hm, i, hi, hc⟩
    exact mem_iUnion.mpr ⟨⟨⟨m, hm⟩, ⟨i, hi⟩⟩, h, hc⟩
  calc
    _ ≤ ∑ q : P × S, (Measure.pi ν) (E q) :=
      (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ q : P × S, (∏ i ∈ S, p i) * a q.1.val := za fun q _ ↦ measure_pi_markedColumn_le ν S B p q.2.val q.2.property
        (cross q.1.val q.2.val) (a q.1.val) hB (hcross _ q.1.property _ q.2.property)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [ze, zm, zw, nsmul_eq_mul]
      simp_rw [← mul_assoc]
      rw [← zh, Finset.sum_coe_sort]
      ac_rfl
end AbunLP
end

section
open MeasureTheory Set StableMarriage
namespace AbunLP
theorem measurable_forwardPivotIncrement {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (ρ : Matching n) (m : Fin n) :
    Measurable (fun a ↦ forwardPivotIncrement d flag ρ a m) := by
  by_cases hm : ρ m ≠ m
  · let q : OffDiagonalCellIndex n := ⟨(m, ρ m), hm.symm⟩
    by_cases hq : flag q = true
    · have hq' : flag (⟨(m, ρ m), hm.symm⟩ : OffDiagonalCellIndex n) = true := hq
      have he : Measurable (fun a : ForwardRevealedMaleScores flag ↦ a ⟨q, hq⟩) :=
        measurable_pi_apply _
      simpa only [forwardPivotIncrement, dif_pos hm, dif_pos hq'] using
        he.sub_const (diagonalPairAt d m).1
    · have hq' : flag (⟨(m, ρ m), hm.symm⟩ : OffDiagonalCellIndex n) ≠ true := hq
      simp only [forwardPivotIncrement, dif_pos hm, dif_neg hq']
      exact measurable_const
  · simp only [forwardPivotIncrement, dif_neg hm]
    exact measurable_const
end AbunLP
end

section
open StableMarriage
namespace AbunLP
variable {n : ℕ} {p : Profile n} {A N : Matching n} {ρ : Equiv.Perm (Fin n)}
private def IsPivotCrossBlocker (p : Profile n) (A N : Matching n) (ρ : Equiv.Perm (Fin n))
    (m w : Fin n) : Prop :=
  ρ m ≠ m ∧ N.symm w ≠ A.symm w ∧
    p.manRank m w < p.manRank m (A (ρ m)) ∧ p.womanRank w m < p.womanRank w (N.symm w)
private theorem IsPivotCrossBlocker.old_partner_ne {m w : Fin n}
    (h : IsPivotCrossBlocker p A N ρ m w) (hfixed : ∀ m, ρ m ≠ m → N m = A m) :
    A m ≠ w := by
  rintro rfl
  apply h.2.1
  rw [← hfixed m h.1, N.symm_apply_apply, hfixed m h.1, A.symm_apply_apply]
theorem IsPivotCrossBlocker.manRank_old_lt {m w : Fin n}
    (h : IsPivotCrossBlocker p A N ρ m w) (hN : IsStable p N)
    (hfixed : ∀ m, ρ m ≠ m → N m = A m) :
    p.manRank m (A m) < p.manRank m w := by
  have hne := h.old_partner_ne hfixed
  have hnot : ¬ p.manRank m w < p.manRank m (A m) := fun hlt ↦
    hN m w ⟨(hfixed m h.1).trans_ne hne, (hfixed m h.1).symm ▸ hlt, h.2.2.2⟩
  exact lt_of_le_of_ne (le_of_not_gt hnot) (fun heq ↦ hne ((p.manRank m).injective heq))
theorem IsPivotCrossBlocker.womanRank_old_lt {m w : Fin n}
    (h : IsPivotCrossBlocker p A N ρ m w) (hρ : IsExposedRotation p A ρ)
    (hN : IsStable p N) (hfixed : ∀ m, ρ m ≠ m → N m = A m) :
    p.womanRank w (A.symm w) < p.womanRank w m := by
  have hnot : ¬ p.womanRank w m < p.womanRank w (A.symm w) := fun hlt ↦
    (not_lt_of_ge ((IsSuccessor.min_rank ((IsExposedRotation.successor hρ) m h.1)) w ⟨h.manRank_old_lt hN hfixed, hlt⟩)) h.2.2.1
  apply lt_of_le_of_ne (le_of_not_gt hnot)
  intro heq
  have hh := (p.womanRank w).injective heq
  exact h.old_partner_ne hfixed ((congrArg A hh).symm.trans (A.apply_symm_apply w))
theorem isExposedRotation_iff_no_pivotCrossBlocker
    (hρ : IsExposedRotation p A ρ) (hN : IsStable p N)
    (hfixed : ∀ m, ρ m ≠ m → N m = A m) :
    IsExposedRotation p N ρ ↔ ∀ m w, ¬ IsPivotCrossBlocker p A N ρ m w := by
  constructor
  · intro he m w h
    have ht := hfixed (ρ m) (ρ.injective.ne h.1)
    have hman : p.manRank m (N m) < p.manRank m w := by
      rw [hfixed m h.1]
      exact h.manRank_old_lt hN hfixed
    have hle := (IsSuccessor.min_rank ((IsExposedRotation.successor he) m h.1)) w ⟨hman, h.2.2.2⟩
    rw [ht] at hle
    exact (not_lt_of_ge hle) h.2.2.1
  · intro h
    refine (IsExposedRotation.mk ((IsExposedRotation.isCycle hρ)) (fun m hm ↦ ?_))
    have hold := hfixed m hm
    have ht := hfixed (ρ m) (ρ.injective.ne hm)
    have hs := (IsExposedRotation.successor hρ) m hm
    constructor
    · constructor
      · simpa only [hold, ht] using (IsSuccessor.eligible hs).1
      · have hinv := N.symm_apply_apply (ρ m)
        rw [ht] at hinv
        simpa only [ht, hinv, Equiv.symm_apply_apply] using (IsSuccessor.eligible hs).2
    · intro w hw
      by_cases hw' : N.symm w = A.symm w
      · have hwA : IsEligibleSuccessor p A m w :=
          ⟨by simpa only [hold] using hw.1, by simpa only [hw'] using hw.2⟩
        simpa only [ht] using (IsSuccessor.min_rank hs) w hwA
      · apply le_of_not_gt
        intro hlt
        exact h m w ⟨hm, hw', by simpa only [ht] using hlt, hw.2⟩
private def IsPivotCrossRectangle (x : ScoreProfile n) (A N : Matching n)
    (ρ : Equiv.Perm (Fin n)) (m w : Fin n) : Prop :=
  ρ m ≠ m ∧ N.symm w ≠ A.symm w ∧
    x (.inl m) (A m) < x (.inl m) w ∧ x (.inl m) w < x (.inl m) (A (ρ m)) ∧
    x (.inr w) (A.symm w) < x (.inr w) m ∧ x (.inr w) m < x (.inr w) (N.symm w)
theorem isPivotCrossBlocker_iff_score_rectangle {x : ScoreProfile n}
    (hx : ∀ i, z4 (x i))
    (hρ : IsExposedRotation (profileOfScores x) A ρ) (hN : IsStable (profileOfScores x) N)
    (hfixed : ∀ m, ρ m ≠ m → N m = A m) (m w : Fin n) :
    IsPivotCrossBlocker (profileOfScores x) A N ρ m w ↔ IsPivotCrossRectangle x A N ρ m w := by
  let hm := rankPermutation_lt_iff (hx (.inl m))
  let hw := rankPermutation_lt_iff (hx (.inr w))
  exact ⟨fun h ↦ ⟨h.1, h.2.1, (hm _ _).mp (h.manRank_old_lt hN hfixed),
    (hm _ _).mp h.2.2.1, (hw _ _).mp (h.womanRank_old_lt hρ hN hfixed), (hw _ _).mp h.2.2.2⟩,
    fun ⟨ha, hb, _, hc, _, hd⟩ ↦ ⟨ha, hb, (hm _ _).mpr hc, (hw _ _).mpr hd⟩⟩
theorem isExposedRotation_profileOfScores_iff_no_pivotCrossRectangle {x : ScoreProfile n}
    (hx : ∀ i, z4 (x i))
    (hρ : IsExposedRotation (profileOfScores x) A ρ) (hN : IsScoreStable x N)
    (hfixed : ∀ m, ρ m ≠ m → N m = A m) :
    IsExposedRotation (profileOfScores x) N ρ ↔
      ∀ m w, ¬ IsPivotCrossRectangle x A N ρ m w := by
  have hstable := (isStable_profileOfScores_iff hx N).mpr hN
  simpa only [isPivotCrossBlocker_iff_score_rectangle hx hρ hstable hfixed] using
    isExposedRotation_iff_no_pivotCrossBlocker hρ hstable hfixed
end AbunLP
end

section
open StableMarriage
namespace AbunLP
variable {n : ℕ} {p : Profile n} {μ ρ σ : Matching n}
theorem undoReverseRotation_symm_apply (μ σ : Matching n) (w : Fin n) :
    (undoReverseRotation μ σ).symm w = μ.symm (σ w) :=
  rfl
theorem undoReverseRotation_apply_of_not_mem_support {m : Fin n} (hm : μ m ∉ σ.support) :
    undoReverseRotation μ σ m = μ m :=
  (undoReverseRotation μ σ).symm.injective <| calc
    (undoReverseRotation μ σ).symm (undoReverseRotation μ σ m) = m :=
      (undoReverseRotation μ σ).symm_apply_apply m
    _ = μ.symm (μ m) := (μ.symm_apply_apply m).symm
    _ = (undoReverseRotation μ σ).symm (μ m) := by
      rw [undoReverseRotation_symm_apply, Equiv.Perm.notMem_support.mp hm]
theorem exists_crossed_scores_of_not_exposed_after_reversePermutation {x : ScoreProfile n}
    (hx : ∀ i, z4 (x i)) (hμ : IsStable (profileOfScores x) μ)
    (hρ : IsExposedRotation (profileOfScores x) μ ρ)
    (hσ : RealizesSuccessorPermutation (swapProfile (profileOfScores x)) μ.symm σ)
    (hdisj : ∀ m ∈ ρ.support, μ m ∉ σ.support)
    (hfail : ¬ IsExposedRotation (profileOfScores x) (undoReverseRotation μ σ) ρ) :
    ∃ m ∈ ρ.support, ∃ w ∈ σ.support,
      x (.inl m) (μ m) < x (.inl m) w ∧
      x (.inl m) w < x (.inl m) (μ (ρ m)) ∧
      x (.inr w) (μ.symm w) < x (.inr w) m ∧
      x (.inr w) m < x (.inr w) (μ.symm (σ w)) :=
  have hfixed (m : Fin n) (hm : ρ m ≠ m) : undoReverseRotation μ σ m = μ m :=
    undoReverseRotation_apply_of_not_mem_support (hdisj m (Equiv.Perm.mem_support.mpr hm))
  have hN := (isStable_profileOfScores_iff hx _).mp (hσ.undo_stable hμ)
  Classical.byContradiction fun hnone ↦ hfail
    ((isExposedRotation_profileOfScores_iff_no_pivotCrossRectangle hx hρ hN hfixed).mpr
      fun m w hr ↦ hnone
        ⟨m, Equiv.Perm.mem_support.mpr hr.1, w,
          Equiv.Perm.mem_support.mpr fun he ↦ hr.2.1
            ((undoReverseRotation_symm_apply μ σ w).trans (congrArg μ.symm he)),
          by simpa only [undoReverseRotation_symm_apply] using hr.2.2⟩)
end AbunLP
end

section
open scoped BigOperators ENNReal
namespace AbunLP
theorem goodReverseSupportPermutations_weight_le_one {n : ℕ}
    (k : ℕ) (r : Fin n → ℝ≥0∞) (hr : ∑ i, r i = 1)
    (A : Finset (Fin n)) (F : Fin n → Finset (Fin n)) :
    (∑ σ ∈ goodReverseSupportPermutations k A F, ∏ i ∈ σ.support, r i) ≤ 1 := by
  classical
  refine (x6 ?_).trans (sum_supportPermutation_weights_le_one k r hr)
  intro σ hσ
  exact (xg σ).mpr (mem_goodReverseSupportPermutations.mp hσ).1
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
private def reverseMovedColumns {n : ℕ} (μ σ : Matching n) : Finset (Fin n) :=
  σ.support.map μ.symm.toEmbedding
theorem mem_reverseMovedColumns {n : ℕ} (μ σ : Matching n) (i : Fin n) :
    i ∈ reverseMovedColumns μ σ ↔ μ i ∈ σ.support := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := qo.mp h
    change μ.symm w = i at he
    rw [← he, Equiv.apply_symm_apply]
    exact hw
  · intro h
    exact qo.mpr ⟨μ i, h, μ.symm_apply_apply i⟩
private def reverseCompatibilityCover {n : ℕ} (μ ρ σ : Matching n) (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) :
    Set (ForwardRevealedMaleScores flag × ForwardInactiveColumns flag) :=
  {z | (∀ i ∈ reverseMovedColumns μ σ, z.2 i ∈
      forwardInactiveRelaxedReverseArcEvent d flag ρ.support i (μ.symm (σ (μ i)))) ∧
    ∃ m ∈ ρ.support, ∃ i ∈ reverseMovedColumns μ σ,
      z.2 i ∈ forwardInactiveRelaxedCrossEvent d flag ρ.support i (μ.symm (σ (μ i))) m
        (forwardPivotIncrement d flag ρ z.1 m)}
set_option maxHeartbeats 800000 in
theorem measurableSet_reverseCompatibilityCover {n : ℕ} (μ ρ σ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool) :
    MeasurableSet (reverseCompatibilityCover μ ρ σ d flag) := by
  let S := reverseMovedColumns μ σ
  let B (i : Fin n) :=
    forwardInactiveRelaxedReverseArcEvent d flag ρ.support i (μ.symm (σ (μ i)))
  let V := ForwardRevealedMaleScores flag × ForwardInactiveColumns flag
  let E (m i : Fin n) : Set V := {z | z.2 i ∈
    forwardInactiveRelaxedCrossEvent d flag ρ.support i (μ.symm (σ (μ i))) m
      (forwardPivotIncrement d flag ρ z.1 m)}
  have he : reverseCompatibilityCover μ ρ σ d flag =
      (⋂ i : S, {z : V | z.2 i.val ∈ B i.val}) ∩
        (⋃ m : ρ.support, ⋃ i : S, E m.val i.val) := by
    ext z
    constructor
    · rintro ⟨h, m, hm, i, hi, hc⟩
      exact ⟨mem_iInter.mpr (fun i ↦ h i.val i.property),
        mem_iUnion.mpr ⟨⟨m, hm⟩, mem_iUnion.mpr ⟨⟨i, hi⟩, hc⟩⟩⟩
    · intro h
      obtain ⟨m, hm⟩ := mem_iUnion.mp h.2
      obtain ⟨i, hi⟩ := mem_iUnion.mp hm
      exact ⟨fun j hj ↦ mem_iInter.mp h.1 ⟨j, hj⟩, m.val, m.property, i.val, i.property, hi⟩
  rw [he]
  refine (MeasurableSet.iInter fun i ↦ ?_).inter
    (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun i ↦ ?_)
  · exact (measurableSet_forwardInactiveRelaxedReverseArcEvent d flag ρ.support i.val _).preimage
      ((measurable_pi_apply i.val).comp measurable_snd)
  · let g (z : V) : ForwardRevealedMaleScores flag ×
        (ForwardInactiveColumnIndex flag i.val → ℝ × ℝ) := (z.1, z.2 i.val)
    have hg : Measurable g :=
      measurable_fst.prodMk ((measurable_pi_apply i.val).comp measurable_snd)
    let dx : ForwardRevealedMaleScores flag → ℝ := fun v ↦ forwardPivotIncrement d flag ρ v m.val
    have hdx : Measurable dx := measurable_forwardPivotIncrement d flag ρ m.val
    let F : Set (ForwardRevealedMaleScores flag ×
        (ForwardInactiveColumnIndex flag i.val → ℝ × ℝ)) := {z | z.2 ∈
      forwardInactiveRelaxedCrossEvent d flag ρ.support i.val (μ.symm (σ (μ i.val))) m.val
        (dx z.1)}
    have hF := @measurableSet_forwardInactiveRelaxedCrossEvent_varying n
      (ForwardRevealedMaleScores flag) inferInstance d flag ρ.support i.val
      (μ.symm (σ (μ i.val))) m.val dx hdx
    change MeasurableSet (g ⁻¹' F)
    exact hF.preimage hg
theorem measure_reverseCompatibilityCover_section_le {n : ℕ} (μ ρ σ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (v : ForwardRevealedMaleScores flag)
    (hy0 : ∀ i, 0 ≤ (diagonalPairAt d i).2) (hy1 : ∀ i, (diagonalPairAt d i).2 < 1)
    (hx : ∀ i, (diagonalPairAt d i).1 ∈ Icc 0 1)
    (hX : 0 < ∑ i, (diagonalPairAt d i).1) {a D : ℝ} (ha : 0 < a)
    (hcomp : ∀ i (t : ForwardKeptColumnIndex flag ρ.support i),
      (∑ j, (diagonalPairAt d j).1) / a ≤ forwardKeptCompetitorMass d t)
    (hΔ0 : ∀ m ∈ ρ.support, 0 ≤ forwardPivotIncrement d flag ρ v m)
    (hΔ : (∑ m ∈ ρ.support, forwardPivotIncrement d flag ρ v m) ≤ D) :
    let X := ∑ i, (diagonalPairAt d i).1
    (Measure.pi (normalizedForwardInactiveColumnLaw d flag))
      (Prod.mk v ⁻¹' reverseCompatibilityCover μ ρ σ d flag) ≤
      (z0 a ^ σ.support.card * ∏ i ∈ σ.support, reverseSpouseWeights μ d i) *
        (σ.support.card : ℝ≥0∞) * z0 (a * D / X) := by
  intro X
  let L := normalizedForwardInactiveColumnLaw d flag
  let : ∀ i : Fin n, IsProbabilityMeasure (L i) := fun i ↦
    normalizedForwardInactiveColumnLaw_isProbabilityMeasure d flag i (hy0 i) (hy1 i)
  let S := reverseMovedColumns μ σ
  let j (i : Fin n) := μ.symm (σ (μ i))
  let B (i : Fin n) := forwardInactiveRelaxedReverseArcEvent d flag ρ.support i (j i)
  let dx (m : Fin n) := forwardPivotIncrement d flag ρ v m
  let C (m i : Fin n) := forwardInactiveRelaxedCrossEvent d flag ρ.support i (j i) m (dx m)
  let p (i : Fin n) := z0 a * reverseSpouseWeights μ d (σ (μ i))
  let b (m : Fin n) := z0 (a * dx m / X)
  have hp : (∏ i ∈ S, p i) = z0 a ^ σ.support.card * ∏ i ∈ σ.support, reverseSpouseWeights μ d i := by
    change (∏ i ∈ σ.support.map μ.symm.toEmbedding, p i) = _
    rw [Finset.prod_map]
    simp only [p, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    rw [σ.prod_comp σ.support (fun i ↦ z0 a * reverseSpouseWeights μ d i)
      (fun _ h ↦ Equiv.Perm.mem_support.mpr h), zq, x5]
  have hb : (∑ m ∈ ρ.support, b m) ≤ z0 (a * D / X) := by
    change (∑ m ∈ ρ.support, z0 (a * dx m / X)) ≤ _
    rw [← zr (fun m hm ↦
      div_nonneg (mul_nonneg ha.le (hΔ0 m hm)) hX.le), ← xd, ← zh]
    exact z5 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΔ ha.le) hX.le)
  calc
    _ ≤ (∏ i ∈ S, p i) * (S.card : ℝ≥0∞) * ∑ m ∈ ρ.support, b m :=
      measure_pi_exists_markedColumn_le L S ρ.support B C p b
        (fun i _ ↦ normalizedForwardInactiveColumnLaw_relaxedReverseArc_le d flag ρ.support i
          (j i) (hy0 i) (hy1 i) hx hX ha (fun t _ ↦ hcomp i t))
        (fun m hm i _ ↦ normalizedForwardInactiveColumnLaw_relaxedCross_le d flag ρ.support i
          (j i) m (hy0 i) (hy1 i) hx hX ha (hΔ0 m hm) (fun t _ ↦ hcomp i t))
    _ ≤ _ := by
      rw [hp, show S.card = σ.support.card from Finset.card_map _]
      exact mul_le_mul_right hb _
private def incompatibleReversePermutationEvent {n : ℕ} (μ ρ σ : Matching n)
    (d : DiagonalScorePairs n) : Set (OffDiagonalScorePairs n) :=
  {z | let p := profileOfScores ((splitScorePairs μ).symm (d, z))
       RealizesSuccessorPermutation (swapProfile p) μ.symm σ ∧
         ¬ IsExposedRotation p (undoReverseRotation μ σ) ρ}
theorem incompatibleReversePermutationEvent_ae_le_cover {n : ℕ}
    (μ ρ σ : Matching n) (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag))
    (ht : ∀ᵐ z ∂(offDiagonalScoreLaw n),
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r))
    (hρ : ∀ᵐ z ∂forwardMaskRevealLaw d flag U,
      IsExposedRotation (profileOfScores ((splitScorePairs μ).symm (d, z))) μ ρ)
    (hdisj : ∀ m ∈ ρ.support, μ m ∉ σ.support) :
    incompatibleReversePermutationEvent μ ρ σ d ≤ᵐ[forwardMaskRevealLaw d flag U]
      forwardRevealWithColumns flag ⁻¹' reverseCompatibilityCover μ ρ σ d flag := by
  have hnon : MeasurableSet (offDiagonalNonblocking d) :=
    MeasurableSet.univ_pi fun _ ↦ (measurableSet_Iio.prod measurableSet_Iio).compl
  unfold forwardMaskRevealLaw at hρ ⊢
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem (measurableSet_forwardScoreMaskEvent d flag)),
    ae_restrict_of_ae (ae_restrict_of_ae (ae_restrict_mem hnon)),
    ae_restrict_of_ae (ae_restrict_of_ae (ae_restrict_of_ae ht)), hρ]
    with z hzmask hzstable hzt hze hbad
  let x := (splitScorePairs μ).symm (d, z)
  have he : splitScorePairs μ x = (d, z) := (splitScorePairs μ).apply_symm_apply _
  have hdiag (i : Fin n) : diagonalPairAt d i = (x (.inl i) (μ i), x (.inr (μ i)) i) := by
    simpa only [he] using diagonalPairAt_splitScorePairs μ x i
  have hs : IsScoreStable x μ := (isScoreStable_iff_splitScorePairs μ x).2
    (by simpa only [he] using hzstable)
  have hmask : (splitScorePairs μ x).2 ∈ forwardScoreMaskEvent (splitScorePairs μ x).1 flag :=
    by simpa only [he] using hzmask
  have hkept (w : Fin n) (hw : w ∈ σ.support) : μ.symm (σ w) ∉ ρ.support := by
    intro hm
    apply hdisj _ hm
    rw [Equiv.apply_symm_apply]
    exact Equiv.Perm.mem_support.mpr (σ.injective.ne (Equiv.Perm.mem_support.mp hw))
  let v := (forwardRevealWithColumns flag z).1
  let b := (forwardRevealWithColumns flag z).2
  have harc (i : Fin n) (hi : i ∈ reverseMovedColumns μ σ) :
      b i ∈ forwardInactiveReverseArcEvent d flag i (μ.symm (σ (μ i))) := by
    have hw := (mem_reverseMovedColumns μ σ i).mp hi
    have hne : μ.symm (σ (μ i)) ≠ i := fun e ↦
      Equiv.Perm.mem_support.mp hw (by simpa only [Equiv.apply_symm_apply] using congrArg μ e)
    have h := (isSuccessor_swapProfile_iff_forwardInactiveReverseArcEvent μ x flag hs hzt hmask
      i _ hne).mp (hbad.1 (μ i) hw)
    rw [he] at h
    exact h
  change (∀ i ∈ reverseMovedColumns μ σ, b i ∈ _) ∧ ∃ m ∈ ρ.support, ∃ i ∈
    reverseMovedColumns μ σ, b i ∈ forwardInactiveRelaxedCrossEvent d flag ρ.support i
      (μ.symm (σ (μ i))) m (forwardPivotIncrement d flag ρ v m)
  refine ⟨fun i hi ↦ forwardInactiveReverseArcEvent_subset_relaxed d flag ρ.support i _
    (hkept _ ((mem_reverseMovedColumns μ σ i).mp hi)) (harc i hi), ?_⟩
  obtain ⟨m, hm, w, hw, hmlo, hmhi, hwlo, hwhi⟩ :=
    exists_crossed_scores_of_not_exposed_after_reversePermutation hzt
      ((isStable_profileOfScores_iff hzt μ).mpr hs) hze hbad.1 hdisj hbad.2
  let i := μ.symm w
  have hiw : μ i = w := μ.apply_symm_apply w
  have hi : i ∈ reverseMovedColumns μ σ := (mem_reverseMovedColumns μ σ i).mpr (hiw.symm ▸ hw)
  have hne : m ≠ i := fun e ↦ hdisj m hm (e.symm ▸ (hiw.symm ▸ hw))
  let q : OffDiagonalCellIndex n := ⟨(m, i), hne⟩
  have hflag : flag q ≠ true := by
    intro hf
    have hh := mem_pi.mp hzmask q (mem_univ _)
    change z q ∈ forwardScoreCellFlagEvent (diagonalPairAt d m).1
      (diagonalPairAt d i).2 (flag q) at hh
    rw [hf, forwardScoreCellFlagEvent, if_pos rfl, forwardEligibleScoreCell, hdiag] at hh
    have hq : z q = (x (.inl m) w, x (.inr w) m) := by
      simpa only [he, show μ q.val.2 = w from hiw] using splitScorePairs_offDiagonal_apply μ x q
    have hlt := (mem_prod.mp hh).2
    rw [hq, hdiag i, hiw] at hlt
    exact hwlo.not_gt (show x (.inr w) m < x (.inr w) i from hlt)
  let c : ForwardInactiveColumnIndex flag i := ⟨⟨q, hflag⟩, rfl⟩
  obtain ⟨t, ht'⟩ := mem_iUnion.mp (harc i hi)
  have htLabel : forwardInactiveColumnMan t.val = μ.symm (σ (μ i)) := t.property
  have hcell (u : ForwardInactiveColumnIndex flag i) :
      b i u = (x (.inl (forwardInactiveColumnMan u)) w, x (.inr w) (forwardInactiveColumnMan u)) := by
    change z u.val.val = _
    simpa only [he, u.property, hiw] using splitScorePairs_offDiagonal_apply μ x u.val.val
  have hdx : forwardPivotIncrement d flag ρ v m =
      x (.inl m) (μ (ρ m)) - x (.inl m) (μ m) := by
    simpa only [he] using forwardPivotIncrement_eq_of_exposed μ ρ x flag hzt hmask hze
      (Equiv.Perm.mem_support.mp hm)
  refine ⟨m, hm, i, hi, mem_forwardInactiveRelaxedCrossEvent_of_reverseArc t.val c
    htLabel rfl (hkept _ (hiw.symm ▸ hw)) hm ht' ?_⟩
  rw [reverseCompatibilityRectangle, hcell c, hcell t.val, hdx, hdiag, hdiag, htLabel, hiw]
  simp only [forwardInactiveColumnMan, c, q, mem_prod, mem_Ioo]
  refine ⟨⟨hmlo, ?_⟩, ⟨hwlo, ?_⟩⟩
  · linarith only [show x (.inl m) w < x (.inl m) (μ (ρ m)) from hmhi]
  · linarith only [show x (.inr w) m < x (.inr w) (μ.symm (σ w)) from hwhi]
private structure ReverseCompatibilityControls {n : ℕ} (μ ρ : Matching n) (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (U : Set (ForwardRevealedMaleScores flag))
    (a D : ℝ) : Prop where
  measurable_reveal : MeasurableSet U
  female_nonneg : ∀ i, 0 ≤ (diagonalPairAt d i).2
  female_lt_one : ∀ i, (diagonalPairAt d i).2 < 1
  male_mem : ∀ i, (diagonalPairAt d i).1 ∈ Icc 0 1
  male_total_pos : 0 < ∑ i, (diagonalPairAt d i).1
  inflation_pos : 0 < a
  kept_mass : ∀ i (t : ForwardKeptColumnIndex flag ρ.support i),
    (∑ j, (diagonalPairAt d j).1) / a ≤ forwardKeptCompetitorMass d t
  increment_nonneg : ∀ v ∈ U, ∀ m ∈ ρ.support, 0 ≤ forwardPivotIncrement d flag ρ v m
  increment_sum_le : ∀ v ∈ U, (∑ m ∈ ρ.support, forwardPivotIncrement d flag ρ v m) ≤ D
  tie_free : ∀ᵐ z ∂(offDiagonalScoreLaw n),
    ∀ r, z4 ((splitScorePairs μ).symm (d, z) r)
  pivot_exposed : ∀ᵐ z ∂forwardMaskRevealLaw d flag U,
    IsExposedRotation (profileOfScores ((splitScorePairs μ).symm (d, z))) μ ρ
theorem measure_incompatibleReversePermutationEvent_le {n : ℕ} (μ ρ σ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) {a D : ℝ}
    (h : ReverseCompatibilityControls μ ρ d flag U a D)
    (hdisj : ∀ m ∈ ρ.support, μ m ∉ σ.support) :
    let X := ∑ i, (diagonalPairAt d i).1
    (forwardMaskRevealLaw d flag U) (incompatibleReversePermutationEvent μ ρ σ d) ≤
      (forwardMaskRevealLaw d flag U) univ *
        ((z0 a ^ σ.support.card * ∏ i ∈ σ.support, reverseSpouseWeights μ d i) *
          (σ.support.card : ℝ≥0∞) * z0 (a * D / X)) := by
  intro X
  rw [forwardMaskRevealLaw_univ μ d flag U h.measurable_reveal h.female_nonneg h.female_lt_one
    h.tie_free]
  exact forwardMaskRevealLaw_measure_le_of_column_sections d flag U h.measurable_reveal
    h.female_nonneg h.female_lt_one (reverseCompatibilityCover μ ρ σ d flag)
    (measurableSet_reverseCompatibilityCover μ ρ σ d flag)
    (incompatibleReversePermutationEvent_ae_le_cover μ ρ σ d flag U h.tie_free h.pivot_exposed hdisj)
    (fun v hv ↦ measure_reverseCompatibilityCover_section_le μ ρ σ d flag v h.female_nonneg
      h.female_lt_one h.male_mem h.male_total_pos h.inflation_pos h.kept_mass
      (h.increment_nonneg v hv) (h.increment_sum_le v hv))
theorem sum_measure_incompatibleReversePermutationEvent_le {n : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (k : ℕ) {a D : ℝ}
    (h : ReverseCompatibilityControls μ ρ d flag U a D) :
    let X := ∑ i, (diagonalPairAt d i).1
    let S := goodReverseSupportPermutations k (ρ.support.map μ.toEmbedding)
      (forwardMaskForbiddenTargets μ flag)
    (∑ σ ∈ S, (forwardMaskRevealLaw d flag U) (incompatibleReversePermutationEvent μ ρ σ d)) ≤
      (forwardMaskRevealLaw d flag U) univ *
        (z0 a ^ k * (k : ℝ≥0∞) * z0 (a * D / X)) := by
  intro X S
  let ν := forwardMaskRevealLaw d flag U
  let c := z0 a ^ k * (k : ℝ≥0∞) * z0 (a * D / X)
  let r := reverseSpouseWeights μ d
  calc
    _ ≤ ∑ σ ∈ S, (ν univ * c) * ∏ i ∈ σ.support, r i := by
      refine za fun σ hσ ↦ ?_
      have hs := mem_goodReverseSupportPermutations.mp hσ
      have hd (m : Fin n) (hm : m ∈ ρ.support) : μ m ∉ σ.support :=
        fun ht ↦ (hs.2 (μ m) ht).1 (qo.mpr ⟨m, hm, rfl⟩)
      have hbad := measure_incompatibleReversePermutationEvent_le μ ρ σ d flag U h hd
      dsimp only at hbad
      rw [hs.1] at hbad
      refine hbad.trans_eq ?_
      dsimp only [c, ν, r, X]
      ac_rfl
    _ = (ν univ * c) * ∑ σ ∈ S, ∏ i ∈ σ.support, r i := (zh ..).symm
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_right
        (goodReverseSupportPermutations_weight_le_one k r
          (sum_reverseSpouseWeights μ d (fun i ↦ (h.male_mem i).1) h.male_total_pos) _ _) (ν univ * c)
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
private def compatibleReversePermutationEvent {n : ℕ} (μ ρ σ : Matching n)
    (d : DiagonalScorePairs n) : Set (OffDiagonalScorePairs n) :=
  {z | let p := profileOfScores ((splitScorePairs μ).symm (d, z))
       RealizesSuccessorPermutation (swapProfile p) μ.symm σ ∧
         IsExposedRotation p (undoReverseRotation μ σ) ρ}
private theorem measurable_reconstructedProfile {n : ℕ} (μ : Matching n)
    (d : DiagonalScorePairs n) : Measurable (fun z : OffDiagonalScorePairs n ↦
      profileOfScores ((splitScorePairs μ).symm (d, z))) :=
  (measurable_profileOfScores n).comp
    ((splitScorePairs μ).symm.measurable.comp (measurable_const.prodMk measurable_id))
theorem measurableSet_compatibleReversePermutationEvent {n : ℕ} (μ ρ σ : Matching n)
    (d : DiagonalScorePairs n) : MeasurableSet (compatibleReversePermutationEvent μ ρ σ d) :=
  measurable_reconstructedProfile μ d (MeasurableSet.of_discrete : MeasurableSet
    {p : Profile n | RealizesSuccessorPermutation (swapProfile p) μ.symm σ ∧
      IsExposedRotation p (undoReverseRotation μ σ) ρ})
theorem measurableSet_incompatibleReversePermutationEvent {n : ℕ} (μ ρ σ : Matching n)
    (d : DiagonalScorePairs n) : MeasurableSet (incompatibleReversePermutationEvent μ ρ σ d) :=
  measurable_reconstructedProfile μ d (MeasurableSet.of_discrete : MeasurableSet
    {p : Profile n | RealizesSuccessorPermutation (swapProfile p) μ.symm σ ∧
      ¬ IsExposedRotation p (undoReverseRotation μ σ) ρ})
theorem lintegral_card_compatibleReversePermutations {n : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (S : Finset (Matching n)) (ν : Measure (OffDiagonalScorePairs n)) :
    (∫⁻ z, ((compatibleReversePermutations S
      (profileOfScores ((splitScorePairs μ).symm (d, z))) μ ρ).card : ℝ≥0∞) ∂ν) =
      ∑ σ ∈ S, ν (compatibleReversePermutationEvent μ ρ σ d) := by
  classical
  let E := fun σ ↦ compatibleReversePermutationEvent μ ρ σ d
  have hpoint (z : OffDiagonalScorePairs n) :
      ((compatibleReversePermutations S (profileOfScores ((splitScorePairs μ).symm (d, z)))
        μ ρ).card : ℝ≥0∞) = ∑ σ ∈ S, (E σ).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
    calc
      _ = ∑ σ ∈ S.filter (fun σ ↦ z ∈ E σ), (1 : ℝ≥0∞) := by
        have he : compatibleReversePermutations S
            (profileOfScores ((splitScorePairs μ).symm (d, z))) μ ρ =
            S.filter (fun σ ↦ z ∈ E σ) := by
          ext σ
          rw [mem_compatibleReversePermutations]
          exact (z7 (s := S) (a := σ) (p := fun τ ↦ z ∈ E τ)).symm
        rw [he, ze, nsmul_eq_mul, mul_one]
      _ = _ := by simp only [zp, indicator_apply]
  simp_rw [hpoint]
  rw [lintegral_finsetSum _ (fun σ _ ↦ measurable_const.indicator
    (measurableSet_compatibleReversePermutationEvent μ ρ σ d))]
  exact z9 rfl fun σ _ ↦ lintegral_indicator_one
    (measurableSet_compatibleReversePermutationEvent μ ρ σ d)
theorem lintegral_realizedReversePermutationCount_eq_compat_add_loss {n : ℕ}
    (μ ρ : Matching n) (d : DiagonalScorePairs n) (S : Finset (Matching n))
    (ν : Measure (OffDiagonalScorePairs n)) :
    (∫⁻ z, (realizedReversePermutationCount S
      (swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))) μ.symm : ℝ≥0∞) ∂ν) =
      (∫⁻ z, ((compatibleReversePermutations S
        (profileOfScores ((splitScorePairs μ).symm (d, z))) μ ρ).card : ℝ≥0∞) ∂ν) +
      ∑ σ ∈ S, ν (incompatibleReversePermutationEvent μ ρ σ d) := by
  let P := fun z : OffDiagonalScorePairs n ↦ swapProfile (profileOfScores
    ((splitScorePairs μ).symm (d, z)))
  have hP : Measurable P :=
    (show Measurable (swapProfile (n := n)) from fun _ _ ↦ MeasurableSet.of_discrete).comp
      (measurable_reconstructedProfile μ d)
  change (∫⁻ z, (realizedReversePermutationCount S (P z) μ.symm : ℝ≥0∞) ∂ν) = _
  rw [lintegral_realizedReversePermutationCount ν P hP μ.symm S,
    lintegral_card_compatibleReversePermutations μ ρ d S ν, ← xf]
  refine z9 rfl fun σ _ ↦ ?_
  let A := compatibleReversePermutationEvent μ ρ σ d
  let B := incompatibleReversePermutationEvent μ ρ σ d
  have he : {z | RealizesSuccessorPermutation (P z) μ.symm σ} = A ∪ B := by
    ext z
    simp only [P, A, B, compatibleReversePermutationEvent, incompatibleReversePermutationEvent,
      mem_union, mem_ofPred_eq, ← and_or_left, em, and_true]
  have hd : Disjoint A B := ja.mpr fun _ hA hB ↦ hB.2 hA.2
  rw [he, measure_union hd (measurableSet_incompatibleReversePermutationEvent μ ρ σ d)]
private structure ReverseUnfilteredControls {n : ℕ} (μ ρ : Matching n) (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (K : ℕ) (η : ℝ≥0∞) : Prop where
  forbidden_weight : ∀ i,
    ∑ j ∈ forwardMaskForbiddenTargets μ flag i, reverseSpouseWeights μ d j ≤ η
  label_loss : ∀ k ∈ zc 2 K,
    reverseGoodLabelLoss k (reverseSpouseWeights μ d) (ρ.support.map μ.toEmbedding) η ≤ z0 (1 / 4)
  cumulative_error : (K : ℝ) * reverseLowerArcError (∑ i, (diagonalPairAt d i).1) ≤ 1 / 4
private theorem measurable_card_compatibleReverseSupportFamily {n : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool) (k : ℕ) :
    Measurable (fun z : OffDiagonalScorePairs n ↦ ((compatibleReverseSupportFamily μ ρ flag k
      (profileOfScores ((splitScorePairs μ).symm (d, z)))).card : ℝ≥0∞)) :=
  (show Measurable (fun p : Profile n ↦
    ((compatibleReverseSupportFamily μ ρ flag k p).card : ℝ≥0∞)) from
      fun _ _ ↦ MeasurableSet.of_discrete).comp (measurable_reconstructedProfile μ d)
theorem lintegral_card_compatibleReverseSupportFamily_ge {n K k : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) {a D : ℝ} {η : ℝ≥0∞}
    (h : ReverseCompatibilityControls μ ρ d flag U a D)
    (hlow : ReverseUnfilteredControls μ ρ d flag K η) (hk : k ∈ zc 2 K)
    (ha : 1 ≤ a)
    (hbudget : z0 a ^ K * (K : ℝ≥0∞) * z0 (a * D / ∑ i, (diagonalPairAt d i).1) ≤ z0 (3 / 32)) :
    (forwardMaskRevealLaw d flag U) univ * z0 (3 / 32) ≤
      ∫⁻ z, ((compatibleReverseSupportFamily μ ρ flag k
        (profileOfScores ((splitScorePairs μ).symm (d, z)))).card : ℝ≥0∞)
        ∂forwardMaskRevealLaw d flag U := by
  let ν := forwardMaskRevealLaw d flag U
  let A := ρ.support.map μ.toEmbedding
  let S := goodReverseSupportPermutations k A (forwardMaskForbiddenTargets μ flag)
  let c := ν univ
  let G := ∫⁻ z, ((compatibleReverseSupportFamily μ ρ flag k
    (profileOfScores ((splitScorePairs μ).symm (d, z)))).card : ℝ≥0∞) ∂ν
  let B := ∑ σ ∈ S, ν (incompatibleReversePermutationEvent μ ρ σ d)
  have hk' := zi.mp hk
  have hδ := reverseLowerArcError_mem_Icc h.male_total_pos.le
  have hkδ := (mul_le_mul_of_nonneg_right (xy.mpr hk'.2)
    hδ.1).trans hlow.cumulative_error
  have hsurv := reverseSupportCoefficient_ge hδ.2 hkδ (hlow.label_loss k hk)
  have hunf := lintegral_realizedReverseSupportCount_fixedMask_ge μ d flag U h.measurable_reveal
    A hk'.1 η hlow.forbidden_weight h.female_nonneg h.female_lt_one h.male_mem
    h.male_total_pos h.tie_free
  have hmass : c = (forwardScoreMaskActiveMaleLaw d flag) U *
      (forwardScoreMaskInactiveColumnLaw d flag) univ :=
    forwardMaskRevealLaw_univ μ d flag U h.measurable_reveal h.female_nonneg h.female_lt_one h.tie_free
  have htotal : c * z0 (3 / 16) ≤ G + B := by
    dsimp only at hunf
    rw [← hmass, mul_assoc, lintegral_realizedReversePermutationCount_eq_compat_add_loss] at hunf
    exact (mul_le_mul_right hsurv c).trans hunf
  have hbad : B ≤ c * z0 (3 / 32) := by
    have hb := sum_measure_incompatibleReversePermutationEvent_le μ ρ d flag U k h
    have ha' : 1 ≤ z0 a := by
      simpa only [zl] using z5 ha
    refine hb.trans (mul_le_mul_right (?_ : _ ≤ z0 (3 / 32)) c)
    exact (mul_le_mul_left (mul_le_mul' (pow_le_pow_right' ha' hk'.2)
      (xy.mpr hk'.2)) _).trans hbudget
  have hfinite : c * z0 (3 / 32) ≠ ⊤ := by
    let : IsFiniteMeasure ν := by unfold ν forwardMaskRevealLaw; infer_instance
    exact q9 (measure_ne_top ν univ) x3
  apply (qn hfinite).mp
  calc
    _ = c * z0 (3 / 16) := by
      change c * z0 (3 / 32) + c * z0 (3 / 32) = _
      rw [← mul_add, ← x1 (by norm_num) (by norm_num)]
      norm_num
    _ ≤ G + B := htotal
    _ ≤ c * z0 (3 / 32) + G :=
      (add_le_add le_rfl hbad).trans_eq (add_comm _ _)
theorem lintegral_sum_card_compatibleReverseSupportFamily_ge {n K : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) {a D : ℝ} {η : ℝ≥0∞}
    (h : ReverseCompatibilityControls μ ρ d flag U a D)
    (hlow : ReverseUnfilteredControls μ ρ d flag K η) (ha : 1 ≤ a)
    (hbudget : z0 a ^ K * (K : ℝ≥0∞) * z0 (a * D / ∑ i, (diagonalPairAt d i).1) ≤ z0 (3 / 32)) :
    (forwardMaskRevealLaw d flag U) univ * z0 (3 / 32) * ((K - 1 : ℕ) : ℝ≥0∞) ≤
      ∫⁻ z, (∑ k ∈ zc 2 K, ((compatibleReverseSupportFamily μ ρ flag k
        (profileOfScores ((splitScorePairs μ).symm (d, z)))).card : ℝ≥0∞))
        ∂forwardMaskRevealLaw d flag U := by
  let c := (forwardMaskRevealLaw d flag U) univ * z0 (3 / 32)
  rw [lintegral_finsetSum _ (fun k _ ↦ measurable_card_compatibleReverseSupportFamily μ ρ d flag k)]
  calc
    _ = ∑ _k ∈ zc 2 K, c := by
      rw [ze, Nat.card_Icc, show K + 1 - 2 = K - 1 by omega, nsmul_eq_mul, mul_comm]
    _ ≤ _ := za fun k hk ↦
      lintegral_card_compatibleReverseSupportFamily_ge μ ρ d flag U h hlow hk ha hbudget
end AbunLP
end

section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace AbunLP
variable {ι : Type*}
private def reverseColumnLongSuccessorEvent [DecidableEq ι] (y : ℝ) (v : ι → ℝ) (t : ℝ) :
    Set (ι → ℝ × ℝ) :=
  {z | ∃ i, z ∈ reverseSuccessorColumnEvent y v i ∧ t < (z i).2 - y}
theorem measurableSet_reverseColumnLongSuccessorEvent [Fintype ι] [DecidableEq ι]
    (y : ℝ) (v : ι → ℝ) (t : ℝ) : MeasurableSet (reverseColumnLongSuccessorEvent y v t) := by
  unfold reverseColumnLongSuccessorEvent
  simp only [ofPred_exists, ofPred_and]
  exact MeasurableSet.iUnion fun i ↦
    (measurableSet_reverseSuccessorColumnEvent y v i).inter
      (measurableSet_lt measurable_const ((measurable_pi_apply i).snd.sub_const y))
private theorem inactiveFemaleScoreLaw_ae_le_one (y : ℝ) :
    ∀ᵐ s ∂inactiveFemaleScoreLaw y, s ≤ 1 := by
  have hzero : inactiveFemaleScoreLaw y (Ioi (1 : ℝ)) = 0 := by
    rw [inactiveFemaleScoreLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioi,
      unitScoreLaw, Measure.restrict_apply (measurableSet_Ioi.inter measurableSet_Ici)]
    have hempty : Ioi (1 : ℝ) ∩ Ici y ∩ Icc 0 1 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h ↦ (not_lt_of_ge h.2.2) h.1.1
    rw [hempty, measure_empty, smul_zero]
  simpa only [mem_Ioi, not_lt] using measure_eq_zero_iff_ae_notMem.mp hzero
theorem reverseColumnLongSuccessorEvent_mass_le [Fintype ι] [DecidableEq ι] {y t : ℝ}
    {v : ι → ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (hv : ∀ i, v i ∈ Icc 0 1) (ht : 0 ≤ t) :
    (Measure.pi fun _ : ι ↦ unitScoreLaw.prod (inactiveFemaleScoreLaw y))
      (reverseColumnLongSuccessorEvent y v t) ≤ z0 (z6 (-t * ∑ i, v i)) := by
  let ν := unitScoreLaw.prod (inactiveFemaleScoreLaw y)
  have := inactiveFemaleScoreLaw_isProbabilityMeasure hy0 hy1
  change (Measure.pi fun _ : ι ↦ ν) _ ≤ _
  by_cases hfit : t ≤ 1 - y
  · let A (j : ι) : Set (ℝ × ℝ) :=
      {q | q.1 < v j ∧ y < q.2 ∧ q.2 < y + (1 - y) * t}
    have hsub : reverseColumnLongSuccessorEvent y v t ⊆ qa.pi (fun j ↦ (A j)ᶜ) := by
      rintro z ⟨i, hi, hlong⟩
      apply mem_pi.mpr
      intro j _
      change ¬ ((z j).1 < v j ∧ y < (z j).2 ∧ (z j).2 < y + (1 - y) * t)
      intro hj
      have hcut : y + (1 - y) * t ≤ y + t := by nlinarith [mul_nonneg hy0 ht]
      have hlt : (z j).2 < (z i).2 := hj.2.2.trans_le (hcut.trans (by linarith))
      have hne : j ≠ i := fun he ↦ (lt_irrefl _ (he ▸ hlt))
      exact hi.2.2 ⟨j, hne⟩ ⟨hlt, hj.1⟩
    have ht1 : t ≤ 1 := hfit.trans (sub_le_self _ hy0)
    have hmeas (j : ι) : MeasurableSet (A j) :=
      (measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_const))
    have hmass (j : ι) : ν (A j)ᶜ = z0 (1 - v j * t) := by
      rw [measure_compl (hmeas j) (measure_ne_top _ _), measure_univ]
      have hshort : ν (A j) = z0 (v j) * z0 t :=
        inactiveCell_reverseEligible_increment_mass (hv j) hy0 hy1 ⟨ht, ht1⟩
      rw [hshort, ← z8 (hv j).1, ← zl,
        ← xa _ (mul_nonneg (hv j).1 ht)]
    calc
      _ ≤ (Measure.pi fun _ : ι ↦ ν) (qa.pi (fun j ↦ (A j)ᶜ)) := measure_mono hsub
      _ = ∏ j, z0 (1 - v j * t) := by rw [Measure.pi_pi]; simp only [hmass]
      _ ≤ ∏ j, z0 (z6 (-t * v j)) := by
        refine x7 fun j _ ↦ z5 ?_
        simpa only [sub_eq_add_neg, neg_mul, add_comm, mul_comm t] using zv (-t * v j)
      _ = _ := by
        rw [← zy (fun j _ ↦ (Real.exp_pos (-t * v j)).le),
          ← qu, zh]
  · have hcell : ∀ᵐ q ∂ν, q.2 ≤ 1 :=
      Measure.quasiMeasurePreserving_snd.ae (inactiveFemaleScoreLaw_ae_le_one y)
    have hcol : ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ ν), ∀ j, (z j).2 ≤ 1 :=
      Filter.eventually_all.2 fun j ↦
        (Measure.tendsto_eval_ae_ae (μ := fun _ : ι ↦ ν) (i := j)).eventually hcell
    have hzero : (Measure.pi fun _ : ι ↦ ν) (reverseColumnLongSuccessorEvent y v t) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hcol] with z hz
      rintro ⟨i, _, hi⟩
      exact hfit (hi.le.trans (sub_le_sub_right (hz i) y))
    rw [hzero]
    exact zero_le
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
theorem measurable_reverseScoreIncrement {n : ℕ} (μ : Matching n) (w j : Fin n) :
    Measurable (fun x : ScoreProfile n ↦ reverseScoreIncrement x μ w j) := by
  have hrow : Measurable (fun x : ScoreProfile n ↦ x (.inr w)) := measurable_pi_apply _
  exact ((measurable_pi_apply j).comp hrow).sub ((measurable_pi_apply (μ.symm w)).comp hrow)
private def scoreLongReverseSuccessorEvent {n : ℕ} (μ : Matching n) (t : ℝ) : Set (ScoreProfile n) :=
  {x | ∃ w j, IsSuccessor (swapProfile (profileOfScores x)) μ.symm w j ∧
    t < reverseScoreIncrement x μ w j}
theorem measurableSet_scoreLongReverseSuccessorEvent {n : ℕ} (μ : Matching n) (t : ℝ) :
    MeasurableSet (scoreLongReverseSuccessorEvent μ t) := by
  unfold scoreLongReverseSuccessorEvent
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun j ↦ ?_
  exact ((measurable_profileOfScores n) (MeasurableSet.of_discrete :
    MeasurableSet {p : Profile n | IsSuccessor (swapProfile p) μ.symm w j})).inter
      (measurableSet_lt measurable_const (measurable_reverseScoreIncrement μ w j))
private def fixedDiagonalLongReverseSuccessorEvent {n : ℕ} (μ : Matching n)
    (d : DiagonalScorePairs n) (t : ℝ) : Set (OffDiagonalScorePairs n) :=
  (fun z ↦ (splitScorePairs μ).symm (d, z)) ⁻¹' scoreLongReverseSuccessorEvent μ t
theorem measurable_fixedDiagonalReconstruction {n : ℕ} (μ : Matching n)
    (d : DiagonalScorePairs n) :
    Measurable (fun z : OffDiagonalScorePairs n ↦ (splitScorePairs μ).symm (d, z)) :=
  (splitScorePairs μ).symm.measurable.comp (measurable_const.prodMk measurable_id)
theorem measurableSet_fixedDiagonalLongReverseSuccessorEvent {n : ℕ} (μ : Matching n)
    (d : DiagonalScorePairs n) (t : ℝ) :
    MeasurableSet (fixedDiagonalLongReverseSuccessorEvent μ d t) :=
  (measurableSet_scoreLongReverseSuccessorEvent μ t).preimage
    (measurable_fixedDiagonalReconstruction μ d)
private def longReverseColumnCover {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (t : ℝ) : Set (ForwardInactiveColumns flag) :=
  ⋃ i : Fin n, (fun z : ForwardInactiveColumns flag ↦ z i) ⁻¹'
    reverseColumnLongSuccessorEvent (diagonalPairAt d i).2
      (fun q ↦ (diagonalPairAt d q.val.val.val.1).1) t
theorem measurableSet_longReverseColumnCover {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (t : ℝ) :
    MeasurableSet (longReverseColumnCover d flag t) :=
  MeasurableSet.iUnion fun i ↦ (measurableSet_reverseColumnLongSuccessorEvent _ _ _).preimage
    (measurable_pi_apply i)
theorem fixedDiagonalLongReverseSuccessorEvent_ae_le_cover {n : ℕ} (μ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (t : ℝ)
    (ht : ∀ᵐ z ∂(offDiagonalScoreLaw n),
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r)) :
    fixedDiagonalLongReverseSuccessorEvent μ d t ≤ᵐ[forwardMaskRevealLaw d flag U]
      (Prod.snd ∘ forwardRevealWithColumns flag) ⁻¹' longReverseColumnCover d flag t := by
  have hnon : MeasurableSet (offDiagonalNonblocking d) :=
    MeasurableSet.univ_pi fun _ ↦ (measurableSet_Iio.prod measurableSet_Iio).compl
  unfold forwardMaskRevealLaw
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem (measurableSet_forwardScoreMaskEvent d flag)),
    ae_restrict_of_ae (ae_restrict_of_ae (ae_restrict_mem hnon)),
    ae_restrict_of_ae (ae_restrict_of_ae (ae_restrict_of_ae ht))] with z hzmask hzstable hzt h
  let x := (splitScorePairs μ).symm (d, z)
  have he : splitScorePairs μ x = (d, z) := (splitScorePairs μ).apply_symm_apply _
  obtain ⟨w, j, hj, hlong⟩ : x ∈ scoreLongReverseSuccessorEvent μ t := h
  let i := μ.symm w
  have hiw : μ i = w := μ.apply_symm_apply w
  have hne : j ≠ i := fun e ↦ by
    have hh := (IsSuccessor.eligible hj).1
    rw [e] at hh
    exact (lt_irrefl _) hh
  have hstable : IsScoreStable x μ := (isScoreStable_iff_splitScorePairs μ x).2
    (by simpa only [he] using hzstable)
  have hmask : (splitScorePairs μ x).2 ∈ forwardScoreMaskEvent (splitScorePairs μ x).1 flag :=
    by simpa only [he] using hzmask
  obtain ⟨q, hq, hcol⟩ := exists_reverseSuccessorColumnEvent_of_isSuccessor μ x flag
    hstable hzt hmask i j hne (hiw.symm ▸ hj)
  let b := (forwardRevealWithColumns flag z).2
  change b ∈ longReverseColumnCover d flag t
  refine mem_iUnion.mpr ⟨i, q, ?_, ?_⟩
  · simpa only [he, b, forwardRevealWithColumns, q3, Prod.map_snd,
      forwardScoreMaskRevealAndInactive] using hcol
  have hcell : b i q = (x (.inl j) w, x (.inr w) j) := by
    change z q.val.val = _
    simpa only [he, q.property, hiw, hq] using splitScorePairs_offDiagonal_apply μ x q.val.val
  have hdiag : diagonalPairAt d i = (x (.inl i) w, x (.inr w) i) := by
    simpa only [he, hiw] using diagonalPairAt_splitScorePairs μ x i
  change t < (b i q).2 - (diagonalPairAt d i).2
  rw [hcell, hdiag]
  exact hlong
theorem measure_fixedDiagonalLongReverseSuccessorEvent_le {n : ℕ} (μ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (hU : MeasurableSet U)
    (hy0 : ∀ i, 0 ≤ (diagonalPairAt d i).2) (hy1 : ∀ i, (diagonalPairAt d i).2 < 1)
    (hx : ∀ i, (diagonalPairAt d i).1 ∈ Icc 0 1) {S t : ℝ} (ht₀ : 0 ≤ t)
    (hS : ∀ i, S ≤ ∑ q : ForwardInactiveColumnIndex flag i, (diagonalPairAt d q.val.val.val.1).1)
    (ht : ∀ᵐ z ∂(offDiagonalScoreLaw n),
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r)) :
    (forwardMaskRevealLaw d flag U) (fixedDiagonalLongReverseSuccessorEvent μ d t) ≤
      (forwardMaskRevealLaw d flag U) univ *
        ((n : ℝ≥0∞) * z0 (z6 (-t * S))) := by
  let V : Set (ForwardRevealedMaleScores flag × ForwardInactiveColumns flag) :=
    Prod.snd ⁻¹' longReverseColumnCover d flag t
  rw [forwardMaskRevealLaw_univ μ d flag U hU hy0 hy1 ht]
  refine forwardMaskRevealLaw_measure_le_of_column_sections d flag U hU hy0 hy1 V
    ((measurableSet_longReverseColumnCover d flag t).preimage measurable_snd)
    (fixedDiagonalLongReverseSuccessorEvent_ae_le_cover μ d flag U t ht) fun _ _ ↦ ?_
  let ν := normalizedForwardInactiveColumnLaw d flag
  have (i : Fin n) : IsProbabilityMeasure (ν i) :=
    normalizedForwardInactiveColumnLaw_isProbabilityMeasure d flag i (hy0 i) (hy1 i)
  change (Measure.pi ν) (longReverseColumnCover d flag t) ≤ _
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, z0 (z6 (-t * S)) := by
      refine za fun i _ ↦ ?_
      rw [(measurePreserving_eval ν i).measure_preimage
        (measurableSet_reverseColumnLongSuccessorEvent _ _ _).nullMeasurableSet]
      refine (reverseColumnLongSuccessorEvent_mass_le (hy0 i) (hy1 i)
        (fun q : ForwardInactiveColumnIndex flag i ↦ hx q.val.val.val.1) ht₀).trans
          (z5 (xn.mpr ?_))
      exact mul_le_mul_of_nonpos_left (hS i) (neg_nonpos.mpr ht₀)
    _ = _ := by simp only [ze, zm, zd, nsmul_eq_mul]
theorem measure_fixedDiagonalLongReverseSuccessorEvent_cutoff_le {n : ℕ} (μ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (hU : MeasurableSet U) (hn : 0 < n)
    (hy0 : ∀ i, 0 ≤ (diagonalPairAt d i).2) (hy1 : ∀ i, (diagonalPairAt d i).2 < 1)
    (hx : ∀ i, (diagonalPairAt d i).1 ∈ Icc 0 1) {X : ℝ} (hX : 0 < X)
    (hS : ∀ i, X / 2 ≤ ∑ q : ForwardInactiveColumnIndex flag i, (diagonalPairAt d q.val.val.val.1).1)
    (ht : ∀ᵐ z ∂(offDiagonalScoreLaw n),
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r)) :
    (forwardMaskRevealLaw d flag U)
      (fixedDiagonalLongReverseSuccessorEvent μ d (reverseIncrementCutoff n X)) ≤
      (forwardMaskRevealLaw d flag U) univ * z0 ((n : ℝ) ^ (-7 : ℤ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ zb (n : ℝ) := xw (by exact_mod_cast jc hn)
  have ht₀ : 0 ≤ reverseIncrementCutoff n X := by unfold reverseIncrementCutoff; positivity
  have he : z6 (-reverseIncrementCutoff n X * (X / 2)) = (n : ℝ) ^ (-8 : ℤ) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hn']
    congr 1
    unfold reverseIncrementCutoff
    norm_num
    field_simp [hX.ne']; ring
  refine (measure_fixedDiagonalLongReverseSuccessorEvent_le μ d flag U hU hy0 hy1 hx ht₀ hS ht).trans_eq ?_
  rw [he, ← zn n, ← z8 hn'.le]
  congr 2
  calc
    (n : ℝ) * (n : ℝ) ^ (-8 : ℤ) = (n : ℝ) ^ (1 : ℤ) * (n : ℝ) ^ (-8 : ℤ) := by rw [zpow_one]
    _ = (n : ℝ) ^ (-7 : ℤ) := by rw [← zpow_add₀ hn'.ne']; norm_num
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
theorem measurableSet_reverseCollectionIncrementGood {n : ℕ} (μ σ : Matching n) (t : ℝ) :
    MeasurableSet {x : ScoreProfile n | reverseCollectionIncrementGood x μ σ t} := by
  have he : {x : ScoreProfile n | reverseCollectionIncrementGood x μ σ t} =
      ⋂ w : σ.support, {x : ScoreProfile n |
        reverseScoreIncrement x μ w.val (μ.symm (σ w.val)) ≤ t} := by
    ext x
    exact ⟨fun hx ↦ mem_iInter.mpr fun w ↦ hx w.val w.property,
      fun hx w hw ↦ mem_iInter.mp hx ⟨w, hw⟩⟩
  rw [he]
  exact MeasurableSet.iInter fun w ↦ measurableSet_le
    (measurable_reverseScoreIncrement μ w.val (μ.symm (σ w.val))) measurable_const
theorem mem_scoreLongReverseSuccessorEvent_of_not_incrementGood {n : ℕ}
    (x : ScoreProfile n) (μ σ : Matching n) (t : ℝ)
    (hσ : RealizesSuccessorPermutation (swapProfile (profileOfScores x)) μ.symm σ)
    (hbad : ¬ reverseCollectionIncrementGood x μ σ t) : x ∈ scoreLongReverseSuccessorEvent μ t := by
  classical
  by_contra h
  apply hbad
  intro w hw
  exact le_of_not_gt fun ht ↦ h ⟨w, μ.symm (σ w), hσ w hw, ht⟩
private noncomputable def incrementRejectedReverseSupportFamily {n : ℕ} (μ ρ : Matching n)
    (flag : OffDiagonalCellIndex n → Bool) (k : ℕ) (t : ℝ) (x : ScoreProfile n) :
    Finset (Matching n) := by
  classical
  exact (compatibleReverseSupportFamily μ ρ flag k (profileOfScores x)).filter fun σ ↦
    ¬ reverseCollectionIncrementGood x μ σ t
private noncomputable def shortCycleRejectedCandidates {n : ℕ} (μ ρ : Matching n)
    (flag : OffDiagonalCellIndex n → Bool) (k L : ℕ) : Finset (Matching n) := by
  classical
  exact (goodReverseSupportPermutations k (ρ.support.map μ.toEmbedding)
    (forwardMaskForbiddenTargets μ flag)).filter fun σ ↦ shortCycleCapBad L σ.cycleType
theorem measurable_finsetCard_of_mem {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (F : Ω → Finset α) (hF : ∀ a, MeasurableSet {z | a ∈ F z}) :
    Measurable (fun z ↦ ((F z).card : ℝ≥0∞)) := by
  classical
  let G (a : α) := ({z | a ∈ F z} : Set Ω).indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hG (a : α) : Measurable (G a) := measurable_const.indicator (hF a)
  have he : (fun z ↦ ((F z).card : ℝ≥0∞)) = fun z ↦ ∑ a, G a z := by
    funext z
    have hs : z1.filter (fun a ↦ a ∈ F z) = F z := by ext a; simp
    simp only [G, indicator_apply, mem_ofPred_eq, ← zp, hs]
    simp
  rw [he]
  exact zo _ fun a _ ↦ hG a
private theorem measurableSet_mem_compatibleReverseSupportFamily {n : ℕ} (μ ρ σ : Matching n)
    (flag : OffDiagonalCellIndex n → Bool) (k : ℕ) :
    MeasurableSet {x : ScoreProfile n | σ ∈ compatibleReverseSupportFamily μ ρ flag k
      (profileOfScores x)} :=
  measurable_profileOfScores n (MeasurableSet.of_discrete : MeasurableSet {p : Profile n |
    σ ∈ compatibleReverseSupportFamily μ ρ flag k p})
theorem measurable_card_filteredReverseSupportFamily {n : ℕ} (μ ρ : Matching n)
    (flag : OffDiagonalCellIndex n → Bool) (k L : ℕ) (t : ℝ) :
    Measurable (fun x ↦ ((filteredReverseSupportFamily μ ρ flag k L t x).card : ℝ≥0∞)) := by
  apply measurable_finsetCard_of_mem
  intro σ
  simp only [filteredReverseSupportFamily, z7, ofPred_and]
  exact (measurableSet_mem_compatibleReverseSupportFamily μ ρ σ flag k).inter
    ((MeasurableSet.const _).inter (measurableSet_reverseCollectionIncrementGood μ σ t))
theorem card_compatibleReverseSupportFamily_le_filtered_add_rejections {n : ℕ}
    (μ ρ : Matching n) (flag : OffDiagonalCellIndex n → Bool) (k L : ℕ) (t : ℝ)
    (x : ScoreProfile n) :
    (compatibleReverseSupportFamily μ ρ flag k (profileOfScores x)).card ≤
      (filteredReverseSupportFamily μ ρ flag k L t x).card +
      realizedReversePermutationCount (shortCycleRejectedCandidates μ ρ flag k L)
        (swapProfile (profileOfScores x)) μ.symm +
      (incrementRejectedReverseSupportFamily μ ρ flag k t x).card := by
  classical
  let S := compatibleReverseSupportFamily μ ρ flag k (profileOfScores x)
  let F := filteredReverseSupportFamily μ ρ flag k L t x
  let A := (shortCycleRejectedCandidates μ ρ flag k L).filter
    (RealizesSuccessorPermutation (swapProfile (profileOfScores x)) μ.symm)
  let B := incrementRejectedReverseSupportFamily μ ρ flag k t x
  have hsub : S ⊆ (F ∪ A) ∪ B := by
    intro σ hσ
    simp only [Finset.mem_union]
    by_cases hi : reverseCollectionIncrementGood x μ σ t
    · left
      by_cases hs : shortCycleCapBad L σ.cycleType
      · right
        have hm := mem_compatibleReversePermutations.mp hσ
        exact z7.mpr ⟨z7.mpr ⟨hm.1, hs⟩, hm.2.1⟩
      · left
        exact z7.mpr ⟨hσ, hs, hi⟩
    · right
      exact z7.mpr ⟨hσ, hi⟩
  calc
    _ ≤ ((F ∪ A) ∪ B).card := q5 hsub
    _ ≤ (F ∪ A).card + B.card := qz _ _
    _ ≤ _ := Nat.add_le_add_right (qz F A) _
theorem sum_card_realizedReverseFamilies_le_two_pow {n : ℕ} (p : Profile n) (M : Matching n)
    (I : Finset ℕ) (S : ℕ → Finset (Matching n))
    (hsize : ∀ k ∈ I, ∀ σ ∈ S k, σ.support.card = k)
    (hreal : ∀ k ∈ I, ∀ σ ∈ S k, RealizesSuccessorPermutation p M σ) :
    (∑ k ∈ I, (S k).card) ≤ 2 ^ numExposedRotations p M := by
  classical
  have hd : (I : Set ℕ).PairwiseDisjoint S := by
    intro k hk l hl hne
    exact xm.mpr fun σ hs ht ↦ hne ((hsize k hk σ hs).symm.trans (hsize l hl σ ht))
  rw [← j5 hd, ← Nat.card_eq_finsetCard, ← card_realizesSuccessorPermutation p M]
  let f (σ : ↥(I.biUnion S)) : {σ : Matching n // RealizesSuccessorPermutation p M σ} :=
    ⟨σ.val, by
      obtain ⟨k, hk, hs⟩ := j8.mp σ.property
      exact hreal k hk σ.val hs⟩
  exact qj f fun _ _ h ↦ Subtype.ext
    (congrArg (fun y : {σ : Matching n // RealizesSuccessorPermutation p M σ} ↦ y.val) h)
theorem sum_card_incrementRejectedReverseSupportFamily_le_indicator {n : ℕ}
    (μ ρ : Matching n) (flag : OffDiagonalCellIndex n → Bool) (I : Finset ℕ) (t : ℝ)
    (x : ScoreProfile n) :
    (∑ k ∈ I, ((incrementRejectedReverseSupportFamily μ ρ flag k t x).card : ℝ≥0∞)) ≤
      (scoreLongReverseSuccessorEvent μ t).indicator (fun x ↦ (2 : ℝ≥0∞) ^
        numExposedRotations (swapProfile (profileOfScores x)) μ.symm) x := by
  classical
  let S := fun k ↦ incrementRejectedReverseSupportFamily μ ρ flag k t x
  have hσ (k : ℕ) (σ : Matching n) (h : σ ∈ S k) :
      σ.support.card = k ∧ RealizesSuccessorPermutation (swapProfile (profileOfScores x)) μ.symm σ ∧
        ¬ reverseCollectionIncrementGood x μ σ t := by
    obtain ⟨hc, hb⟩ := z7.mp h
    have hm := mem_compatibleReversePermutations.mp hc
    exact ⟨(mem_goodReverseSupportPermutations.mp hm.1).1, hm.2.1, hb⟩
  by_cases hx : x ∈ scoreLongReverseSuccessorEvent μ t
  · rw [indicator_of_mem hx]
    exact_mod_cast sum_card_realizedReverseFamilies_le_two_pow
      (swapProfile (profileOfScores x)) μ.symm I S (fun k _ σ h ↦ (hσ k σ h).1)
        (fun k _ σ h ↦ (hσ k σ h).2.1)
  · rw [indicator_of_notMem hx]
    have hz (k : ℕ) : S k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun σ h ↦
      hx (mem_scoreLongReverseSuccessorEvent_of_not_incrementGood x μ σ t
        (hσ k σ h).2.1 (hσ k σ h).2.2)
    change (∑ k ∈ I, ((S k).card : ℝ≥0∞)) ≤ 0
    simp only [hz, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero, le_refl]
end AbunLP
end

section
open scoped BigOperators
namespace AbunLP
private def colorSize {α : Type*} [Fintype α] (c : α → Fin 3) (i : Fin 3) : ℕ := z2 {x // c x = i}
private theorem colorSize_sum {α : Type*} [Fintype α] (c : α → Fin 3) :
    ∑ i, colorSize c i = z2 α := by
  simpa only [colorSize, j6] using xq (Equiv.sigmaFiberEquiv c)
private abbrev ColorShape (α : Type*) [Fintype α] :=
  Fin (z2 α + 1) × Fin (z2 α + 1)
private def colorShape {α : Type*} [Fintype α] (c : α → Fin 3) : ColorShape α :=
  (⟨colorSize c 0, jd (xc (fun x ↦ c x = 0))⟩,
    ⟨colorSize c 1, jd (xc (fun x ↦ c x = 1))⟩)
private theorem colorSize_eq_of_colorShape_eq {α : Type*} [Fintype α] {c d : α → Fin 3}
    (h : colorShape c = colorShape d) (i : Fin 3) : colorSize c i = colorSize d i := by
  have h₀ : colorSize c 0 = colorSize d 0 := congrArg (fun q : ColorShape α ↦ q.1.val) h
  have h₁ : colorSize c 1 = colorSize d 1 := congrArg (fun q : ColorShape α ↦ q.2.val) h
  have h₂ : colorSize c 2 = colorSize d 2 := by
    have hc := colorSize_sum c
    have hd := colorSize_sum d
    rw [Fin.sum_univ_three] at hc hd
    omega
  fin_cases i <;> assumption
private noncomputable def colorRelabel {α : Type*} [Fintype α] {c d : α → Fin 3}
    (h : colorShape c = colorShape d) : Equiv.Perm α :=
  Equiv.ofFiberEquiv fun i ↦ xk (colorSize_eq_of_colorShape_eq h i)
private theorem colorRelabel_map {α : Type*} [Fintype α] {c d : α → Fin 3}
    (h : colorShape c = colorShape d) (a : α) : d (colorRelabel h a) = c a :=
  Equiv.ofFiberEquiv_map _ _
private abbrev ColorPreservingPerm (α : Type*) :=
  Σ c : α → Fin 3, {σ : Equiv.Perm α // ∀ a, c (σ a) = c a}
open scoped Classical in
private theorem card_colorPreservingPerm_le {α : Type*} [Fintype α] : qb (ColorPreservingPerm α) ≤
      (z2 α).factorial * (z2 α + 1) ^ 2 := by
  rw [zk]
  let S := jh (colorShape (α := α))
  let shape (c : α → Fin 3) : S := ⟨colorShape c, ⟨c, rfl⟩⟩
  let rep (v : S) : α → Fin 3 := Classical.choose v.property
  have hrep (v : S) : colorShape (rep v) = v.val := Classical.choose_spec v.property
  let base (c : α → Fin 3) : Equiv.Perm α := colorRelabel (hrep (shape c))
  let encode (p : ColorPreservingPerm α) : S × Equiv.Perm α :=
    (shape p.1, (base p.1).trans p.2.val)
  have hencode (p : ColorPreservingPerm α) (a : α) :
      p.1 ((encode p).2 a) = rep (shape p.1) a :=
    (p.2.property _).trans (colorRelabel_map (hrep (shape p.1)) a)
  have hinj : z4 encode := by
    rintro ⟨c, σ⟩ ⟨d, τ⟩ heq
    have hshape : shape c = shape d := congrArg Prod.fst heq
    have hperm := congrArg Prod.snd heq
    have hcd : c = d := by
      funext a
      obtain ⟨x, rfl⟩ := ((encode ⟨c, σ⟩).2).surjective a
      have hc := hencode ⟨c, σ⟩ x
      have hd := hencode ⟨d, τ⟩ x
      rw [hshape] at hc
      exact hc.trans (hd.symm.trans (congrArg (fun e : Equiv.Perm α ↦ d (e x)) hperm).symm)
    subst d
    have hστ : σ = τ := by
      apply Subtype.ext
      ext a
      obtain ⟨x, rfl⟩ := (base c).surjective a
      exact congrArg (fun e : Equiv.Perm α ↦ e x) hperm
    rw [hστ]
  calc
    _ ≤ z2 (S × Equiv.Perm α) := ql encode hinj
    _ ≤ _ := by
      rw [jf, x4, mul_comm, pow_two]
      apply j1
      calc
        _ ≤ z2 (ColorShape α) := xc _
        _ = _ := by simp only [ColorShape, jf, zd]
open scoped Classical in
theorem sum_three_pow_cycleFactorsFinset_support_le {n : ℕ} (s : Finset (Fin n)) :
    (∑ σ ∈ (z1 : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ σ.support = s),
      3 ^ σ.cycleFactorsFinset.card) ≤ s.card.factorial * (s.card + 1) ^ 2 := by
  let F := (z1 : Finset (Equiv.Perm (Fin n))).filter (fun σ ↦ σ.support = s)
  have hsupport (σ : F) : σ.val.support = s := (z7.mp σ.property).2
  let restrict (σ : F) : Equiv.Perm s :=
    σ.val.subtypePerm (Equiv.Perm.isInvariant_of_support_le (hsupport σ).le)
  have hrestrict : z4 restrict := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ s
    · exact congrArg (fun e : Equiv.Perm s ↦ (e ⟨x, hx⟩ : Fin n)) h
    · have hσ : x ∉ σ.val.support := by rwa [hsupport σ]
      have hτ : x ∉ τ.val.support := by rwa [hsupport τ]
      exact (Equiv.Perm.notMem_support.mp hσ).trans (Equiv.Perm.notMem_support.mp hτ).symm
  let cycle (σ : F) (a : s) : σ.val.cycleFactorsFinset :=
    ⟨σ.val.cycleOf a, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (by
      rw [hsupport σ]
      exact a.property)⟩
  let A := Σ σ : F, σ.val.cycleFactorsFinset → Fin 3
  let f (p : A) : ColorPreservingPerm s :=
    ⟨p.2 ∘ cycle p.1, ⟨restrict p.1, fun a ↦
      congrArg p.2 (Subtype.ext (Equiv.Perm.cycleOf_self_apply p.1.val a))⟩⟩
  have hf : z4 f := by
    rintro ⟨σ, c⟩ ⟨τ, d⟩ heq
    have hστ : σ = τ := hrestrict (congrArg (fun p : ColorPreservingPerm s ↦ p.2.val) heq)
    subst τ
    suffices c = d by rw [this]
    funext ρ
    obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp ρ.property).1.nonempty_support
    have has : a ∈ s := (hsupport σ) ▸ Equiv.Perm.mem_cycleFactorsFinset_support_le ρ.property ha
    let x : s := ⟨a, has⟩
    have hρ : cycle σ x = ρ := Subtype.ext (Equiv.Perm.cycle_is_cycleOf ha ρ.property).symm
    have h := congrArg (fun p : ColorPreservingPerm s ↦ p.1 x) heq
    change c (cycle σ x) = d (cycle σ x) at h
    rwa [hρ] at h
  have hA : qb A = ∑ σ ∈ F, 3 ^ σ.cycleFactorsFinset.card := by
    simp only [zk, A, j6, Fintype.card_fun, zd, zw]
    exact Finset.sum_attach F (fun σ ↦ 3 ^ σ.cycleFactorsFinset.card)
  change (∑ σ ∈ F, 3 ^ σ.cycleFactorsFinset.card) ≤ _
  rw [← hA]
  calc
    _ ≤ qb (ColorPreservingPerm s) := qj f hf
    _ ≤ (z2 s).factorial * (z2 s + 1) ^ 2 :=
      card_colorPreservingPerm_le (α := s)
    _ = _ := by rw [zw]
end AbunLP
end

section
open scoped BigOperators ENNReal
open Finset Filter
namespace AbunLP
private theorem sum_cast_range_gaussian (j : ℕ) :
    (∑ i ∈ range j, (i : ℝ)) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring
theorem descFactorial_div_pow_le_exp {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (n.descFactorial j : ℝ) / (n : ℝ) ^ j ≤ z6 (-((j : ℝ) * ((j : ℝ) - 1) / (2 * (n : ℝ)))) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hi (i : ℕ) (h : i ∈ range j) : i ≤ n := (mem_range.mp h).le.trans hj
  have hpow : (n : ℝ) ^ j = ∏ _i ∈ range j, (n : ℝ) := by simp
  calc
    _ = ∏ i ∈ range j, (1 - (i : ℝ) / (n : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hpow, ← prod_div_distrib]
      refine prod_congr rfl fun i h ↦ ?_
      rw [Nat.cast_sub (hi i h)]
      field_simp
    _ ≤ ∏ i ∈ range j, z6 (-((i : ℝ) / (n : ℝ))) :=
      prod_le_prod (fun i h ↦ sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        (xy.mpr (hi i h)))) fun i _ ↦ by
          simpa [sub_eq_add_neg, add_comm] using zv (-((i : ℝ) / (n : ℝ)))
    _ = _ := by
      rw [← qu, sum_neg_distrib, ← sum_div, sum_cast_range_gaussian]
      congr 1
      ring
private theorem sum_exp_neg_div_le (s : ℝ) (hs : 0 < s) (m : ℕ) :
    (∑ j ∈ range m, z6 (-((j : ℝ) / s))) ≤ 1 + s := by
  let r := z6 (-(1 / s))
  have hr₀ : 0 ≤ r := x9 _
  have hr₁ : r < 1 := by
    calc
      r < z6 0 := Real.exp_lt_exp.mpr (neg_neg_of_pos (one_div_pos.mpr hs))
      _ = 1 := Real.exp_zero
  have hrle : r ≤ s / (1 + s) := by
    calc
      r = (z6 (1 / s))⁻¹ := Real.exp_neg _
      _ ≤ (1 / s + 1)⁻¹ :=
        inv_anti₀ (by positivity) (zv (1 / s))
      _ = s / (1 + s) := by field_simp
  have hmul : 1 ≤ (1 + s) * (1 - r) := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + s)).mp hrle
    nlinarith
  have heq (j : ℕ) : z6 (-((j : ℝ) / s)) = r ^ j := by
    dsimp [r]
    rw [← xr]
    congr 1
    ring
  simp only [heq]
  have hgeom : (∑ j ∈ range m, r ^ j) * (1 - r) ≤ 1 := by
    rw [geom_sum_mul_of_le_one hr₁.le]
    exact sub_le_self _ (pow_nonneg hr₀ _)
  exact le_of_mul_le_mul_right (hgeom.trans hmul) (sub_pos.mpr hr₁)
theorem coexposure_descFactorial_sum_le_sqrt {n : ℕ} (hn : 0 < n) {δ C : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ C / z3 (n : ℝ)) :
    (∑ j ∈ range (n + 1), (1 + δ) ^ j * ((n.descFactorial j : ℝ) / (n : ℝ) ^ j)) ≤
      2 * z6 ((C + 3 / 2) ^ 2 / 2) * z3 (n : ℝ) := by
  let s := z3 (n : ℝ)
  have hs : 0 < s := x2.mpr (by positivity)
  have hs₂ : s ^ 2 = (n : ℝ) := xv (by positivity)
  have hs₁ : 1 ≤ s := by
    change 1 ≤ z3 (n : ℝ)
    rw [← Real.sqrt_one]
    exact jb (by exact_mod_cast hn)
  let D := C + 3 / 2
  have hexp (j : ℕ) :
      (j : ℝ) * δ - (j : ℝ) * ((j : ℝ) - 1) / (2 * (n : ℝ)) ≤
        D ^ 2 / 2 - (j : ℝ) / s := by
    let t := (j : ℝ) / s
    have ht : 0 ≤ t := by positivity
    have ht₂ : (j : ℝ) ^ 2 / (n : ℝ) = t ^ 2 := by
      simp only [t, div_pow, hs₂]
    have ht₁ : (j : ℝ) / (n : ℝ) ≤ t := by
      rw [← hs₂, pow_two, ← div_div]
      exact div_le_self ht hs₁
    have hδj : (j : ℝ) * δ ≤ C * t := by
      calc
        _ ≤ (j : ℝ) * (C / s) :=
          mul_le_mul_of_nonneg_left hδ (zg _)
        _ = C * t := by dsimp [t]; ring
    calc
      _ = (j : ℝ) * δ - ((j : ℝ) ^ 2 / (n : ℝ) - (j : ℝ) / (n : ℝ)) / 2 := by ring
      _ ≤ C * t - (t ^ 2 - t) / 2 := by rw [ht₂]; linarith
      _ ≤ D ^ 2 / 2 - t := by dsimp [D]; nlinarith [sq_nonneg (t - (C + 3 / 2))]
  calc
    _ ≤ ∑ j ∈ range (n + 1), z6 (D ^ 2 / 2) * z6 (-((j : ℝ) / s)) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      have hδp : (1 + δ) ^ j ≤ (z6 δ) ^ j :=
        pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using zv δ) _
      calc
        _ ≤ (z6 δ) ^ j * z6 (-((j : ℝ) * ((j : ℝ) - 1) / (2 * (n : ℝ)))) :=
          mul_le_mul hδp (descFactorial_div_pow_le_exp hn hj') (by positivity) (by positivity)
        _ = z6 ((j : ℝ) * δ - (j : ℝ) * ((j : ℝ) - 1) / (2 * (n : ℝ))) := by
          rw [← xr, ← Real.exp_add]
          congr 1
        _ ≤ _ := by
          rw [← Real.exp_add, ← sub_eq_add_neg]
          exact xn.mpr (hexp j)
    _ = z6 (D ^ 2 / 2) * ∑ j ∈ range (n + 1), z6 (-((j : ℝ) / s)) :=
      (mul_sum ..).symm
    _ ≤ z6 (D ^ 2 / 2) * (1 + s) :=
      mul_le_mul_of_nonneg_left (sum_exp_neg_div_le s hs _) (x9 _)
    _ ≤ _ := by
      calc
        _ ≤ z6 (D ^ 2 / 2) * (2 * s) :=
          mul_le_mul_of_nonneg_left (by linarith) (x9 _)
        _ = _ := by dsimp [D, s]; ring
private noncomputable def coexposureEsymm {ι : Type*} (s : Finset ι) (j : ℕ) (w : ι → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard j, ∏ i ∈ t, w i
private theorem coexposureEsymm_zero {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    coexposureEsymm s 0 w = 1 := by simp [coexposureEsymm]
private theorem coexposureEsymm_congr {ι : Type*} {s : Finset ι} (j : ℕ) {w v : ι → ℝ}
    (h : ∀ i ∈ s, w i = v i) : coexposureEsymm s j w = coexposureEsymm s j v :=
  sum_congr rfl fun _ ht ↦ prod_congr rfl fun i hi ↦ h i ((mem_powersetCard.mp ht).1 hi)
private theorem coexposureEsymm_nonneg {ι : Type*} (s : Finset ι) (j : ℕ) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ coexposureEsymm s j w :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun i _ ↦ hw i
private theorem coexposureEsymm_insert_succ {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {a : ι} (ha : a ∉ s) (j : ℕ) (w : ι → ℝ) :
    coexposureEsymm (insert a s) (j + 1) w =
      coexposureEsymm s (j + 1) w + w a * coexposureEsymm s j w := by
  have hnot (k : ℕ) {t : Finset ι} (ht : t ∈ s.powersetCard k) : a ∉ t :=
    fun hat ↦ ha ((mem_powersetCard.mp ht).1 hat)
  have hdisj : Disjoint (s.powersetCard (j + 1)) ((s.powersetCard j).image (insert a)) :=
    disjoint_left.mpr fun t ht ht' ↦ by
      obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
      exact hnot (j + 1) ht (mem_insert_self a u)
  have hinj : ji (insert a) (s.powersetCard j : Set (Finset ι)) := by
    intro t ht u hu he
    have he' := congrArg (fun v : Finset ι ↦ v.erase a) he
    simpa only [erase_insert (hnot j ht), erase_insert (hnot j hu)] using he'
  unfold coexposureEsymm
  rw [powersetCard_succ_insert ha j, sum_union hdisj, sum_image hinj, mul_sum]
  congr 1
  exact sum_congr rfl fun t ht ↦ prod_insert (hnot j ht)
private theorem coexposureEsymm_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) :
    coexposureEsymm s 1 w = ∑ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty => simp [coexposureEsymm, powersetCard_one]
  | @insert a s ha ih =>
    rw [coexposureEsymm_insert_succ ha 0, coexposureEsymm_zero, mul_one,
      ih, sum_insert ha, add_comm]
private theorem coexposureEsymm_insert_insert {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {a b : ι} (ha : a ∉ insert b s) (hb : b ∉ s) (j : ℕ) (w : ι → ℝ) :
    coexposureEsymm (insert a (insert b s)) (j + 2) w =
      coexposureEsymm s (j + 2) w + (w a + w b) * coexposureEsymm s (j + 1) w +
        w a * w b * coexposureEsymm s j w := by
  rw [show j + 2 = (j + 1) + 1 by rfl, coexposureEsymm_insert_succ ha,
    coexposureEsymm_insert_succ hb, coexposureEsymm_insert_succ hb]
  ring
private abbrev coexposureSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
private theorem exists_coexposure_smoothing {ι : Type*} [Fintype ι]
    {w : ι → ℝ} (hw : w ∈ coexposureSimplex ι) {a b : ι} (hab : a ≠ b) (hne : w a ≠ w b)
    (j : ℕ) :
    ∃ v ∈ coexposureSimplex ι, coexposureEsymm univ j w ≤ coexposureEsymm univ j v ∧
      (∑ i, (v i) ^ 2) < ∑ i, (w i) ^ 2 := by
  classical
  let t := (univ.erase a).erase b
  have hat : a ∉ t := fun h ↦ notMem_erase a _ (mem_erase.mp h).2
  have hbt : b ∉ t := notMem_erase _ _
  have hat' : a ∉ insert b t := by simp [hab, hat]
  have hdecomp : insert a (insert b t) = univ := by
    ext i
    by_cases hi : i = a
    · simp [hi]
    by_cases hi' : i = b
    · simp [hi']
    simp [t, hi, hi']
  have hsplit (f : ι → ℝ) : (∑ i, f i) = f a + f b + ∑ i ∈ t, f i := by
    rw [← hdecomp, sum_insert hat', sum_insert hbt]
    ring
  let c := (w a + w b) / 2
  let v := fun i ↦ if i = a ∨ i = b then c else w i
  have hva : v a = c := by simp [v]
  have hvb : v b = c := by simp [v]
  have hvt (i : ι) (hi : i ∈ t) : v i = w i := by
    have hia : i ≠ a := fun h ↦ hat (h ▸ hi)
    have hib : i ≠ b := fun h ↦ hbt (h ▸ hi)
    simp [v, hia, hib]
  have hsum : ∑ i, v i = 1 := by
    rw [← hw.2, hsplit v, hsplit w, hva, hvb, sum_congr rfl hvt]
    dsimp [c]
    ring
  have hnonneg (i : ι) : 0 ≤ v i := by
    dsimp [v, c]
    split_ifs <;> positivity [hw.1 i, hw.1 a, hw.1 b]
  refine ⟨v, ⟨hnonneg, hsum⟩, ?_, ?_⟩
  · cases j with
    | zero => simp only [coexposureEsymm_zero, le_refl]
    | succ j =>
      cases j with
      | zero =>
        rw [show 0 + 1 = 1 by rfl, coexposureEsymm_one, coexposureEsymm_one, hw.2, hsum]
      | succ j =>
        change coexposureEsymm univ (j + 2) w ≤ coexposureEsymm univ (j + 2) v
        rw [← hdecomp, coexposureEsymm_insert_insert hat' hbt,
          coexposureEsymm_insert_insert hat' hbt,
          coexposureEsymm_congr (j + 2) hvt, coexposureEsymm_congr (j + 1) hvt,
          coexposureEsymm_congr j hvt, hva, hvb]
        have hcc : c + c = w a + w b := by dsimp [c]; ring
        have hm : w a * w b ≤ c * c := by dsimp [c]; nlinarith [sq_nonneg (w a - w b)]
        rw [hcc]
        gcongr
        exact coexposureEsymm_nonneg t j hw.1
  · rw [hsplit (fun i ↦ (v i) ^ 2), hsplit (fun i ↦ (w i) ^ 2)]
    simp only [hva, hvb]
    rw [sum_congr rfl (fun i hi ↦ congrArg (fun z : ℝ ↦ z ^ 2) (hvt i hi))]
    dsimp [c]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
theorem coexposureEsymm_le_uniform {n : ℕ} (hn : 0 < n) (j : ℕ) {w : Fin n → ℝ}
    (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) :
    coexposureEsymm univ j w ≤ (n.choose j : ℝ) * (1 / (n : ℝ)) ^ j := by
  classical
  let E := coexposureEsymm (univ : Finset (Fin n)) j
  have hE : Continuous E :=
    continuous_finsetSum _ fun t _ ↦ continuous_finsetProd _ fun i _ ↦ continuous_apply i
  let S := coexposureSimplex (Fin n)
  have hS : IsCompact S := by
    exact isCompact_stdSimplex (𝕜 := ℝ) (ι := Fin n)
  have hwS : w ∈ S := ⟨hw₀, hw⟩
  obtain ⟨u, hu, humax⟩ := hS.exists_isMaxOn ⟨w, hwS⟩ hE.continuousOn
  let T := S ∩ {v | E v = E u}
  have hT : IsCompact T := hS.inter_right (isClosed_eq hE continuous_const)
  have hsq : Continuous (fun v : Fin n → ℝ ↦ ∑ i, (v i) ^ 2) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2
  obtain ⟨v, hv, hvmin⟩ := hT.exists_isMinOn ⟨u, hu, rfl⟩ hsq.continuousOn
  have hconst (a b : Fin n) : v a = v b := by
    by_contra hne
    have hab : a ≠ b := fun h ↦ hne (congrArg v h)
    obtain ⟨z, hz, hzE, hzsq⟩ := exists_coexposure_smoothing hv.1 hab hne j
    have hzT : z ∈ T := ⟨hz, (humax hz).antisymm (hv.2 ▸ hzE)⟩
    exact (not_lt_of_ge (hvmin hzT)) hzsq
  let a : Fin n := ⟨0, hn⟩
  have hvc : ∑ i : Fin n, v i = (n : ℝ) * v a := by
    calc
      _ = ∑ _i : Fin n, v a := sum_congr rfl fun i _ ↦ hconst i a
      _ = _ := by simp
  have hva : v a = 1 / (n : ℝ) := by
    apply (eq_div_iff (by positivity : (n : ℝ) ≠ 0)).mpr
    rw [mul_comm, ← hvc]
    exact hv.1.2
  have hveq (i : Fin n) : v i = 1 / (n : ℝ) := (hconst i a).trans hva
  calc
    E w ≤ E u := humax hwS
    _ = E v := hv.2.symm
    _ = coexposureEsymm univ j (fun _ ↦ 1 / (n : ℝ)) :=
      coexposureEsymm_congr j fun i _ ↦ hveq i
    _ = _ := by
      calc
        coexposureEsymm univ j (fun _ : Fin n ↦ 1 / (n : ℝ)) =
            ∑ _t ∈ (univ : Finset (Fin n)).powersetCard j, (1 / (n : ℝ)) ^ j :=
          sum_congr rfl fun _ ht ↦ by rw [prod_const, (mem_powersetCard.mp ht).2]
        _ = _ := by simp [sum_const, nsmul_eq_mul, card_powersetCard]
theorem coexposure_weighted_powerset_sum_le_sqrt {n : ℕ} (hn : 0 < n)
    {w : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {δ C : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ C / z3 (n : ℝ)) :
    (∑ t ∈ (univ : Finset (Fin n)).powerset,
      (1 + δ) ^ t.card * (t.card.factorial : ℝ) * ∏ i ∈ t, w i) ≤
        2 * z6 ((C + 3 / 2) ^ 2 / 2) * z3 (n : ℝ) := by
  calc
    _ = ∑ j ∈ range (n + 1), (1 + δ) ^ j * (j.factorial : ℝ) * coexposureEsymm univ j w := by
      rw [sum_powerset, card_univ, zd]
      refine sum_congr rfl fun j _ ↦ ?_
      unfold coexposureEsymm
      rw [mul_sum]
      exact sum_congr rfl fun t ht ↦ by rw [(mem_powersetCard.mp ht).2]
    _ ≤ ∑ j ∈ range (n + 1), (1 + δ) ^ j * ((n.descFactorial j : ℝ) / (n : ℝ) ^ j) := by
      refine sum_le_sum fun j _ ↦ ?_
      calc
        _ ≤ (1 + δ) ^ j * (j.factorial : ℝ) * ((n.choose j : ℝ) * (1 / (n : ℝ)) ^ j) :=
          mul_le_mul_of_nonneg_left (coexposureEsymm_le_uniform hn j hw₀ hw) (by positivity)
        _ = _ := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_pow, one_pow]
          ring
    _ ≤ _ := coexposure_descFactorial_sum_le_sqrt hn hδ₀ hδ
end AbunLP
end

section
open Finset
open scoped BigOperators ENNReal
namespace AbunLP
theorem reverse_weighted_powerset_sum_le_n_mul_sqrt {n : ℕ} (hn : 0 < n)
    {w : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {δ C : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ C / z3 (n : ℝ)) :
    (∑ t ∈ (univ : Finset (Fin n)).powerset,
      (t.card.factorial : ℝ) * ((t.card : ℝ) + 1) ^ 2 * (1 + δ) ^ t.card *
        ∏ i ∈ t, w i) ≤
      2 * z6 ((4 * C + 3 + 3 / 2) ^ 2 / 2) * (n : ℝ) * z3 n := by
  let s := z3 (n : ℝ)
  let u := 1 / s
  let Δ := (1 + δ) * (1 + u) ^ 2 - 1
  have hs₀ : 0 < s := x2.mpr (by positivity)
  have hs₁ : 1 ≤ s := by
    simpa [s] using jb (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hs₂ : s ^ 2 = (n : ℝ) := xv (zg n)
  have hu₀ : 0 ≤ u := one_div_nonneg.mpr hs₀.le
  have hu₁ : u ≤ 1 := (div_le_one hs₀).mpr hs₁
  have hΔ : 1 + Δ = (1 + δ) * (1 + u) ^ 2 := by dsimp [Δ]; ring
  have hΔ₀ : 0 ≤ Δ := sub_nonneg.mpr
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith)))
  have hu_sq : u ^ 2 ≤ u := by nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hu₁)]
  have hpert : Δ ≤ (4 * C + 3) / s :=
    calc
      Δ ≤ (1 + δ) * (1 + 3 * u) - 1 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) _
      _ ≤ 4 * δ + 3 * u := by nlinarith [mul_nonneg hδ₀ (sub_nonneg.mpr hu₁)]
      _ ≤ _ := by
        have hδs : δ ≤ C / s := hδ
        rw [add_div, mul_div_assoc]
        dsimp only [u]
        rw [mul_one_div]
        linarith only [hδs]
  have hq (j : ℕ) : ((j : ℝ) + 1) ^ 2 ≤ (n : ℝ) * ((1 + u) ^ 2) ^ j := by
    have hbern : 1 + (j : ℝ) * u ≤ (1 + u) ^ j := one_add_mul_le_pow (by linarith) j
    have hsu : s * u = 1 := by
      dsimp only [u]
      rw [mul_one_div, div_self hs₀.ne']
    have hscale : (j : ℝ) + 1 ≤ s * (1 + (j : ℝ) * u) := by
      rw [mul_add, mul_one, mul_left_comm s, hsu, mul_one]
      linarith only [hs₁]
    calc
      _ ≤ (s * ((1 + u) ^ j)) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (hscale.trans (mul_le_mul_of_nonneg_left hbern hs₀.le)) _
      _ = _ := by
        rw [mul_pow, hs₂, ← pow_mul, ← pow_mul, Nat.mul_comm j 2]
  calc
    _ ≤ ∑ t ∈ (univ : Finset (Fin n)).powerset,
          (n : ℝ) * ((1 + Δ) ^ t.card * (t.card.factorial : ℝ) * ∏ i ∈ t, w i) := by
      refine sum_le_sum fun t _ ↦ ?_
      calc
        _ ≤ (t.card.factorial : ℝ) * ((n : ℝ) * ((1 + u) ^ 2) ^ t.card) *
              (1 + δ) ^ t.card * ∏ i ∈ t, w i :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hq _) (zg _))
              (pow_nonneg (by positivity) _))
            (prod_nonneg fun i _ ↦ hw₀ i)
        _ = _ := by
          rw [hΔ, mul_pow (1 + δ) ((1 + u) ^ 2)]
          ring
    _ = (n : ℝ) * ∑ t ∈ (univ : Finset (Fin n)).powerset,
          (1 + Δ) ^ t.card * (t.card.factorial : ℝ) * ∏ i ∈ t, w i := (mul_sum ..).symm
    _ ≤ (n : ℝ) * (2 * z6 ((4 * C + 3 + 3 / 2) ^ 2 / 2) * z3 n) :=
      mul_le_mul_of_nonneg_left
        (coexposure_weighted_powerset_sum_le_sqrt hn hw₀ hw hΔ₀ hpert)
        (zg n)
    _ = _ := by ring
theorem reverse_weighted_powerset_sum_le_n_mul_sqrt_ennreal {n : ℕ} (hn : 0 < n)
    {w : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {δ C : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ C / z3 (n : ℝ)) :
    (∑ t ∈ (univ : Finset (Fin n)).powerset,
      (t.card.factorial : ℝ≥0∞) * ((t.card : ℝ≥0∞) + 1) ^ 2 *
        (z0 (1 + δ)) ^ t.card * ∏ i ∈ t, z0 (w i)) ≤ z0 (2 * z6 ((4 * C + 3 + 3 / 2) ^ 2 / 2) * (n : ℝ) * z3 n) := by
  have ha : 0 ≤ 1 + δ := by positivity
  calc
    _ = z0 (∑ t ∈ (univ : Finset (Fin n)).powerset,
          (t.card.factorial : ℝ) * ((t.card : ℝ) + 1) ^ 2 *
            (1 + δ) ^ t.card * ∏ i ∈ t, w i) := by
      rw [zr (fun t _ ↦
        mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ hw₀ i))]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [z8 (by positivity), z8 (by positivity), z8 (zg _), zn, xb (by positivity), x1 (zg _) zero_le_one, zn, zl, xb ha, zy (fun i _ ↦ hw₀ i)]
    _ ≤ _ := z5
      (reverse_weighted_powerset_sum_le_n_mul_sqrt hn hw₀ hw hδ₀ hδ)
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
theorem sum_three_colored_successorPermutation_product_le {n : ℕ}
    (a : ℝ≥0∞) (w : Fin n → ℝ≥0∞) :
    (∑ σ : Matching n, (3 : ℝ≥0∞) ^ σ.cycleFactorsFinset.card *
      ∏ i ∈ σ.support, a * w (σ i)) ≤
      ∑ s ∈ (z1 : Finset (Fin n)).powerset,
        (s.card.factorial : ℝ≥0∞) * ((s.card : ℝ≥0∞) + 1) ^ 2 * a ^ s.card *
          ∏ i ∈ s, w i := by
  classical
  rw [sum_weighted_successorPermutation_product_by_support]
  refine za fun s _ ↦ ?_
  have hs :
      (∑ σ ∈ z1.filter (fun σ : Matching n ↦ σ.support = s),
        (3 : ℝ≥0∞) ^ σ.cycleFactorsFinset.card) ≤
        (s.card.factorial : ℝ≥0∞) * ((s.card : ℝ≥0∞) + 1) ^ 2 := by
    exact_mod_cast sum_three_pow_cycleFactorsFinset_support_le s
  simpa only [mul_assoc] using
    (mul_le_mul_left hs (a ^ s.card * ∏ i ∈ s, w i))
theorem lintegral_four_pow_numExposedRotations_le_mul {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (P : Ω → Profile n) (hP : Measurable P) (M : Matching n)
    (c : ℝ≥0∞)
    (hn : 0 < n) {w : Fin n → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    {δ C : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ C / z3 (n : ℝ))
    (harc : ∀ σ : Matching n, ν {x | RealizesSuccessorPermutation (P x) M σ} ≤ c *
      ∏ i ∈ σ.support, z0 (1 + δ) * z0 (w (σ i))) :
    (∫⁻ x, (4 : ℝ≥0∞) ^ numExposedRotations (P x) M ∂ν) ≤
      c * z0 (2 * z6 ((4 * C + 3 + 3 / 2) ^ 2 / 2) *
        (n : ℝ) * z3 n) := by
  have h := lintegral_cycleWeight_numExposedRotations_le ν P hP M 3 _ harc
  rw [show (3 : ℝ≥0∞) + 1 = 4 by norm_num] at h
  refine h.trans ?_
  simp_rw [← mul_assoc, mul_comm _ c, mul_assoc c]
  rw [← zh]
  exact mul_le_mul_right ((sum_three_colored_successorPermutation_product_le _ _).trans
    (reverse_weighted_powerset_sum_le_n_mul_sqrt_ennreal hn hw₀ hw hδ₀ hδ)) c
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
theorem ae_diagonal_ae_injective_scoreRows {n : ℕ} (μ : Matching n) :
    ∀ᵐ d ∂diagonalScoreLaw n, ∀ᵐ z ∂offDiagonalScoreLaw n,
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r) :=
  Measure.ae_ae_of_ae_prod
    (((measurePreserving_splitScorePairs μ).symm).quasiMeasurePreserving.ae (ae_injective_rows n))
theorem lintegral_four_pow_numReverseExposedRotations_fixedMask_le {n : ℕ}
    (μ : Matching n) (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (A : Set (ForwardActiveCellIndex flag → ℝ)) (hA : MeasurableSet A) (hn : 0 < n)
    (hy0 : ∀ i, 0 ≤ (diagonalPairAt d i).2) (hy1 : ∀ i, (diagonalPairAt d i).2 < 1)
    (hx : ∀ i, (diagonalPairAt d i).1 ∈ Icc 0 1)
    (hX : 0 < ∑ i, (diagonalPairAt d i).1)
    {δ C : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ C / z3 (n : ℝ))
    (hcomp : ∀ (i : Fin n) (q : ForwardInactiveColumnIndex flag i),
      (∑ j, (diagonalPairAt d j).1) / (1 + δ) ≤
        ∑ k : {k : ForwardInactiveColumnIndex flag i // k ≠ q},
          (diagonalPairAt d k.val.val.val.val.1).1)
    (ht : ∀ᵐ z ∂(offDiagonalScoreLaw n),
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r)) :
    let ν := ((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
      (forwardScoreMaskEvent d flag)
    let G := (Prod.fst ∘ forwardScoreMaskRevealAndInactive flag) ⁻¹' A
    (∫⁻ z in G, (4 : ℝ≥0∞) ^ numExposedRotations
      (swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))) μ.symm ∂ν) ≤
      (forwardScoreMaskActiveMaleLaw d flag) A *
        (forwardScoreMaskInactiveColumnLaw d flag) univ * z0 (2 * z6 ((4 * C + 3 + 3 / 2) ^ 2 / 2) * (n : ℝ) * z3 n) := by
  intro ν G
  let X := ∑ i, (diagonalPairAt d i).1
  let w (j : Fin n) := (diagonalPairAt d (μ.symm j)).1 / X
  let P (z : OffDiagonalScorePairs n) :=
    swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))
  have hP : Measurable P :=
    (show Measurable (swapProfile (n := n)) from fun _ _ ↦ MeasurableSet.of_discrete).comp
      ((measurable_profileOfScores n).comp
        ((splitScorePairs μ).symm.measurable.comp (measurable_const.prodMk measurable_id)))
  have hw₀ (j : Fin n) : 0 ≤ w j := div_nonneg (hx _).1 hX.le
  have hw : ∑ j, w j = 1 := by
    rw [← qf μ (fun i ↦ (diagonalPairAt d i).1 / X) w
      (fun i ↦ by simp only [w, Equiv.symm_apply_apply]), ← xd]
    exact div_self hX.ne'
  refine lintegral_four_pow_numExposedRotations_le_mul (ν.restrict G) P hP μ.symm
    ((forwardScoreMaskActiveMaleLaw d flag) A * (forwardScoreMaskInactiveColumnLaw d flag) univ)
    hn hw₀ hw hδ₀ hδ fun σ ↦ ?_
  change forwardMaskRevealLaw d flag A {z | RealizesSuccessorPermutation (P z) μ.symm σ} ≤ _
  rw [measure_realizesReverseSuccessorPermutation_fixedMask μ σ d flag A hA hy0 hy1 ht]
  refine mul_le_mul_right (x7 fun i _ ↦ ?_) _
  exact normalizedForwardInactiveColumnLaw_reverseArc_le d flag (μ.symm i) (μ.symm (σ i))
    (hy0 _) (hy1 _) hx hX (by positivity) (fun q _ ↦ hcomp _ q)
end AbunLP
end

section
open MeasureTheory
open scoped ENNReal
namespace AbunLP
variable {Ω : Type*} [MeasurableSpace Ω]
theorem lintegral_restrict_le_rpow_measure_mul_secondMoment (μ : Measure Ω) (E : Set Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in E, f x ∂μ) ≤ (μ E) ^ (1 / 2 : ℝ) *
      (∫⁻ x, f x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  calc
    _ ≤ (μ E) ^ (1 / 2 : ℝ) *
        (∫⁻ x in E, f x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
      simpa only [Pi.mul_apply, one_mul, one_pow, lintegral_const,
        Measure.restrict_apply_univ, ENNReal.rpow_two] using
        ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict E) (p := 2) (q := 2)
          (Real.holderConjugate_iff.mpr (by norm_num)) (f := fun _ ↦ 1)
          measurable_const.aemeasurable hf.aemeasurable
    _ ≤ _ := mul_le_mul_right
      (q2 (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num)) _
theorem lintegral_restrict_le_mass_mul_filterLoss (μ : Measure Ω) (E : Set Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {c p M : ℝ≥0∞} (hE : μ E ≤ c * p)
    (hM : (∫⁻ x, f x ^ (2 : ℕ) ∂μ) ≤ c * M) :
    (∫⁻ x in E, f x ∂μ) ≤ c * p ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
  calc
    _ ≤ (μ E) ^ (1 / 2 : ℝ) * (∫⁻ x, f x ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) :=
      lintegral_restrict_le_rpow_measure_mul_secondMoment μ E hf
    _ ≤ (c * p) ^ (1 / 2 : ℝ) * (c * M) ^ (1 / 2 : ℝ) :=
      mul_le_mul' (q2 hE (by norm_num)) (q2 hM (by norm_num))
    _ = _ := by
      have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
      have hcs : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hhalf hhalf,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
          ENNReal.rpow_one]
      rw [qp _ _ hhalf, qp _ _ hhalf]
      calc
        _ = (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) * p ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) :=
          by ac_rfl
        _ = _ := by rw [hcs]
theorem filterLossFactor_le_sqrt_div_sq (n C : ℝ) (hn : 1 ≤ n) (hC : 0 ≤ C) : z0 (n ^ (-7 : ℝ)) ^ (1 / 2 : ℝ) * z0 (C * n * z3 n) ^ (1 / 2 : ℝ) ≤ z0 (z3 C / n ^ (2 : ℕ)) := by
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hp : 0 ≤ n ^ (-7 : ℝ) := x8 hnpos.le _
  have hM : 0 ≤ C * n * z3 n := mul_nonneg (mul_nonneg hC hnpos.le) (jj _)
  have hh : 0 ≤ (1 / 2 : ℝ) := by norm_num
  rw [qk hp hh, qk hM hh,
    ← z8 (x8 hp _)]
  apply z5
  rw [xe n, Real.mul_rpow (mul_nonneg hC hnpos.le) (x8 hnpos.le _),
    Real.mul_rpow hC hnpos.le, ← Real.rpow_mul hnpos.le (-7), ← Real.rpow_mul hnpos.le (1 / 2), xe C]
  calc
    _ = C ^ (1 / 2 : ℝ) * (n ^ ((-7 : ℝ) * (1 / 2)) * n ^ (1 / 2 : ℝ) *
        n ^ ((1 / 2 : ℝ) * (1 / 2))) := by ac_rfl
    _ = C ^ (1 / 2 : ℝ) * n ^ (-11 / 4 : ℝ) := by
      rw [← q6 hnpos, ← q6 hnpos]
      norm_num
    _ ≤ C ^ (1 / 2 : ℝ) * n ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
        (x8 hC _)
    _ = _ := by
      rw [Real.rpow_neg hnpos.le, Real.rpow_two]
      exact (div_eq_mul_inv _ _).symm
theorem lintegral_restrict_le_mass_mul_sqrt_div_sq (μ : Measure Ω) (E : Set Ω)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {c : ℝ≥0∞} {n C : ℝ}
    (hn : 1 ≤ n) (hC : 0 ≤ C) (hE : μ E ≤ c * z0 (n ^ (-7 : ℝ)))
    (hM : (∫⁻ x, f x ^ (2 : ℕ) ∂μ) ≤ c * z0 (C * n * z3 n)) :
    (∫⁻ x in E, f x ∂μ) ≤ c * z0 (z3 C / n ^ (2 : ℕ)) := by
  exact (lintegral_restrict_le_mass_mul_filterLoss μ E hf hE hM).trans
    (by rw [mul_assoc]; exact mul_le_mul_right (filterLossFactor_le_sqrt_div_sq n C hn hC) c)
end AbunLP
end

section
open scoped BigOperators ENNReal
namespace AbunLP
theorem factorial_mul_sum_powersetCard_weights_le_one {α : Type*} [Fintype α]
    [DecidableEq α] (k : ℕ) (r : α → ℝ≥0∞) (hr : ∑ i, r i = 1) :
    (k.factorial : ℝ≥0∞) * ∑ s ∈ (z1 : Finset α).powersetCard k,
      ∏ i ∈ s, r i ≤ 1 := by
  classical
  let T := (z1 : Finset α).powersetCard k
  let I := Σ s : T, Fin k ≃ (↑s.val : Set α)
  let f (q : I) (i : Fin k) : α := (q.2 i).val
  have hRange (q : I) : jh (f q) = (q.1.val : Set α) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (q.2 i).property
    · intro ha
      obtain ⟨i, hi⟩ := q.2.surjective ⟨a, ha⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hf : z4 f := by
    rintro ⟨s, e⟩ ⟨t, g⟩ h
    have hst : s = t := Subtype.ext (Finset.coe_injective (by
      rw [← hRange ⟨s, e⟩, ← hRange ⟨t, g⟩, h]))
    subst t
    exact congrArg (Sigma.mk s) (Equiv.ext (fun i ↦ Subtype.ext (congrFun h i)))
  have hprod (q : I) : (∏ i, r (f q i)) = ∏ i ∈ q.1.val, r i :=
    (xp q.2 _ (fun i ↦ r i.val) (fun _ ↦ rfl)).trans
      (qy _ _)
  have hc (s : T) : z2 (Fin k ≃ (↑s.val : Set α)) = k.factorial := by
    have hs : s.val.card = k := (zx.mp s.property).2
    let e : Fin k ≃ (↑s.val : Set α) := xk (by simp [hs])
    simpa only [zd] using Fintype.card_equiv e
  calc
    _ = ∑ q : I, ∏ i, r (f q i) := by
      rw [je]
      simp_rw [hprod]
      simp only [ze, zm, hc, nsmul_eq_mul]
      rw [← zh]
      exact congrArg (fun z : ℝ≥0∞ ↦ (k.factorial : ℝ≥0∞) * z)
        (zz T (fun _ ↦ Iff.rfl) (fun s ↦ ∏ i ∈ s, r i))
    _ = ∑ x ∈ z1.image f, ∏ i, r (x i) :=
      (xs (s := z1) (f := fun x : Fin k → α ↦ ∏ i, r (x i))
        (fun _ _ _ _ h ↦ hf h)).symm
    _ ≤ ∑ x : Fin k → α, ∏ i, r (x i) := x6 (x0 _)
    _ = 1 := by rw [← jk]; simp [hr]
open scoped Classical in
theorem card_support_cycleType_le {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (s : Finset α) (hs : s.card = k) (Bad : Multiset ℕ → Prop) :
    ((z1 : Finset (Equiv.Perm α)).filter
      (fun σ ↦ σ.support = s ∧ Bad σ.cycleType)).card ≤
      ((z1 : Finset (Equiv.Perm (Fin k))).filter (fun σ ↦ Bad σ.cycleType)).card := by
  classical
  let e : Fin k ≃ (↑s : Set α) := xk (by simp [hs])
  let P := (z1 : Finset (Equiv.Perm α)).filter
    (fun σ ↦ σ.support = s ∧ Bad σ.cycleType)
  let Q := (z1 : Finset (Equiv.Perm (Fin k))).filter (fun σ ↦ Bad σ.cycleType)
  have hP (σ : P) : σ.val.support = s ∧ Bad σ.val.cycleType :=
    (xg σ.val).mp σ.property
  let transport (σ : P) : Equiv.Perm (Fin k) :=
    e.symm.permCongr (σ.val.subtypePerm (Equiv.Perm.isInvariant_of_support_le (hP σ).1.le))
  have hrecover (σ : P) : (transport σ).extendDomain e = σ.val := by
    let p := σ.val.subtypePerm (Equiv.Perm.isInvariant_of_support_le (hP σ).1.le)
    have h : e.permCongr (transport σ) = p := e.permCongr.apply_symm_apply p
    change Equiv.Perm.ofSubtype (e.permCongr (transport σ)) = σ.val
    rw [h]
    exact Equiv.Perm.ofSubtype_subtypePerm
      (Equiv.Perm.isInvariant_of_support_le (hP σ).1.le)
      (fun a ha ↦ (hP σ).1 ▸ Equiv.Perm.mem_support.mpr ha)
  let f (σ : P) : Q := ⟨transport σ, (xg (transport σ)).mpr (by
    rw [← Equiv.Perm.cycleType_extendDomain e, hrecover]
    exact (hP σ).2)⟩
  have hf : z4 f := by
    intro σ τ h
    apply Subtype.ext
    have hh := congrArg (fun u : Q ↦ u.val.extendDomain e) h
    change (transport σ).extendDomain e = (transport τ).extendDomain e at hh
    simpa only [hrecover] using hh
  simpa only [zw] using ql f hf
open scoped Classical in
theorem sum_supportPermutation_cycleType_weights_le {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (Bad : Multiset ℕ → Prop) (r : α → ℝ≥0∞) (hr : ∑ i, r i = 1) :
    (∑ σ ∈ (z1 : Finset (Equiv.Perm α)).filter
        (fun σ ↦ σ.support.card = k ∧ Bad σ.cycleType), ∏ i ∈ σ.support, r i) ≤
      (((z1 : Finset (Equiv.Perm (Fin k))).filter
        (fun σ ↦ Bad σ.cycleType)).card : ℝ≥0∞) / (k.factorial : ℝ≥0∞) := by
  classical
  let S := (z1 : Finset (Equiv.Perm α)).filter
    (fun σ ↦ σ.support.card = k ∧ Bad σ.cycleType)
  let T := (z1 : Finset α).powersetCard k
  let B := ((z1 : Finset (Equiv.Perm (Fin k))).filter
    (fun σ ↦ Bad σ.cycleType)).card
  have hmaps (σ : Equiv.Perm α) (hσ : σ ∈ S) : σ.support ∈ T := zx.mpr ⟨x0 _, (z7.mp hσ).2.1⟩
  change (∑ σ ∈ S, ∏ i ∈ σ.support, r i) ≤ (B : ℝ≥0∞) / (k.factorial : ℝ≥0∞)
  rw [← xj hmaps (fun σ ↦ ∏ i ∈ σ.support, r i)]
  calc
    _ ≤ ∑ s ∈ T, (B : ℝ≥0∞) * ∏ i ∈ s, r i := by
      refine za fun s hs ↦ ?_
      let P := S.filter (fun σ ↦ σ.support = s)
      have hp : P.card ≤ B := by
        refine (q5 ?_).trans
          (card_support_cycleType_le s (zx.mp hs).2 Bad)
        intro σ hσ
        obtain ⟨hS, hSupp⟩ := z7.mp hσ
        exact z7.mpr ⟨zt _, hSupp, (z7.mp hS).2.2⟩
      have hp' : (P.card : ℝ≥0∞) ≤ B := by exact_mod_cast hp
      calc
        _ = ∑ σ ∈ P, ∏ i ∈ s, r i := z9 rfl fun σ hσ ↦ by rw [(z7.mp hσ).2]
        _ = (P.card : ℝ≥0∞) * ∏ i ∈ s, r i := by rw [ze, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_left hp' _
    _ = (B : ℝ≥0∞) * ∑ s ∈ T, ∏ i ∈ s, r i := (zh ..).symm
    _ ≤ _ := by
      have hfac : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast xx k
      apply (ENNReal.le_div_iff_mul_le (Or.inl hfac)
        (Or.inl (xh _))).mpr
      calc
        _ = (B : ℝ≥0∞) * ((k.factorial : ℝ≥0∞) * ∑ s ∈ T, ∏ i ∈ s, r i) := by ac_rfl
        _ ≤ (B : ℝ≥0∞) * 1 :=
          mul_le_mul_right (factorial_mul_sum_powersetCard_weights_le_one k r hr) _
        _ = _ := mul_one _
end AbunLP
end

section
open scoped BigOperators ENNReal
namespace AbunLP
theorem shortCycleHarmonic_le_log (k L : ℕ) (hL : 2 ≤ L) :
    (∑ j ∈ zc 2 (min L k), (1 : ℝ) / j) ≤ zb (L : ℝ) := by
  have h₁ : 1 ∈ zc 1 L := zi.mpr ⟨le_rfl, by omega⟩
  have he : (zc 1 L).erase 1 = zc 2 L := by
    ext j
    simp only [Finset.mem_erase, zi]
    omega
  have hh := harmonic_le_one_add_log L
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  rw [← qx (zc 1 L) (fun j ↦ (j : ℝ)⁻¹) h₁, he,
    Nat.cast_one, inv_one] at hh
  calc
    _ ≤ ∑ j ∈ zc 2 L, (1 : ℝ) / j := zj
        (fun j hj ↦ zi.mpr ⟨(zi.mp hj).1,
          (zi.mp hj).2.trans (min_le_left _ _)⟩)
        (fun j _ _ ↦ by positivity)
    _ ≤ _ := by
      simp only [one_div]
      linarith only [hh]
open scoped Classical in
theorem finiteCountChebyshev {α : Type*} [Fintype α] [Nonempty α] (C : α → ℕ)
    {H B : ℝ} (hB : 0 < B) (hH : H ≤ B)
    (hmean : (∑ i, (C i : ℝ)) = (z2 α : ℝ) * H)
    (hpair : (∑ i, (C i : ℝ) * ((C i : ℝ) - 1)) ≤ (z2 α : ℝ) * H ^ 2) :
    ((z1.filter (fun i ↦ (3 / 2 : ℝ) * B < (C i : ℝ))).card : ℝ) /
      (z2 α : ℝ) ≤ 4 / B := by
  let S := z1.filter (fun i ↦ (3 / 2 : ℝ) * B < (C i : ℝ))
  have hs : (∑ i, ((C i : ℝ) - H) ^ 2) ≤ (z2 α : ℝ) * H := by
    calc
      _ = ∑ i, ((C i : ℝ) * ((C i : ℝ) - 1) + (C i : ℝ) -
          2 * H * (C i : ℝ) + H ^ 2) := z9 rfl fun i _ ↦ by ring
      _ = (∑ i, (C i : ℝ) * ((C i : ℝ) - 1)) + (∑ i, (C i : ℝ)) -
          2 * H * (∑ i, (C i : ℝ)) + (z2 α : ℝ) * H ^ 2 := by
        simp only [xf, Finset.sum_sub_distrib, ← zh, ze, zm, nsmul_eq_mul]
      _ ≤ _ := by
        rw [hmean]
        nlinarith only [hpair]
  have htail : (S.card : ℝ) * (B / 2) ^ 2 ≤ (z2 α : ℝ) * B := by
    calc
      _ = ∑ i ∈ S, (B / 2) ^ 2 := by simp only [ze, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, ((C i : ℝ) - H) ^ 2 := by
        refine za fun i hi ↦ ?_
        have hci : (3 / 2 : ℝ) * B < (C i : ℝ) := (z7.mp hi).2
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hci, hH]) 2
      _ ≤ ∑ i, ((C i : ℝ) - H) ^ 2 := zj (x0 _) fun i _ _ ↦ sq_nonneg _
      _ ≤ (z2 α : ℝ) * H := hs
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (zg _)
  have hc : 0 < (z2 α : ℝ) := by exact_mod_cast Fintype.card_pos
  change (S.card : ℝ) / (z2 α : ℝ) ≤ 4 / B
  apply (div_le_div_iff₀ hc hB).mpr
  calc
    _ = (S.card * (B / 2) ^ 2) * (4 / B) := by field_simp; ring
    _ ≤ ((z2 α : ℝ) * B) * (4 / B) :=
      mul_le_mul_of_nonneg_right htail (by positivity)
    _ = _ := by field_simp
open scoped Classical in
theorem shortCycleChebyshev_ennreal {k L : ℕ} (hL : 2 ≤ L) (C : Equiv.Perm (Fin k) → ℕ)
    (hmean : (∑ σ, (C σ : ℝ)) =
      (k.factorial : ℝ) * (∑ j ∈ zc 2 (min L k), (1 : ℝ) / j))
    (hpair : (∑ σ, (C σ : ℝ) * ((C σ : ℝ) - 1)) ≤
      (k.factorial : ℝ) * (∑ j ∈ zc 2 (min L k), (1 : ℝ) / j) ^ 2) :
    ((z1.filter (fun σ ↦ (3 / 2 : ℝ) * zb (L : ℝ) < (C σ : ℝ))).card :
      ℝ≥0∞) / (k.factorial : ℝ≥0∞) ≤ z0 (4 / zb (L : ℝ)) := by
  have hB : 0 < zb (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hc : z2 (Equiv.Perm (Fin k)) = k.factorial := by
    rw [x4, zd]
  have h := finiteCountChebyshev C hB (shortCycleHarmonic_le_log k L hL)
    (by simpa only [hc] using hmean) (by simpa only [hc] using hpair)
  rw [hc] at h
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  simpa only [zs hf, zn] using z5 h
end AbunLP
end

section
open Equiv Equiv.Perm
open scoped BigOperators
namespace AbunLP
variable {α : Type*} [Fintype α] [DecidableEq α]
private def shortCycleCount (L : ℕ) (σ : Perm α) : ℕ :=
  (σ.cycleType.filter (· ≤ L)).card
private abbrev CycleComplement (c : Perm α) := {x : α // x ∉ c.support}
private theorem disjoint_ofSubtype_cycleComplement (c : Perm α)
    (τ : Perm (CycleComplement c)) : Disjoint τ.ofSubtype c := by
  intro x
  by_cases hx : x ∈ c.support
  · exact Or.inl (ofSubtype_apply_of_not_mem τ (not_not_intro hx))
  · exact Or.inr (notMem_support.mp hx)
private theorem mem_cycleFactorsFinset_of_complement_mul (c : Perm α) (hc : c.IsCycle)
    (τ : Perm (CycleComplement c)) : c ∈ (τ.ofSubtype * c).cycleFactorsFinset := by
  rw [(disjoint_ofSubtype_cycleComplement c τ).cycleFactorsFinset_mul_eq_union,
    hc.cycleFactorsFinset_eq_singleton]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self c)
private theorem remainder_support_subset {c g : Perm α} (h : c ∈ g.cycleFactorsFinset) :
    (g * c⁻¹).support ≤ c.supportᶜ := by
  intro x hx
  exact xl.mpr fun hxc ↦ xm.mp (disjoint_mul_inv_of_mem_cycleFactorsFinset h).disjoint_support hx hxc
private noncomputable def markedCycleEquivComplement (c : Perm α) (hc : c.IsCycle) :
    {g : Perm α // c ∈ g.cycleFactorsFinset} ≃ Perm (CycleComplement c) :=
  (Equiv.ofBijective
    (fun τ : Perm (CycleComplement c) ↦ ⟨τ.ofSubtype * c,
      mem_cycleFactorsFinset_of_complement_mul c hc τ⟩)
    ⟨fun _ _ h ↦ ofSubtype_injective (mul_right_cancel (congrArg Subtype.val h)),
      fun g ↦ by
        have hs := remainder_support_subset g.property
        let τ : Perm (CycleComplement c) :=
          (g.val * c⁻¹).subtypePerm (fun x ↦ by
            simpa only [xl] using isInvariant_of_support_le hs x)
        have hτ : τ.ofSubtype = g.val * c⁻¹ :=
          ofSubtype_subtypePerm _ (fun x hx ↦ xl.mp (hs (mem_support.mpr hx)))
        refine ⟨τ, Subtype.ext ?_⟩
        change τ.ofSubtype * c = g.val
        rw [hτ, inv_mul_cancel_right]⟩).symm
private theorem sum_markedCycle_remainders {A : Type*} [AddCommMonoid A]
    (c : Perm α) (hc : c.IsCycle) (F : Multiset ℕ → A) :
    (∑ g ∈ z1.filter (fun g : Perm α ↦ c ∈ g.cycleFactorsFinset),
      F (g * c⁻¹).cycleType) =
      ∑ τ : Perm (CycleComplement c), F τ.cycleType := by
  classical
  rw [zz (p := fun g : Perm α ↦ c ∈ g.cycleFactorsFinset) _ (by simp)]
  let e := (markedCycleEquivComplement c hc).symm
  symm
  refine qf e _ _ fun τ ↦ ?_
  change F τ.cycleType = F ((τ.ofSubtype * c) * c⁻¹).cycleType
  rw [mul_inv_cancel_right, cycleType_ofSubtype]
open scoped Classical in
private theorem sum_cycleFactors_remainders {A : Type*} [AddCommMonoid A]
    (Q : ℕ → Prop) [DecidablePred Q] (F : Multiset ℕ → A) :
    (∑ g : Perm α, ∑ c ∈ g.cycleFactorsFinset.filter (fun c ↦ Q c.support.card),
      F (g * c⁻¹).cycleType) =
    ∑ c ∈ z1.filter (fun c : Perm α ↦ c.IsCycle ∧ Q c.support.card),
      ∑ τ : Perm (CycleComplement c), F τ.cycleType := by
  classical
  calc
    _ = ∑ g : Perm α, ∑ c : Perm α,
        if c ∈ g.cycleFactorsFinset ∧ Q c.support.card then F (g * c⁻¹).cycleType else 0 := by
      refine z9 rfl fun g _ ↦ ?_
      rw [← zp]
      congr 1
      ext c
      simp
    _ = ∑ c : Perm α, ∑ g : Perm α,
        if c ∈ g.cycleFactorsFinset ∧ Q c.support.card then F (g * c⁻¹).cycleType else 0 :=
      Finset.sum_comm
    _ = _ := by
      rw [zp]
      refine z9 rfl fun c _ ↦ ?_
      by_cases hc : c.IsCycle ∧ Q c.support.card
      · rw [if_pos hc]
        simp only [hc.2, and_true]
        rw [← zp]
        exact sum_markedCycle_remainders c hc.1 F
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun g _ ↦ if_neg fun hg ↦ ?_
        exact hc ⟨(mem_cycleFactorsFinset_iff.mp hg.1).1, hg.2⟩
private theorem shortCycleCount_eq_card (L : ℕ) (g : Perm α) :
    shortCycleCount L g = (g.cycleFactorsFinset.filter (fun c ↦ c.support.card ≤ L)).card := by
  simp only [shortCycleCount, Equiv.Perm.cycleType, Multiset.filter_map, Multiset.card_map]
  rfl
private theorem card_cycleComplement (c : Perm α) : z2 (CycleComplement c) = z2 α - c.support.card := by
  rw [← Finset.card_compl, ← zw]
  exact xq (Equiv.subtypeEquivRight fun x ↦ xl.symm)
open scoped Classical in
private theorem sum_shortCycleCount_eq_sum_cycleComplement (L : ℕ) :
    (∑ g : Perm α, (shortCycleCount L g : ℝ)) =
      ∑ c ∈ z1.filter (fun c : Perm α ↦ c.IsCycle ∧ c.support.card ≤ L),
        (zf (z2 α - c.support.card) : ℝ) := by
  convert sum_cycleFactors_remainders (α := α) (· ≤ L) (fun _ ↦ (1 : ℝ)) using 1
  · refine z9 rfl fun g _ ↦ ?_
    simp [shortCycleCount_eq_card]
  · refine z9 rfl fun c _ ↦ ?_
    simp only [ze, zm, nsmul_eq_mul, mul_one, x4,
      card_cycleComplement]
open scoped Classical in
private theorem sum_cycleComplement_support_card (j : ℕ) (hj₂ : 2 ≤ j) (hjk : j ≤ z2 α) :
    (∑ c ∈ z1.filter (fun c : Perm α ↦ c.IsCycle ∧ c.support.card = j),
      (zf (z2 α - c.support.card) : ℝ)) =
      (zf (z2 α) : ℝ) * (1 / (j : ℝ)) := by
  let s := z1.filter (fun c : Perm α ↦ c.IsCycle ∧ c.support.card = j)
  change ∑ c ∈ s, _ = _
  have hs (c : Perm α) (hc : c ∈ s) : c.support.card = j := (z7.mp hc).2.2
  have he : s = z1.filter (fun c : Perm α ↦ c.cycleType = {j}) := by
    ext c
    simp only [s, z7, zt, true_and]
    constructor
    · rintro ⟨hc, hj⟩
      rw [hc.cycleType, hj]
    · intro h
      have hc : c.IsCycle := card_cycleType_eq_one.mp (by rw [h]; simp)
      rw [hc.cycleType, Multiset.singleton_inj] at h
      exact ⟨hc, h⟩
  have hm : s.card * (zf (z2 α - j) * j) = zf (z2 α) := by
    rw [he]
    simpa [hjk, hj₂] using card_of_cycleType_mul_eq α ({j} : Multiset ℕ)
  have hmR : (s.card : ℝ) * ((zf (z2 α - j) : ℝ) * (j : ℝ)) =
      (zf (z2 α) : ℝ) := by exact_mod_cast hm
  have hjR : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  calc
    _ = ∑ _ ∈ s, (zf (z2 α - j) : ℝ) := z9 rfl fun c hc ↦ by rw [hs c hc]
    _ = _ := by
      rw [ze, nsmul_eq_mul, mul_one_div, eq_div_iff hjR, mul_assoc]
      exact hmR
private theorem sum_shortCycleCount_general (L : ℕ) :
    (∑ g : Perm α, (shortCycleCount L g : ℝ)) =
      (zf (z2 α) : ℝ) *
        ∑ j ∈ zc 2 (min L (z2 α)), (1 : ℝ) / j := by
  classical
  let s := z1.filter (fun c : Perm α ↦ c.IsCycle ∧ c.support.card ≤ L)
  let t := zc 2 (min L (z2 α))
  have hmaps (c : Perm α) (hc : c ∈ s) : c.support.card ∈ t := by
    obtain ⟨hcyc, hL⟩ := (z7.mp hc).2
    exact zi.mpr ⟨hcyc.two_le_card_support, le_min hL (j4 _)⟩
  rw [sum_shortCycleCount_eq_sum_cycleComplement]
  change (∑ c ∈ s, (zf (z2 α - c.support.card) : ℝ)) = _
  rw [← xj hmaps, zh]
  refine z9 rfl fun j hj ↦ ?_
  obtain ⟨hj₂, hmin⟩ := zi.mp hj
  have hjk : j ≤ z2 α := hmin.trans (min_le_right _ _)
  have hjL : j ≤ L := hmin.trans (min_le_left _ _)
  have hfiber : s.filter (fun c ↦ c.support.card = j) = z1.filter (fun c : Perm α ↦ c.IsCycle ∧ c.support.card = j) := by
    ext c
    simp only [s, z7, zt, true_and]
    constructor
    · rintro ⟨⟨hc, _⟩, h⟩
      exact ⟨hc, h⟩
    · rintro ⟨hc, rfl⟩
      exact ⟨⟨hc, hjL⟩, rfl⟩
  rw [hfiber]
  exact sum_cycleComplement_support_card (α := α) j hj₂ hjk
theorem sum_shortCycleCount (k L : ℕ) :
    (∑ g : Perm (Fin k), (shortCycleCount L g : ℝ)) =
      (zf k : ℝ) * ∑ j ∈ zc 2 (min L k), (1 : ℝ) / j := by
  simpa only [zd] using sum_shortCycleCount_general (α := Fin k) L
private theorem shortCycleCount_remove {g c : Perm α} {L : ℕ}
    (hc : c ∈ g.cycleFactorsFinset) (hL : c.support.card ≤ L) :
    (shortCycleCount L (g * c⁻¹) : ℝ) = (shortCycleCount L g : ℝ) - 1 := by
  have hd := (disjoint_mul_inv_of_mem_cycleFactorsFinset hc).cycleType_mul
  rw [inv_mul_cancel_right, (mem_cycleFactorsFinset_iff.mp hc).1.cycleType] at hd
  have heq : shortCycleCount L g = shortCycleCount L (g * c⁻¹) + 1 := by
    simp [shortCycleCount, hd, Multiset.filter_add, Multiset.filter_singleton, hL]
  rw [heq, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
open scoped Classical in
private theorem sum_shortCyclePairs_eq_sum_cycleComplement (L : ℕ) :
    (∑ g : Perm α, (shortCycleCount L g : ℝ) * ((shortCycleCount L g : ℝ) - 1)) =
      ∑ c ∈ z1.filter (fun c : Perm α ↦ c.IsCycle ∧ c.support.card ≤ L),
        ∑ τ : Perm (CycleComplement c), (shortCycleCount L τ : ℝ) := by
  calc
    _ = ∑ g : Perm α, ∑ c ∈ g.cycleFactorsFinset.filter (fun c ↦ c.support.card ≤ L),
        (shortCycleCount L (g * c⁻¹) : ℝ) := by
      refine z9 rfl fun g _ ↦ ?_
      have hconst : ∀ c ∈ g.cycleFactorsFinset.filter (fun c ↦ c.support.card ≤ L),
          (shortCycleCount L (g * c⁻¹) : ℝ) = (shortCycleCount L g : ℝ) - 1 := by
        intro c hc
        obtain ⟨hcg, hcL⟩ := z7.mp hc
        exact shortCycleCount_remove hcg hcL
      rw [z9 rfl hconst, ze, nsmul_eq_mul, ← shortCycleCount_eq_card]
    _ = _ := sum_cycleFactors_remainders (· ≤ L) (fun t ↦ ((t.filter (· ≤ L)).card : ℝ))
private theorem shortCycleHarmonic_mono (L k k' : ℕ) (h : k ≤ k') :
    (∑ j ∈ zc 2 (min L k), (1 : ℝ) / j) ≤
      ∑ j ∈ zc 2 (min L k'), (1 : ℝ) / j := by
  apply zj
  · intro j hj
    obtain ⟨h₂, hjmax⟩ := zi.mp hj
    exact zi.mpr ⟨h₂, hjmax.trans (min_le_min_left L h)⟩
  · intro j _ _
    positivity
private theorem sum_shortCyclePairs_general (L : ℕ) :
    (∑ g : Perm α, (shortCycleCount L g : ℝ) * ((shortCycleCount L g : ℝ) - 1)) ≤
      (zf (z2 α) : ℝ) *
        (∑ j ∈ zc 2 (min L (z2 α)), (1 : ℝ) / j) ^ 2 := by
  classical
  let s := z1.filter (fun c : Perm α ↦ c.IsCycle ∧ c.support.card ≤ L)
  let H : ℝ := ∑ j ∈ zc 2 (min L (z2 α)), (1 : ℝ) / j
  rw [sum_shortCyclePairs_eq_sum_cycleComplement]
  change (∑ c ∈ s, ∑ τ : Perm (CycleComplement c), (shortCycleCount L τ : ℝ)) ≤
    (zf (z2 α) : ℝ) * H ^ 2
  calc
    _ ≤ ∑ c ∈ s, (zf (z2 α - c.support.card) : ℝ) * H := by
      refine za fun c _ ↦ ?_
      rw [sum_shortCycleCount_general, card_cycleComplement]
      exact mul_le_mul_of_nonneg_left (shortCycleHarmonic_mono L _ _ (Nat.sub_le _ _)) (by positivity)
    _ = _ := by
      rw [← xz, ← sum_shortCycleCount_eq_sum_cycleComplement (α := α) L,
        sum_shortCycleCount_general]
      change (zf (z2 α) : ℝ) * H * H = _
      rw [pow_two, mul_assoc]
theorem sum_shortCycleCount_mul_sub_one_le (k L : ℕ) :
    (∑ g : Perm (Fin k), (shortCycleCount L g : ℝ) * ((shortCycleCount L g : ℝ) - 1)) ≤
      (zf k : ℝ) * (∑ j ∈ zc 2 (min L k), (1 : ℝ) / j) ^ 2 := by
  simpa only [zd] using sum_shortCyclePairs_general (α := Fin k) L
end AbunLP
end

section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
private structure ReverseFilterUpperControls {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (δ C : ℝ) : Prop where
  perturbation_nonneg : 0 ≤ δ
  perturbation_le : δ ≤ C / z3 (n : ℝ)
  competitor_mass : ∀ (i : Fin n) (q : ForwardInactiveColumnIndex flag i),
    (∑ j, (diagonalPairAt d j).1) / (1 + δ) ≤
      ∑ t : {t : ForwardInactiveColumnIndex flag i // t ≠ q},
        (diagonalPairAt d t.val.val.val.val.1).1
  available_mass : ∀ i, (∑ j, (diagonalPairAt d j).1) / 2 ≤
    ∑ q : ForwardInactiveColumnIndex flag i, (diagonalPairAt d q.val.val.val.1).1
open scoped Classical in
theorem shortCycleCapBad_uniformMass_le (k L : ℕ) (hL : 2 ≤ L) :
    (((z1 : Finset (Equiv.Perm (Fin k))).filter
      (fun σ ↦ shortCycleCapBad L σ.cycleType)).card : ℝ≥0∞) /
      (k.factorial : ℝ≥0∞) ≤ z0 (4 / zb (L : ℝ)) :=
  shortCycleChebyshev_ennreal hL (shortCycleCount L)
    (sum_shortCycleCount k L) (sum_shortCycleCount_mul_sub_one_le k L)
private theorem measurable_reconstructedReverseProfile {n : ℕ} (μ : Matching n)
    (d : DiagonalScorePairs n) : Measurable (fun z : OffDiagonalScorePairs n ↦
      swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))) :=
  (show Measurable (swapProfile (n := n)) from fun _ _ ↦ MeasurableSet.of_discrete).comp
    ((measurable_profileOfScores n).comp (measurable_fixedDiagonalReconstruction μ d))
theorem lintegral_shortCycleRejectedCandidates_le {n : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (k L : ℕ) (hL : 2 ≤ L) {a D δ C : ℝ}
    (h : ReverseCompatibilityControls μ ρ d flag U a D)
    (hu : ReverseFilterUpperControls d flag δ C) :
    (∫⁻ z, (realizedReversePermutationCount (shortCycleRejectedCandidates μ ρ flag k L)
      (swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))) μ.symm : ℝ≥0∞)
      ∂forwardMaskRevealLaw d flag U) ≤
      (forwardMaskRevealLaw d flag U) univ * z0 (1 + δ) ^ k * z0 (4 / zb (L : ℝ)) := by
  classical
  let ν := forwardMaskRevealLaw d flag U
  let P := fun z : OffDiagonalScorePairs n ↦ swapProfile (profileOfScores
    ((splitScorePairs μ).symm (d, z)))
  let S := shortCycleRejectedCandidates μ ρ flag k L
  let r := reverseSpouseWeights μ d
  let c := ν univ
  let q := z0 (1 + δ)
  have hmem (σ : Matching n) (hσ : σ ∈ S) : σ.support.card = k ∧ shortCycleCapBad L σ.cycleType := by
    obtain ⟨h₁, h₂⟩ := z7.mp hσ
    exact ⟨(mem_goodReverseSupportPermutations.mp h₁).1, h₂⟩
  have hW : (∑ σ ∈ S, ∏ i ∈ σ.support, r i) ≤ z0 (4 / zb (L : ℝ)) := by
    let T := (z1 : Finset (Equiv.Perm (Fin n))).filter
      (fun σ ↦ σ.support.card = k ∧ shortCycleCapBad L σ.cycleType)
    have hST : S ⊆ T := fun σ hσ ↦ z7.mpr ⟨zt _, hmem σ hσ⟩
    have hT := sum_supportPermutation_cycleType_weights_le k (shortCycleCapBad L) r
      (sum_reverseSpouseWeights μ d (fun i ↦ (h.male_mem i).1) h.male_total_pos)
    exact (x6 hST).trans (hT.trans (shortCycleCapBad_uniformMass_le k L hL))
  change (∫⁻ z, (realizedReversePermutationCount S (P z) μ.symm : ℝ≥0∞) ∂ν) ≤ _
  rw [lintegral_realizedReversePermutationCount ν P (measurable_reconstructedReverseProfile μ d) μ.symm S]
  calc
    _ ≤ ∑ σ ∈ S, (c * q ^ k) * ∏ i ∈ σ.support, r i := by
      refine za fun σ hσ ↦ ?_
      have he := measure_realizesReverseSuccessorPermutation_fixedMask μ σ d flag U
        h.measurable_reveal h.female_nonneg h.female_lt_one h.tie_free
      rw [← forwardMaskRevealLaw_univ μ d flag U h.measurable_reveal h.female_nonneg
        h.female_lt_one h.tie_free] at he
      change ν {z | RealizesSuccessorPermutation (P z) μ.symm σ} ≤ _
      rw [he, mul_assoc]
      refine mul_le_mul_right ?_ c
      calc
        _ ≤ ∏ i ∈ σ.support, q * r (σ i) := by
          refine x7 fun i _ ↦ ?_
          exact normalizedForwardInactiveColumnLaw_reverseArc_le d flag (μ.symm i) (μ.symm (σ i))
            (h.female_nonneg _) (h.female_lt_one _) h.male_mem h.male_total_pos
            (by linarith [hu.perturbation_nonneg]) (fun j _ ↦ hu.competitor_mass _ j)
        _ = _ := by
          rw [σ.prod_comp σ.support (fun i ↦ q * r i) (fun _ hi ↦ Equiv.Perm.mem_support.mpr hi), zq, x5, (hmem σ hσ).1]
    _ = (c * q ^ k) * ∑ σ ∈ S, ∏ i ∈ σ.support, r i := (zh ..).symm
    _ ≤ _ := mul_le_mul_right hW _
theorem lintegral_sum_shortCycleRejectedCandidates_le {n : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (K L : ℕ) (hL : 2 ≤ L) {a D δ C : ℝ}
    (h : ReverseCompatibilityControls μ ρ d flag U a D)
    (hu : ReverseFilterUpperControls d flag δ C) :
    (∫⁻ z, (∑ k ∈ zc 2 K,
      (realizedReversePermutationCount (shortCycleRejectedCandidates μ ρ flag k L)
        (swapProfile (profileOfScores ((splitScorePairs μ).symm (d, z)))) μ.symm : ℝ≥0∞))
      ∂forwardMaskRevealLaw d flag U) ≤
      (forwardMaskRevealLaw d flag U) univ * z0 (1 + δ) ^ K * z0 (4 / zb (L : ℝ)) * ((K - 1 : ℕ) : ℝ≥0∞) := by
  let ν := forwardMaskRevealLaw d flag U
  let P := fun z : OffDiagonalScorePairs n ↦ swapProfile (profileOfScores
    ((splitScorePairs μ).symm (d, z)))
  let f (k : ℕ) (z : OffDiagonalScorePairs n) : ℝ≥0∞ :=
    realizedReversePermutationCount (shortCycleRejectedCandidates μ ρ flag k L) (P z) μ.symm
  let q := z0 (1 + δ)
  let c := ν univ
  let b := z0 (4 / zb (L : ℝ))
  have hf (k : ℕ) : Measurable (f k) :=
    (show Measurable (fun p : Profile n ↦ (realizedReversePermutationCount
      (shortCycleRejectedCandidates μ ρ flag k L) p μ.symm : ℝ≥0∞)) from
        fun _ _ ↦ MeasurableSet.of_discrete).comp (measurable_reconstructedReverseProfile μ d)
  have hq : 1 ≤ q := by
    rw [← zl]
    exact z5 (le_add_of_nonneg_right hu.perturbation_nonneg)
  change (∫⁻ z, (∑ k ∈ zc 2 K, f k z) ∂ν) ≤ _
  rw [lintegral_finsetSum _ (fun k _ ↦ hf k)]
  calc
    _ ≤ ∑ _k ∈ zc 2 K, (c * q ^ K * b) := by
      refine za fun k hk ↦ ?_
      exact (lintegral_shortCycleRejectedCandidates_le μ ρ d flag U k L hL h hu).trans
        (mul_le_mul_left (mul_le_mul_right (pow_le_pow_right' hq (zi.mp hk).2) c) b)
    _ = _ := by
      rw [ze, Nat.card_Icc, show K + 1 - 2 = K - 1 by omega, nsmul_eq_mul, mul_comm]
theorem lintegral_sum_incrementRejectedReverseSupportFamily_le {n : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (I : Finset ℕ) (hn : 0 < n) {a D δ C : ℝ}
    (h : ReverseCompatibilityControls μ ρ d flag U a D)
    (hu : ReverseFilterUpperControls d flag δ C) :
    let X := ∑ i, (diagonalPairAt d i).1
    let t := reverseIncrementCutoff n X
    (∫⁻ z, (∑ k ∈ I, ((incrementRejectedReverseSupportFamily μ ρ flag k t
      ((splitScorePairs μ).symm (d, z))).card : ℝ≥0∞)) ∂forwardMaskRevealLaw d flag U) ≤
      (forwardMaskRevealLaw d flag U) univ * z0 (z3 (reverseFilterSecondMomentConstant C) / (n : ℝ) ^ 2) := by
  intro X t
  let ν := forwardMaskRevealLaw d flag U
  let E := fixedDiagonalLongReverseSuccessorEvent μ d t
  let P := fun z : OffDiagonalScorePairs n ↦ swapProfile (profileOfScores
    ((splitScorePairs μ).symm (d, z)))
  let f := fun z : OffDiagonalScorePairs n ↦ (2 : ℝ≥0∞) ^ numExposedRotations (P z) μ.symm
  have hf : Measurable f :=
    (show Measurable (fun p : Profile n ↦ (2 : ℝ≥0∞) ^ numExposedRotations p μ.symm) from
      fun _ _ ↦ MeasurableSet.of_discrete).comp (measurable_reconstructedReverseProfile μ d)
  have hE : MeasurableSet E := measurableSet_fixedDiagonalLongReverseSuccessorEvent μ d t
  have hrare : ν E ≤ ν univ * z0 ((n : ℝ) ^ (-7 : ℝ)) := by
    rw [show (n : ℝ) ^ (-7 : ℝ) = (n : ℝ) ^ (-7 : ℤ) by simp]
    exact measure_fixedDiagonalLongReverseSuccessorEvent_cutoff_le μ d flag U h.measurable_reveal
      hn h.female_nonneg h.female_lt_one h.male_mem h.male_total_pos hu.available_mass h.tie_free
  have hM : (∫⁻ z, f z ^ (2 : ℕ) ∂ν) ≤ ν univ * z0 (reverseFilterSecondMomentConstant C * (n : ℝ) * z3 n) := by
    have hpow (z : OffDiagonalScorePairs n) :
        f z ^ (2 : ℕ) = (4 : ℝ≥0∞) ^ numExposedRotations (P z) μ.symm := by
      dsimp only [f]
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp_rw [hpow]
    have hm := lintegral_four_pow_numReverseExposedRotations_fixedMask_le μ d flag U
      h.measurable_reveal hn h.female_nonneg h.female_lt_one h.male_mem h.male_total_pos
      hu.perturbation_nonneg hu.perturbation_le hu.competitor_mass h.tie_free
    dsimp only at hm
    rw [← forwardMaskRevealLaw_univ μ d flag U h.measurable_reveal h.female_nonneg
      h.female_lt_one h.tie_free] at hm
    exact hm
  calc
    _ ≤ ∫⁻ z, E.indicator f z ∂ν := by
      refine lintegral_mono fun z ↦ ?_
      let x := (splitScorePairs μ).symm (d, z)
      have hp := sum_card_incrementRejectedReverseSupportFamily_le_indicator μ ρ flag I t x
      by_cases hz : z ∈ E
      · rw [indicator_of_mem hz]
        simpa only [indicator_of_mem (show x ∈ scoreLongReverseSuccessorEvent μ t from hz)] using hp
      · rw [indicator_of_notMem hz]
        simpa only [indicator_of_notMem (show x ∉ scoreLongReverseSuccessorEvent μ t from hz)] using hp
    _ = ∫⁻ z in E, f z ∂ν := lintegral_indicator hE f
    _ ≤ _ := lintegral_restrict_le_mass_mul_sqrt_div_sq ν E hf
      (by exact_mod_cast jc hn) (by unfold reverseFilterSecondMomentConstant; positivity)
      hrare hM
private theorem lower_after_two_filter_losses {c N g s b : ℝ≥0∞}
    (hc : c ≠ ⊤) (hN : N ≠ ⊤)
    (h : c * z0 (3 / 32) * N ≤ g + s + b)
    (hs : s ≤ c * z0 (3 / 128) * N)
    (hb : b ≤ c * z0 (3 / 128) * N) :
    c * z0 (3 / 64) * N ≤ g := by
  let T := c * z0 (3 / 64) * N
  have hT : T ≠ ⊤ := q9 (q9 hc x3) hN
  have hsum : s + b ≤ T := by
    refine (add_le_add hs hb).trans_eq ?_
    dsimp only [T]
    rw [← add_mul, ← mul_add, ← x1 (by norm_num) (by norm_num)]
    norm_num
  apply (qn hT).mp
  calc
    T + T = c * z0 (3 / 32) * N := by
      dsimp only [T]
      rw [← add_mul, ← mul_add, ← x1 (by norm_num) (by norm_num)]
      norm_num
    _ ≤ g + s + b := h
    _ = g + (s + b) := add_assoc ..
    _ ≤ g + T := add_le_add le_rfl hsum
    _ = T + g := add_comm ..
theorem lintegral_sum_card_filteredReverseSupportFamily_ge {n K : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (L : ℕ) (hL : 2 ≤ L) (hn : 0 < n)
    {a D δ C : ℝ} {η : ℝ≥0∞}
    (h : ReverseCompatibilityControls μ ρ d flag U a D)
    (hlow : ReverseUnfilteredControls μ ρ d flag K η)
    (hu : ReverseFilterUpperControls d flag δ C) (ha : 1 ≤ a)
    (hbudget : z0 a ^ K * (K : ℝ≥0∞) * z0 (a * D / ∑ i, (diagonalPairAt d i).1) ≤ z0 (3 / 32))
    (hshort : z0 (1 + δ) ^ K * z0 (4 / zb (L : ℝ)) ≤ z0 (3 / 128))
    (hinc : z0 (z3 (reverseFilterSecondMomentConstant C) / (n : ℝ) ^ 2) ≤ z0 (3 / 128) * ((K - 1 : ℕ) : ℝ≥0∞)) :
    let X := ∑ i, (diagonalPairAt d i).1
    let t := reverseIncrementCutoff n X
    (forwardMaskRevealLaw d flag U) univ * z0 (3 / 64) * ((K - 1 : ℕ) : ℝ≥0∞) ≤
      ∫⁻ z, (∑ k ∈ zc 2 K, ((filteredReverseSupportFamily μ ρ flag k L t
        ((splitScorePairs μ).symm (d, z))).card : ℝ≥0∞)) ∂forwardMaskRevealLaw d flag U := by
  intro X t
  let ν := forwardMaskRevealLaw d flag U
  let c := ν univ
  let N : ℝ≥0∞ := ((K - 1 : ℕ) : ℝ≥0∞)
  let I := zc 2 K
  let x (z : OffDiagonalScorePairs n) := (splitScorePairs μ).symm (d, z)
  let f (z : OffDiagonalScorePairs n) : ℝ≥0∞ := ∑ k ∈ I,
    ((compatibleReverseSupportFamily μ ρ flag k (profileOfScores (x z))).card : ℝ≥0∞)
  let g (z : OffDiagonalScorePairs n) : ℝ≥0∞ := ∑ k ∈ I,
    ((filteredReverseSupportFamily μ ρ flag k L t (x z)).card : ℝ≥0∞)
  let s (z : OffDiagonalScorePairs n) : ℝ≥0∞ := ∑ k ∈ I,
    (realizedReversePermutationCount (shortCycleRejectedCandidates μ ρ flag k L)
      (swapProfile (profileOfScores (x z))) μ.symm : ℝ≥0∞)
  let b (z : OffDiagonalScorePairs n) : ℝ≥0∞ := ∑ k ∈ I,
    ((incrementRejectedReverseSupportFamily μ ρ flag k t (x z)).card : ℝ≥0∞)
  have hg : Measurable g := zo _ fun k _ ↦
    (measurable_card_filteredReverseSupportFamily μ ρ flag k L t).comp
      (measurable_fixedDiagonalReconstruction μ d)
  have hs : Measurable s := zo _ fun k _ ↦
    (show Measurable (fun p : Profile n ↦ (realizedReversePermutationCount
      (shortCycleRejectedCandidates μ ρ flag k L) p μ.symm : ℝ≥0∞)) from
      fun _ _ ↦ MeasurableSet.of_discrete).comp (measurable_reconstructedReverseProfile μ d)
  have hpoint (z : OffDiagonalScorePairs n) : f z ≤ g z + s z + b z := by
    dsimp only [f, g, s, b]
    rw [← xf, ← xf]
    refine za fun k _ ↦ ?_
    exact_mod_cast card_compatibleReverseSupportFamily_le_filtered_add_rejections μ ρ flag k L t (x z)
  have hraw : c * z0 (3 / 32) * N ≤ ∫⁻ z, f z ∂ν :=
    lintegral_sum_card_compatibleReverseSupportFamily_ge μ ρ d flag U h hlow ha hbudget
  have hsum : c * z0 (3 / 32) * N ≤
      (∫⁻ z, g z ∂ν) + (∫⁻ z, s z ∂ν) + (∫⁻ z, b z ∂ν) := by
    refine hraw.trans ((lintegral_mono hpoint).trans_eq ?_)
    calc
      _ = (∫⁻ z, (g + s) z ∂ν) + (∫⁻ z, b z ∂ν) := lintegral_add_left (hg.add hs) _
      _ = _ := by
        change (∫⁻ z, g z + s z ∂ν) + _ = _
        rw [lintegral_add_left hg]
  have hshort' : (∫⁻ z, s z ∂ν) ≤ c * z0 (3 / 128) * N := by
    have hS := lintegral_sum_shortCycleRejectedCandidates_le μ ρ d flag U K L hL h hu
    rw [mul_assoc c] at hS
    exact hS.trans (mul_le_mul_left (mul_le_mul_right hshort c) N)
  have hinc' : (∫⁻ z, b z ∂ν) ≤ c * z0 (3 / 128) * N := by
    have hB := lintegral_sum_incrementRejectedReverseSupportFamily_le μ ρ d flag U I hn h hu
    exact hB.trans ((mul_le_mul_right hinc c).trans_eq (mul_assoc ..).symm)
  have : IsFiniteMeasure ν := by unfold ν forwardMaskRevealLaw; infer_instance
  exact lower_after_two_filter_losses (measure_ne_top ν univ) (xh _) hsum
    hshort' hinc'
theorem shortCycleLoss_budget_of_log (K L : ℕ) {δ B : ℝ} (hδ : 0 ≤ δ)
    (hKδ : (K : ℝ) * δ ≤ B)
    (hL : (512 / 3 : ℝ) * z6 B ≤ zb (L : ℝ)) : z0 (1 + δ) ^ K * z0 (4 / zb (L : ℝ)) ≤ z0 (3 / 128) := by
  have hbase : 0 ≤ 1 + δ := by linarith
  have hlog : 0 < zb (L : ℝ) := (by positivity : 0 < (512 / 3 : ℝ) * z6 B).trans_le hL
  have hp : (1 + δ) ^ K ≤ z6 B := by
    calc
      _ ≤ (z6 δ) ^ K := pow_le_pow_left₀ hbase
        (by linarith only [zv δ]) _
      _ = z6 ((K : ℝ) * δ) := (xr δ K).symm
      _ ≤ _ := xn.mpr hKδ
  rw [← xb hbase, ← z8 (pow_nonneg hbase _)]
  apply z5
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hlog]
  linarith only [hL]
theorem reverseIncrementLoss_budget_of {n K : ℕ} (C : ℝ) (hn : 0 < n) (hK : 2 ≤ K)
    (hlarge : (128 / 3 : ℝ) * z3 (reverseFilterSecondMomentConstant C) ≤ (n : ℝ) ^ 2) : z0 (z3 (reverseFilterSecondMomentConstant C) / (n : ℝ) ^ 2) ≤ z0 (3 / 128) * ((K - 1 : ℕ) : ℝ≥0∞) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ z0 (3 / 128) := by
      apply z5
      rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)]
      linarith only [hlarge]
    _ = z0 (3 / 128) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_right (by exact_mod_cast (show 1 ≤ K - 1 by omega)) _
theorem eventually_reverseFilterLossBudgets (K L : ℕ → ℕ) (δ : ℕ → ℝ) (C B : ℝ)
    (hK : ∀ᶠ n in atTop, 2 ≤ K n) (hL : Tendsto L atTop atTop)
    (hδ : ∀ᶠ n in atTop, 0 ≤ δ n ∧ (K n : ℝ) * δ n ≤ B) :
    ∀ᶠ n in atTop, 2 ≤ L n ∧ z0 (1 + δ n) ^ K n * z0 (4 / zb (L n : ℝ)) ≤ z0 (3 / 128) ∧ z0 (z3 (reverseFilterSecondMomentConstant C) / (n : ℝ) ^ 2) ≤ z0 (3 / 128) * ((K n - 1 : ℕ) : ℝ≥0∞) := by
  have hlog : Tendsto (fun n ↦ zb (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hL)
  filter_upwards [hK, hL.eventually_ge_atTop 2, hδ, hlog.eventually_ge_atTop
      ((512 / 3 : ℝ) * z6 B), eventually_ge_atTop (1 : ℕ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        ((128 / 3 : ℝ) * z3 (reverseFilterSecondMomentConstant C))]
    with n hKn hLn hδn hlogn hn hlarge
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  exact ⟨hLn, shortCycleLoss_budget_of_log (K n) (L n) hδn.1 hδn.2 hlogn,
    reverseIncrementLoss_budget_of C (Nat.zero_lt_of_lt hn) hKn (hlarge.trans hsq)⟩
end AbunLP
end

section
open MeasureTheory Set StableMarriage
namespace AbunLP
theorem ae_isExposedRotation_of_forwardReveal_subset {n : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (U : Set (ForwardRevealedMaleScores flag)) (hU : MeasurableSet U)
    (hsub : U ⊆ forwardRevealExposureEvent ρ flag)
    (ht : ∀ᵐ z ∂(offDiagonalScoreLaw n),
      ∀ r, z4 ((splitScorePairs μ).symm (d, z) r)) :
    ∀ᵐ z ∂forwardMaskRevealLaw d flag U,
      IsExposedRotation (profileOfScores ((splitScorePairs μ).symm (d, z))) μ ρ := by
  unfold forwardMaskRevealLaw
  filter_upwards [ae_restrict_mem (hU.preimage (measurable_fst.comp
      (measurable_forwardScoreMaskRevealAndInactive flag))),
    ae_restrict_of_ae (ae_restrict_mem (measurableSet_forwardScoreMaskEvent d flag)),
    ae_restrict_of_ae (ae_restrict_of_ae (ae_restrict_of_ae ht))] with z hz hzmask hzt
  let x := (splitScorePairs μ).symm (d, z)
  have he : splitScorePairs μ x = (d, z) := (splitScorePairs μ).apply_symm_apply _
  apply (isExposedRotation_iff_forwardRevealExposureEvent μ ρ x flag hzt
    (by simpa only [he] using hzmask)).mpr
  simpa only [he, q3, forwardRevealWithColumns, Prod.map_fst, id_eq] using
    hsub hz
end AbunLP
end

section
open Filter Real
open scoped BigOperators ENNReal Topology
namespace AbunLP
theorem reverseGoodLabelLoss_le_of_squareRoot {n k : ℕ} {a C B E : ℝ}
    (hn : 0 < n) (hC : 0 ≤ C) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hk : (k : ℝ) ≤ a * z3 (n : ℝ)) (r : Fin n → ℝ≥0∞)
    (A : Finset (Fin n)) (η : ℝ≥0∞)
    (hsq : ∑ i, (r i) ^ 2 ≤ z0 (C / n))
    (hsupport : ∑ i ∈ A, r i ≤ z0 (B / z3 n))
    (hforbid : η ≤ z0 (E / z3 n)) :
    reverseGoodLabelLoss k r A η ≤ z0 (C * a ^ 2 / 2 + (B + E) * a) := by
  have hnR : 0 < (n : ℝ) := qv.mpr hn
  have hs : 0 < z3 (n : ℝ) := x2.2 hnR
  have hk2 : (k : ℝ) ^ 2 ≤ a ^ 2 * n := by
    simpa only [mul_pow, xv hnR.le] using pow_le_pow_left₀ (zg k) hk 2
  have hc : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith only [zg (α := ℝ) k]
  have hterm₁ : (k.choose 2 : ℝ) * (C / n) ≤ C * a ^ 2 / 2 := calc
    _ ≤ (a ^ 2 * n / 2) * (C / n) :=
      mul_le_mul_of_nonneg_right (hc.trans (div_le_div_of_nonneg_right hk2 (by norm_num)))
        (div_nonneg hC hnR.le)
    _ = _ := by field_simp
  have hterm₂ {v : ℝ} (hv : 0 ≤ v) : (k : ℝ) * (v / z3 n) ≤ v * a := calc
    _ ≤ (a * z3 n) * (v / z3 n) :=
      mul_le_mul_of_nonneg_right hk (div_nonneg hv hs.le)
    _ = _ := by field_simp
  calc
    reverseGoodLabelLoss k r A η ≤
        (k.choose 2 : ℝ≥0∞) * z0 (C / n) +
          (k : ℝ≥0∞) * z0 (B / z3 n) +
          (k : ℝ≥0∞) * z0 (E / z3 n) :=
      add_le_add (add_le_add (mul_le_mul_right hsq _) (mul_le_mul_right hsupport _))
        (mul_le_mul_right hforbid _)
    _ ≤ _ := by
      simp only [← zn, ← z8 (zg _)]
      rw [← x1 (by positivity) (by positivity),
        ← x1 (by positivity) (by positivity)]
      exact z5 (by linarith only [hterm₁, hterm₂ hB, hterm₂ hE,
        show (B + E) * a = B * a + E * a by ring])
theorem eventually_reverseArcLowerBudget_uniform {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : ℕ) (X : ℝ),
      c * (n : ℝ) ^ (3 / 5 : ℝ) ≤ X → (K : ℝ) ≤ a * z3 n →
      (K : ℝ) * reverseLowerArcError X ≤ 1 / 4 := by
  have hlim := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (a / c)
  filter_upwards [(tendsto_order.mp hlim).2 (1 / 4) (by norm_num),
    eventually_gt_atTop (0 : ℕ)] with n hsmall hn K X hX hK
  have hn' : 0 < (n : ℝ) := qv.mpr hn
  have hd : 0 < c * (n : ℝ) ^ (3 / 5 : ℝ) := mul_pos hc (Real.rpow_pos_of_pos hn' _)
  calc
    _ = (K : ℝ) / (1 + X) := by rw [reverseLowerArcError, mul_one_div]
    _ ≤ (a * z3 n) / (c * (n : ℝ) ^ (3 / 5 : ℝ)) :=
      div_le_div₀ (mul_nonneg ha (jj _)) hK hd (by linarith)
    _ = (a / c) * (n : ℝ) ^ (-(1 / 10) : ℝ) := by
      rw [xe, show (-(1 / 10) : ℝ) = 1 / 2 - 3 / 5 by norm_num,
        Real.rpow_sub hn']
      ring
    _ ≤ _ := hsmall.le
end AbunLP
end

section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
private structure ReverseMaskGeometry {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (ρ : Matching n) (s u p : ℝ) : Prop where
  score_mem : ∀ i, (diagonalPairAt d i).1 ∈ Ico 0 1 ∧ (diagonalPairAt d i).2 ∈ Ico 0 1
  total_ge_two : 2 ≤ reverseDiagonalMaleTotal d
  max_nonneg : 0 ≤ s
  omitted_nonneg : 0 ≤ u
  pivot_nonneg : 0 ≤ p
  max_score : ∀ i, (diagonalPairAt d i).1 ≤ s * reverseDiagonalMaleTotal d
  omitted_score : ∀ i, forwardMaskOmittedMass d flag i ≤ u * reverseDiagonalMaleTotal d
  pivot_score : (∑ i ∈ ρ.support, (diagonalPairAt d i).1) ≤ p * reverseDiagonalMaleTotal d
private def reverseRawArcError (s u : ℝ) : ℝ := 2 * (2 * s + u)
private def reverseRelaxedArcInflation (s u p : ℝ) : ℝ := 1 + 2 * (2 * s + u + p)
theorem measurableSet_eligiblePivotRevealSet {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (ρ : Matching n) (D : ℝ) :
    MeasurableSet (eligiblePivotRevealSet d flag ρ D) := by
  have hs : MeasurableSet {v : ForwardRevealedMaleScores flag |
      ∀ τ : Matching n, v ∈ forwardRevealExposureEvent τ flag ↔ τ = ρ} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun τ ↦ ?_
    by_cases ht : τ = ρ
    · simpa only [ht, iff_true, ofPred_mem_eq] using
        measurableSet_forwardRevealExposureEvent ρ flag
    · simpa only [ht, iff_false, ← mem_compl_iff, ofPred_mem_eq] using
        (measurableSet_forwardRevealExposureEvent τ flag).compl
  have hnonneg : MeasurableSet {v : ForwardRevealedMaleScores flag |
      ∀ m ∈ ρ.support, 0 ≤ forwardPivotIncrement d flag ρ v m} := by
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun m ↦ ?_
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (measurable_forwardPivotIncrement d flag ρ m)
  have hsum : MeasurableSet {v : ForwardRevealedMaleScores flag |
      (∑ m ∈ ρ.support, forwardPivotIncrement d flag ρ v m) ≤ D} :=
    measurableSet_le (zo _ (fun m _ ↦
      measurable_forwardPivotIncrement d flag ρ m)) measurable_const
  exact hs.inter (hnonneg.inter hsum)
theorem total_div_one_add_two_mul_le_remaining {X q : ℝ} (hX : 0 ≤ X) (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 2) : X / (1 + 2 * q) ≤ X * (1 - q) := by
  have hp : 0 < 1 + 2 * q := by linarith
  apply (div_le_iff₀ hp).mpr
  calc
    X = X * 1 := (mul_one _).symm
    _ ≤ X * ((1 - q) * (1 + 2 * q)) := by
      apply mul_le_mul_of_nonneg_left _ hX
      nlinarith only [mul_nonneg hq (show 0 ≤ 1 - 2 * q by linarith)]
    _ = _ := (mul_assoc ..).symm
namespace ReverseMaskGeometry
variable {n : ℕ} {d : DiagonalScorePairs n} {flag : OffDiagonalCellIndex n → Bool}
  {μ ρ : Matching n} {s u p : ℝ}
theorem available_ge (h : ReverseMaskGeometry d flag ρ s u p) (i : Fin n) :
    reverseDiagonalMaleTotal d * (1 - (s + u)) ≤
      ∑ q : ForwardInactiveColumnIndex flag i, forwardInactiveColumnThreshold d q := by
  rw [sum_forwardInactiveColumn_eq]
  have hi := h.max_score i
  have hm := h.omitted_score i
  unfold reverseDiagonalMaleTotal at *
  nlinarith only [hi, hm]
theorem competitor_ge (h : ReverseMaskGeometry d flag ρ s u p) {i : Fin n}
    (q : ForwardInactiveColumnIndex flag i) :
    reverseDiagonalMaleTotal d * (1 - (2 * s + u)) ≤
      ∑ t : {t : ForwardInactiveColumnIndex flag i // t ≠ q},
        forwardInactiveColumnThreshold d t.val := by
  rw [sum_forwardInactiveCompetitor_eq]
  have hi := h.max_score i
  have hm := h.omitted_score i
  have hq := h.max_score (forwardInactiveColumnMan q)
  unfold reverseDiagonalMaleTotal at *
  change _ ≤ _ - _ - _ - (diagonalPairAt d (forwardInactiveColumnMan q)).1
  nlinarith only [hi, hm, hq]
theorem kept_competitor_ge (h : ReverseMaskGeometry d flag ρ s u p) {i : Fin n}
    (q : ForwardKeptColumnIndex flag ρ.support i) :
    reverseDiagonalMaleTotal d * (1 - (2 * s + u + p)) ≤ forwardKeptCompetitorMass d q := by
  refine le_trans ?_ (forwardKeptCompetitorMass_ge d q (fun j ↦ (h.score_mem j).1.1))
  have hi := h.max_score i
  have hm := h.omitted_score i
  have hq := h.max_score (forwardInactiveColumnMan q.val)
  have hp := h.pivot_score
  unfold reverseDiagonalMaleTotal at *
  change _ ≤ _ - _ - _ - _ - (diagonalPairAt d (forwardInactiveColumnMan q.val)).1
  nlinarith only [hi, hm, hq, hp]
theorem forbidden_weight_le (h : ReverseMaskGeometry d flag ρ s u p) (i : Fin n) :
    (∑ j ∈ forwardMaskForbiddenTargets μ flag i, reverseSpouseWeights μ d j) ≤ z0 (s + u) := by
  have hX : 0 < reverseDiagonalMaleTotal d := by linarith [h.total_ge_two]
  rw [sum_forwardMaskForbiddenTargets_reverseSpouseWeights μ d flag i
    (fun j ↦ (h.score_mem j).1.1) hX]
  apply z5
  apply (div_le_iff₀ hX).mpr
  linarith only [h.max_score (μ.symm i), h.omitted_score (μ.symm i)]
theorem pivot_weight_le (h : ReverseMaskGeometry d flag ρ s u p) :
    (∑ j ∈ ρ.support.map μ.toEmbedding, reverseSpouseWeights μ d j) ≤ z0 p := by
  have hX : 0 < reverseDiagonalMaleTotal d := by linarith [h.total_ge_two]
  simp only [Finset.sum_map, reverseSpouseWeights, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
  change (∑ i ∈ ρ.support, z0 ((diagonalPairAt d i).1 /
    reverseDiagonalMaleTotal d)) ≤ _
  rw [← zr (fun i _ ↦ div_nonneg (h.score_mem i).1.1 hX.le),
    ← xd]
  exact z5 ((div_le_iff₀ hX).mpr h.pivot_score)
theorem momentControls (h : ReverseMaskGeometry d flag ρ s u p) (K : ℕ) (D C : ℝ)
    (hq : 2 * s + u + p ≤ 1 / 2)
    (hlabel : ∀ k ∈ zc 2 K,
      reverseGoodLabelLoss k (reverseSpouseWeights μ d) (ρ.support.map μ.toEmbedding)
        (z0 (s + u)) ≤ z0 (1 / 4))
    (hδ : (K : ℝ) * reverseLowerArcError (reverseDiagonalMaleTotal d) ≤ 1 / 4)
    (hu : reverseRawArcError s u ≤ C / z3 (n : ℝ))
    (ht : ∀ᵐ z ∂offDiagonalScoreLaw n,
      ∀ row, z4 ((splitScorePairs μ).symm (d, z) row)) :
    ReverseCompatibilityControls μ ρ d flag (eligiblePivotRevealSet d flag ρ D)
        (reverseRelaxedArcInflation s u p) D ∧
      ReverseUnfilteredControls μ ρ d flag K (z0 (s + u)) ∧
      ReverseFilterUpperControls d flag (reverseRawArcError s u) C := by
  let X := reverseDiagonalMaleTotal d
  let U := eligiblePivotRevealSet d flag ρ D
  have hX : 0 < X := by linarith [h.total_ge_two]
  have hm (i : Fin n) : (diagonalPairAt d i).1 ∈ Icc 0 1 :=
    ⟨(h.score_mem i).1.1, (h.score_mem i).1.2.le⟩
  have hU : MeasurableSet U := measurableSet_eligiblePivotRevealSet d flag ρ D
  have hrel : 0 ≤ 2 * s + u + p := by
    linarith [h.max_nonneg, h.omitted_nonneg, h.pivot_nonneg]
  have hraw : 0 ≤ 2 * s + u := by linarith [h.max_nonneg, h.omitted_nonneg]
  have hraw' : 2 * s + u ≤ 1 / 2 := by linarith [h.pivot_nonneg]
  have hhalf (q : ℝ) (hq : q ≤ 1 / 2) : X / 2 ≤ X * (1 - q) := calc
    _ = X * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hX.le
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hU, fun i ↦ (h.score_mem i).2.1, fun i ↦ (h.score_mem i).2.2, hm, hX,
      show 0 < reverseRelaxedArcInflation s u p from by
        unfold reverseRelaxedArcInflation
        linarith,
      fun i q ↦ (total_div_one_add_two_mul_le_remaining hX.le hrel hq).trans
        (h.kept_competitor_ge q),
      fun _ hv ↦ hv.2.1, fun _ hv ↦ hv.2.2, ht, ?_⟩
    exact ae_isExposedRotation_of_forwardReveal_subset μ ρ d flag U hU
      (fun _ hv ↦ (hv.1 ρ).mpr rfl) ht
  · exact ⟨h.forbidden_weight_le, hlabel, hδ⟩
  · refine ⟨show 0 ≤ reverseRawArcError s u from mul_nonneg (by norm_num) hraw, hu,
      fun i q ↦ (total_div_one_add_two_mul_le_remaining hX.le hraw hraw').trans
        (h.competitor_ge q), fun i ↦ (hhalf _ (by linarith [h.max_nonneg])).trans
          (h.available_ge i)⟩
end ReverseMaskGeometry
theorem reverseCompatibilityBudget_of_squareRoot {n K : ℕ} {a X D κ Q V : ℝ}
    (hn : 0 < n) (hQ : 0 ≤ Q) (hV : 0 ≤ V)
    (hK : (K : ℝ) ≤ κ * z3 (n : ℝ))
    (ha : 1 ≤ a) (ha₂ : a ≤ 2) (haQ : a ≤ 1 + Q / z3 (n : ℝ))
    (hD : D / X ≤ V / z3 (n : ℝ))
    (hsmall : z6 (κ * Q) * (2 * κ * V) ≤ 3 / 32) : z0 a ^ K * (K : ℝ≥0∞) * z0 (a * D / X) ≤ z0 (3 / 32) := by
  have hs : 0 < z3 (n : ℝ) := x2.2 (by exact_mod_cast hn)
  have ha₀ : 0 ≤ a := by linarith
  have hpow : a ^ K ≤ z6 (κ * Q) := by
    calc
      _ ≤ (z6 (Q / z3 (n : ℝ))) ^ K := pow_le_pow_left₀ ha₀
        (haQ.trans (by linarith only [zv (Q / z3 (n : ℝ))])) _
      _ = z6 ((K : ℝ) * (Q / z3 (n : ℝ))) := (xr ..).symm
      _ ≤ _ := xn.mpr (calc
        _ ≤ (κ * z3 (n : ℝ)) * (Q / z3 (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hK (div_nonneg hQ hs.le)
        _ = _ := by field_simp)
  have hfac : a * D / X ≤ 2 * (V / z3 (n : ℝ)) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hD ha₀).trans
      (mul_le_mul_of_nonneg_right ha₂ (div_nonneg hV hs.le))
  have hfac' : z0 (a * D / X) ≤ z0 (2 * (V / z3 (n : ℝ))) := z5 hfac
  calc
    _ ≤ z0 (z6 (κ * Q)) * (K : ℝ≥0∞) * z0 (2 * (V / z3 (n : ℝ))) := by
      rw [← xb ha₀]
      exact mul_le_mul' (mul_le_mul_left (z5 hpow) _) hfac'
    _ = z0 (z6 (κ * Q) * ((K : ℝ) *
        (2 * (V / z3 (n : ℝ))))) := by
      rw [mul_assoc, ← zn,
        ← z8 (zg _), ← z8 (x9 _)]
    _ ≤ _ := by
      apply z5
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hK (by positivity)) (x9 _)).trans ?_
      refine le_of_eq_of_le ?_ hsmall
      field_simp
      done
theorem eventually_reverseRawMaskBudget (Cx : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1 < n ∧
      2 * (Cx * zb n / n) + (n : ℝ) ^ (-11 / 20 : ℝ) ≤ 1 / z3 (n : ℝ) := by
  have hlog := (((isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).const_mul_left
    (4 * Cx)).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).eventuallyLE
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1 : ℕ), hlog, hpow.eventually_ge_atTop 2]
    with n hn hln hpn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let R := z3 (n : ℝ)
  have hR : 0 < R := x2.mpr hn₀
  have hR2 : R ^ 2 = (n : ℝ) := xv hn₀.le
  have hln' : 4 * Cx * zb n ≤ R := by
    have hh : |4 * Cx * zb (n : ℝ)| ≤ |(n : ℝ) ^ (1 / 2 : ℝ)| := hln
    rw [← xe, abs_of_nonneg hR.le] at hh
    exact (le_abs_self _).trans hh
  have hA : 2 * (Cx * zb n / n) ≤ 1 / (2 * R) := by
    calc
      _ = (4 * Cx * zb n) / (2 * (n : ℝ)) := by ring
      _ ≤ R / (2 * (n : ℝ)) := div_le_div_of_nonneg_right hln' (by positivity)
      _ = _ := by rw [← hR2]; field_simp
  have hB : (n : ℝ) ^ (-11 / 20 : ℝ) ≤ 1 / (2 * R) := by
    rw [show (-11 / 20 : ℝ) = -(1 / 2 + 1 / 20) by norm_num, Real.rpow_neg hn₀.le, q6 hn₀, ← xe, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hpn hR.le
  exact ⟨hn, (add_le_add hA hB).trans_eq (by ring)⟩
theorem reverseMaleTotal_ge_of_scoreBand {n : ℕ} {X Y c : ℝ}
    (hn : 0 < n) (hc : 0 ≤ c) (hY : 0 < Y)
    (hY' : Y ≤ (n : ℝ) ^ (2 / 5 : ℝ)) (hXY : c * n ≤ X * Y) :
    c * (n : ℝ) ^ (3 / 5 : ℝ) ≤ X := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ((le_div_iff₀ hY).mpr ?_).trans ((div_le_iff₀ hY).mpr hXY)
  calc
    _ ≤ (c * (n : ℝ) ^ (3 / 5 : ℝ)) * (n : ℝ) ^ (2 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_left hY' (by positivity)
    _ = c * (n : ℝ) := by
      rw [mul_assoc, ← q6 hn₀, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, qr]
theorem reversePivotIncrementRatio_le_of_scoreProduct {n : ℕ} {X Y c B D : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hX : 0 < X) (hY : 0 < Y) (hB : 0 ≤ B)
    (hXY : c * n ≤ X * Y) (hD : Y * D ≤ B * z3 (n : ℝ)) :
    D / X ≤ (B / c) / z3 (n : ℝ) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR : 0 < z3 (n : ℝ) := x2.2 hn₀
  calc
    _ ≤ ((B * z3 (n : ℝ)) / Y) / X :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hY).mpr (by linarith)) hX.le
    _ = (B * z3 (n : ℝ)) / (X * Y) := by ring
    _ ≤ (B * z3 (n : ℝ)) / (c * n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hXY
    _ = (B * z3 (n : ℝ)) / (c * (z3 (n : ℝ)) ^ 2) := by
      rw [xv hn₀.le]
    _ = _ := by field_simp
private structure EligibleReverseMomentCertificate {n : ℕ} (μ ρ : Matching n)
    (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (K L : ℕ) (D s u p : ℝ) : Prop where
  n_pos : 0 < n
  short_scale : 2 ≤ L
  compatibility : ReverseCompatibilityControls μ ρ d flag (eligiblePivotRevealSet d flag ρ D)
    (reverseRelaxedArcInflation s u p) D
  unfiltered : ReverseUnfilteredControls μ ρ d flag K (z0 (s + u))
  upper : ReverseFilterUpperControls d flag (reverseRawArcError s u) 2
  relaxed_inflation_ge_one : 1 ≤ reverseRelaxedArcInflation s u p
  compatibility_budget : z0 (reverseRelaxedArcInflation s u p) ^ K *
    (K : ℝ≥0∞) * z0
      (reverseRelaxedArcInflation s u p * D / reverseDiagonalMaleTotal d) ≤ z0 (3 / 32)
  short_budget : z0 (1 + reverseRawArcError s u) ^ K * z0 (4 / zb (L : ℝ)) ≤ z0 (3 / 128)
  increment_budget : z0
    (z3 (reverseFilterSecondMomentConstant 2) / (n : ℝ) ^ 2) ≤ z0 (3 / 128) * ((K - 1 : ℕ) : ℝ≥0∞)
theorem eventually_eligibleReverseMomentCertificate (K L : ℕ → ℕ)
    {Cx H B V κ c : ℝ} (hCx : 0 ≤ Cx) (hH : 0 ≤ H) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hκ : 0 ≤ κ) (hc : 0 < c)
    (hK : ∀ᶠ n in atTop, 2 ≤ K n ∧ (K n : ℝ) ≤ κ * z3 (n : ℝ))
    (hL : Tendsto L atTop atTop)
    (hsmallLabel : H * κ ^ 2 / 2 + (B + 1) * κ ≤ 1 / 4)
    (hsmallCompat : z6 (κ * (2 * (1 + B))) * (2 * κ * V) ≤ 3 / 32) :
    ∀ᶠ n : ℕ in atTop,
      let s := Cx * zb (n : ℝ) / n
      let u := (n : ℝ) ^ (-11 / 20 : ℝ)
      let p := B / z3 (n : ℝ)
      ∀ (μ ρ : Matching n) (d : DiagonalScorePairs n)
        (flag : OffDiagonalCellIndex n → Bool) (D : ℝ),
        ReverseMaskGeometry d flag ρ s u p →
        c * (n : ℝ) ^ (3 / 5 : ℝ) ≤ reverseDiagonalMaleTotal d →
        (∑ j, (reverseSpouseWeights μ d j) ^ 2) ≤ z0 (H / n) →
        D / reverseDiagonalMaleTotal d ≤ V / z3 (n : ℝ) →
        (∀ᵐ z ∂offDiagonalScoreLaw n,
          ∀ row, z4 ((splitScorePairs μ).symm (d, z) row)) →
        EligibleReverseMomentCertificate μ ρ d flag (K n) (L n) D s u p := by
  let s (n : ℕ) := Cx * zb (n : ℝ) / n
  let u (n : ℕ) := (n : ℝ) ^ (-11 / 20 : ℝ)
  let δ (n : ℕ) := reverseRawArcError (s n) (u n)
  let R (n : ℕ) := z3 (n : ℝ)
  have hraw := eventually_reverseRawMaskBudget Cx
  have hδ : ∀ᶠ n in atTop, 0 ≤ δ n ∧ (K n : ℝ) * δ n ≤ 2 * κ := by
    filter_upwards [hraw, hK] with n hn hk
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog : 0 ≤ zb (n : ℝ) := xw (by exact_mod_cast hn.1.le)
    have hR : 0 < R n := x2.2 hn₀
    have hs : 0 ≤ s n := div_nonneg (mul_nonneg hCx hlog) hn₀.le
    have hu : 0 ≤ u n := x8 hn₀.le _
    have hn' : 2 * s n + u n ≤ 1 / R n := hn.2
    have hδn : δ n ≤ 2 / R n := by
      change 2 * (2 * s n + u n) ≤ 2 / R n
      calc
        _ ≤ 2 * (1 / R n) := mul_le_mul_of_nonneg_left hn' (by norm_num)
        _ = _ := by ring
    refine ⟨show 0 ≤ 2 * (2 * s n + u n) by positivity, ?_⟩
    calc
      _ ≤ (K n : ℝ) * (2 / R n) := mul_le_mul_of_nonneg_left hδn (zg _)
      _ ≤ (κ * R n) * (2 / R n) :=
        mul_le_mul_of_nonneg_right hk.2 (div_nonneg (by norm_num) hR.le)
      _ = _ := by field_simp
  have hfilter := eventually_reverseFilterLossBudgets K L δ 2 (2 * κ)
    (hK.mono fun _ h ↦ h.1) hL hδ
  have hlarge : ∀ᶠ n in atTop, 2 * (1 + B) ≤ R n :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  filter_upwards [hraw, hK, hfilter, hlarge,
    eventually_reverseArcLowerBudget_uniform hκ hc]
    with n hraw_n hKn hf hlarge_n hlow
  dsimp only
  intro μ ρ d flag D hgeom hXrate hweights hD ht
  let X := reverseDiagonalMaleTotal d
  let p := B / R n
  let a := reverseRelaxedArcInflation (s n) (u n) p
  have hn : 0 < n := by omega
  have hR : 0 < R n := x2.2 (by exact_mod_cast hn)
  have hraw' : 2 * s n + u n ≤ 1 / R n := hraw_n.2
  have hq₁ : 2 * s n + u n + p ≤ (1 + B) / R n := by
    rw [add_div]
    exact add_le_add_left hraw' p
  have hq : 2 * s n + u n + p ≤ 1 / 2 := hq₁.trans
    ((div_le_iff₀ hR).mpr (by linarith))
  have ha : 1 ≤ a := by
    change 1 ≤ 1 + 2 * (2 * s n + u n + p)
    have hs : 0 ≤ s n := hgeom.max_nonneg
    have hu : 0 ≤ u n := hgeom.omitted_nonneg
    have hp : 0 ≤ p := hgeom.pivot_nonneg
    exact le_add_of_nonneg_right (by positivity)
  have ha₂ : a ≤ 2 := by
    change 1 + 2 * (2 * s n + u n + p) ≤ 2
    linarith
  have haQ : a ≤ 1 + (2 * (1 + B)) / R n := by
    change 1 + 2 * (2 * s n + u n + p) ≤ _
    rw [mul_div_assoc]
    linarith
  have hη : z0 (s n + u n) ≤ z0 (1 / R n) := z5 (by linarith [hgeom.max_nonneg])
  have hlabel : ∀ k ∈ zc 2 (K n),
      reverseGoodLabelLoss k (reverseSpouseWeights μ d) (ρ.support.map μ.toEmbedding)
        (z0 (s n + u n)) ≤ z0 (1 / 4) := by
    intro k hk
    have hk' : (k : ℝ) ≤ (K n : ℝ) := by exact_mod_cast (zi.mp hk).2
    exact (reverseGoodLabelLoss_le_of_squareRoot hn hH hB (by norm_num : 0 ≤ (1 : ℝ))
      (hk'.trans hKn.2) _ _ _ hweights hgeom.pivot_weight_le hη).trans
      (z5 hsmallLabel)
  have hδlo := hlow (K n) X hXrate hKn.2
  have hupper : δ n ≤ 2 / R n := by
    change 2 * (2 * s n + u n) ≤ 2 / R n
    calc
      _ ≤ 2 * (1 / R n) := mul_le_mul_of_nonneg_left hraw' (by norm_num)
      _ = _ := by ring
  obtain ⟨hcomp, hunf, hup⟩ := hgeom.momentControls (μ := μ) (K n) D 2 hq hlabel hδlo hupper ht
  refine ⟨hn, hf.1, hcomp, hunf, hup, ha, ?_, hf.2.1, hf.2.2⟩
  exact reverseCompatibilityBudget_of_squareRoot hn (by linarith) hV hKn.2 ha ha₂ haQ
    hD hsmallCompat
end AbunLP
end

section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal Topology
namespace AbunLP
private theorem LocalPivotGeometry.base {n : ℕ} {b A B : ℝ} {μ ρ : Matching n}
    {d : DiagonalScorePairs n} {flag : OffDiagonalCellIndex n → Bool}
    (h : LocalPivotGeometry b A B μ ρ d flag) : d ∈ pivotBaseDiagonalBand n := by
  obtain ⟨he,_,_,_,_,_,_,_⟩ := h
  exact he
private theorem LocalPivotGeometry.male_squares {n : ℕ} {b A B : ℝ} {μ ρ : Matching n}
    {d : DiagonalScorePairs n} {flag : OffDiagonalCellIndex n → Bool}
    (h : LocalPivotGeometry b A B μ ρ d flag) : (∑ j, (reverseSpouseWeights μ d j) ^ 2) ≤ z0 (24 / (n : ℝ)) := by
  obtain ⟨_,_,_,_,he,_,_,_⟩ := h
  exact he
private theorem LocalPivotGeometry.omitted_score {n : ℕ} {b A B : ℝ} {μ ρ : Matching n}
    {d : DiagonalScorePairs n} {flag : OffDiagonalCellIndex n → Bool}
    (h : LocalPivotGeometry b A B μ ρ d flag) : ∀ j, forwardMaskOmittedMass d flag j ≤ (n : ℝ) ^ (-11 / 20 : ℝ) * reverseDiagonalMaleTotal d := by
  obtain ⟨_,_,_,_,_,_,he,_⟩ := h
  exact he
private theorem LocalPivotGeometry.pivot_score {n : ℕ} {b A B : ℝ} {μ ρ : Matching n}
    {d : DiagonalScorePairs n} {flag : OffDiagonalCellIndex n → Bool}
    (h : LocalPivotGeometry b A B μ ρ d flag) : (∑ i ∈ ρ.support, (diagonalPairAt d i).1) ≤ (B / z3 (n : ℝ)) * reverseDiagonalMaleTotal d := by
  obtain ⟨_,_,_,_,_,_,_,he⟩ := h
  exact he
theorem isLocallyEligiblePivot_reconstruct_iff {n : ℕ} {b A B : ℝ}
    (μ ρ : Matching n) (d : DiagonalScorePairs n) (z : OffDiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool) (hmask : z ∈ forwardScoreMaskEvent d flag) :
    IsLocallyEligiblePivot b A B ((splitScorePairs μ).symm (d, z)) μ ρ ↔
      LocalPivotGeometry b A B μ ρ d flag ∧
        (forwardRevealWithColumns flag z).1 ∈
          eligiblePivotRevealSet d flag ρ (localPivotIncrementCap B d) := by
  have hflag := (forwardMaskOfScores_eq_iff d z flag).mpr hmask
  unfold IsLocallyEligiblePivot
  rw [MeasurableEquiv.apply_symm_apply]
  dsimp only
  rw [hflag]
theorem eventually_localPivotGeometry_certificate (K L : ℕ → ℕ)
    {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hK : ∀ᶠ n in atTop, 2 ≤ K n ∧ (K n : ℝ) ≤ κ * z3 (n : ℝ))
    (hL : Tendsto L atTop atTop)
    (hsmallLabel : 24 * κ ^ 2 / 2 + (B + 1) * κ ≤ 1 / 4)
    (hsmallCompat : z6 (κ * (2 * (1 + B))) * (2 * κ * (B / (1 / 128))) ≤ 3 / 32) :
    ∀ᶠ n : ℕ in atTop, ∀ {b A : ℝ} (μ ρ : Matching n) (d : DiagonalScorePairs n)
      (flag : OffDiagonalCellIndex n → Bool), LocalPivotGeometry b A B μ ρ d flag →
      (∀ᵐ z ∂offDiagonalScoreLaw n,
        ∀ row, z4 ((splitScorePairs μ).symm (d, z) row)) →
      EligibleReverseMomentCertificate μ ρ d flag (K n) (L n) (localPivotIncrementCap B d)
        (2048 * zb (n : ℝ) / n) ((n : ℝ) ^ (-11 / 20 : ℝ))
        (B / z3 (n : ℝ)) := by
  have hc : 0 < (1 / 128 : ℝ) := by norm_num
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 ≤ (1 / 128 : ℝ) * (n : ℝ) ^ (3 / 5 : ℝ) :=
    ((((tendsto_rpow_atTop (by norm_num : 0 < (3 / 5 : ℝ))).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc).eventually_ge_atTop 2)
  filter_upwards [eventually_eligibleReverseMomentCertificate K L
    (Cx := 2048) (H := 24) (V := B / (1 / 128)) (by norm_num) (by norm_num) hB
    (div_nonneg hB hc.le) hκ hc hK hL hsmallLabel hsmallCompat,
    hlarge, eventually_gt_atTop (0 : ℕ)] with n hcert hlarge hn
  intro b A μ ρ d flag hgeom ht
  have hY : 0 < pivotDiagonalFemaleTotal d := lt_of_lt_of_le (by norm_num) (LocalPivotGeometry.base hgeom).2.1
  have hXY : (1 / 128 : ℝ) * n ≤ reverseDiagonalMaleTotal d * pivotDiagonalFemaleTotal d := by
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (LocalPivotGeometry.base hgeom).2.2.2.1
  have hXrate := reverseMaleTotal_ge_of_scoreBand hn hc.le hY (LocalPivotGeometry.base hgeom).2.2.1 hXY
  have hX : 0 < reverseDiagonalMaleTotal d := lt_of_lt_of_le (by norm_num) (hlarge.trans hXrate)
  have hlog : 0 ≤ zb (n : ℝ) := xw (by exact_mod_cast (show 1 ≤ n from hn))
  have hgeometry : ReverseMaskGeometry d flag ρ (2048 * zb (n : ℝ) / n)
      ((n : ℝ) ^ (-11 / 20 : ℝ)) (B / z3 (n : ℝ)) := by
    refine ⟨(LocalPivotGeometry.base hgeom).1, hlarge.trans hXrate, ?_, by positivity, by positivity, ?_,
      (LocalPivotGeometry.omitted_score hgeom), (LocalPivotGeometry.pivot_score hgeom)⟩
    · exact div_nonneg (mul_nonneg (by norm_num) hlog) (zg _)
    · intro i
      apply (div_le_iff₀ hX).mp
      exact normalizedMaleScore_le_of_spouseProduct hn (LocalPivotGeometry.base hgeom).2.1 (LocalPivotGeometry.base hgeom).2.2.2.1
        ((LocalPivotGeometry.base hgeom).2.2.2.2.2 i)
  have hD : pivotDiagonalFemaleTotal d * localPivotIncrementCap B d ≤ B * z3 (n : ℝ) := by
    rw [localPivotIncrementCap, mul_comm, div_mul_cancel₀ _ hY.ne']
  exact hcert μ ρ d flag _ hgeometry hXrate (LocalPivotGeometry.male_squares hgeom)
    (reversePivotIncrementRatio_le_of_scoreProduct hn hc hX hY hB hXY hD) ht
theorem eventually_ae_diagonal_localPivotGeometry_certificate (K L : ℕ → ℕ)
    {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hK : ∀ᶠ n in atTop, 2 ≤ K n ∧ (K n : ℝ) ≤ κ * z3 (n : ℝ))
    (hL : Tendsto L atTop atTop)
    (hsmallLabel : 24 * κ ^ 2 / 2 + (B + 1) * κ ≤ 1 / 4)
    (hsmallCompat : z6 (κ * (2 * (1 + B))) * (2 * κ * (B / (1 / 128))) ≤ 3 / 32) :
    ∀ᶠ n : ℕ in atTop, ∀ μ : Matching n, ∀ᵐ d ∂diagonalScoreLaw n,
      ∀ {b A : ℝ} (ρ : Matching n) (flag : OffDiagonalCellIndex n → Bool),
        LocalPivotGeometry b A B μ ρ d flag →
        EligibleReverseMomentCertificate μ ρ d flag (K n) (L n) (localPivotIncrementCap B d)
          (2048 * zb (n : ℝ) / n) ((n : ℝ) ^ (-11 / 20 : ℝ))
          (B / z3 (n : ℝ)) := by
  filter_upwards [eventually_localPivotGeometry_certificate K L hB hκ hK hL hsmallLabel
    hsmallCompat] with n hn μ
  filter_upwards [ae_diagonal_ae_injective_scoreRows μ] with d ht b A ρ flag hgeom
  exact hn μ ρ d flag hgeom ht
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
variable {n : ℕ}
theorem mem_markedFilteredChoices {μ ρ σ : Matching n} {flag : OffDiagonalCellIndex n → Bool}
    {K L : ℕ} {t : ℝ} {x : ScoreProfile n} :
    σ ∈ markedFilteredChoices μ ρ flag K L t x ↔ σ.support.card ≤ K ∧
      σ ∈ filteredReverseSupportFamily μ ρ flag σ.support.card L t x := by
  classical
  simp [markedFilteredChoices]
theorem support_card_eq_of_mem_filteredReverseSupportFamily {μ ρ σ : Matching n}
    {flag : OffDiagonalCellIndex n → Bool} {k L : ℕ} {t : ℝ} {x : ScoreProfile n}
    (h : σ ∈ filteredReverseSupportFamily μ ρ flag k L t x) : σ.support.card = k := by
  classical
  have hcomp := mem_compatibleReversePermutations.mp (z7.mp h).1
  exact (mem_goodReverseSupportPermutations.mp hcomp.1).1
theorem sum_card_filteredReverseSupportFamily_le_card_markedFilteredChoices
    (μ ρ : Matching n) (flag : OffDiagonalCellIndex n → Bool)
    (K L : ℕ) (t : ℝ) (x : ScoreProfile n) :
    (∑ k ∈ zc 2 K, (filteredReverseSupportFamily μ ρ flag k L t x).card) ≤
      (markedFilteredChoices μ ρ flag K L t x).card := by
  classical
  let S (k : ℕ) := filteredReverseSupportFamily μ ρ flag k L t x
  have hdisj : (↑(zc 2 K) : Set ℕ).PairwiseDisjoint S := by
    intro k _ l _ hne
    exact xm.mpr fun σ hk hl ↦
      hne ((support_card_eq_of_mem_filteredReverseSupportFamily hk).symm.trans
        (support_card_eq_of_mem_filteredReverseSupportFamily hl))
  change (∑ k ∈ zc 2 K, (S k).card) ≤ _
  rw [← j5 hdisj]
  apply q5
  intro σ hσ
  obtain ⟨k, hk, hσ⟩ := j8.mp hσ
  have hcard := support_card_eq_of_mem_filteredReverseSupportFamily hσ
  exact mem_markedFilteredChoices.mpr
    ⟨hcard.trans_le (zi.mp hk).2, hcard.symm ▸ hσ⟩
theorem measurableSet_mem_markedFilteredChoices (μ ρ σ : Matching n)
    (flag : OffDiagonalCellIndex n → Bool) (K L : ℕ)
    {t : ScoreProfile n → ℝ} (ht : Measurable t) :
    MeasurableSet {x : ScoreProfile n | σ ∈ markedFilteredChoices μ ρ flag K L (t x) x} := by
  classical
  have hinc :
      MeasurableSet {x : ScoreProfile n | reverseCollectionIncrementGood x μ σ (t x)} := by
    have he : {x : ScoreProfile n | reverseCollectionIncrementGood x μ σ (t x)} =
        ⋂ w : σ.support, {x : ScoreProfile n |
          reverseScoreIncrement x μ w.val (μ.symm (σ w.val)) ≤ t x} := by
      ext x
      exact ⟨fun h ↦ mem_iInter.mpr fun w ↦ h w.val w.property,
        fun h w hw ↦ mem_iInter.mp h ⟨w, hw⟩⟩
    rw [he]
    exact MeasurableSet.iInter fun w ↦
      measurableSet_le (measurable_reverseScoreIncrement μ w.val (μ.symm (σ w.val))) ht
  have hcomp : MeasurableSet {x : ScoreProfile n |
      σ ∈ compatibleReverseSupportFamily μ ρ flag σ.support.card (profileOfScores x)} :=
    measurable_profileOfScores n (MeasurableSet.of_discrete : MeasurableSet
      {p : Profile n | σ ∈ compatibleReverseSupportFamily μ ρ flag σ.support.card p})
  simp only [mem_markedFilteredChoices, filteredReverseSupportFamily, z7,
    ofPred_and]
  exact (MeasurableSet.const _).inter (hcomp.inter ((MeasurableSet.const _).inter hinc))
theorem measurable_card_markedFilteredChoices (μ ρ : Matching n)
    (flag : OffDiagonalCellIndex n → Bool) (K L : ℕ)
    {t : ScoreProfile n → ℝ} (ht : Measurable t) :
    Measurable (fun x ↦ ((markedFilteredChoices μ ρ flag K L (t x) x).card : ℝ)) := by
  have h := measurable_finsetCard_of_mem (fun x ↦ markedFilteredChoices μ ρ flag K L (t x) x)
    (fun σ ↦ measurableSet_mem_markedFilteredChoices μ ρ σ flag K L ht)
  simpa only [qe, ENNReal.toReal_natCast] using
    ENNReal.measurable_toReal.comp h
private theorem measurable_mask_switch {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable β] [MeasurableSingletonClass β] {M : α → β}
    (hM : Measurable M) {f : β → α → γ} (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x ↦ f (M x) x) := by
  intro s hs
  let E (j : β) := {x : α | M x = j ∧ f j x ∈ s}
  have he : (fun x ↦ f (M x) x) ⁻¹' s = ⋃ j, E j := by
    ext x
    change f (M x) x ∈ s ↔ x ∈ ⋃ j, E j
    simp only [mem_iUnion, E, mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨M x, rfl, hx⟩, fun ⟨j, hj, hx⟩ ↦ hj.symm ▸ hx⟩
  rw [he]
  exact MeasurableSet.iUnion fun j ↦ (hM (measurableSet_singleton j)).inter (hf j hs)
theorem measurable_localFilteredDecorationCount (b A B : ℝ) (K L : ℕ) (μ ρ : Matching n) :
    Measurable (localFilteredDecorationCount b A B K L μ ρ) := by
  classical
  let M (x : ScoreProfile n) :=
    forwardMaskOfScores (splitScorePairs μ x).1 (splitScorePairs μ x).2
  let t (x : ScoreProfile n) := reverseIncrementCutoff n (maleSpouseTotal x μ)
  let f (flag : OffDiagonalCellIndex n → Bool) (x : ScoreProfile n) :=
    ((markedFilteredChoices μ ρ flag K L (t x) x).card : ℝ)
  have hM : Measurable M :=
    (measurable_jointForwardMaskOfScores n).comp (splitScorePairs μ).measurable
  have ht : Measurable t := measurable_const.div (measurable_maleSpouseTotal μ)
  have hf (flag : OffDiagonalCellIndex n → Bool) : Measurable (f flag) :=
    measurable_card_markedFilteredChoices μ ρ flag K L ht
  exact (measurable_mask_switch hM hf).ite (measurableSet_isLocallyEligiblePivot b A B μ ρ)
    measurable_const
theorem localFilteredDecorationCount_nonneg (b A B : ℝ) (K L : ℕ)
    (μ ρ : Matching n) (x : ScoreProfile n) :
    0 ≤ localFilteredDecorationCount b A B K L μ ρ x := by
  classical
  unfold localFilteredDecorationCount
  split <;> positivity
theorem localFilteredDecorationCount_le_factorial (b A B : ℝ) (K L : ℕ)
    (μ ρ : Matching n) (x : ScoreProfile n) :
    localFilteredDecorationCount b A B K L μ ρ x ≤ (n.factorial : ℝ) := by
  classical
  unfold localFilteredDecorationCount
  split
  · apply xy.mpr
    simpa only [x4, zd] using j4 (markedFilteredChoices μ ρ
        (forwardMaskOfScores (splitScorePairs μ x).1 (splitScorePairs μ x).2)
        K L (reverseIncrementCutoff n (maleSpouseTotal x μ)) x)
  · positivity
theorem integrable_localFilteredDecorationCount (b A B : ℝ) (K L : ℕ) (μ ρ : Matching n)
    (ν : Measure (ScoreProfile n)) [IsFiniteMeasure ν] :
    Integrable (localFilteredDecorationCount b A B K L μ ρ) ν := by
  refine (integrable_const (n.factorial : ℝ)).mono'
    (measurable_localFilteredDecorationCount b A B K L μ ρ).aestronglyMeasurable
    (xo fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (localFilteredDecorationCount_nonneg b A B K L μ ρ x)]
  exact localFilteredDecorationCount_le_factorial b A B K L μ ρ x
theorem localFilteredDecorationCount_of_eligible_of_fixedMask {b A B : ℝ}
    (K L : ℕ) {μ ρ : Matching n} {x : ScoreProfile n} {flag : OffDiagonalCellIndex n → Bool}
    (h : IsLocallyEligiblePivot b A B x μ ρ)
    (hmask : (splitScorePairs μ x).2 ∈ forwardScoreMaskEvent (splitScorePairs μ x).1 flag) :
    localFilteredDecorationCount b A B K L μ ρ x = ((
      markedFilteredChoices μ ρ flag K L
        (reverseIncrementCutoff n (reverseDiagonalMaleTotal (splitScorePairs μ x).1)) x).card :
      ℝ) := by
  classical
  rw [localFilteredDecorationCount, if_pos h, (forwardMaskOfScores_eq_iff _ _ _).mpr hmask,
    reverseDiagonalMaleTotal_splitScorePairs]
end AbunLP
end

section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
theorem forwardMaskRevealLaw_mono {n : ℕ} (d : DiagonalScorePairs n)
    (flag : OffDiagonalCellIndex n → Bool)
    {U V : Set (ForwardRevealedMaleScores flag)} (hUV : U ⊆ V) :
    forwardMaskRevealLaw d flag U ≤ forwardMaskRevealLaw d flag V :=
  Measure.restrict_mono (Set.preimage_mono hUV) le_rfl
theorem ReverseCompatibilityControls.restrict_reveal {n : ℕ} {μ ρ : Matching n}
    {d : DiagonalScorePairs n} {flag : OffDiagonalCellIndex n → Bool}
    {U V : Set (ForwardRevealedMaleScores flag)} {a D : ℝ}
    (h : ReverseCompatibilityControls μ ρ d flag U a D)
    (hV : MeasurableSet V) (hVU : V ⊆ U) :
    ReverseCompatibilityControls μ ρ d flag V a D :=
  ⟨hV, h.female_nonneg, h.female_lt_one, h.male_mem, h.male_total_pos, h.inflation_pos,
    h.kept_mass, fun v hv ↦ h.increment_nonneg v (hVU hv),
    fun v hv ↦ h.increment_sum_le v (hVU hv), h.tie_free,
    ae_mono (forwardMaskRevealLaw_mono d flag hVU) h.pivot_exposed⟩
theorem EligibleReverseMomentCertificate.filteredFamilyMoment_of_subset
    {n K L : ℕ} {μ ρ : Matching n} {d : DiagonalScorePairs n}
    {flag : OffDiagonalCellIndex n → Bool} {D s u p : ℝ}
    (h : EligibleReverseMomentCertificate μ ρ d flag K L D s u p)
    {U : Set (ForwardRevealedMaleScores flag)} (hU : MeasurableSet U)
    (hsub : U ⊆ eligiblePivotRevealSet d flag ρ D) :
    (forwardMaskRevealLaw d flag U) univ * z0 (3 / 64) * ((K - 1 : ℕ) : ℝ≥0∞) ≤
      ∫⁻ z, (∑ k ∈ zc 2 K, ((filteredReverseSupportFamily μ ρ flag k L
        (reverseIncrementCutoff n (reverseDiagonalMaleTotal d))
        ((splitScorePairs μ).symm (d, z))).card : ℝ≥0∞)) ∂forwardMaskRevealLaw d flag U :=
  lintegral_sum_card_filteredReverseSupportFamily_ge μ ρ d flag U L h.short_scale h.n_pos
    (h.compatibility.restrict_reveal hU hsub) h.unfiltered h.upper
    h.relaxed_inflation_ge_one h.compatibility_budget h.short_budget h.increment_budget
section ConditionalOrder
variable {Ω : Type*} {m m₀ : MeasurableSpace Ω}
theorem ae_le_condExp_of_forall_setIntegral_le (hm : m ≤ m₀) (ν : @Measure Ω m₀)
    [IsFiniteMeasure ν] {f g : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hgm : StronglyMeasurable[m] g)
    (h : ∀ S, MeasurableSet[m] S → (∫ x in S, g x ∂ν) ≤ ∫ x in S, f x ∂ν) :
    g ≤ᵐ[ν] ν[f|m] := by
  have hcm : StronglyMeasurable[m] (ν[f|m]) := stronglyMeasurable_condExp
  have hgi : Integrable g (ν.trim hm) := hg.trim hm hgm
  have hci : Integrable (ν[f|m]) (ν.trim hm) := integrable_condExp.trim hm hcm
  apply ae_of_ae_trim hm
  refine ae_le_of_forall_setIntegral_le hgi hci fun S hS _ ↦ ?_
  rw [← setIntegral_trim hm hgm hS, ← setIntegral_trim hm hcm hS, setIntegral_condExp hm hf hS]
  exact h S hS
end ConditionalOrder
private instance {n : ℕ} (μ : Matching n) : IsFiniteMeasure (stableMarkScoreLaw μ) :=
  inferInstanceAs (IsFiniteMeasure ((continuousScoreLaw n).restrict _))
theorem lintegral_stableMarkScoreLaw {n : ℕ} (μ : Matching n)
    {f : ScoreProfile n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂stableMarkScoreLaw μ) =
      ∫⁻ d, ∫⁻ z, f ((splitScorePairs μ).symm (d, z))
        ∂((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)) ∂diagonalScoreLaw n := by
  simpa only [stableMarkScoreLaw, mem_univ, and_true, Measure.restrict_univ] using
    continuousScoreLaw_lintegral_stable_and_diagonal μ (C := univ) MeasurableSet.univ hf
theorem lintegral_offDiagonalNonblocking_eq_sum_masks {n : ℕ}
    (d : DiagonalScorePairs n) (f : OffDiagonalScorePairs n → ℝ≥0∞) :
    (∫⁻ z, f z ∂((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d))) =
      ∑ flag : OffDiagonalCellIndex n → Bool,
        ∫⁻ z in forwardScoreMaskEvent d flag, f z
          ∂((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)) := by
  classical
  have hU : (⋃ flag ∈ (z1 : Finset (OffDiagonalCellIndex n → Bool)),
      forwardScoreMaskEvent d flag) = univ := by
    ext z
    constructor
    · exact fun _ ↦ mem_univ _
    · intro _
      exact mem_iUnion.mpr ⟨forwardMaskOfScores d z, mem_iUnion.mpr
        ⟨zt _, (forwardMaskOfScores_eq_iff _ _ _).mp rfl⟩⟩
  let ν := (offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)
  calc
    _ = ∫⁻ z in ⋃ flag ∈ (z1 : Finset (OffDiagonalCellIndex n → Bool)),
        forwardScoreMaskEvent d flag, f z ∂ν := by rw [hU, Measure.restrict_univ]
    _ = _ := by
      refine lintegral_biUnion_finset ?_ (fun flag _ ↦ measurableSet_forwardScoreMaskEvent d flag) _
      intro a _ b _ hab
      exact ja.mpr fun z ha hb ↦ hab
        (((forwardMaskOfScores_eq_iff d z a).mpr ha).symm.trans
          ((forwardMaskOfScores_eq_iff d z b).mpr hb))
end AbunLP
end

section
open MeasureTheory Set StableMarriage
open scoped ENNReal
namespace AbunLP
variable {n : ℕ}
private def extendPivotActiveValues (flag : OffDiagonalCellIndex n → Bool)
    (a : ForwardActiveCellIndex flag → ℝ) (q : OffDiagonalCellIndex n) : ℝ :=
  if h : flag q = true then a ⟨q, h⟩ else 0
theorem measurable_extendPivotActiveValues (flag : OffDiagonalCellIndex n → Bool) :
    Measurable (extendPivotActiveValues flag) := by
  apply measurable_pi_iff.2
  intro q
  by_cases h : flag q = true
  · simpa only [extendPivotActiveValues, dif_pos h] using
      (measurable_pi_apply (⟨q, h⟩ : ForwardActiveCellIndex flag))
  · simp only [extendPivotActiveValues, dif_neg h]
    exact measurable_const
theorem measurable_pivotMaleRevealFromScores (n : ℕ) :
    Measurable (@pivotMaleRevealFromScores n) := by
  have hmask := measurable_jointForwardMaskOfScores n
  apply measurable_fst.prodMk (hmask.prodMk ?_)
  apply measurable_pi_iff.2
  intro q
  exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply q).comp hmask)
    measurable_const) ((measurable_pi_apply q).comp measurable_snd).fst measurable_const
theorem measurable_pivotMaleReveal (μ : Matching n) : Measurable (pivotMaleReveal μ) :=
  (measurable_pivotMaleRevealFromScores n).comp (splitScorePairs μ).measurable
theorem pivotMaleRevealSpace_le (μ : Matching n) :
    pivotMaleRevealSpace μ ≤ (inferInstance : MeasurableSpace (ScoreProfile n)) :=
  (measurable_pivotMaleReveal μ).comap_le
private def pivotMaleRevealSection (flag : OffDiagonalCellIndex n → Bool)
    (z : DiagonalScorePairs n × ForwardRevealedMaleScores flag) : PivotMaleRevealData n :=
  (z.1, flag, extendPivotActiveValues flag z.2)
theorem measurable_pivotMaleRevealSection (flag : OffDiagonalCellIndex n → Bool) :
    Measurable (pivotMaleRevealSection flag) :=
  measurable_fst.prodMk
    (measurable_const.prodMk ((measurable_extendPivotActiveValues flag).comp measurable_snd))
theorem pivotMaleReveal_reconstruct (μ : Matching n) (d : DiagonalScorePairs n)
    (z : OffDiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    (hflag : z ∈ forwardScoreMaskEvent d flag) :
    pivotMaleReveal μ ((splitScorePairs μ).symm (d, z)) =
      pivotMaleRevealSection flag (d, (forwardRevealWithColumns flag z).1) := by
  have he : forwardMaskOfScores d z = flag := (forwardMaskOfScores_eq_iff d z flag).2 hflag
  simp only [pivotMaleReveal, MeasurableEquiv.apply_symm_apply, pivotMaleRevealFromScores, he,
    pivotMaleRevealSection]
  congr 2
private def pivotEligibleRevealDataSet (b A B : ℝ) (μ ρ : Matching n) : Set (PivotMaleRevealData n) :=
  {z | LocalPivotGeometry b A B μ ρ z.1 z.2.1 ∧
    (fun q : ForwardActiveCellIndex z.2.1 ↦ z.2.2 q.val) ∈
      eligiblePivotRevealSet z.1 z.2.1 ρ (localPivotIncrementCap B z.1)}
theorem measurableSet_pivotEligibleRevealDataSet (b A B : ℝ) (μ ρ : Matching n) :
    MeasurableSet (pivotEligibleRevealDataSet b A B μ ρ) := by
  let F (flag : OffDiagonalCellIndex n → Bool) (z : PivotMaleRevealData n) :
      DiagonalScorePairs n × ForwardRevealedMaleScores flag :=
    (z.1, fun q ↦ z.2.2 q.val)
  have hF (flag : OffDiagonalCellIndex n → Bool) : Measurable (F flag) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun q ↦
      (measurable_pi_apply q.val).comp measurable_snd.snd)
  let E (flag : OffDiagonalCellIndex n → Bool) : Set (PivotMaleRevealData n) :=
    {z | z.2.1 = flag} ∩
    (Prod.fst ⁻¹' {d | LocalPivotGeometry b A B μ ρ d flag} ∩
      F flag ⁻¹' {z | z.2 ∈ eligiblePivotRevealSet z.1 flag ρ (localPivotIncrementCap B z.1)})
  have he : pivotEligibleRevealDataSet b A B μ ρ = ⋃ flag, E flag := by
    ext z
    refine ⟨fun h ↦ mem_iUnion.mpr ⟨z.2.1, rfl, h.1, h.2⟩, fun h ↦ ?_⟩
    obtain ⟨flag, heq, hd, ha⟩ := mem_iUnion.mp h
    change z.2.1 = flag at heq
    subst flag
    exact ⟨hd, ha⟩
  rw [he]
  refine MeasurableSet.iUnion fun flag ↦
    (measurableSet_eq_fun measurable_snd.fst measurable_const).inter ?_
  exact ((measurableSet_localPivotGeometry b A B μ ρ flag).preimage measurable_fst).inter
    ((measurableSet_jointEligiblePivotReveal B flag ρ).preimage (hF flag))
theorem mem_pivotEligibleRevealDataSet_iff (b A B : ℝ) (μ ρ : Matching n)
    (x : ScoreProfile n) :
    pivotMaleReveal μ x ∈ pivotEligibleRevealDataSet b A B μ ρ ↔
      IsLocallyEligiblePivot b A B x μ ρ := by
  let z := splitScorePairs μ x
  let flag := forwardMaskOfScores z.1 z.2
  have h : (fun q : ForwardActiveCellIndex flag ↦
      (pivotMaleReveal μ x).2.2 q.val) = (forwardRevealWithColumns flag z.2).1 := by
    funext q
    change (if flag q.val = true then (z.2 q.val).1 else 0) = (z.2 q.val).1
    rw [if_pos q.property]
  change (LocalPivotGeometry b A B μ ρ z.1 flag ∧
    (fun q : ForwardActiveCellIndex flag ↦ (pivotMaleReveal μ x).2.2 q.val) ∈
      eligiblePivotRevealSet z.1 flag ρ (localPivotIncrementCap B z.1)) ↔
    IsLocallyEligiblePivot b A B x μ ρ
  rw [h]
  rfl
theorem measurableSet_isLocallyEligiblePivot_maleRevealSpace (b A B : ℝ)
    (μ ρ : Matching n) :
    @MeasurableSet (ScoreProfile n) (pivotMaleRevealSpace μ)
      {x | IsLocallyEligiblePivot b A B x μ ρ} := by
  exact MeasurableSpace.measurableSet_comap.mpr
    ⟨pivotEligibleRevealDataSet b A B μ ρ, measurableSet_pivotEligibleRevealDataSet b A B μ ρ,
      Set.ext fun _ ↦ mem_pivotEligibleRevealDataSet_iff b A B μ ρ _⟩
end AbunLP
end

section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal Topology
namespace AbunLP
variable {n : ℕ}
theorem measurable_maleReveal_localPivotMeanFloor (b A B : ℝ) (K : ℕ) (μ ρ : Matching n) :
    Measurable[pivotMaleRevealSpace μ] (localPivotMeanFloor b A B K μ ρ) :=
  measurable_const.indicator (measurableSet_isLocallyEligiblePivot_maleRevealSpace b A B μ ρ)
theorem integrable_localPivotMeanFloor (b A B : ℝ) (K : ℕ) (μ ρ : Matching n) :
    Integrable (localPivotMeanFloor b A B K μ ρ) (stableMarkScoreLaw μ) :=
  (integrable_const _).indicator (measurableSet_isLocallyEligiblePivot b A B μ ρ)
private theorem lintegral_fixedMask_meanFloor_le {b A B : ℝ} (K L : ℕ)
    (μ ρ : Matching n) (d : DiagonalScorePairs n) (flag : OffDiagonalCellIndex n → Bool)
    {W : Set (PivotMaleRevealData n)} (hW : MeasurableSet W)
    (hcert : LocalPivotGeometry b A B μ ρ d flag →
      EligibleReverseMomentCertificate μ ρ d flag K L (localPivotIncrementCap B d)
        (2048 * zb (n : ℝ) / n) ((n : ℝ) ^ (-11 / 20 : ℝ))
        (B / z3 (n : ℝ))) :
    let R (z : OffDiagonalScorePairs n) := (splitScorePairs μ).symm (d, z)
    let S := pivotMaleReveal μ ⁻¹' W
    let ν := ((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
      (forwardScoreMaskEvent d flag)
    (∫⁻ z, S.indicator (fun x ↦ z0 (localPivotMeanFloor b A B K μ ρ x)) (R z) ∂ν)
      ≤ ∫⁻ z, S.indicator (fun x ↦ z0
        (localFilteredDecorationCount b A B K L μ ρ x)) (R z) ∂ν := by
  classical
  dsimp only
  let R (z : OffDiagonalScorePairs n) := (splitScorePairs μ).symm (d, z)
  let S := pivotMaleReveal μ ⁻¹' W
  let ν := ((offDiagonalScoreLaw n).restrict (offDiagonalNonblocking d)).restrict
    (forwardScoreMaskEvent d flag)
  let c : ℝ := (3 / 64 : ℝ) * ((K - 1 : ℕ) : ℝ)
  let U₀ := eligiblePivotRevealSet d flag ρ (localPivotIncrementCap B d)
  let U := U₀ ∩ (fun v ↦ pivotMaleRevealSection flag (d, v)) ⁻¹' W
  let V := (fun z ↦ (forwardRevealWithColumns flag z).1) ⁻¹' U
  let N (z : OffDiagonalScorePairs n) : ℝ≥0∞ := (markedFilteredChoices μ ρ flag K L
    (reverseIncrementCutoff n (reverseDiagonalMaleTotal d)) (R z)).card
  have hmask : ∀ᵐ z ∂ν, z ∈ forwardScoreMaskEvent d flag :=
    ae_restrict_mem (measurableSet_forwardScoreMaskEvent d flag)
  change (∫⁻ z, S.indicator (fun x ↦ z0 (localPivotMeanFloor b A B K μ ρ x)) (R z) ∂ν)
    ≤ ∫⁻ z, S.indicator (fun x ↦ z0
      (localFilteredDecorationCount b A B K L μ ρ x)) (R z) ∂ν
  by_cases hgeo : LocalPivotGeometry b A B μ ρ d flag
  · have hU : MeasurableSet U := (measurableSet_eligiblePivotRevealSet d flag ρ _).inter
      (hW.preimage ((measurable_pivotMaleRevealSection flag).comp
        (measurable_const.prodMk measurable_id)))
    have hV : MeasurableSet V := hU.preimage (measurable_forwardRevealWithColumns flag).fst
    have hL : (fun z ↦ S.indicator (fun x ↦ z0
        (localPivotMeanFloor b A B K μ ρ x)) (R z)) =ᵐ[ν]
        V.indicator (fun _ ↦ z0 c) := by
      filter_upwards [hmask] with z hz
      have hE := isLocallyEligiblePivot_reconstruct_iff (b := b) (A := A) (B := B) μ ρ d z flag hz
      have hR := pivotMaleReveal_reconstruct μ d z flag hz
      by_cases h₁ : R z ∈ S <;> by_cases h₂ : IsLocallyEligiblePivot b A B (R z) μ ρ
      all_goals
        have h₁' : R z ∈ S ↔ pivotMaleRevealSection flag
            (d, (forwardRevealWithColumns flag z).1) ∈ W := by
          change pivotMaleReveal μ (R z) ∈ W ↔ _
          rw [show pivotMaleReveal μ (R z) = _ from hR]
        have h₂' : IsLocallyEligiblePivot b A B (R z) μ ρ ↔
            (forwardRevealWithColumns flag z).1 ∈ U₀ := (hE.trans (and_iff_right hgeo))
        have hV' : z ∈ V ↔ R z ∈ S ∧ IsLocallyEligiblePivot b A B (R z) μ ρ := by
          change ((forwardRevealWithColumns flag z).1 ∈ U₀ ∧
            pivotMaleRevealSection flag (d, (forwardRevealWithColumns flag z).1) ∈ W) ↔ _
          rw [← h₁', ← h₂', and_comm]
        simp [localPivotMeanFloor, indicator_apply, hV', h₁, h₂, c]
    have hN : (fun z ↦ S.indicator (fun x ↦ z0
        (localFilteredDecorationCount b A B K L μ ρ x)) (R z)) =ᵐ[ν] V.indicator N := by
      filter_upwards [hmask] with z hz
      have hE := isLocallyEligiblePivot_reconstruct_iff (b := b) (A := A) (B := B) μ ρ d z flag hz
      have hR := pivotMaleReveal_reconstruct μ d z flag hz
      have hV' : z ∈ V ↔ R z ∈ S ∧ IsLocallyEligiblePivot b A B (R z) μ ρ := by
        change ((forwardRevealWithColumns flag z).1 ∈ U₀ ∧
          pivotMaleRevealSection flag (d, (forwardRevealWithColumns flag z).1) ∈ W) ↔ _
        change _ ↔ pivotMaleReveal μ (R z) ∈ W ∧ _
        rw [show pivotMaleReveal μ (R z) = _ from hR, hE, and_iff_right hgeo, and_comm]
      by_cases h₁ : R z ∈ S
      · by_cases h₂ : IsLocallyEligiblePivot b A B (R z) μ ρ
        · have hs : splitScorePairs μ (R z) = (d, z) := (splitScorePairs μ).apply_symm_apply _
          have hz' : (splitScorePairs μ (R z)).2 ∈
              forwardScoreMaskEvent (splitScorePairs μ (R z)).1 flag := by rw [hs]; exact hz
          rw [indicator_of_mem h₁, indicator_of_mem (hV'.mpr ⟨h₁, h₂⟩),
            localFilteredDecorationCount_of_eligible_of_fixedMask K L h₂ hz', hs]
          simp [N]
        · simp [localFilteredDecorationCount, hV', h₁, h₂]
      · simp [hV', h₁]
    rw [lintegral_congr_ae hL, lintegral_congr_ae hN, lintegral_indicator hV,
      lintegral_indicator hV, lintegral_const]
    change z0 c * (forwardMaskRevealLaw d flag U) univ ≤
      ∫⁻ z, N z ∂forwardMaskRevealLaw d flag U
    have hc : z0 c = z0 (3 / 64) * ((K - 1 : ℕ) : ℝ≥0∞) := by
      rw [← zn, ← z8 (by norm_num)]
    rw [hc]
    calc
      _ = (forwardMaskRevealLaw d flag U) univ * z0 (3 / 64) *
          ((K - 1 : ℕ) : ℝ≥0∞) := by ac_rfl
      _ ≤ _ := ((hcert hgeo).filteredFamilyMoment_of_subset hU inter_subset_left).trans ?_
    apply lintegral_mono
    intro z
    change (∑ k ∈ zc 2 K, ((filteredReverseSupportFamily μ ρ flag k L
      (reverseIncrementCutoff n (reverseDiagonalMaleTotal d)) (R z)).card : ℝ≥0∞)) ≤ N z
    rw [← Nat.cast_sum]
    exact xy.mpr (sum_card_filteredReverseSupportFamily_le_card_markedFilteredChoices
      μ ρ flag K L (reverseIncrementCutoff n (reverseDiagonalMaleTotal d)) (R z))
  · have hz : (fun z ↦ S.indicator (fun x ↦ z0
        (localPivotMeanFloor b A B K μ ρ x)) (R z)) =ᵐ[ν] (fun _ ↦ 0) := by
      filter_upwards [hmask] with z hz
      have hE := isLocallyEligiblePivot_reconstruct_iff (b := b) (A := A) (B := B) μ ρ d z flag hz
      have hnot : ¬ IsLocallyEligiblePivot b A B (R z) μ ρ := fun h ↦ hgeo (hE.mp h).1
      simp [localPivotMeanFloor, indicator_apply, hnot]
    rw [lintegral_congr_ae hz, lintegral_zero]
    exact zero_le
theorem setLIntegral_localPivotMeanFloor_le {b A B : ℝ} (K L : ℕ) (μ ρ : Matching n)
    (hcert : ∀ᵐ d ∂diagonalScoreLaw n, ∀ flag,
      LocalPivotGeometry b A B μ ρ d flag →
      EligibleReverseMomentCertificate μ ρ d flag K L (localPivotIncrementCap B d)
        (2048 * zb (n : ℝ) / n) ((n : ℝ) ^ (-11 / 20 : ℝ))
        (B / z3 (n : ℝ)))
    {S : Set (ScoreProfile n)} (hS : MeasurableSet[pivotMaleRevealSpace μ] S) :
    (∫⁻ x in S, z0 (localPivotMeanFloor b A B K μ ρ x) ∂stableMarkScoreLaw μ) ≤
      ∫⁻ x in S, z0 (localFilteredDecorationCount b A B K L μ ρ x)
        ∂stableMarkScoreLaw μ := by
  have hSm := pivotMaleRevealSpace_le μ _ hS
  change ∃ W : Set (PivotMaleRevealData n), MeasurableSet W ∧ pivotMaleReveal μ ⁻¹' W = S at hS
  obtain ⟨W, hW, rfl⟩ := hS
  let S := pivotMaleReveal μ ⁻¹' W
  let f := fun x ↦ z0 (localPivotMeanFloor b A B K μ ρ x)
  let g := fun x ↦ z0 (localFilteredDecorationCount b A B K L μ ρ x)
  have hf : Measurable f := qq.comp
    ((measurable_maleReveal_localPivotMeanFloor b A B K μ ρ).mono (pivotMaleRevealSpace_le μ) le_rfl)
  have hg : Measurable g := qq.comp
    (measurable_localFilteredDecorationCount b A B K L μ ρ)
  change (∫⁻ x in S, f x ∂stableMarkScoreLaw μ) ≤ ∫⁻ x in S, g x ∂stableMarkScoreLaw μ
  calc
    _ = ∫⁻ x, S.indicator f x ∂stableMarkScoreLaw μ := (lintegral_indicator hSm f).symm
    _ ≤ ∫⁻ x, S.indicator g x ∂stableMarkScoreLaw μ := by
      rw [lintegral_stableMarkScoreLaw μ (hf.indicator hSm),
        lintegral_stableMarkScoreLaw μ (hg.indicator hSm)]
      apply lintegral_mono_ae
      filter_upwards [hcert] with d hd
      rw [lintegral_offDiagonalNonblocking_eq_sum_masks d,
        lintegral_offDiagonalNonblocking_eq_sum_masks d]
      exact za fun flag _ ↦
        lintegral_fixedMask_meanFloor_le K L μ ρ d flag hW (hd flag)
    _ = _ := lintegral_indicator hSm g
theorem setIntegral_localPivotMeanFloor_le {b A B : ℝ} (K L : ℕ) (μ ρ : Matching n)
    (hcert : ∀ᵐ d ∂diagonalScoreLaw n, ∀ flag,
      LocalPivotGeometry b A B μ ρ d flag →
      EligibleReverseMomentCertificate μ ρ d flag K L (localPivotIncrementCap B d)
        (2048 * zb (n : ℝ) / n) ((n : ℝ) ^ (-11 / 20 : ℝ))
        (B / z3 (n : ℝ)))
    {S : Set (ScoreProfile n)} (hS : MeasurableSet[pivotMaleRevealSpace μ] S) :
    (∫ x in S, localPivotMeanFloor b A B K μ ρ x ∂stableMarkScoreLaw μ) ≤
      ∫ x in S, localFilteredDecorationCount b A B K L μ ρ x ∂stableMarkScoreLaw μ := by
  have hf := (integrable_localPivotMeanFloor b A B K μ ρ).integrableOn (s := S)
  have hg := (integrable_localFilteredDecorationCount b A B K L μ ρ
    (stableMarkScoreLaw μ)).integrableOn (s := S)
  have hnf : 0 ≤ᵐ[(stableMarkScoreLaw μ).restrict S] localPivotMeanFloor b A B K μ ρ :=
    Eventually.of_forall (localPivotMeanFloor_nonneg b A B K μ ρ)
  have hng : 0 ≤ᵐ[(stableMarkScoreLaw μ).restrict S] localFilteredDecorationCount b A B K L μ ρ :=
    Eventually.of_forall (localFilteredDecorationCount_nonneg b A B K L μ ρ)
  rw [integral_eq_lintegral_of_nonneg_ae hnf hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hng hg.aestronglyMeasurable]
  exact ENNReal.toReal_mono ((hasFiniteIntegral_iff_ofReal hng).mp hg.2).ne
    (setLIntegral_localPivotMeanFloor_le K L μ ρ hcert hS)
theorem localPivotMeanFloor_le_conditionalMean_ae {b A B : ℝ} (K L : ℕ) (μ ρ : Matching n)
    (hcert : ∀ᵐ d ∂diagonalScoreLaw n, ∀ flag,
      LocalPivotGeometry b A B μ ρ d flag →
      EligibleReverseMomentCertificate μ ρ d flag K L (localPivotIncrementCap B d)
        (2048 * zb (n : ℝ) / n) ((n : ℝ) ^ (-11 / 20 : ℝ))
        (B / z3 (n : ℝ))) :
    localPivotMeanFloor b A B K μ ρ ≤ᵐ[stableMarkScoreLaw μ]
      localPivotConditionalMean b A B K L μ ρ :=
  ae_le_condExp_of_forall_setIntegral_le (pivotMaleRevealSpace_le μ) (stableMarkScoreLaw μ)
    (integrable_localFilteredDecorationCount b A B K L μ ρ (stableMarkScoreLaw μ))
    (integrable_localPivotMeanFloor b A B K μ ρ)
    (measurable_maleReveal_localPivotMeanFloor b A B K μ ρ).stronglyMeasurable
    (fun _ hS ↦ setIntegral_localPivotMeanFloor_le K L μ ρ hcert hS)
theorem eventually_localPivotMeanFloor_le_conditionalMean_ae' (K L : ℕ → ℕ)
    {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hK : ∀ᶠ n in atTop, 2 ≤ K n ∧ (K n : ℝ) ≤ κ * z3 (n : ℝ))
    (hL : Tendsto L atTop atTop)
    (hsmallLabel : 24 * κ ^ 2 / 2 + (B + 1) * κ ≤ 1 / 4)
    (hsmallCompat : z6 (κ * (2 * (1 + B))) * (2 * κ * (B / (1 / 128))) ≤ 3 / 32) :
    ∀ᶠ n : ℕ in atTop, ∀ (μ ρ : Matching n) (b A : ℝ),
      localPivotMeanFloor b A B (K n) μ ρ ≤ᵐ[stableMarkScoreLaw μ]
        localPivotConditionalMean b A B (K n) (L n) μ ρ := by
  filter_upwards [eventually_ae_diagonal_localPivotGeometry_certificate K L hB hκ hK hL
    hsmallLabel hsmallCompat] with n hn μ ρ b A
  exact localPivotMeanFloor_le_conditionalMean_ae (K n) (L n) μ ρ <|
    (hn μ).mono fun d hd flag hgeom ↦ hd ρ flag hgeom
end AbunLP
end

section
open Filter MeasureTheory Set StableMarriage
open scoped BigOperators ENNReal
namespace AbunLP
theorem RealizesDirectedCycle.eq_of_mem_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → Option ι} {σ τ : Equiv.Perm ι} (hσ : RealizesDirectedCycle f σ)
    (hτ : RealizesDirectedCycle f τ) {i : ι} (hiσ : i ∈ σ.support)
    (hiτ : i ∈ τ.support) : σ = τ := by
  have hagree (j : ι) (hjσ : j ∈ σ.support) (hjτ : j ∈ τ.support) : σ j = τ j :=
    Option.some.inj ((hσ.2 j hjσ).symm.trans (hτ.2 j hjτ))
  have horbit (k : ℕ) : (σ ^ k) i = (τ ^ k) i ∧
      (σ ^ k) i ∈ σ.support ∧ (τ ^ k) i ∈ τ.support := by
    induction k with
    | zero => simpa using And.intro (rfl : i = i) (And.intro hiσ hiτ)
    | succ k ih =>
      obtain ⟨heq, hs, ht⟩ := ih
      simp only [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨(hagree _ hs (heq ▸ ht)).trans (congrArg τ heq),
        Equiv.Perm.apply_mem_support.mpr hs, Equiv.Perm.apply_mem_support.mpr ht⟩
  apply Equiv.ext
  intro j
  by_cases hj : j ∈ σ.support
  · obtain ⟨k, hk⟩ := hσ.1.exists_pow_eq
      (Equiv.Perm.mem_support.mp hiσ) (Equiv.Perm.mem_support.mp hj)
    apply hagree j hj
    rw [← hk, (horbit k).1]
    exact (horbit k).2.2
  · have hjτ : j ∉ τ.support := by
      intro hjτ
      obtain ⟨k, hk⟩ := hτ.1.exists_pow_eq
        (Equiv.Perm.mem_support.mp hiτ) (Equiv.Perm.mem_support.mp hjτ)
      apply hj
      rw [← hk, ← (horbit k).1]
      exact (horbit k).2.1
    exact (Equiv.Perm.notMem_support.mp hj).trans (Equiv.Perm.notMem_support.mp hjτ).symm
theorem RealizesDirectedCycle.disjoint_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ι → Option ι} {σ τ : Equiv.Perm ι} (hσ : RealizesDirectedCycle f σ)
    (hτ : RealizesDirectedCycle f τ) (hne : σ ≠ τ) : Disjoint σ.support τ.support := xm.mpr fun _ hiσ hiτ ↦ hne (RealizesDirectedCycle.eq_of_mem_support hσ hτ hiσ hiτ)
end AbunLP
end

end
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem OMA.solution : OMA.R_LennonPittel_lennon_pittel_conjecture_R3_H2_R1_H2_R1_H1_R1.H1 :=
  @AbunLP.eventually_localPivotMeanFloor_le_conditionalMean_ae'
