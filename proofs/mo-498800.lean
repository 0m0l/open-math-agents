import OMAStatements.S_mo_498800
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel

open OMA.S_mo_498800 MeasureTheory Set Filter Metric
open scoped Topology RealInnerProductSpace

noncomputable section

local instance dualMeasurableSpace {d N : ℕ} : MeasurableSpace (Dual d N) :=
  borel _
local instance dualBorelSpace {d N : ℕ} : BorelSpace (Dual d N) :=
  ⟨rfl⟩

local instance bilinearTopologicalAddGroup {d N : ℕ} :
    IsTopologicalAddGroup (Bilinear d N) :=
  ContinuousLinearMap.topologicalAddGroup

local instance bilinearContinuousAdd {d N : ℕ} : ContinuousAdd (Bilinear d N) :=
  (bilinearTopologicalAddGroup (d := d) (N := N)).toContinuousAdd

local instance bilinearContinuousSub {d N : ℕ} : ContinuousSub (Bilinear d N) :=
  IsTopologicalAddGroup.to_continuousSub (G := Bilinear d N)

namespace OMA.S_mo_498800

variable {d N : ℕ} {μ : Measure (Point d)}

private lemma distinctOpen : IsOpen (distinct (d := d) (N := N)) := by
  classical
  have he : distinct (d := d) (N := N) =
      ⋂ i : Fin N, ⋂ j : Fin N, if i = j then univ else {x | x i ≠ x j} := by
    ext x
    simp only [distinct, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h i j
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using (h.ne hij)
    · intro h i j heq
      by_contra hij
      simpa [hij, heq] using h i j
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  split
  · exact isOpen_univ
  · exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)

private lemma continuous_squaredLeft (z : Point d) :
    Continuous (fun y => squaredDistance y z) := by
  unfold squaredDistance
  fun_prop

private lemma continuous_squaredRight (y : Point d) (i : Fin N) :
    Continuous (fun x : Config d N => squaredDistance y (x i)) := by
  unfold squaredDistance
  fun_prop

private lemma measurable_cell (x : Config d N) (i : Fin N) :
    MeasurableSet (cell x i) := by
  classical
  have he : cell x i =
      ⋂ j : Fin N, if j = i then univ else
        {y | squaredDistance y (x i) < squaredDistance y (x j)} := by
    ext y
    simp only [cell, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h j
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h j hj
    · intro h j hj
      simpa [hj] using h j
  rw [he]
  apply MeasurableSet.iInter
  intro j
  split
  · exact MeasurableSet.univ
  · exact (isOpen_lt (continuous_squaredLeft _) (continuous_squaredLeft _)).measurableSet

private lemma measurable_mark (x : Config d N) (i : Fin N) :
    Measurable (mark x i) :=
  measurable_const.indicator (measurable_cell x i)

private lemma mark_bounds (x : Config d N) (i : Fin N) (y : Point d) :
    0 ≤ mark x i y ∧ mark x i y ≤ 1 := by
  classical
  by_cases h : y ∈ cell x i <;> simp [mark, h]

/-- Equidistance from two distinct sites is a proper affine hyperplane. -/
private lemma volume_tie (p q : Point d) (hpq : p ≠ q) :
    volume {y : Point d | squaredDistance y p = squaredDistance y q} = 0 := by
  let L : Point d →L[ℝ] ℝ := innerSL ℝ (p - q)
  let c : ℝ := (‖p‖ ^ 2 - ‖q‖ ^ 2) / 2
  let H := (affineSpan ℝ ({c} : Set ℝ)).comap L.toLinearMap.toAffineMap
  have hLH : ∀ y : Point d, y ∈ H ↔ L y = c := by
    intro y
    change L y ∈ affineSpan ℝ ({c} : Set ℝ) ↔ L y = c
    exact AffineSubspace.mem_affineSpan_singleton _ _
  have hn : H ≠ ⊤ := by
    intro h
    have hall (y : Point d) : L y = c := (hLH y).1 (by simp [h])
    have hz : c = 0 := by simpa using (hall 0).symm
    have hp : 0 < ⟪p - q, p - q⟫ :=
      real_inner_self_pos.mpr (sub_ne_zero.mpr hpq)
    have h0 := hall (p - q)
    rw [hz] at h0
    exact hp.ne' h0
  refine measure_mono_null (t := (H : Set (Point d))) ?_ (Measure.addHaar_affineSubspace volume H hn)
  intro y hy
  apply (hLH y).2
  change ⟪p - q, y⟫ = (‖p‖ ^ 2 - ‖q‖ ^ 2) / 2
  change ‖p - y‖ ^ 2 = ‖q - y‖ ^ 2 at hy
  rw [norm_sub_sq_real, norm_sub_sq_real] at hy
  rw [inner_sub_left]
  linarith

private lemma ae_no_ties (hμ : μ ≪ (volume : Measure (Point d)))
    (x : Config d N) (hx : x ∈ distinct) :
    ∀ᵐ y ∂μ, ∀ i j : Fin N, i ≠ j →
      squaredDistance y (x i) ≠ squaredDistance y (x j) := by
  classical
  simp only [ae_all_iff]
  intro i j hij
  rw [ae_iff]
  push Not
  exact hμ (volume_tie (x i) (x j) (hx.ne hij))

private lemma eventually_comparison (x : Config d N) (y : Point d) (i j : Fin N)
    (h : squaredDistance y (x i) < squaredDistance y (x j)) :
    ∀ᶠ z in 𝓝 x, squaredDistance y (z i) < squaredDistance y (z j) :=
  (isOpen_lt (continuous_squaredRight y i)
    (continuous_squaredRight y j)).mem_nhds h

private lemma eventually_cell (x : Config d N) (y : Point d) (i : Fin N)
    (h : y ∈ cell x i) : ∀ᶠ z in 𝓝 x, y ∈ cell z i := by
  classical
  have hs (j : Fin N) : ∀ᶠ z : Config d N in 𝓝 x, j ≠ i →
      squaredDistance y (z i) < squaredDistance y (z j) := by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => False.elim (h hj)
    · exact (eventually_comparison x y i j (h j hj)).mono fun _ hlt _ => hlt
  exact Filter.eventually_all.mpr hs

private lemma eventually_mark (x : Config d N) (y : Point d) (i : Fin N)
    (hy : ∀ j k : Fin N, j ≠ k → squaredDistance y (x j) ≠ squaredDistance y (x k)) :
    (fun z : Config d N => mark z i y) =ᶠ[𝓝 x] fun _ => mark x i y := by
  classical
  by_cases h : y ∈ cell x i
  · filter_upwards [eventually_cell x y i h] with z hz
    simp [mark, h, hz]
  · change ¬ (∀ j ≠ i, squaredDistance y (x i) < squaredDistance y (x j)) at h
    push Not at h
    obtain ⟨j, hj, hle⟩ := h
    have hgt := lt_of_le_of_ne hle (hy j i hj)
    filter_upwards [eventually_comparison x y j i hgt] with z hz
    have hnot (w : Config d N) (hw : squaredDistance y (w j) < squaredDistance y (w i)) :
        y ∉ cell w i := fun hw' => (not_lt_of_ge hw.le) (hw' j hj)
    simp [mark, hnot z hz, hnot x hgt]

private lemma cellMass_eq_integral [IsFiniteMeasure μ] (x : Config d N) (i : Fin N) :
    cellMass μ x i = ∫ y, mark x i y ∂μ := by
  change cellMass μ x i = ∫ y, (cell x i).indicator (fun _ => (1 : ℝ)) y ∂μ
  rw [integral_indicator (measurable_cell x i), integral_const]
  simp [cellMass]

private lemma cellMass_continuous (hμ : μ ≪ (volume : Measure (Point d)))
    [IsFiniteMeasure μ] (i : Fin N) : ContinuousOn (fun x => cellMass μ x i) distinct := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  simp only [ContinuousAt, cellMass_eq_integral]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun z => (measurable_mark z i).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun z => Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mark_bounds z i y).1]
      exact (mark_bounds z i y).2
  · filter_upwards [ae_no_ties hμ x hx] with y hy
    exact tendsto_const_nhds.congr' (eventually_mark x y i hy).symm

private def pointGradient (x : Config d N) (y : Point d) : Dual d N :=
  ∑ i : Fin N, (2 * mark x i y) • row i (x i - y)

private def gradient (μ : Measure (Point d)) (x : Config d N) : Dual d N :=
  ∫ y, pointGradient x y ∂μ

private def pointLoss [NeZero N] (x : Config d N) (y : Point d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => squaredDistance y (x i))

private lemma winner_loss [NeZero N] {x : Config d N} {y : Point d} {i : Fin N}
    (h : y ∈ cell x i) : pointLoss x y = squaredDistance y (x i) := by
  apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
  apply Finset.le_inf'
  intro j _
  by_cases hj : j = i
  · simp [hj]
  · exact (h j hj).le

private lemma pointGradient_measurable (x : Config d N) :
    Measurable (pointGradient x) := by
  unfold pointGradient
  exact Finset.measurable_sum _ (fun i _ =>
    (measurable_const.mul (measurable_mark x i)).smul
      ((row i).continuous.comp (continuous_const.sub continuous_id)).measurable)

private lemma hasFDerivAt_pointLoss [NeZero N] (x : Config d N) (y : Point d)
    (hy : ∀ i j : Fin N, i ≠ j →
      squaredDistance y (x i) ≠ squaredDistance y (x j)) :
    HasFDerivAt (fun z => pointLoss z y) (pointGradient x y) x := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin N => squaredDistance y (x i))
  have hwin : y ∈ cell x i := by
    intro j hj
    apply lt_of_le_of_ne _ (hy i j hj.symm)
    rw [← hi]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  have he : pointGradient x y = 2 • row i (x i - y) := by
    unfold pointGradient
    rw [Finset.sum_eq_single i]
    · rw [show mark x i y = 1 from Set.indicator_of_mem hwin _, mul_one]
      simp only [two_smul]
    · intro j _ hj
      have hnot : y ∉ cell x j := fun h => (not_lt_of_ge (hwin j hj).le) (h i hj.symm)
      simp [mark, hnot]
    · simp
  rw [he]
  let L : Config d N →L[ℝ] Point d := ContinuousLinearMap.proj i
  have hL : HasFDerivAt (fun z => L z) L x := L.hasFDerivAt
  have hd := (hL.sub_const y).norm_sq
  have hd' : HasFDerivAt (fun z : Config d N => squaredDistance y (z i))
      (2 • row i (x i - y)) x := hd
  apply hd'.congr_of_eventuallyEq
  filter_upwards [eventually_cell x y i hwin] with z hz
  exact winner_loss hz


private lemma integrable_norm [IsFiniteMeasure μ]
    (h₂ : Integrable (fun y : Point d => ‖y‖ ^ 2) μ) :
    Integrable (fun y : Point d => ‖y‖) μ := by
  refine (h₂.add (integrable_const 1)).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_of_nonneg (norm_nonneg y)]
  change ‖y‖ ≤ ‖y‖ ^ 2 + 1
  nlinarith [sq_nonneg (‖y‖ - 1)]

private lemma pointLoss_measurable [NeZero N] (x : Config d N) :
    Measurable (pointLoss x) := by
  exact (Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun i _ => continuous_squaredLeft (x i))).measurable

private lemma pointLoss_integrable [NeZero N] [IsFiniteMeasure μ]
    (h₂ : Integrable (fun y : Point d => ‖y‖ ^ 2) μ) (x : Config d N) :
    Integrable (pointLoss x) μ := by
  have hi : Integrable (fun y : Point d => 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) μ :=
    (integrable_const _).add (h₂.const_mul 2)
  refine hi.mono' (pointLoss_measurable x).aestronglyMeasurable <|
    Eventually.of_forall fun y => ?_
  let i : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  have hnonneg : 0 ≤ pointLoss x y :=
    Finset.le_inf' _ _ (fun j _ => sq_nonneg _)
  have hmin : pointLoss x y ≤ ‖x i - y‖ ^ 2 :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have htri := (norm_sub_le (x i) y).trans
    (add_le_add_left (norm_le_pi_norm x i) _)
  rw [Real.norm_of_nonneg hnonneg]
  calc
    pointLoss x y ≤ ‖x i - y‖ ^ 2 := hmin
    _ ≤ (‖x‖ + ‖y‖) ^ 2 := by gcongr
    _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma inf_diff_le [NeZero N] (f g : Fin N → ℝ) (D : ℝ)
    (h : ∀ i, |f i - g i| ≤ D) :
    |Finset.univ.inf' Finset.univ_nonempty f -
      Finset.univ.inf' Finset.univ_nonempty g| ≤ D := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  obtain ⟨j, hj, hgj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have h1 := Finset.inf'_le g hi
  have h2 := Finset.inf'_le f hj
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [hfi]
    linarith [(abs_le.mp (h i)).1]
  · rw [hgj]
    linarith [(abs_le.mp (h j)).2]

private lemma pointLoss_lip [NeZero N] (x z : Config d N) (y : Point d)
    (hz : z ∈ ball x 1) :
    ‖pointLoss z y - pointLoss x y‖ ≤ (2 * (‖x‖ + ‖y‖) + 1) * ‖z - x‖ := by
  rw [Real.norm_eq_abs]
  apply inf_diff_le
  intro i
  rw [mem_ball, dist_eq_norm] at hz
  have hsub : ‖(z i - y) - (x i - y)‖ ≤ ‖z - x‖ := by
    rw [sub_sub_sub_cancel_right]
    exact norm_le_pi_norm (z - x) i
  have hn1 := (abs_norm_sub_norm_le (z i - y) (x i - y)).trans hsub
  have hn2 := (norm_sub_le (x i) y).trans (add_le_add_left (norm_le_pi_norm x i) _)
  have hzxy : ‖z i - y‖ ≤ ‖x i - y‖ + ‖z - x‖ := by
    linarith [(abs_le.mp hn1).2]
  have hn3 : ‖z i - y‖ + ‖x i - y‖ ≤ 2 * (‖x‖ + ‖y‖) + 1 := by
    linarith
  simp only [squaredDistance]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul hn3 hn1 (abs_nonneg _) (by positivity)

private lemma weightedRow_integrable [IsFiniteMeasure μ]
    (h₁ : Integrable (fun y : Point d => ‖y‖) μ) (i : Fin N) (p : Point d)
    {w : Point d → ℝ} (hw : Measurable w) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ y, ‖w y‖ ≤ K) :
    Integrable (fun y => w y • row i (p - y)) μ := by
  have hi : Integrable (fun y : Point d => (K * ‖row (d := d) i‖) * (‖p‖ + ‖y‖)) μ :=
    ((integrable_const _).add h₁).const_mul _
  refine hi.mono' (hw.smul ((row i).continuous.comp
      (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable ?_
  refine Eventually.of_forall fun y => ?_
  rw [norm_smul, mul_assoc]
  exact mul_le_mul (hb y)
    (((row i).le_opNorm (p - y)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le p y) (norm_nonneg _)))
    (norm_nonneg _) hK

private lemma mark_mul_norm (x : Config d N) (i : Fin N) (y : Point d) :
    ‖2 * mark x i y‖ ≤ 2 := by
  have h := mark_bounds x i y
  rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) h.1)]
  linarith [h.2]

private lemma pointGradient_integrable [IsFiniteMeasure μ]
    (h₁ : Integrable (fun y : Point d => ‖y‖) μ) (x : Config d N) :
    Integrable (pointGradient x) μ := by
  unfold pointGradient
  refine integrable_finsetSum (f := fun i y =>
    (2 * mark x i y) • row i (x i - y)) Finset.univ ?_
  intro i _
  exact weightedRow_integrable h₁ i (x i) (measurable_const.mul (measurable_mark x i))
    (by norm_num) (mark_mul_norm x i)

private lemma hasFDerivAt_distortion [NeZero N] [IsFiniteMeasure μ]
    (hμ : μ ≪ (volume : Measure (Point d)))
    (h₂ : Integrable (fun y : Point d => ‖y‖ ^ 2) μ)
    (x : Config d N) (hx : x ∈ distinct) :
    HasFDerivAt (distortion μ) (gradient μ x) x := by
  have hi : Integrable (fun y : Point d => 2 * (‖x‖ + ‖y‖) + 1) μ :=
    (((integrable_const _).add (integrable_norm h₂)).const_mul 2).add (integrable_const _)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip'
    (ball_mem_nhds x zero_lt_one)
    (fun z _ => (pointLoss_measurable z).aestronglyMeasurable)
    (pointLoss_integrable h₂ x) (pointGradient_measurable x).aestronglyMeasurable
    (Eventually.of_forall fun y z hz => pointLoss_lip x z y hz) hi
    ((ae_no_ties hμ x hx).mono fun y hy => hasFDerivAt_pointLoss x y hy)).2



private lemma switch_zero (x : Config d N) : cellSwitch μ x 0 = 0 := by
  simp [cellSwitch]

private lemma diagonal_continuous [IsFiniteMeasure μ]
    (hμ : μ ≪ (volume : Measure (Point d))) :
    ContinuousOn (diagonal (N := N) μ) distinct := by
  unfold diagonal
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  exact (continuousOn_const.mul (cellMass_continuous hμ i)).smul continuousOn_const

private lemma gradient_increment [IsFiniteMeasure μ]
    (h₁ : Integrable (fun y : Point d => ‖y‖) μ) (x h : Config d N) :
    gradient μ (x + h) - gradient μ x =
      cellSwitch μ x h + diagonal μ (x + h) h := by
  have hw (z : Config d N) (i : Fin N) (p : Point d) :
      Integrable (fun y => (2 * mark z i y) • row i (p - y)) μ :=
    weightedRow_integrable h₁ i p (measurable_const.mul (measurable_mark z i))
      (by norm_num) (mark_mul_norm z i)
  let switched (i : Fin N) (y : Point d) :=
    (2 * (mark (x + h) i y - mark x i y)) • row i (x i - y)
  have hs (i : Fin N) : Integrable (switched i) μ := by
    have hsub := (hw (x + h) i (x i)).sub (hw x i (x i))
    change Integrable (fun y => (2 * mark (x + h) i y) • row i (x i - y) -
      (2 * mark x i y) • row i (x i - y)) μ at hsub
    exact hsub.congr (Eventually.of_forall fun y => by
      simp only [switched]
      rw [mul_sub]
      exact (sub_smul (R := ℝ) (2 * mark (x + h) i y) (2 * mark x i y)
        (row i (x i - y))).symm)
  let diagonalTerm (i : Fin N) (y : Point d) := (2 * mark (x + h) i y) • row i (h i)
  have hd (i : Fin N) : Integrable (diagonalTerm i) μ := by
    refine (integrable_const (2 * ‖row i (h i)‖)).mono' ?_ ?_
    · exact ((measurable_const.mul (measurable_mark (x + h) i)).smul
        measurable_const).aestronglyMeasurable
    · exact Eventually.of_forall fun y => by
        simp only [diagonalTerm, norm_smul]
        exact mul_le_mul_of_nonneg_right (mark_mul_norm (x + h) i y) (norm_nonneg _)
  have hdint : diagonal μ (x + h) h = ∫ y, ∑ i : Fin N, diagonalTerm i y ∂μ := by
    rw [integral_finsetSum _ (fun i _ => hd i)]
    simp only [diagonal, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [diagonalTerm, integral_smul_const]
    rw [integral_const_mul, ← cellMass_eq_integral]
  rw [gradient, gradient, ← integral_sub (pointGradient_integrable h₁ _)
    (pointGradient_integrable h₁ _), cellSwitch, hdint]
  change (∫ y, pointGradient (x + h) y - pointGradient x y ∂μ) =
    (∫ y, ∑ i : Fin N, switched i y ∂μ) + (∫ y, ∑ i : Fin N, diagonalTerm i y ∂μ)
  rw [← integral_add (integrable_finsetSum _ (fun i _ => hs i))
      (integrable_finsetSum _ (fun i _ => hd i))]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.add_apply, pointGradient, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [switched, diagonalTerm,
    show x i + h i - y = (x i - y) + h i by abel, map_add, smul_add]
  rw [mul_sub, sub_smul (R := ℝ) (2 * mark (x + h) i y) (2 * mark x i y)
    (row i (x i - y))]
  abel

/-- The mass term contributes its value at the unperturbed configuration. -/
private lemma hasFDerivAt_diagonal_increment [IsFiniteMeasure μ]
    (hμ : μ ≪ (volume : Measure (Point d))) (x : Config d N) (hx : x ∈ distinct) :
    HasFDerivAt (fun h : Config d N => diagonal μ (x + h) h) (diagonal μ x) 0 := by
  have hc : ContinuousAt (diagonal μ) x :=
    (diagonal_continuous hμ x hx).continuousAt (distinctOpen.mem_nhds hx)
  have ht : Tendsto (fun h : Config d N => ‖diagonal μ (x + h) - diagonal μ x‖)
      (𝓝 0) (𝓝 0) := by
    have htr : Tendsto (fun h : Config d N => x + h) (𝓝 0) (𝓝 x) := by
      have hc' : Continuous (fun h : Config d N => x + h) := by fun_prop
      simpa only [add_zero] using hc'.tendsto 0
    have hdiff := (hc.tendsto.comp htr).sub (tendsto_const_nhds
      (x := diagonal μ x) (f := 𝓝 (0 : Config d N)))
    have hnorm : Continuous (fun A : Bilinear d N => ‖A‖) :=
      @continuous_norm (Bilinear d N) (by infer_instance)
    have hnormdiff := (hnorm.tendsto (diagonal μ x - diagonal μ x)).comp hdiff
    have hzero : diagonal μ x - diagonal μ x = 0 := sub_self (diagonal μ x)
    rw [hzero, ContinuousLinearMap.opNorm_zero] at hnormdiff
    exact hnormdiff
  rw [hasFDerivAt_iff_tendsto]
  simp only [sub_zero, map_zero]
  refine squeeze_zero (fun h => by positivity) (fun h => ?_) ht
  change ‖h‖⁻¹ * ‖(diagonal μ (x + h) - diagonal μ x) h‖ ≤ _
  calc
    ‖h‖⁻¹ * ‖(diagonal μ (x + h) - diagonal μ x) h‖
      ≤ ‖h‖⁻¹ * (‖diagonal μ (x + h) - diagonal μ x‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
    _ ≤ ‖diagonal μ (x + h) - diagonal μ x‖ := by
      by_cases hh : ‖h‖ = 0
      · rw [hh, inv_zero, zero_mul]
        exact norm_nonneg (diagonal μ (x + h) - diagonal μ x)
      · rw [mul_left_comm, inv_mul_cancel₀ hh, mul_one]

private lemma switch_hasFDerivAt_iff (x : Config d N) (B : Bilinear d N) :
    HasFDerivAt (cellSwitch μ x) B 0 ↔
      Tendsto (fun h : Config d N => ‖h‖⁻¹ * ‖cellSwitch μ x h - B h‖) (𝓝 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_tendsto, switch_zero]
  simp

private lemma gradient_derivative_iff [IsFiniteMeasure μ]
    (hμ : μ ≪ (volume : Measure (Point d)))
    (h₁ : Integrable (fun y : Point d => ‖y‖) μ)
    (x : Config d N) (hx : x ∈ distinct) (B : Bilinear d N) :
    HasFDerivAt (gradient μ) (diagonal μ x + B) x ↔
      HasFDerivAt (cellSwitch μ x) B 0 := by
  have he (h : Config d N) :
      gradient μ (x + h) - gradient μ x =
        cellSwitch μ x h + diagonal μ (x + h) h :=
    gradient_increment h₁ x h
  have hd := hasFDerivAt_diagonal_increment hμ x hx
  have heq : HasFDerivAt (fun h : Config d N => gradient μ (x + h))
      (diagonal μ x + B) 0 ↔ HasFDerivAt (gradient μ) (diagonal μ x + B) x := by
    simpa only [add_zero] using
      (hasFDerivAt_comp_add_left (f := gradient μ) (f' := diagonal μ x + B) (x := 0) x)
  rw [← heq]
  constructor
  · intro hg
    have hp := (hg.sub_const (gradient μ x)).sub hd
    have hf : (fun h => gradient μ (x + h) - gradient μ x - diagonal μ (x + h) h) =
        cellSwitch μ x := by
      funext h
      rw [he h, add_sub_cancel_right]
    change HasFDerivAt
      (fun h => gradient μ (x + h) - gradient μ x - diagonal μ (x + h) h)
      (diagonal μ x + B - diagonal μ x) 0 at hp
    rwa [hf, show diagonal μ x + B - diagonal μ x = B from
      add_sub_cancel_left (G := Bilinear d N) (diagonal μ x) B] at hp
  · intro hs
    have hp := (hs.add hd).add_const (gradient μ x)
    have hf : (fun h => cellSwitch μ x h + diagonal μ (x + h) h + gradient μ x) =
        fun h => gradient μ (x + h) := by
      funext h
      rw [← he h, sub_add_cancel]
    change HasFDerivAt
      (fun h => cellSwitch μ x h + diagonal μ (x + h) h + gradient μ x)
      (B + diagonal μ x) 0 at hp
    rwa [hf, add_comm B] at hp

private lemma row_apply (i : Fin N) (p : Point d) (w : Config d N) :
    row i p w = ⟪p, w i⟫ := rfl

private lemma diagonal_coordinate (x : Config d N) (a b : Fin N × Fin d) :
    diagonal μ x (coordinate b) (coordinate a) =
      if a = b then 2 * cellMass μ x a.1 else 0 := by
  classical
  rcases a with ⟨i, k⟩
  rcases b with ⟨j, l⟩
  simp only [diagonal, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [coordinate, Pi.single_eq_same, row_apply]
    by_cases hij : i = j
    · subst j
      simp only [Pi.single_eq_same, EuclideanSpace.inner_single_left, map_one, one_mul,
        PiLp.single_apply, Prod.mk.injEq, true_and]
      by_cases hkl : k = l
      · simp [hkl]
      · simp [hkl, Ne.symm hkl]
    · simp [hij]
  · intro u _ hu
    simp [coordinate, Pi.single_eq_of_ne hu]
  · simp

private lemma switch_entry_limit (x : Config d N) (B : Bilinear d N)
    (hB : HasFDerivAt (cellSwitch μ x) B 0) (a b : Fin N × Fin d) :
    limUnder (𝓝[≠] (0 : ℝ))
        (fun t => cellSwitch μ x (t • coordinate b) (coordinate a) / t) =
      B (coordinate b) (coordinate a) := by
  let eval := ContinuousLinearMap.apply ℝ ℝ (coordinate (d := d) (N := N) a)
  have ht : HasDerivAt (fun t : ℝ => t • coordinate b) (coordinate b) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (coordinate b)
  have hBd := hB.comp_hasDerivAt_of_eq 0 ht (zero_smul ℝ (coordinate b)).symm
  have hev := eval.hasFDerivAt.comp_hasDerivAt 0 hBd
  apply Filter.Tendsto.limUnder_eq
  simpa [eval, switch_zero, div_eq_mul_inv, mul_comm] using hev.tendsto_slope_zero

private lemma contDiffOn_one_iff {f : Config d N → Dual d N} :
    ContDiffOn ℝ 1 f distinct ↔
      DifferentiableOn ℝ f distinct ∧ ContinuousOn (fderiv ℝ f) distinct := by
  simpa using (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (f := f) distinctOpen)

end OMA.S_mo_498800

theorem OMA.solution : type_of% @OMA.S_mo_498800.main := by
  classical
  intro d N hN hd E g hE hconn hmeas μ hmass h₂
  let : IsProbabilityMeasure μ := ⟨hmass⟩
  have hμ : μ ≪ (volume : Measure (Point d)) :=
    (withDensity_absolutelyContinuous _ _).trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have h₁ := integrable_norm h₂
  have hg (x : Config d N) (hx : x ∈ distinct) :
      HasFDerivAt (distortion μ) (gradient μ x) x :=
    hasFDerivAt_distortion hμ h₂ x hx
  have hEq : EqOn (fderiv ℝ (distortion (N := N) μ)) (gradient μ) distinct :=
    fun x hx => (hg x hx).fderiv
  have hdiff : DifferentiableOn ℝ (distortion (N := N) μ) distinct :=
    fun x hx => (hg x hx).differentiableAt.differentiableWithinAt
  have hCD : ContDiffOn ℝ 2 (distortion (N := N) μ) distinct ↔
      ContDiffOn ℝ 1 (gradient (N := N) μ) distinct := by
    have h := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := 1)
      (f := distortion (N := N) μ) distinctOpen
    rw [contDiffOn_congr hEq] at h
    simpa [one_add_one_eq_two, hdiff] using h
  have hdiag : ContinuousOn (diagonal (N := N) μ) distinct := diagonal_continuous hμ
  have hcriterion :
      ContDiffOn ℝ 2 (distortion (N := N) μ) distinct ↔
        ∃ B, ContinuousSwitchField (N := N) μ B := by
    rw [hCD, contDiffOn_one_iff]
    constructor
    · rintro ⟨hgd, hgc⟩
      refine ⟨fun x => fderiv ℝ (gradient μ) x - diagonal μ x, hgc.sub hdiag, ?_⟩
      intro x hx
      apply (switch_hasFDerivAt_iff x _).1
      apply (gradient_derivative_iff hμ h₁ x hx _).1
      have hgdAt := (hgd x hx).differentiableAt (distinctOpen.mem_nhds hx)
      have he : diagonal μ x + (fderiv ℝ (gradient μ) x - diagonal μ x) =
          fderiv ℝ (gradient μ) x := by
        rw [add_comm (diagonal μ x)]
        exact sub_add_cancel (G := Bilinear d N) (fderiv ℝ (gradient μ) x) (diagonal μ x)
      rw [he]
      exact hgdAt.hasFDerivAt
    · rintro ⟨B, hBc, hB⟩
      have hG (x : Config d N) (hx : x ∈ distinct) :
          HasFDerivAt (gradient μ) (diagonal μ x + B x) x :=
        (gradient_derivative_iff hμ h₁ x hx _).2
          ((switch_hasFDerivAt_iff x _).2 (hB x hx))
      refine ⟨fun x hx => (hG x hx).differentiableAt.differentiableWithinAt, ?_⟩
      exact (hdiag.add hBc).congr (fun x hx => (hG x hx).fderiv)
  refine ⟨hcriterion, ?_⟩
  intro h x hx a b
  obtain ⟨B, _, hB⟩ := hcriterion.1 h
  have hs := (switch_hasFDerivAt_iff x (B x)).2 (hB x hx)
  have hG := (gradient_derivative_iff hμ h₁ x hx (B x)).2 hs
  have hF : HasFDerivAt (fderiv ℝ (distortion μ)) (diagonal μ x + B x) x :=
    hG.congr_of_eventuallyEq
      ((show ∀ᶠ z in 𝓝 x, z ∈ distinct from distinctOpen.mem_nhds hx).mono
        (fun z hz => hEq hz))
  simp only [hessian, hF.fderiv, add_apply, diagonal_coordinate,
    switch_entry_limit x (B x) hs]

end
