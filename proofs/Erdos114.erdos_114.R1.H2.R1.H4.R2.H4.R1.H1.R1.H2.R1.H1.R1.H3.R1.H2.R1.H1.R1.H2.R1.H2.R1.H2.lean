import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
Complete kernel-verified proof of Eremenko-Hayman H1 for Erdos Problem 114
(OMA.R_Erdos114_erdos_114_R1.H1): Lemma 4 (prover-b) + Zero-Beltrami Lemma 5 (prover-a).
-/

section Lemma4Part
/-
Continuity of Hausdorff lemniscate length for fixed-degree monic complex polynomials
(Eremenko-Hayman, Michigan Math. J. 46 (1999), Lemma 4 continuity) and the circle-integral
representation via pointwise inverse-branch convergence.

Private Erdős 114 Prize Squad component (100% original from-scratch Lean 4 formalization).
-/

namespace OMA.Erdos114Lemma4

open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

noncomputable section

-- ============================================================================
-- Section 1: 1D Hausdorff measure of injective C^1 curves in ℂ
-- ============================================================================

lemma hausdorffMeasure_one_finite_eq_zero {s : Set ℂ} (hs : s.Finite) :
    (μH[1] : Measure ℂ) s = 0 := by
  have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
  exact hs.measure_zero _

lemma hausdorffMeasure_one_image_le_of_norm_le {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ c * ‖x - y‖) :
    (μH[1] : Measure ℂ) (f '' s) ≤ ENNReal.ofReal c * volume s := by
  have hlip : LipschitzOnWith (Real.toNNReal c) f s := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simpa [dist_eq_norm, Real.coe_toNNReal c hc] using hf x hx y hy
  have h := hlip.hausdorffMeasure_image_le zero_le_one
  rw [ENNReal.rpow_one, hausdorffMeasure_real] at h
  exact h

lemma le_hausdorffMeasure_one_image_of_norm_ge {f : ℝ → ℂ} {s : Set ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ x ∈ s, ∀ y ∈ s, c * ‖x - y‖ ≤ ‖f x - f y‖) :
    ENNReal.ofReal c * volume s ≤ (μH[1] : Measure ℂ) (f '' s) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp
    · let g : ℂ → ℝ := Function.invFunOn f s
      have hleft : ∀ x ∈ s, g (f x) = x := by
        intro x hx
        have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
        have hmem : g (f x) ∈ s := Function.invFunOn_mem hx'
        have hfeq : f (g (f x)) = f x := Function.invFunOn_eq hx'
        have hle := hf (g (f x)) hmem x hx
        rw [hfeq, sub_self, norm_zero] at hle
        have h0 : ‖g (f x) - x‖ = 0 :=
          le_antisymm (by nlinarith [norm_nonneg (g (f x) - x)]) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) g (f '' s) := by
        refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
        rcases hu with ⟨x, hx, rfl⟩
        rcases hv with ⟨y, hy, rfl⟩
        rw [hleft x hx, hleft y hy, dist_eq_norm, dist_eq_norm,
          Real.coe_toNNReal c⁻¹ (inv_nonneg.mpr hc)]
        have h1 := hf x hx y hy
        rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
        exact h1
      have h1 := hlip.hausdorffMeasure_image_le zero_le_one
      rw [ENNReal.rpow_one, hausdorffMeasure_real] at h1
      have himg : g '' (f '' s) = s := by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [hleft y hy]
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
      rw [himg] at h1
      have hcoe : ((Real.toNNReal c⁻¹ : ℝ≥0) : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ :=
        ENNReal.ofReal_inv_of_pos hc_pos
      rw [hcoe] at h1
      have hne0 : ENNReal.ofReal c ≠ 0 := by
        simp [ENNReal.ofReal_eq_zero, not_le.mpr hc_pos]
      have hnetop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
      calc ENNReal.ofReal c * volume s
          ≤ ENNReal.ofReal c * ((ENNReal.ofReal c)⁻¹ * (μH[1] : Measure ℂ) (f '' s)) := by gcongr
        _ = (ENNReal.ofReal c * (ENNReal.ofReal c)⁻¹) * (μH[1] : Measure ℂ) (f '' s) := by
            rw [mul_assoc]
        _ = (μH[1] : Measure ℂ) (f '' s) := by
            rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul]

/-- Uniform grid partition of `[a, b]` into `M` subintervals `[t_j, t_{j+1}]`. -/
private def gridPt (a b : ℝ) (M : ℕ) (j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (M : ℝ))

private lemma gridPt_zero (a b : ℝ) (M : ℕ) : gridPt a b M 0 = a := by
  simp [gridPt]

private lemma gridPt_end (a b : ℝ) {M : ℕ} (hM : 0 < M) : gridPt a b M M = b := by
  unfold gridPt
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma gridPt_sub_succ (a b : ℝ) (M j : ℕ) :
    gridPt a b M (j + 1) - gridPt a b M j = (b - a) / (M : ℝ) := by
  unfold gridPt; push_cast; ring

private lemma gridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    gridPt a b M i ≤ gridPt a b M j := by
  unfold gridPt
  have hstep : 0 ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  nlinarith

private lemma gridPt_Icc_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

private lemma gridPt_Ioo_subset {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {j : ℕ} (hj : j < M) :
    Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Ioo a b := by
  intro x hx
  have hlo : a ≤ gridPt a b M j :=
    (gridPt_zero a b M).symm.trans_le (gridPt_mono hab M (Nat.zero_le j))
  have hhi : gridPt a b M (j + 1) ≤ b :=
    (gridPt_mono hab M (by omega : j + 1 ≤ M)).trans_eq (gridPt_end a b hM)
  exact ⟨lt_of_le_of_lt hlo hx.1, lt_of_lt_of_le hx.2 hhi⟩

private lemma Icc_eq_biUnion_grid {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) :
    Icc a b = ⋃ j ∈ Finset.range M, Icc (gridPt a b M j) (gridPt a b M (j + 1)) := by
  ext x
  simp only [mem_Icc, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hax, hxb⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, hM, ?_, ?_⟩ <;> simp [gridPt, le_antisymm hxb hax]
    · have hstep_pos : 0 < (b - a) / (M : ℝ) :=
        div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM)
      let k := min (M - 1) (Nat.floor ((x - a) / ((b - a) / (M : ℝ))))
      refine ⟨k, by omega, ?_, ?_⟩
      · unfold gridPt
        have hk : (k : ℝ) ≤ (x - a) / ((b - a) / (M : ℝ)) := by
          have h1 : (k : ℝ) ≤ (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          exact h1.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hax) (le_of_lt hstep_pos)))
        have hmul := (le_div_iff₀ hstep_pos).mp hk
        linarith
      · by_cases htop : M - 1 ≤ Nat.floor ((x - a) / ((b - a) / (M : ℝ)))
        · have hk : k = M - 1 := min_eq_left htop
          rw [hk, show M - 1 + 1 = M by omega, gridPt_end a b hM]
          exact hxb
        · have hk : k = Nat.floor ((x - a) / ((b - a) / (M : ℝ))) := min_eq_right (by omega)
          rw [hk]
          unfold gridPt
          have hltf : (x - a) / ((b - a) / (M : ℝ)) <
              (Nat.floor ((x - a) / ((b - a) / (M : ℝ))) : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hltf
          push_cast
          linarith
  · rintro ⟨j, hj, h1, h2⟩
    exact gridPt_Icc_subset hab hM hj ⟨h1, h2⟩

private lemma hausdorffMeasure_one_image_grid_sum {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M)
    {γ : ℝ → ℂ} (hcont : ContinuousOn γ (Icc a b)) (hinj : InjOn γ (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) =
      ∑ j ∈ Finset.range M, (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) := by
  let E : Set ℂ := γ '' (Finset.image (gridPt a b M) (Finset.range (M + 1)) : Set ℝ)
  have hE_zero : (μH[1] : Measure ℂ) E = 0 :=
    hausdorffMeasure_one_finite_eq_zero ((Finset.finite_toSet _).image γ)
  have hpiece_eq : ∀ j ∈ Finset.range M,
      (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) =
        (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j _
    have hdiff : γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆
        γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl ⟨x, ⟨h1, h2⟩, rfl⟩
    have hpair_zero : (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} = 0 :=
      hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _)
    refine le_antisymm ?_ (measure_mono (image_mono Ioo_subset_Icc_self))
    calc (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
        ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) ∪
            {γ (gridPt a b M j), γ (gridPt a b M (j + 1))}) := measure_mono hdiff
      _ ≤ (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} :=
          measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
          rw [hpair_zero, add_zero]
  have hmeas : ∀ j ∈ Finset.range M,
      MeasurableSet (γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro j hj
    have hj' : j < M := Finset.mem_range.mp hj
    have hle : gridPt a b M j ≤ gridPt a b M (j + 1) := gridPt_mono hab M (Nat.le_succ j)
    have hkc : IsCompact (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
      isCompact_Icc.image_of_continuousOn (hcont.mono (gridPt_Icc_subset hab hM hj'))
    have hset : γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1)) =
        (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) \
          {γ (gridPt a b M j), γ (gridPt a b M (j + 1))} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, Ioo_subset_Icc_self hx, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (left_mem_Icc.mpr hle)) h1
          linarith [hx.1]
        · have := hinj (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hx))
            (gridPt_Icc_subset hab hM hj' (right_mem_Icc.mpr hle)) h2
          linarith [hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hne⟩
        refine ⟨x, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hx.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne hx.2 fun h => hne (Or.inr (by rw [h]; rfl))
    rw [hset]
    exact hkc.measurableSet.diff ((Set.finite_singleton _).insert _).measurableSet
  have hdisj : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun j => γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have hxe : x = y := hinj (gridPt_Icc_subset hab hM hi' (Ioo_subset_Icc_self hx))
      (gridPt_Icc_subset hab hM hj' (Ioo_subset_Icc_self hy)) hxy.symm
    subst hxe
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hab M (show i + 1 ≤ j by omega)
      linarith [hx.2, hy.1]
    · have := gridPt_mono hab M (show j + 1 ≤ i by omega)
      linarith [hy.2, hx.1]
  have hunion : γ '' Icc a b ⊆
      (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Icc_eq_biUnion_grid hab hM] at hx
    rcases mem_iUnion₂.mp hx with ⟨j, hj, hxj⟩
    rw [Finset.mem_range] at hj
    rcases eq_or_lt_of_le hxj.1 with rfl | h1
    · exact Or.inr ⟨gridPt a b M j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
    · rcases eq_or_lt_of_le hxj.2 with rfl | h2
      · exact Or.inr ⟨gridPt a b M (j + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩), rfl⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, ⟨x, ⟨h1, h2⟩, rfl⟩⟩)
  have hrev : (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ⊆ γ '' Icc a b :=
    iUnion₂_subset fun j hj => image_mono (Ioo_subset_Icc_self.trans (gridPt_Icc_subset hab hM (Finset.mem_range.mp hj)))
  have heq_open : (μH[1] : Measure ℂ) (γ '' Icc a b) =
      (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (γ '' Icc a b)
        ≤ (μH[1] : Measure ℂ) ((⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) ∪ E) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ j ∈ Finset.range M, γ '' Ioo (gridPt a b M j) (gridPt a b M (j + 1))) +
            (μH[1] : Measure ℂ) E := measure_union_le _ _
      _ = _ := by rw [hE_zero, add_zero]
  rw [heq_open, measure_biUnion_finset hdisj hmeas]
  exact Finset.sum_congr rfl fun j hj => (hpiece_eq j hj).symm

/-- Exact 1D Hausdorff measure of an injective C^1 curve `γ : [a, b] → ℂ`. -/
theorem hausdorffMeasure_one_image_Icc_eq_integral {a b : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → ℂ} (hinj : InjOn γ (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Icc a b)) :
    (μH[1] : Measure ℂ) (γ '' Icc a b) = ENNReal.ofReal (∫ t in a..b, ‖γ' t‖) := by
  have hcont : ContinuousOn γ (Icc a b) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hint_nn : 0 ≤ ∫ t in a..b, ‖γ' t‖ :=
    intervalIntegral.integral_nonneg hab fun t _ => norm_nonneg _
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Icc_self, image_singleton, hausdorffMeasure_one_finite_eq_zero (Set.finite_singleton _),
      intervalIntegral.integral_same, ENNReal.ofReal_zero]
  have happrox : ∀ ε > 0,
      ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a)) ≤ (μH[1] : Measure ℂ) (γ '' Icc a b) ∧
      (μH[1] : Measure ℂ) (γ '' Icc a b) ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
    intro ε hε
    have huc : UniformContinuousOn γ' (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hcont'
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < (b - a) / δ := div_pos (sub_pos.mpr hlt) hδ_pos
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hstep_pos : 0 < (b - a) / (M : ℝ) := div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hM_pos)
    have hstep_lt : (b - a) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
      have := (div_lt_iff₀ hδ_pos).mp hM_gt
      linarith
    have hcell : ∀ j ∈ Finset.range M,
        ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) ≤
          (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ∧
        (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) ≤
          ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr (by linarith))
      have hmvt : ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
          ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ ≤ ε * ‖x - y‖ := by
        intro x hx y hy
        let g : ℝ → ℂ := fun t => γ t - (t : ℂ) * γ' t₀
        have hg_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt g (γ' t - γ' t₀) t := by
          intro t ht
          have h1 := hderiv t (hsub ht)
          have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * γ' t₀) (γ' t₀) t := by
            have hof : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
            simpa using hof.mul_const (γ' t₀)
          exact h1.sub h2
        have hg_bound : ∀ t ∈ Icc t₀ t₁, ‖deriv g t‖ ≤ ε := by
          intro t ht
          rw [(hg_deriv t ht).deriv]
          have hdist : dist t t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hlen]
          exact le_of_lt (by simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist)
        have hconv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hg_deriv t ht).differentiableAt) hg_bound hy hx
        have hgeq : g x - g y = (γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀ := by
          simp only [g, Complex.ofReal_sub]; ring
        rwa [hgeq] at hconv
      have hvol : volume (Icc t₀ t₁) = ENNReal.ofReal ((b - a) / (M : ℝ)) := by
        rw [Real.volume_Icc, hlen]
      constructor
      · have hlb := le_hausdorffMeasure_one_image_of_norm_ge (f := γ) (s := Icc t₀ t₁)
          (c := max 0 (‖γ' t₀‖ - ε)) (le_max_left _ _) (fun x hx y hy => ?_)
        · rw [hvol, ← ENNReal.ofReal_mul (le_max_left _ _)] at hlb
          exact hlb
        · rcases le_or_gt (‖γ' t₀‖ - ε) 0 with hneg | hpos
          · rw [max_eq_left hneg, zero_mul]; exact norm_nonneg _
          · rw [max_eq_right (le_of_lt hpos)]
            have hm := hmvt x hx y hy
            have htri : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ - ‖γ x - γ y‖ ≤
                ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ := by
              have h := norm_sub_norm_le (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)
              rwa [norm_sub_rev (((x - y : ℝ) : ℂ) * γ' t₀) (γ x - γ y)] at h
            have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
              rw [norm_mul, Complex.norm_real]
            nlinarith
      · have hub := hausdorffMeasure_one_image_le_of_norm_le (f := γ) (s := Icc t₀ t₁)
          (c := ‖γ' t₀‖ + ε) (by positivity) (fun x hx y hy => ?_)
        · rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at hub
          exact hub
        · have hm := hmvt x hx y hy
          have htri : ‖γ x - γ y‖ ≤ ‖(γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀‖ +
              ‖((x - y : ℝ) : ℂ) * γ' t₀‖ := by
            simpa using norm_add_le ((γ x - γ y) - ((x - y : ℝ) : ℂ) * γ' t₀)
              (((x - y : ℝ) : ℂ) * γ' t₀)
          have hnorm_eq : ‖((x - y : ℝ) : ℂ) * γ' t₀‖ = ‖x - y‖ * ‖γ' t₀‖ := by
            rw [norm_mul, Complex.norm_real]
          nlinarith
    have hint_grid : ∫ t in a..b, ‖γ' t‖ =
        ∑ j ∈ Finset.range M, ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := fun t => ‖γ' t‖)
        (a := gridPt a b M) (n := M) fun j hj => by
          have hsub_u : uIcc (gridPt a b M j) (gridPt a b M (j + 1)) ⊆ Icc a b := by
            rw [uIcc_of_le (gridPt_mono hab M (Nat.le_succ j))]
            exact gridPt_Icc_subset hab hM_pos hj
          exact (hcont'.norm.mono hsub_u).intervalIntegrable
      rw [gridPt_zero, gridPt_end a b hM_pos] at h
      exact h.symm
    have hriem : ∀ j ∈ Finset.range M,
        (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ)) ≤
          ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ∧
        ∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖ ≤
          (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ)) := by
      intro j hj
      have hj' : j < M := Finset.mem_range.mp hj
      have hsub := gridPt_Icc_subset hab hM_pos hj'
      set t₀ := gridPt a b M j
      set t₁ := gridPt a b M (j + 1)
      have hle : t₀ ≤ t₁ := gridPt_mono hab M (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b - a) / (M : ℝ) := gridPt_sub_succ a b M j
      have ht0_mem : t₀ ∈ Icc a b := hsub (left_mem_Icc.mpr hle)
      have hi1 : IntervalIntegrable (fun t => ‖γ' t‖) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc a b := by rw [uIcc_of_le hle]; exact hsub
        exact (hcont'.norm.mono hsub_u).intervalIntegrable
      have hdiff_le : ∀ t ∈ Icc t₀ t₁, ‖γ' t₀‖ - ε ≤ ‖γ' t‖ ∧ ‖γ' t‖ ≤ ‖γ' t₀‖ + ε := by
        intro t ht
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2, hlen]
        have h1 : ‖γ' t - γ' t₀‖ < ε := by
          simpa [dist_eq_norm] using hδ t (hsub ht) t₀ ht0_mem hdist
        have h2 : |‖γ' t‖ - ‖γ' t₀‖| ≤ ‖γ' t - γ' t₀‖ := abs_norm_sub_norm_le _ _
        rw [abs_le] at h2
        constructor <;> linarith
      constructor
      · have h := intervalIntegral.integral_mono_on hle intervalIntegrable_const hi1
          fun t ht => (hdiff_le t ht).1
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
        linarith
      · have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const
          fun t ht => (hdiff_le t ht).2
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
        linarith
    rw [hausdorffMeasure_one_image_grid_sum hab hM_pos hcont hinj]
    have hsum_step : ∑ _j ∈ Finset.range M, ((b - a) / (M : ℝ)) = b - a := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    constructor
    · calc ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - 2 * ε * (b - a))
          ≤ ENNReal.ofReal (∑ j ∈ Finset.range M,
              max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hint_grid]
            have h1 : ∑ j ∈ Finset.range M,
                (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                2 * ε * (b - a) =
                ∑ j ∈ Finset.range M,
                  ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) -
                    2 * ε * ((b - a) / (M : ℝ))) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_step]
            rw [h1]
            refine Finset.sum_le_sum fun j hj => ?_
            have hr := (hriem j hj).2
            have hm : ‖γ' (gridPt a b M j)‖ - ε ≤ max 0 (‖γ' (gridPt a b M j)‖ - ε) :=
              le_max_right _ _
            nlinarith
        _ = ∑ j ∈ Finset.range M,
              ENNReal.ofReal (max 0 (‖γ' (gridPt a b M j)‖ - ε) * ((b - a) / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; exact mul_nonneg (le_max_left _ _) (le_of_lt hstep_pos)
        _ ≤ ∑ j ∈ Finset.range M,
              (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1))) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).1
    · calc ∑ j ∈ Finset.range M,
              (μH[1] : Measure ℂ) (γ '' Icc (gridPt a b M j) (gridPt a b M (j + 1)))
          ≤ ∑ j ∈ Finset.range M,
              ENNReal.ofReal ((‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) :=
            Finset.sum_le_sum fun j hj => (hcell j hj).2
        _ = ENNReal.ofReal (∑ j ∈ Finset.range M,
              (‖γ' (gridPt a b M j)‖ + ε) * ((b - a) / (M : ℝ))) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _; positivity
        _ ≤ ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) + 2 * ε * (b - a)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hint_grid]
            have h1 : ∑ j ∈ Finset.range M,
                (∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                2 * ε * (b - a) =
                ∑ j ∈ Finset.range M,
                  ((∫ t in (gridPt a b M j)..(gridPt a b M (j + 1)), ‖γ' t‖) +
                    2 * ε * ((b - a) / (M : ℝ))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_step]
            rw [h1]
            refine Finset.sum_le_sum fun j hj => ?_
            have hr := (hriem j hj).1
            nlinarith
  have hfin : (μH[1] : Measure ℂ) (γ '' Icc a b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (happrox 1 one_pos).2
  apply (ENNReal.toReal_eq_toReal_iff' hfin ENNReal.ofReal_ne_top).mp
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hub := (happrox _ hε).2
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    rw [ENNReal.toReal_ofReal hint_nn]
    have hcalc : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have : b - a ≠ 0 := by linarith
      field_simp
    linarith
  · refine le_of_forall_pos_le_add fun η hη => ?_
    have hε : 0 < η / (2 * (b - a)) := div_pos hη (by linarith)
    have hlb := (happrox _ hε).1
    have htr := ENNReal.toReal_mono hfin hlb
    rw [ENNReal.toReal_ofReal hint_nn]
    have hcalc : 2 * (η / (2 * (b - a))) * (b - a) = η := by
      have : b - a ≠ 0 := by linarith
      field_simp
    rw [hcalc] at htr
    have hle_of : (∫ t in a..b, ‖γ' t‖) - η ≤ (ENNReal.ofReal ((∫ t in a..b, ‖γ' t‖) - η)).toReal := by
      by_cases hneg : 0 ≤ (∫ t in a..b, ‖γ' t‖) - η
      · rw [ENNReal.toReal_ofReal hneg]
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hneg), ENNReal.toReal_zero]
        linarith
    linarith

-- ============================================================================
-- Section 2: Lemma 1 (line intersections <= 2n), Lemma 2 (1D projection),
--            and Weak Cartan Lemma 3 (root-ball covering)
-- ============================================================================

/-- Every horizontal line `Im z = y₀` meets `Erdos114.lemniscate q` in at most `2 * n` points. -/
theorem lemniscate_inter_im_subset_finset {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdeg : q.natDegree = n) (y₀ : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z ∈ Erdos114.lemniscate q | z.im = y₀} ⊆ (F : Set ℂ) := by
  let qbar : ℂ[X] := q.map (starRingEnd ℂ)
  have hqbar_monic : qbar.Monic := hq.map (starRingEnd ℂ)
  have hqbar_deg : qbar.natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective, hdeg]
  let p₁ : ℂ[X] := q.comp (X + C ((y₀ : ℂ) * Complex.I))
  let p₂ : ℂ[X] := qbar.comp (X - C ((y₀ : ℂ) * Complex.I))
  have hp1_monic : p₁.Monic :=
    hq.comp (Polynomial.monic_X_add_C _) (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero)
  have hp2_monic : p₂.Monic :=
    hqbar_monic.comp (Polynomial.monic_X_sub_C _) (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
  have hp1_deg : p₁.natDegree = n := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, hdeg, mul_one]
  have hp2_deg : p₂.natDegree = n := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, hqbar_deg, mul_one]
  let R : ℂ[X] := p₁ * p₂ - 1
  have hprod_deg : (p₁ * p₂).natDegree = 2 * n := by
    rw [hp1_monic.natDegree_mul hp2_monic, hp1_deg, hp2_deg]; omega
  have hR_deg : R.natDegree = 2 * n := by
    have : (1 : ℂ[X]).natDegree < (p₁ * p₂).natDegree := by simp [hprod_deg]; omega
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt this).trans hprod_deg
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hR_deg; omega
  refine ⟨R.roots.toFinset.image (fun x => x + (y₀ : ℂ) * Complex.I), ?_, ?_⟩
  · calc (R.roots.toFinset.image (fun x => x + (y₀ : ℂ) * Complex.I)).card
        ≤ R.roots.toFinset.card := Finset.card_image_le
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' R
      _ = 2 * n := hR_deg
  · rintro z ⟨hz_lem, hz_im⟩
    have hz_eq : z = (z.re : ℂ) + (y₀ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_im]
    have hconj : starRingEnd ℂ z = (z.re : ℂ) - (y₀ : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hz_im]
    have hhom : Polynomial.eval₂ (starRingEnd ℂ) (starRingEnd ℂ z) q = starRingEnd ℂ (q.eval z) :=
      (Polynomial.hom_eval₂ q (RingHom.id ℂ) (starRingEnd ℂ) z).symm
    have hR_eval : R.eval (z.re : ℂ) = 0 := by
      simp only [R, p₁, p₂, qbar, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [← hz_eq, ← hconj, Polynomial.eval_map, hhom]
      have hnorm : ‖q.eval z‖ = 1 := hz_lem
      have hmul : q.eval z * starRingEnd ℂ (q.eval z) = ((‖q.eval z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, hnorm]
      simp
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(z.re : ℂ), ?_, hz_eq.symm⟩)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr hR_eval)

/-- Every vertical line `Re z = x₀` meets `Erdos114.lemniscate q` in at most `2 * n` points. -/
theorem lemniscate_inter_re_subset_finset {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdeg : q.natDegree = n) (x₀ : ℝ) :
    ∃ F : Finset ℂ, F.card ≤ 2 * n ∧ {z ∈ Erdos114.lemniscate q | z.re = x₀} ⊆ (F : Set ℂ) := by
  let lin : ℂ[X] := C (-Complex.I) * X
  have hlin_deg : lin.natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by simp), Polynomial.natDegree_X]
  have hlin_lc : lin.leadingCoeff = -Complex.I := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  let rot : ℂ[X] := C (Complex.I ^ n) * q.comp lin
  have hIn_ne : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
  have hcomp_lc : (q.comp lin).leadingCoeff = (-Complex.I) ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; exact Nat.one_ne_zero),
      hq.leadingCoeff, one_mul, hdeg, hlin_lc]
  have hrot_deg : rot.natDegree = n := by
    rw [Polynomial.natDegree_C_mul hIn_ne, Polynomial.natDegree_comp, hlin_deg, hdeg, mul_one]
  have hrot_monic : rot.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hcomp_lc, ← mul_pow]
    simp
  obtain ⟨F, hF_card, hF_sub⟩ := lemniscate_inter_im_subset_finset hn hrot_monic hrot_deg x₀
  refine ⟨F.image (fun w => -Complex.I * w), Finset.card_image_le.trans hF_card, ?_⟩
  rintro z ⟨hz_lem, hz_re⟩
  have hw_lem : Complex.I * z ∈ Erdos114.lemniscate rot := by
    change ‖rot.eval (Complex.I * z)‖ = 1
    simp only [rot, lin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
    have hcancel : -Complex.I * (Complex.I * z) = z := by
      calc -Complex.I * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
        _ = z := by simp
    rw [hcancel, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact hz_lem
  have hw_im : (Complex.I * z).im = x₀ := by simp [hz_re]
  have hw_mem : Complex.I * z ∈ F := hF_sub ⟨hw_lem, hw_im⟩
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Complex.I * z, hw_mem, ?_⟩)
  calc -Complex.I * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
    _ = z := by simp

private lemma norm_multiset_prod_eq (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Weak Cartan covering lemma (pigeonhole): if `|q(z) - w₀| ≤ δ` for a monic degree-`n`
polynomial `q`, then `z` lies within `δ^(1/n)` of some root of `q - C w₀`. -/
theorem monic_sub_eval_le_exists_root {n : ℕ} (hn : 1 ≤ n) {q : ℂ[X]}
    (hq : q.Monic) (hdeg : q.natDegree = n) (w₀ : ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    {z : ℂ} (hz : ‖q.eval z - w₀‖ ≤ δ) :
    ∃ r ∈ (q - C w₀).roots, ‖z - r‖ ≤ δ ^ ((n : ℝ)⁻¹) := by
  let p := q - C w₀
  have hp_deg : p.natDegree = n := by
    rw [Polynomial.natDegree_sub_C, hdeg]
  have hp_monic : p.Monic := hq.sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
    rw [Polynomial.degree_eq_natDegree hq.ne_zero, hdeg]
    exact_mod_cast hn
  have hcard : p.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hp_deg]
  have hfac := (IsAlgClosed.splits p).eq_prod_roots_of_monic hp_monic
  have heval : p.eval z = (p.roots.map (fun r => z - r)).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  have hprod : (p.roots.map (fun r => ‖z - r‖)).prod ≤ δ := by
    have hnorm : ‖p.eval z‖ = (p.roots.map (fun r => ‖z - r‖)).prod := by
      rw [heval, norm_multiset_prod_eq, Multiset.map_map]
      rfl
    rw [← hnorm]
    simpa [p] using hz
  by_contra hall
  push Not at hall
  have hlt : (p.roots.map (fun _ => δ ^ ((n : ℝ)⁻¹))).prod < (p.roots.map (fun r => ‖z - r‖)).prod := by
    have hne : p.roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    have aux : ∀ (s : Multiset ℂ), s ≠ 0 → (∀ r ∈ s, δ ^ ((n : ℝ)⁻¹) < ‖z - r‖) →
        (s.map (fun _ => δ ^ ((n : ℝ)⁻¹))).prod < (s.map (fun r => ‖z - r‖)).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro h; exact (h rfl).elim
      | cons a s ih =>
        intro _ hgt
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have ha := hgt a (Multiset.mem_cons_self a s)
        have hnn : 0 ≤ δ ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg hδ _
        by_cases hs : s = 0
        · subst hs; simpa using ha
        · have hs_lt := ih hs fun r hr => hgt r (Multiset.mem_cons_of_mem hr)
          have hs_nn : 0 ≤ (s.map (fun _ => δ ^ ((n : ℝ)⁻¹))).prod :=
            Multiset.prod_nonneg fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact hnn
          exact mul_lt_mul_of_nonneg_of_pos' (le_of_lt ha) hs_lt hs_nn (lt_of_le_of_lt hnn ha)
    exact aux p.roots hne hall
  have hconst : (p.roots.map (fun _ => δ ^ ((n : ℝ)⁻¹))).prod = δ := by
    rw [Multiset.map_const', Multiset.prod_replicate, hcard, ← Real.rpow_natCast,
      ← Real.rpow_mul hδ, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  linarith

/-- Elementary 1D projection / Banach-indicatrix upper bound for a finite family of `C^1` real
functions whose open-interval fibers have combined multiplicity at most `M`. -/
theorem sum_integral_abs_deriv_le {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (hab : ∀ k, a k ≤ b k)
    {f f' : ι → ℝ → ℝ}
    (hderiv : ∀ k, ∀ t ∈ Icc (a k) (b k), HasDerivAt (f k) (f' k t) t)
    (hcont' : ∀ k, ContinuousOn (f' k) (Icc (a k) (b k)))
    {U : Set ℝ} (hU_meas : MeasurableSet U) (hU_fin : volume U ≠ ⊤)
    {M : ℕ}
    (hU_sub : ∀ k, ∀ t ∈ Ioo (a k) (b k), f k t ∈ U)
    (hmult : ∀ x ∈ U, ∃ S : Finset (ι × ℝ), S.card ≤ M ∧
      ∀ k, ∀ t ∈ Ioo (a k) (b k), f k t = x → (k, t) ∈ S) :
    ∑ k : ι, ∫ t in (a k)..(b k), |f' k t| ≤ (M : ℝ) * (volume U).toReal := by
  have hlen_nn : 0 ≤ ∑ k : ι, (b k - a k) :=
    Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hab k)
  suffices hε : ∀ ε > 0,
      ∑ k : ι, ∫ t in (a k)..(b k), |f' k t| ≤
        (M : ℝ) * (volume U).toReal + 2 * ε * ∑ k : ι, (b k - a k) by
    rcases eq_or_lt_of_le hlen_nn with hzero | hpos
    · have h0 := hε 1 one_pos
      rw [← hzero, mul_zero, add_zero] at h0
      exact h0
    · refine le_of_forall_pos_le_add fun η hη => ?_
      have h1 := hε (η / (2 * ∑ k : ι, (b k - a k))) (div_pos hη (by linarith))
      have hcalc : 2 * (η / (2 * ∑ k : ι, (b k - a k))) * ∑ k : ι, (b k - a k) = η := by
        have : ∑ k : ι, (b k - a k) ≠ 0 := ne_of_gt hpos
        field_simp
      linarith
  intro ε hε
  have hex_grid : ∀ k : ι, ∃ N : ℕ, 0 < N ∧
      ∀ j ∈ Finset.range N, ∀ s ∈ Icc (gridPt (a k) (b k) N j) (gridPt (a k) (b k) N (j + 1)),
        ∀ t ∈ Icc (gridPt (a k) (b k) N j) (gridPt (a k) (b k) N (j + 1)),
          |f' k s - f' k t| < ε / 2 := by
    intro k
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous (hcont' k)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b k - a k) / δ + 1)
    have hN_pos : 0 < N := by
      have : (0 : ℝ) < (b k - a k) / δ + 1 := by
        have := div_nonneg (sub_nonneg.mpr (hab k)) (le_of_lt hδ_pos); linarith
      exact Nat.cast_pos.mp (this.trans hN_gt)
    refine ⟨N, hN_pos, fun j hj s hs t ht => ?_⟩
    have hj' : j < N := Finset.mem_range.mp hj
    have hsub := gridPt_Icc_subset (hab k) hN_pos hj'
    have hstep_lt : (b k - a k) / (N : ℝ) < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have h1 : (b k - a k) / δ < (N : ℝ) := by linarith
      have := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    have hdist : dist s t < δ := by
      rw [Real.dist_eq, abs_lt]
      have hlen := gridPt_sub_succ (a k) (b k) N j
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    simpa [Real.dist_eq] using hδ s (hsub hs) t (hsub ht) hdist
  choose N hN_pos hN_osc using hex_grid
  let isSteep (k : ι) (j : ℕ) : Prop :=
    a k < b k ∧ ∀ t ∈ Icc (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1)),
      ε ≤ |f' k t|
  classical
  have hsteep_cell : ∀ k : ι, ∀ j ∈ Finset.range (N k), isSteep k j →
      ∫ t in (gridPt (a k) (b k) (N k) j)..(gridPt (a k) (b k) (N k) (j + 1)), |f' k t| =
        (volume (f k '' Ioo (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1)))).toReal ∧
      MeasurableSet (f k '' Ioo (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1))) := by
    intro k j hj hst
    have hj' : j < N k := Finset.mem_range.mp hj
    have hsub := gridPt_Icc_subset (hab k) (hN_pos k) hj'
    set t₀ := gridPt (a k) (b k) (N k) j
    set t₁ := gridPt (a k) (b k) (N k) (j + 1)
    have ht_lt : t₀ < t₁ := by
      have hlen := gridPt_sub_succ (a k) (b k) (N k) j
      have : 0 < (b k - a k) / (N k : ℝ) := div_pos (sub_pos.mpr hst.1) (Nat.cast_pos.mpr (hN_pos k))
      linarith
    have hosc := hN_osc k j hj
    have hsign : (∀ t ∈ Icc t₀ t₁, 0 < f' k t) ∨ (∀ t ∈ Icc t₀ t₁, f' k t < 0) := by
      have ht0_ge := hst.2 t₀ (left_mem_Icc.mpr (le_of_lt ht_lt))
      rcases le_or_gt 0 (f' k t₀) with hpos | hneg
      · left
        intro t ht
        have ho := hosc t ht t₀ (left_mem_Icc.mpr (le_of_lt ht_lt))
        rw [abs_of_nonneg hpos] at ht0_ge
        rw [abs_lt] at ho
        linarith
      · right
        intro t ht
        have ho := hosc t ht t₀ (left_mem_Icc.mpr (le_of_lt ht_lt))
        rw [abs_of_neg hneg] at ht0_ge
        rw [abs_lt] at ho
        linarith
    have hint' : IntervalIntegrable (f' k) volume t₀ t₁ := by
      have hsub_u : uIcc t₀ t₁ ⊆ Icc (a k) (b k) := by rw [uIcc_of_le (le_of_lt ht_lt)]; exact hsub
      exact ((hcont' k).mono hsub_u).intervalIntegrable
    have hcont_f : ContinuousOn (f k) (Icc t₀ t₁) :=
      fun t ht => (hderiv k t (hsub ht)).continuousAt.continuousWithinAt
    rcases hsign with hpos | hneg
    · have hmono : StrictMonoOn (f k) (Icc t₀ t₁) :=
        strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁) hcont_f fun t ht => by
          rw [interior_Icc] at ht
          rw [(hderiv k t (hsub (Ioo_subset_Icc_self ht))).deriv]
          exact hpos t (Ioo_subset_Icc_self ht)
      have himg : f k '' Ioo t₀ t₁ = Ioo (f k t₀) (f k t₁) := by
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨hmono (left_mem_Icc.mpr (le_of_lt ht_lt)) (Ioo_subset_Icc_self ht) ht.1,
            hmono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr (le_of_lt ht_lt)) ht.2⟩
        · intro hy
          exact intermediate_value_Ioo (le_of_lt ht_lt) hcont_f hy
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv k t (hsub (by rwa [uIcc_of_le (le_of_lt ht_lt)] at ht))) hint'
      have habs_eq : ∫ t in t₀..t₁, |f' k t| = ∫ t in t₀..t₁, f' k t :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le (le_of_lt ht_lt)] at ht
          exact abs_of_pos (hpos t ht)
      rw [habs_eq, hftc, himg, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt (hmono (left_mem_Icc.mpr (le_of_lt ht_lt))
          (right_mem_Icc.mpr (le_of_lt ht_lt)) ht_lt)))]
      exact ⟨rfl, measurableSet_Ioo⟩
    · have hanti : StrictAntiOn (f k) (Icc t₀ t₁) :=
        strictAntiOn_of_deriv_neg (convex_Icc t₀ t₁) hcont_f fun t ht => by
          rw [interior_Icc] at ht
          rw [(hderiv k t (hsub (Ioo_subset_Icc_self ht))).deriv]
          exact hneg t (Ioo_subset_Icc_self ht)
      have himg : f k '' Ioo t₀ t₁ = Ioo (f k t₁) (f k t₀) := by
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨hanti (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr (le_of_lt ht_lt)) ht.2,
            hanti (left_mem_Icc.mpr (le_of_lt ht_lt)) (Ioo_subset_Icc_self ht) ht.1⟩
        · intro hy
          exact intermediate_value_Ioo' (le_of_lt ht_lt) hcont_f hy
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hderiv k t (hsub (by rwa [uIcc_of_le (le_of_lt ht_lt)] at ht))) hint'
      have habs_eq : ∫ t in t₀..t₁, |f' k t| = -(∫ t in t₀..t₁, f' k t) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le (le_of_lt ht_lt)] at ht
          exact abs_of_neg (hneg t ht)
      rw [habs_eq, hftc, neg_sub, himg, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt (hanti (left_mem_Icc.mpr (le_of_lt ht_lt))
          (right_mem_Icc.mpr (le_of_lt ht_lt)) ht_lt)))]
      exact ⟨rfl, measurableSet_Ioo⟩
  have hflat_cell : ∀ k : ι, ∀ j ∈ Finset.range (N k), ¬ isSteep k j →
      ∫ t in (gridPt (a k) (b k) (N k) j)..(gridPt (a k) (b k) (N k) (j + 1)), |f' k t| ≤
        2 * ε * ((b k - a k) / (N k : ℝ)) := by
    intro k j hj hnot
    have hj' : j < N k := Finset.mem_range.mp hj
    set t₀ := gridPt (a k) (b k) (N k) j
    set t₁ := gridPt (a k) (b k) (N k) (j + 1)
    rcases eq_or_lt_of_le (hab k) with heq | hlt
    · simp [t₀, t₁, gridPt, heq]
    · have hle : t₀ ≤ t₁ := gridPt_mono (hab k) (N k) (Nat.le_succ j)
      have hlen : t₁ - t₀ = (b k - a k) / (N k : ℝ) := gridPt_sub_succ (a k) (b k) (N k) j
      have hex : ∃ s ∈ Icc t₀ t₁, |f' k s| < ε := by
        by_contra hall; push Not at hall; exact hnot ⟨hlt, hall⟩
      obtain ⟨s, hs, hs_lt⟩ := hex
      have hsub := gridPt_Icc_subset (hab k) (hN_pos k) hj'
      have hi1 : IntervalIntegrable (fun t => |f' k t|) volume t₀ t₁ := by
        have hsub_u : uIcc t₀ t₁ ⊆ Icc (a k) (b k) := by rw [uIcc_of_le hle]; exact hsub
        exact (((hcont' k).abs).mono hsub_u).intervalIntegrable
      have hbd : ∀ t ∈ Icc t₀ t₁, |f' k t| ≤ 2 * ε := by
        intro t ht
        have ho := hN_osc k j hj t ht s hs
        have htri : |f' k t| - |f' k s| ≤ |f' k t - f' k s| := abs_sub_abs_le_abs_sub _ _
        linarith
      have h := intervalIntegral.integral_mono_on hle hi1 intervalIntegrable_const hbd
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h
      linarith
  let steepPairs : Finset (Σ k : ι, ℕ) :=
    Finset.univ.sigma (fun k => (Finset.range (N k)).filter (fun j => isSteep k j))
  have hsteep_sum :
      ∑ p ∈ steepPairs,
        (volume (f p.1 '' Ioo (gridPt (a p.1) (b p.1) (N p.1) p.2)
          (gridPt (a p.1) (b p.1) (N p.1) (p.2 + 1)))).toReal ≤
        (M : ℝ) * (volume U).toReal := by
    let img (p : Σ k : ι, ℕ) : Set ℝ :=
      f p.1 '' Ioo (gridPt (a p.1) (b p.1) (N p.1) p.2) (gridPt (a p.1) (b p.1) (N p.1) (p.2 + 1))
    have hpt : ∀ x : ℝ, (∑ p ∈ steepPairs, (img p).indicator (1 : ℝ → ℝ≥0∞) x) ≤
        (M : ℝ≥0∞) * U.indicator (1 : ℝ → ℝ≥0∞) x := by
      intro x
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, Pi.one_apply, mul_one]
        obtain ⟨S, hS_card, hS_mem⟩ := hmult x hxU
        let hit := steepPairs.filter (fun p => x ∈ img p)
        have hsum_hit : ∑ p ∈ steepPairs, (img p).indicator (1 : ℝ → ℝ≥0∞) x = (hit.card : ℝ≥0∞) := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := steepPairs) (p := fun p => x ∈ img p)]
          have h0 : ∑ p ∈ steepPairs.filter (fun p => x ∉ img p),
              (img p).indicator (1 : ℝ → ℝ≥0∞) x = 0 :=
            Finset.sum_eq_zero fun p hp => indicator_of_notMem (Finset.mem_filter.mp hp).2 _
          have h1 : ∑ p ∈ hit, (img p).indicator (1 : ℝ → ℝ≥0∞) x = (hit.card : ℝ≥0∞) := by
            calc ∑ p ∈ hit, (img p).indicator (1 : ℝ → ℝ≥0∞) x
                = ∑ _p ∈ hit, (1 : ℝ≥0∞) :=
                  Finset.sum_congr rfl fun p hp => by rw [indicator_of_mem (Finset.mem_filter.mp hp).2]; rfl
              _ = (hit.card : ℝ≥0∞) := by simp
          rw [h0, add_zero, h1]
        rw [hsum_hit]
        have hcard_le : hit.card ≤ S.card := by
          have hchoose : ∀ p : Σ k : ι, ℕ, p ∈ hit →
              ∃ t ∈ Ioo (gridPt (a p.1) (b p.1) (N p.1) p.2)
                (gridPt (a p.1) (b p.1) (N p.1) (p.2 + 1)), f p.1 t = x :=
            fun p hp => (Finset.mem_filter.mp hp).2
          let wit : (p : Σ k : ι, ℕ) → ι × ℝ := fun p =>
            if hp : p ∈ hit then (p.1, (hchoose p hp).choose) else (p.1, 0)
          refine Finset.card_le_card_of_injOn wit ?_ ?_
          · intro p hp
            have hpmem : p ∈ hit := hp
            dsimp only [wit]; rw [dif_pos hpmem]
            have hsp : p ∈ steepPairs := (Finset.mem_filter.mp hpmem).1
            simp only [steepPairs, Finset.mem_sigma, Finset.mem_univ, true_and,
              Finset.mem_filter, Finset.mem_range] at hsp
            have htw := (hchoose p hpmem).choose_spec
            exact hS_mem p.1 _ (gridPt_Ioo_subset (hab p.1) (hN_pos p.1) hsp.1 htw.1) htw.2
          · intro p₁ hp₁ p₂ hp₂ heq
            have hp1 : p₁ ∈ hit := hp₁
            have hp2 : p₂ ∈ hit := hp₂
            dsimp only [wit] at heq
            rw [dif_pos hp1, dif_pos hp2] at heq
            have hk_eq : p₁.1 = p₂.1 := congrArg Prod.fst heq
            rcases p₁ with ⟨k₁, j₁⟩; rcases p₂ with ⟨k₂, j₂⟩
            dsimp only at hk_eq; subst hk_eq
            have ht_eq : (hchoose ⟨k₁, j₁⟩ hp1).choose = (hchoose ⟨k₁, j₂⟩ hp2).choose :=
              congrArg Prod.snd heq
            have ht1 := (hchoose ⟨k₁, j₁⟩ hp1).choose_spec.1
            have ht2 := (hchoose ⟨k₁, j₂⟩ hp2).choose_spec.1
            rw [ht_eq] at ht1
            have hj_eq : j₁ = j₂ := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := gridPt_mono (hab k₁) (N k₁) (show j₁ + 1 ≤ j₂ by omega)
                linarith [ht1.2, ht2.1]
              · have := gridPt_mono (hab k₁) (N k₁) (show j₂ + 1 ≤ j₁ by omega)
                linarith [ht2.2, ht1.1]
            subst hj_eq; rfl
        exact_mod_cast hcard_le.trans hS_card
      · rw [indicator_of_notMem hxU, mul_zero]
        have hzero : ∑ p ∈ steepPairs, (img p).indicator (1 : ℝ → ℝ≥0∞) x = 0 := by
          refine Finset.sum_eq_zero fun p hp => ?_
          apply indicator_of_notMem
          rintro ⟨t, ht, rfl⟩
          simp only [steepPairs, Finset.mem_sigma, Finset.mem_univ, true_and,
            Finset.mem_filter, Finset.mem_range] at hp
          exact hxU (hU_sub p.1 t (gridPt_Ioo_subset (hab p.1) (hN_pos p.1) hp.1 ht))
        rw [hzero]
    have hlint : (∑ p ∈ steepPairs, volume (img p)) ≤ (M : ℝ≥0∞) * volume U := by
      have hmeas_p : ∀ p ∈ steepPairs, MeasurableSet (img p) := by
        intro p hp
        simp only [steepPairs, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
        exact (hsteep_cell p.1 p.2 hp.1 hp.2).2
      calc ∑ p ∈ steepPairs, volume (img p)
          = ∑ p ∈ steepPairs, ∫⁻ x, (img p).indicator (1 : ℝ → ℝ≥0∞) x ∂volume := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [lintegral_indicator_one (hmeas_p p hp)]
        _ = ∫⁻ x, ∑ p ∈ steepPairs, (img p).indicator (1 : ℝ → ℝ≥0∞) x ∂volume := by
            rw [lintegral_finsetSum]
            intro p hp
            exact measurable_const.indicator (hmeas_p p hp)
        _ ≤ ∫⁻ x, (M : ℝ≥0∞) * U.indicator (1 : ℝ → ℝ≥0∞) x ∂volume :=
            lintegral_mono hpt
        _ = (M : ℝ≥0∞) * volume U := by
            rw [lintegral_const_mul _ (measurable_one.indicator hU_meas),
              lintegral_indicator_one hU_meas]
    have hfin_rhs : (M : ℝ≥0∞) * volume U ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) hU_fin
    have hfin_p : ∀ p ∈ steepPairs, volume (img p) ≠ ⊤ := fun p hp =>
      ne_top_of_le_ne_top hfin_rhs ((Finset.single_le_sum (fun _ _ => bot_le) hp).trans hlint)
    calc ∑ p ∈ steepPairs, (volume (img p)).toReal
        = (∑ p ∈ steepPairs, volume (img p)).toReal := (ENNReal.toReal_sum hfin_p).symm
      _ ≤ ((M : ℝ≥0∞) * volume U).toReal := ENNReal.toReal_mono hfin_rhs hlint
      _ = (M : ℝ) * (volume U).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hsplit_all : ∀ k : ι,
      ∫ t in (a k)..(b k), |f' k t| ≤
        (∑ j ∈ (Finset.range (N k)).filter (fun j => isSteep k j),
          (volume (f k '' Ioo (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1)))).toReal) +
        2 * ε * (b k - a k) := by
    intro k
    have hgrid := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun t => |f' k t|) (a := gridPt (a k) (b k) (N k)) (n := N k) fun j hj => by
        have hsub_u : uIcc (gridPt (a k) (b k) (N k) j) (gridPt (a k) (b k) (N k) (j + 1)) ⊆
            Icc (a k) (b k) := by
          rw [uIcc_of_le (gridPt_mono (hab k) (N k) (Nat.le_succ j))]
          exact gridPt_Icc_subset (hab k) (hN_pos k) hj
        exact (((hcont' k).abs).mono hsub_u).intervalIntegrable
    rw [gridPt_zero, gridPt_end (a k) (b k) (hN_pos k)] at hgrid
    rw [← hgrid, ← Finset.sum_filter_add_sum_filter_not (s := Finset.range (N k)) (p := isSteep k)]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_filter] at hj
      exact le_of_eq (hsteep_cell k j hj.1 hj.2).1
    · calc ∑ j ∈ (Finset.range (N k)).filter (fun j => ¬ isSteep k j),
              ∫ t in (gridPt (a k) (b k) (N k) j)..(gridPt (a k) (b k) (N k) (j + 1)), |f' k t|
          ≤ ∑ _j ∈ (Finset.range (N k)).filter (fun j => ¬ isSteep k j),
              2 * ε * ((b k - a k) / (N k : ℝ)) :=
            Finset.sum_le_sum fun j hj => by
              rw [Finset.mem_filter] at hj
              exact hflat_cell k j hj.1 hj.2
        _ ≤ ∑ _j ∈ Finset.range (N k), 2 * ε * ((b k - a k) / (N k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (by linarith) (div_nonneg (sub_nonneg.mpr (hab k)) (Nat.cast_nonneg _))
        _ = 2 * ε * (b k - a k) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hN0 : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN_pos k; omega)
            field_simp
  calc ∑ k : ι, ∫ t in (a k)..(b k), |f' k t|
      ≤ ∑ k : ι, ((∑ j ∈ (Finset.range (N k)).filter (fun j => isSteep k j),
          (volume (f k '' Ioo (gridPt (a k) (b k) (N k) j)
            (gridPt (a k) (b k) (N k) (j + 1)))).toReal) + 2 * ε * (b k - a k)) :=
        Finset.sum_le_sum fun k _ => hsplit_all k
    _ = (∑ p ∈ steepPairs,
          (volume (f p.1 '' Ioo (gridPt (a p.1) (b p.1) (N p.1) p.2)
            (gridPt (a p.1) (b p.1) (N p.1) (p.2 + 1)))).toReal) +
        2 * ε * ∑ k : ι, (b k - a k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sigma]
    _ ≤ (M : ℝ) * (volume U).toReal + 2 * ε * ∑ k : ι, (b k - a k) := by
        linarith

-- ============================================================================
-- Section 3: Monic polynomial coordinates, complex IFT, local inverse branches,
--            and circle-integral representation on regular arcs
-- ============================================================================

/-- The monic degree-`n` polynomial `X^n + ∑_{j < n} a_j X^j`. -/
def monicPoly (n : ℕ) (a : Fin n → ℂ) : ℂ[X] :=
  X ^ n + ∑ j : Fin n, C (a j) * X ^ (j : ℕ)

/-- Critical values of a complex polynomial `p`. -/
def critVals (p : ℂ[X]) : Set ℂ :=
  {w | ∃ z : ℂ, p.derivative.eval z = 0 ∧ p.eval z = w}

/-- The subset of the lemniscate of `p` mapping into the unit-circle arc `{e^{iθ} : θ ∈ I}`. -/
def arcSet (p : ℂ[X]) (I : Set ℝ) : Set ℂ :=
  {z : ℂ | ∃ θ ∈ I, p.eval z = Complex.exp ((θ : ℂ) * Complex.I)}

/-- Circle-integral integrand in `ℝ≥0∞` (taking `∞` at critical values). -/
def circleIntegrandENN (p : ℂ[X]) (θ : ℝ) : ℝ≥0∞ :=
  ((p - C (Complex.exp ((θ : ℂ) * Complex.I))).roots.map
    (fun z => (ENNReal.ofReal ‖p.derivative.eval z‖)⁻¹)).sum

/-- Real-valued circle-integral integrand (equals `∑ 1/|p'(z)|` away from critical values). -/
def circleIntegrand (p : ℂ[X]) (θ : ℝ) : ℝ :=
  ((p - C (Complex.exp ((θ : ℂ) * Complex.I))).roots.map
    (fun z => ‖p.derivative.eval z‖⁻¹)).sum

lemma monicPoly_eval (n : ℕ) (a : Fin n → ℂ) (z : ℂ) :
    (monicPoly n a).eval z = z ^ n + ∑ j : Fin n, a j * z ^ (j : ℕ) := by
  simp [monicPoly, Polynomial.eval_finsetSum]

lemma monicPoly_natDegree_lt_sum (n : ℕ) (a : Fin n → ℂ) :
    (∑ j : Fin n, C (a j) * X ^ (j : ℕ)).degree < (X ^ n : ℂ[X]).degree := by
  rw [Polynomial.degree_X_pow]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ => ?_
  calc (C (a j) * X ^ (j : ℕ)).degree
      ≤ (C (a j)).degree + (X ^ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + (j : ℕ) := add_le_add Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow])
    _ < (n : WithBot ℕ) := by rw [zero_add]; exact_mod_cast j.isLt

lemma monicPoly_monic (n : ℕ) (a : Fin n → ℂ) : (monicPoly n a).Monic :=
  (Polynomial.monic_X_pow n).add_of_left (monicPoly_natDegree_lt_sum n a)

lemma monicPoly_natDegree (n : ℕ) (a : Fin n → ℂ) : (monicPoly n a).natDegree = n := by
  have hlt := monicPoly_natDegree_lt_sum n a
  have hdeg : (monicPoly n a).degree = (n : WithBot ℕ) := by
    unfold monicPoly
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

lemma monicPoly_coeff (n : ℕ) (a : Fin n → ℂ) (k : Fin n) :
    (monicPoly n a).coeff (k : ℕ) = a k := by
  simp only [monicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [if_neg (ne_of_lt k.isLt), zero_add]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : (k : ℕ) ≠ (j : ℕ) := fun h => hjk (Fin.ext h.symm)
    simp [hne]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

lemma eq_monicPoly_of_monic {n : ℕ} {p : ℂ[X]} (hp : p.Monic) (hdeg : p.natDegree = n) :
    p = monicPoly n (fun j => p.coeff (j : ℕ)) := by
  have hsum := hp.as_sum
  rw [hdeg] at hsum
  conv_lhs => rw [hsum]
  rw [monicPoly]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) n).symm

lemma monicPoly_derivative_eval (n : ℕ) (a : Fin n → ℂ) (z : ℂ) :
    (monicPoly n a).derivative.eval z =
      (n : ℂ) * z ^ (n - 1) + ∑ j : Fin n, a j * ((j : ℕ) : ℂ) * z ^ ((j : ℕ) - 1) := by
  have h1 : HasDerivAt (fun w => (monicPoly n a).eval w) ((monicPoly n a).derivative.eval z) z :=
    (monicPoly n a).hasDerivAt z
  have h2 : HasDerivAt (fun w => w ^ n + ∑ j : Fin n, a j * w ^ (j : ℕ))
      ((n : ℂ) * z ^ (n - 1) + ∑ j : Fin n, a j * ((j : ℕ) : ℂ) * z ^ ((j : ℕ) - 1)) z := by
    refine (hasDerivAt_pow n z).add ?_
    have hsum : HasDerivAt (fun w => ∑ j : Fin n, a j * w ^ (j : ℕ))
        (∑ j : Fin n, a j * (((j : ℕ) : ℂ) * z ^ ((j : ℕ) - 1))) z :=
      HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow (j : ℕ) z).const_mul (a j)
    simpa [mul_assoc] using hsum
  have heq : (fun w => (monicPoly n a).eval w) = (fun w => w ^ n + ∑ j : Fin n, a j * w ^ (j : ℕ)) := by
    funext w; exact monicPoly_eval n a w
  rw [heq] at h1
  exact h1.unique h2

lemma continuous_monicPoly_eval (n : ℕ) :
    Continuous (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).eval p.2) := by
  have h : (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).eval p.2) =
      fun p => p.2 ^ n + ∑ j : Fin n, p.1 j * p.2 ^ (j : ℕ) := by
    funext p; exact monicPoly_eval n p.1 p.2
  rw [h]
  exact (continuous_snd.pow n).add (continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_fst).mul (continuous_snd.pow (j : ℕ)))

lemma continuous_monicPoly_deriv_eval (n : ℕ) :
    Continuous (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).derivative.eval p.2) := by
  have h : (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).derivative.eval p.2) =
      fun p => (n : ℂ) * p.2 ^ (n - 1) + ∑ j : Fin n, p.1 j * ((j : ℕ) : ℂ) * p.2 ^ ((j : ℕ) - 1) := by
    funext p; exact monicPoly_derivative_eval n p.1 p.2
  rw [h]
  exact (continuous_const.mul (continuous_snd.pow (n - 1))).add
    (continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp continuous_fst).mul continuous_const).mul
        (continuous_snd.pow ((j : ℕ) - 1)))

/-- The smooth map `(a, z) ↦ (a, p_a(z))` used for the complex Implicit Function Theorem. -/
private def polyMap (n : ℕ) (p : (Fin n → ℂ) × ℂ) : (Fin n → ℂ) × ℂ :=
  (p.1, (monicPoly n p.1).eval p.2)

private lemma contDiff_polyMap (n : ℕ) : ContDiff ℂ 1 (polyMap n) := by
  have h : polyMap n = fun p => (p.1, p.2 ^ n + ∑ j : Fin n, p.1 j * p.2 ^ (j : ℕ)) := by
    funext p; simp [polyMap, monicPoly_eval]
  rw [h]
  refine contDiff_fst.prodMk ?_
  refine (contDiff_snd.pow n).add (ContDiff.sum fun j _ => ?_)
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).contDiff.comp contDiff_fst).mul
    (contDiff_snd.pow (j : ℕ))

private def polyMapLin (n : ℕ) (z₀ : ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ∑ j : Fin n, (z₀ ^ (j : ℕ)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j

private lemma polyMapLin_apply (n : ℕ) (z₀ : ℂ) (da : Fin n → ℂ) :
    polyMapLin n z₀ da = ∑ j : Fin n, da j * z₀ ^ (j : ℕ) := by
  simp [polyMapLin, mul_comm]

private def polyMapDerivEquiv (n : ℕ) (a₀ : Fin n → ℂ) (z₀ : ℂ)
    (hd : (monicPoly n a₀).derivative.eval z₀ ≠ 0) :
    ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) where
  toFun v := (v.1, polyMapLin n z₀ v.1 + (monicPoly n a₀).derivative.eval z₀ * v.2)
  invFun v := (v.1, ((monicPoly n a₀).derivative.eval z₀)⁻¹ * (v.2 - polyMapLin n z₀ v.1))
  map_add' u v := by
    ext <;> simp [map_add, mul_add]; ring
  map_smul' c v := by
    ext <;> simp [map_smul, smul_eq_mul]; ring
  left_inv v := by
    ext
    · rfl
    · dsimp only
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ hd]
  right_inv v := by
    ext
    · rfl
    · dsimp only
      rw [mul_inv_cancel_left₀ hd, add_sub_cancel]
  continuous_toFun :=
    continuous_fst.prodMk (((polyMapLin n z₀).continuous.comp continuous_fst).add
      (continuous_const.mul continuous_snd))
  continuous_invFun :=
    continuous_fst.prodMk (continuous_const.mul
      (continuous_snd.sub ((polyMapLin n z₀).continuous.comp continuous_fst)))

private lemma hasFDerivAt_polyMap (n : ℕ) (a₀ : Fin n → ℂ) (z₀ : ℂ)
    (hd : (monicPoly n a₀).derivative.eval z₀ ≠ 0) :
    HasFDerivAt (polyMap n) ((polyMapDerivEquiv n a₀ z₀ hd : ((Fin n → ℂ) × ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)))
      (a₀, z₀) := by
  have heval : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).eval p.2)
      ((polyMapLin n z₀).comp (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ) +
        ((monicPoly n a₀).derivative.eval z₀) • ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) (a₀, z₀) := by
    have hfun : (fun p : (Fin n → ℂ) × ℂ => (monicPoly n p.1).eval p.2) =
        fun p => p.2 ^ n + ∑ j : Fin n, p.1 j * p.2 ^ (j : ℕ) := by
      funext p; exact monicPoly_eval n p.1 p.2
    rw [hfun]
    have hpow : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => p.2 ^ n)
        (((n : ℂ) * z₀ ^ (n - 1)) • ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) (a₀, z₀) := by
      have h1 := ((hasDerivAt_pow n z₀).hasFDerivAt).comp (a₀, z₀)
        (hasFDerivAt_snd (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ))
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_eq_mul]; ring)
    have hterm : ∀ j : Fin n,
        HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => p.1 j * p.2 ^ (j : ℕ))
          ((z₀ ^ (j : ℕ)) • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
              (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ)) +
            (a₀ j * ((j : ℕ) : ℂ) * z₀ ^ ((j : ℕ) - 1)) • ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ)
          (a₀, z₀) := by
      intro j
      have hf1 : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => p.1 j)
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
            (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ))
          (a₀, z₀) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).hasFDerivAt).comp (a₀, z₀)
          (hasFDerivAt_fst (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ))
      have hf2 : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ => p.2 ^ (j : ℕ))
          ((((j : ℕ) : ℂ) * z₀ ^ ((j : ℕ) - 1)) • ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ) (a₀, z₀) := by
        have h1 := ((hasDerivAt_pow (j : ℕ) z₀).hasFDerivAt).comp (a₀, z₀)
          (hasFDerivAt_snd (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ))
        exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_eq_mul]; ring)
      refine (hf1.mul hf2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
    refine (hpow.add hsum).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_apply, sum_apply, ContinuousLinearMap.proj_apply, polyMapLin_apply,
      monicPoly_derivative_eval, smul_eq_mul]
    rw [Finset.sum_add_distrib, add_mul, Finset.sum_mul]
    ring
  have hprod := (hasFDerivAt_fst (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ) (p := (a₀, z₀))).prodMk heval
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  ext <;> simp [polyMapDerivEquiv, smul_eq_mul]

/-- Local smooth inverse branch around a single simple root `(a₀, z₀)` of `monicPoly n a₀`. -/
private lemma exists_single_local_branch {n : ℕ} (a₀ : Fin n → ℂ) (z₀ : ℂ)
    (hd : (monicPoly n a₀).derivative.eval z₀ ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ (U : Set (Fin n → ℂ)) (V : Set ℂ) (g : (Fin n → ℂ) → ℂ → ℂ),
      IsOpen U ∧ a₀ ∈ U ∧ IsOpen V ∧ (monicPoly n a₀).eval z₀ ∈ V ∧
      ContinuousOn (fun p : (Fin n → ℂ) × ℂ => g p.1 p.2) (U ×ˢ V) ∧
      g a₀ ((monicPoly n a₀).eval z₀) = z₀ ∧
      (∀ a ∈ U, ∀ w ∈ V, g a w ∈ Metric.ball z₀ r) ∧
      (∀ a ∈ U, ∀ w ∈ V, (monicPoly n a).eval (g a w) = w) ∧
      (∀ a ∈ U, ∀ w ∈ V, (monicPoly n a).derivative.eval (g a w) ≠ 0) ∧
      (∀ a ∈ U, ∀ w ∈ V, HasDerivAt (g a) (((monicPoly n a).derivative.eval (g a w))⁻¹) w) := by
  have hcd : ContDiffAt ℂ 1 (polyMap n) (a₀, z₀) := (contDiff_polyMap n).contDiffAt
  have hf' := hasFDerivAt_polyMap n a₀ z₀ hd
  have h1ne0 : (1 : WithTop ℕ∞) ≠ 0 := by simp
  let e := hcd.toOpenPartialHomeomorph (polyMap n) hf' h1ne0
  set w₀ := (monicPoly n a₀).eval z₀
  have hmem_tgt : (a₀, w₀) ∈ e.target :=
    hcd.image_mem_toOpenPartialHomeomorph_target hf' h1ne0
  have hsymm_cd : ContDiffAt ℂ 1 e.symm (a₀, w₀) :=
    hcd.to_localInverse hf' h1ne0
  have hsymm_at0 : e.symm (a₀, w₀) = (a₀, z₀) :=
    hcd.localInverse_apply_image hf' h1ne0
  have hev_cd : ∀ᶠ y in 𝓝 (a₀, w₀), ContDiffAt ℂ 1 e.symm y :=
    hsymm_cd.eventually (by simp)
  have hev_tgt : ∀ᶠ y in 𝓝 (a₀, w₀), y ∈ e.target := e.open_target.mem_nhds hmem_tgt
  have hev_ball : ∀ᶠ y in 𝓝 (a₀, w₀), (e.symm y).2 ∈ Metric.ball z₀ r := by
    have hc : ContinuousAt (fun y => (e.symm y).2) (a₀, w₀) :=
      continuous_snd.continuousAt.comp hsymm_cd.continuousAt
    exact hc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hsymm_at0]; exact Metric.mem_ball_self hr))
  have hev_dne : ∀ᶠ y in 𝓝 (a₀, w₀), (monicPoly n (e.symm y).1).derivative.eval (e.symm y).2 ≠ 0 := by
    have hc : ContinuousAt (fun y => (monicPoly n (e.symm y).1).derivative.eval (e.symm y).2) (a₀, w₀) :=
      (continuous_monicPoly_deriv_eval n).continuousAt.comp hsymm_cd.continuousAt
    exact hc.eventually_ne (by simpa [hsymm_at0] using hd)
  have hev_all := hev_cd.and (hev_tgt.and (hev_ball.and hev_dne))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_all
  obtain ⟨pa, hpa, pw, hpw, hprod⟩ := hev_all
  obtain ⟨U, hU_sub, hU_open, ha₀_U⟩ := mem_nhds_iff.mp hpa
  obtain ⟨V, hV_sub, hV_open, hw₀_V⟩ := mem_nhds_iff.mp hpw
  let g : (Fin n → ℂ) → ℂ → ℂ := fun a w => (e.symm (a, w)).2
  have hUV : ∀ a ∈ U, ∀ w ∈ V,
      ContDiffAt ℂ 1 e.symm (a, w) ∧ (a, w) ∈ e.target ∧
        g a w ∈ Metric.ball z₀ r ∧ (monicPoly n (e.symm (a, w)).1).derivative.eval (g a w) ≠ 0 :=
    fun a ha w hw => hprod (hU_sub ha) (hV_sub hw)
  have hfst_eq : ∀ a ∈ U, ∀ w ∈ V, (e.symm (a, w)).1 = a ∧ (monicPoly n a).eval (g a w) = w := by
    intro a ha w hw
    have hrt := e.right_inv (hUV a ha w hw).2.1
    have h1 : polyMap n (e.symm (a, w)) = (a, w) := hrt
    have hf1 : (e.symm (a, w)).1 = a := congrArg Prod.fst h1
    have hf2 : (monicPoly n (e.symm (a, w)).1).eval (e.symm (a, w)).2 = w := congrArg Prod.snd h1
    rw [hf1] at hf2
    exact ⟨hf1, hf2⟩
  refine ⟨U, V, g, hU_open, ha₀_U, hV_open, hw₀_V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (continuous_snd.continuousAt.comp (hUV p.1 hp.1 p.2 hp.2).1.continuousAt).continuousWithinAt
  · simp [g, hsymm_at0]
  · intro a ha w hw; exact (hUV a ha w hw).2.2.1
  · intro a ha w hw; exact (hfst_eq a ha w hw).2
  · intro a ha w hw
    have hne := (hUV a ha w hw).2.2.2
    rwa [(hfst_eq a ha w hw).1] at hne
  · intro a ha w hw
    have hcd' := (hUV a ha w hw).1
    have hdiff_g : DifferentiableAt ℂ (g a) w := by
      have h1 : DifferentiableAt ℂ e.symm (a, w) := hcd'.differentiableAt (by simp)
      have h2 : DifferentiableAt ℂ (fun ζ : ℂ => (a, ζ)) w :=
        (differentiableAt_const a).prodMk differentiableAt_id
      exact differentiableAt_snd.comp w (h1.comp w h2)
    have hderiv_g : HasDerivAt (g a) (deriv (g a) w) w := hdiff_g.hasDerivAt
    have hcomp : HasDerivAt (fun ζ => (monicPoly n a).eval (g a ζ))
        ((monicPoly n a).derivative.eval (g a w) * deriv (g a) w) w :=
      ((monicPoly n a).hasDerivAt (g a w)).comp w hderiv_g
    have hev_id : (fun ζ => (monicPoly n a).eval (g a ζ)) =ᶠ[𝓝 w] id := by
      filter_upwards [hV_open.mem_nhds hw] with ζ hζ
      exact (hfst_eq a ha ζ hζ).2
    have hid : HasDerivAt (fun ζ => (monicPoly n a).eval (g a ζ)) 1 w :=
      (hasDerivAt_id w).congr_of_eventuallyEq hev_id
    have hmul : (monicPoly n a).derivative.eval (g a w) * deriv (g a) w = 1 :=
      hcomp.unique hid
    have hd_eq : deriv (g a) w = ((monicPoly n a).derivative.eval (g a w))⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    rwa [hd_eq] at hderiv_g

private lemma rootMultiplicity_eq_one_of_deriv_ne_zero {p : ℂ[X]} {z : ℂ}
    (hr : p.eval z = 0) (hd : p.derivative.eval z ≠ 0) :
    p.rootMultiplicity z = 1 := by
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at hd; exact hd rfl
  have hge1 : 1 ≤ p.rootMultiplicity z :=
    Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hp_ne).mpr hr)
  have hd_mult : p.derivative.rootMultiplicity z = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hd)
  have hrel := Polynomial.derivative_rootMultiplicity_of_root hr
  omega

/-- All `n` smooth local inverse branches simultaneously on a neighborhood `U ×ˢ V` around any
`(a₀, w₀)` where `w₀` is not a critical value of `monicPoly n a₀`. -/
theorem exists_local_inverse_branches {n : ℕ} (hn : 1 ≤ n) (a₀ : Fin n → ℂ) (w₀ : ℂ)
    (hreg : w₀ ∉ critVals (monicPoly n a₀)) :
    ∃ (U : Set (Fin n → ℂ)) (V : Set ℂ) (g : Fin n → (Fin n → ℂ) → ℂ → ℂ),
      IsOpen U ∧ a₀ ∈ U ∧ IsOpen V ∧ w₀ ∈ V ∧
      (∀ j, ContinuousOn (fun p : (Fin n → ℂ) × ℂ => g j p.1 p.2) (U ×ˢ V)) ∧
      (∀ a ∈ U, ∀ w ∈ V, Function.Injective (fun j => g j a w)) ∧
      (∀ j, ∀ a ∈ U, ∀ w ∈ V, (monicPoly n a).eval (g j a w) = w) ∧
      (∀ j, ∀ a ∈ U, ∀ w ∈ V, (monicPoly n a).derivative.eval (g j a w) ≠ 0) ∧
      (∀ j, ∀ a ∈ U, ∀ w ∈ V, HasDerivAt (g j a) (((monicPoly n a).derivative.eval (g j a w))⁻¹) w) ∧
      (∀ a ∈ U, ∀ w ∈ V, (monicPoly n a - C w).roots = Finset.univ.val.map (fun j => g j a w)) := by
  let q₀ := monicPoly n a₀ - C w₀
  have hq0_deg : q₀.natDegree = n := by
    rw [Polynomial.natDegree_sub_C, monicPoly_natDegree]
  have hq0_monic : q₀.Monic :=
    (monicPoly_monic n a₀).sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
      rw [Polynomial.degree_eq_natDegree (monicPoly_monic n a₀).ne_zero, monicPoly_natDegree]
      exact_mod_cast hn
  have hq0_card : q₀.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hq0_deg]
  have hq0_nodup : q₀.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro ζ
    by_cases hmem : ζ ∈ q₀.roots
    · have hev : (monicPoly n a₀).eval ζ = w₀ := by
        have := (Polynomial.mem_roots hq0_monic.ne_zero).mp hmem
        simpa [q₀, sub_eq_zero] using this
      have hd_ne : (monicPoly n a₀).derivative.eval ζ ≠ 0 :=
        fun hd0 => hreg ⟨ζ, hd0, hev⟩
      have hq_deriv : q₀.derivative = (monicPoly n a₀).derivative := by
        simp [q₀]
      have hmult1 : q₀.rootMultiplicity ζ = 1 :=
        rootMultiplicity_eq_one_of_deriv_ne_zero ((Polynomial.mem_roots hq0_monic.ne_zero).mp hmem)
          (by rwa [hq_deriv])
      rw [Polynomial.count_roots, hmult1]
    · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le 1
  -- Enumerate the n distinct roots of q₀
  have hcard_finset : q₀.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hq0_nodup, hq0_card]
  let zEquiv : Fin n ≃ q₀.roots.toFinset := (Fintype.equivFinOfCardEq (by simpa using hcard_finset)).symm
  let z : Fin n → ℂ := fun j => (zEquiv j).1
  have hz_inj : Function.Injective z := fun i j hij => zEquiv.injective (Subtype.ext hij)
  have hz_eval : ∀ j, (monicPoly n a₀).eval (z j) = w₀ := by
    intro j
    have hmem : z j ∈ q₀.roots := Multiset.mem_toFinset.mp (zEquiv j).2
    have := (Polynomial.mem_roots hq0_monic.ne_zero).mp hmem
    simpa [q₀, sub_eq_zero] using this
  have hz_dne : ∀ j, (monicPoly n a₀).derivative.eval (z j) ≠ 0 :=
    fun j hd0 => hreg ⟨z j, hd0, hz_eval j⟩
  -- Pick r > 0 so balls B(z j, r) are pairwise disjoint
  have hex_r : ∃ r : ℝ, 0 < r ∧ ∀ i j : Fin n, i ≠ j → 2 * r ≤ dist (z i) (z j) := by
    let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    by_cases hpe : pairs.Nonempty
    · let dmin := pairs.inf' hpe (fun p => dist (z p.1) (z p.2))
      have hd_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        exact dist_pos.mpr fun h => hne (hz_inj h)
      refine ⟨dmin / 2, half_pos hd_pos, fun i j hij => ?_⟩
      have hmem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
      have hle : dmin ≤ dist (z i) (z j) := Finset.inf'_le _ hmem
      linarith
    · refine ⟨1, one_pos, fun i j hij => ?_⟩
      exfalso; exact hpe ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩⟩
  obtain ⟨r, hr_pos, hr_sep⟩ := hex_r
  have hsingle : ∀ j : Fin n, ∃ (Uj : Set (Fin n → ℂ)) (Vj : Set ℂ) (gj : (Fin n → ℂ) → ℂ → ℂ),
      IsOpen Uj ∧ a₀ ∈ Uj ∧ IsOpen Vj ∧ w₀ ∈ Vj ∧
      ContinuousOn (fun p : (Fin n → ℂ) × ℂ => gj p.1 p.2) (Uj ×ˢ Vj) ∧
      (∀ a ∈ Uj, ∀ w ∈ Vj, gj a w ∈ Metric.ball (z j) r) ∧
      (∀ a ∈ Uj, ∀ w ∈ Vj, (monicPoly n a).eval (gj a w) = w) ∧
      (∀ a ∈ Uj, ∀ w ∈ Vj, (monicPoly n a).derivative.eval (gj a w) ≠ 0) ∧
      (∀ a ∈ Uj, ∀ w ∈ Vj, HasDerivAt (gj a) (((monicPoly n a).derivative.eval (gj a w))⁻¹) w) := by
    intro j
    obtain ⟨Uj, Vj, gj, hUo, haU, hVo, hwV, hcont, _, hball, hev, hdne, hder⟩ :=
      exists_single_local_branch a₀ (z j) (hz_dne j) hr_pos
    rw [hz_eval j] at hwV
    exact ⟨Uj, Vj, gj, hUo, haU, hVo, hwV, hcont, hball, hev, hdne, hder⟩
  choose Uj Vj g hUo haU hVo hwV hcont hball hev hdne hder using hsingle
  let U : Set (Fin n → ℂ) := ⋂ j : Fin n, Uj j
  let V : Set ℂ := ⋂ j : Fin n, Vj j
  have hU_open : IsOpen U := isOpen_iInter_of_finite hUo
  have ha₀_U : a₀ ∈ U := mem_iInter.mpr haU
  have hV_open : IsOpen V := isOpen_iInter_of_finite hVo
  have hw₀_V : w₀ ∈ V := mem_iInter.mpr hwV
  have hU_sub : ∀ j, U ⊆ Uj j := fun j => iInter_subset _ j
  have hV_sub : ∀ j, V ⊆ Vj j := fun j => iInter_subset _ j
  have hg_inj : ∀ a ∈ U, ∀ w ∈ V, Function.Injective (fun j => g j a w) := by
    intro a ha w hw i j hij
    dsimp only at hij
    by_contra hne
    have hi : dist (g i a w) (z i) < r := Metric.mem_ball.mp (hball i a (hU_sub i ha) w (hV_sub i hw))
    have hj : dist (g j a w) (z j) < r := Metric.mem_ball.mp (hball j a (hU_sub j ha) w (hV_sub j hw))
    have htri := dist_triangle (z i) (g i a w) (z j)
    rw [dist_comm (z i) (g i a w)] at htri
    rw [hij] at hi htri
    linarith [hr_sep i j hne]
  refine ⟨U, V, g, hU_open, ha₀_U, hV_open, hw₀_V, ?_, hg_inj, ?_, ?_, ?_, ?_⟩
  · intro j; exact (hcont j).mono (prod_mono (hU_sub j) (hV_sub j))
  · intro j a ha w hw; exact hev j a (hU_sub j ha) w (hV_sub j hw)
  · intro j a ha w hw; exact hdne j a (hU_sub j ha) w (hV_sub j hw)
  · intro j a ha w hw; exact hder j a (hU_sub j ha) w (hV_sub j hw)
  · intro a ha w hw
    let q := monicPoly n a - C w
    have hq_deg : q.natDegree = n := by rw [Polynomial.natDegree_sub_C, monicPoly_natDegree]
    have hq_monic : q.Monic :=
      (monicPoly_monic n a).sub_of_left <| Polynomial.degree_C_le.trans_lt <| by
        rw [Polynomial.degree_eq_natDegree (monicPoly_monic n a).ne_zero, monicPoly_natDegree]
        exact_mod_cast hn
    have hq_card : q.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hq_deg]
    let m : Multiset ℂ := Finset.univ.val.map (fun j => g j a w)
    have hm_nodup : m.Nodup :=
      Multiset.Nodup.map (hg_inj a ha w hw) Finset.univ.nodup
    have hm_le : m ≤ q.roots := by
      rw [Multiset.le_iff_subset hm_nodup]
      intro ζ hζ
      rcases Multiset.mem_map.mp hζ with ⟨j, _, rfl⟩
      exact (Polynomial.mem_roots hq_monic.ne_zero).mpr
        (by simp [q, hev j a (hU_sub j ha) w (hV_sub j hw)])
    have hm_card : m.card = q.roots.card := by
      simp [m, hq_card]
    exact (Multiset.eq_of_le_of_card_le hm_le (le_of_eq hm_card.symm)).symm

private lemma exp_mul_I_injOn_Ioo : InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
    (Ioo (0 : ℝ) (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [Complex.exp_eq_exp_iff_exists_int] at heq
  rcases heq with ⟨k, hk⟩
  have hreal : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
    have hmul : ((θ₁ : ℂ) - (θ₂ : ℂ) - (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I = 0 := by
      push_cast
      linear_combination hk
    have h0 : (θ₁ : ℂ) - (θ₂ : ℂ) - (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  have hk0 : k = 0 := by
    by_contra hne
    have hpi : 0 < Real.pi := Real.pi_pos
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [h₁.1, h₂.2]
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [h₁.2, h₂.1]
  rw [hk0] at hreal; simp at hreal; exact hreal

private lemma finite_preimage_eval {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (_hp : p.Monic) (hdeg : p.natDegree = n) {S : Set ℂ} (hS : S.Finite) :
    {z : ℂ | p.eval z ∈ S}.Finite := by
  have h1 : ∀ w : ℂ, {z : ℂ | p.eval z = w}.Finite := by
    intro w
    have hq_ne : p - C w ≠ 0 := by
      have hd : (p - C w).natDegree = n := by rw [Polynomial.natDegree_sub_C, hdeg]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    refine ((p - C w).roots.toFinset.finite_toSet).subset fun z hz => ?_
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (by simpa [sub_eq_zero] using hz)))
  have heq : {z : ℂ | p.eval z ∈ S} = ⋃ w ∈ S, {z : ℂ | p.eval z = w} := by
    ext z; simp
  rw [heq]
  exact hS.biUnion fun w _ => h1 w

private lemma arcSet_Icc_eq_integral_of_branch {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℂ)
    {u v : ℝ} (huv : u ≤ v) (hsub : Icc u v ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    {g : Fin n → ℂ → ℂ}
    (hcont : ∀ j, ContinuousOn (fun t : ℝ => g j (Complex.exp ((t : ℂ) * Complex.I))) (Icc u v))
    (hinj_j : ∀ t ∈ Icc u v, Function.Injective (fun j => g j (Complex.exp ((t : ℂ) * Complex.I))))
    (hev : ∀ j, ∀ t ∈ Icc u v, (monicPoly n a).eval (g j (Complex.exp ((t : ℂ) * Complex.I))) =
      Complex.exp ((t : ℂ) * Complex.I))
    (hdne : ∀ j, ∀ t ∈ Icc u v, (monicPoly n a).derivative.eval (g j (Complex.exp ((t : ℂ) * Complex.I))) ≠ 0)
    (hder : ∀ j, ∀ t ∈ Icc u v, HasDerivAt (g j)
      (((monicPoly n a).derivative.eval (g j (Complex.exp ((t : ℂ) * Complex.I))))⁻¹)
      (Complex.exp ((t : ℂ) * Complex.I)))
    (hroots : ∀ t ∈ Icc u v, (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).roots =
      Finset.univ.val.map (fun j => g j (Complex.exp ((t : ℂ) * Complex.I)))) :
    (μH[1] : Measure ℂ) (arcSet (monicPoly n a) (Icc u v)) =
      ENNReal.ofReal (∫ t in u..v, circleIntegrand (monicPoly n a) t) := by
  let γ : Fin n → ℝ → ℂ := fun j t => g j (Complex.exp ((t : ℂ) * Complex.I))
  let γ' : Fin n → ℝ → ℂ := fun j t =>
    ((monicPoly n a).derivative.eval (γ j t))⁻¹ * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
  have hγ_deriv : ∀ j, ∀ t ∈ Icc u v, HasDerivAt (γ j) (γ' j t) t := by
    intro j t ht
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
    exact (hder j t ht).comp t hexp
  have hγ'_norm : ∀ j, ∀ t ∈ Icc u v, ‖γ' j t‖ = ‖(monicPoly n a).derivative.eval (γ j t)‖⁻¹ := by
    intro j t _
    simp only [γ', norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hγ'_cont : ∀ j, ContinuousOn (γ' j) (Icc u v) := by
    intro j
    have h1 : ContinuousOn (fun t : ℝ => (monicPoly n a).derivative.eval (γ j t)) (Icc u v) :=
      ((monicPoly n a).derivative.continuous.comp_continuousOn (hcont j))
    have h2 : ContinuousOn (fun t : ℝ => ((monicPoly n a).derivative.eval (γ j t))⁻¹) (Icc u v) :=
      h1.inv₀ fun t ht => hdne j t ht
    have h3 : ContinuousOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I) (Icc u v) :=
      ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const).continuousOn
    exact h2.mul h3
  have hγ_inj : ∀ j, InjOn (γ j) (Icc u v) := by
    intro j t₁ ht₁ t₂ ht₂ heq
    dsimp only [γ] at heq
    have h1 := hev j t₁ ht₁
    have h2 := hev j t₂ ht₂
    rw [heq] at h1
    exact exp_mul_I_injOn_Ioo (hsub ht₁) (hsub ht₂) (h1.symm.trans h2)
  have harc_eq : arcSet (monicPoly n a) (Icc u v) = ⋃ j : Fin n, γ j '' Icc u v := by
    ext z
    constructor
    · rintro ⟨t, ht, htz⟩
      have hq_ne : monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I)) ≠ 0 := by
        have hd : (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).natDegree = n := by
          rw [Polynomial.natDegree_sub_C, monicPoly_natDegree]
        intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
      have hmem : z ∈ (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).roots :=
        (Polynomial.mem_roots hq_ne).mpr (by simp [htz])
      rw [hroots t ht] at hmem
      rcases Multiset.mem_map.mp hmem with ⟨j, _, rfl⟩
      exact mem_iUnion.mpr ⟨j, ⟨t, ht, rfl⟩⟩
    · intro hz
      rcases mem_iUnion.mp hz with ⟨j, t, ht, rfl⟩
      exact ⟨t, ht, hev j t ht⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin n => γ j '' Icc u v) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h2⟩
    dsimp only [γ] at h2
    have he1 := hev i t₁ ht₁
    have he2 := hev j t₂ ht₂
    rw [h2] at he2
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (hsub ht₁) (hsub ht₂) (he1.symm.trans he2)
    subst ht_eq
    exact hij (hinj_j t₁ ht₁ h2.symm)
  have hmeas : ∀ j : Fin n, MeasurableSet (γ j '' Icc u v) := fun j =>
    (isCompact_Icc.image_of_continuousOn (hcont j)).measurableSet
  have hci_eq : ∀ t ∈ Icc u v, circleIntegrand (monicPoly n a) t = ∑ j : Fin n, ‖γ' j t‖ := by
    intro t ht
    unfold circleIntegrand
    rw [hroots t ht, Multiset.map_map]
    change (Finset.univ.val.map (fun j : Fin n => ‖(monicPoly n a).derivative.eval (γ j t)‖⁻¹)).sum = _
    change ∑ j : Fin n, ‖(monicPoly n a).derivative.eval (γ j t)‖⁻¹ = ∑ j : Fin n, ‖γ' j t‖
    exact Finset.sum_congr rfl fun j _ => (hγ'_norm j t ht).symm
  rw [harc_eq, measure_iUnion hdisj hmeas, tsum_fintype]
  have hsum_meas : ∑ j : Fin n, (μH[1] : Measure ℂ) (γ j '' Icc u v) =
      ∑ j : Fin n, ENNReal.ofReal (∫ t in u..v, ‖γ' j t‖) :=
    Finset.sum_congr rfl fun j _ =>
      hausdorffMeasure_one_image_Icc_eq_integral huv (hγ_inj j) (hγ_deriv j) (hγ'_cont j)
  rw [hsum_meas, ← ENNReal.ofReal_sum_of_nonneg (fun j _ =>
    intervalIntegral.integral_nonneg huv fun t _ => norm_nonneg _)]
  congr 1
  rw [← intervalIntegral.integral_finsetSum]
  · exact intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le huv] at ht; exact (hci_eq t ht).symm
  · intro j _
    have hsub_u : uIcc u v ⊆ Icc u v := by rw [uIcc_of_le huv]
    exact ((hγ'_cont j).norm.mono hsub_u).intervalIntegrable

private lemma arcSet_Icc_grid_sum {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n)
    {α β : ℝ} (hαβ : α ≤ β) (hsub : Icc α β ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    {M : ℕ} (hM_pos : 0 < M) :
    (μH[1] : Measure ℂ) (arcSet p (Icc α β)) =
      ∑ k ∈ Finset.range M,
        (μH[1] : Measure ℂ) (arcSet p (Icc (gridPt α β M k) (gridPt α β M (k + 1)))) := by
  have hcont_exp : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  let Epts : Set ℂ := {z : ℂ | p.eval z ∈
    (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
      (Finset.image (gridPt α β M) (Finset.range (M + 1)) : Set ℝ)}
  have hEpts_zero : (μH[1] : Measure ℂ) Epts = 0 :=
    hausdorffMeasure_one_finite_eq_zero (finite_preimage_eval hn hp hdeg ((Finset.finite_toSet _).image _))
  have hpiece_eq : ∀ k ∈ Finset.range M,
      (μH[1] : Measure ℂ) (arcSet p (Icc (gridPt α β M k) (gridPt α β M (k + 1)))) =
        (μH[1] : Measure ℂ) (arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) := by
    intro k hk
    have hk' : k < M := Finset.mem_range.mp hk
    have hdiff : arcSet p (Icc (gridPt α β M k) (gridPt α β M (k + 1))) ⊆
        arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1))) ∪ Epts := by
      rintro z ⟨t, ht, htz⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact Or.inr ⟨gridPt α β M k, Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr (by omega), rfl⟩), htz.symm⟩
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact Or.inr ⟨gridPt α β M (k + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩), htz.symm⟩
        · exact Or.inl ⟨t, ⟨h1, h2⟩, htz⟩
    refine le_antisymm ?_ (measure_mono fun z ⟨t, ht, htz⟩ => ⟨t, Ioo_subset_Icc_self ht, htz⟩)
    calc (μH[1] : Measure ℂ) (arcSet p (Icc (gridPt α β M k) (gridPt α β M (k + 1))))
        ≤ (μH[1] : Measure ℂ) (arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1))) ∪ Epts) :=
          measure_mono hdiff
      _ ≤ (μH[1] : Measure ℂ) (arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) +
            (μH[1] : Measure ℂ) Epts := measure_union_le _ _
      _ = _ := by rw [hEpts_zero, add_zero]
  have hmeas_oo : ∀ k ∈ Finset.range M,
      MeasurableSet (arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) := by
    intro k hk
    have hk' : k < M := Finset.mem_range.mp hk
    have hcell_sub := gridPt_Icc_subset hαβ hM_pos hk'
    have hpre : arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1))) =
        (fun z => p.eval z) ⁻¹'
          ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
            Ioo (gridPt α β M k) (gridPt α β M (k + 1))) := by
      ext z; simp [arcSet, eq_comm]
    rw [hpre]
    have hset : (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
          Ioo (gridPt α β M k) (gridPt α β M (k + 1)) =
        ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
          Icc (gridPt α β M k) (gridPt α β M (k + 1))) \
        {Complex.exp ((gridPt α β M k : ℂ) * Complex.I),
          Complex.exp ((gridPt α β M (k + 1) : ℂ) * Complex.I)} := by
      have hle : gridPt α β M k ≤ gridPt α β M (k + 1) := gridPt_mono hαβ M (Nat.le_succ k)
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
        rintro (h1 | h2)
        · have := exp_mul_I_injOn_Ioo (hsub (hcell_sub (Ioo_subset_Icc_self ht)))
            (hsub (hcell_sub (left_mem_Icc.mpr hle))) h1
          linarith [ht.1]
        · have := exp_mul_I_injOn_Ioo (hsub (hcell_sub (Ioo_subset_Icc_self ht)))
            (hsub (hcell_sub (right_mem_Icc.mpr hle))) h2
          linarith [ht.2]
      · rintro ⟨⟨t, ht, rfl⟩, hne⟩
        refine ⟨t, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne ht.1 fun h => hne (Or.inl (by rw [h]))
        · exact lt_of_le_of_ne ht.2 fun h => hne (Or.inr (by rw [h]; rfl))
    have hmeas_img : MeasurableSet ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
        Ioo (gridPt α β M k) (gridPt α β M (k + 1))) := by
      rw [hset]
      exact (isCompact_Icc.image hcont_exp).measurableSet.diff
        ((Set.finite_singleton _).insert _).measurableSet
    exact hmeas_img.preimage p.continuous.measurable
  have hdisj_oo : PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun k => arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) := by
    intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
    have hi' : i < M := Finset.mem_range.mp hi
    have hj' : j < M := Finset.mem_range.mp hj
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo
      (hsub (gridPt_Icc_subset hαβ hM_pos hi' (Ioo_subset_Icc_self ht₁)))
      (hsub (gridPt_Icc_subset hαβ hM_pos hj' (Ioo_subset_Icc_self ht₂))) (h1.symm.trans h2)
    subst ht_eq
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := gridPt_mono hαβ M (show i + 1 ≤ j by omega); linarith [ht₁.2, ht₂.1]
    · have := gridPt_mono hαβ M (show j + 1 ≤ i by omega); linarith [ht₂.2, ht₁.1]
  have hunion : arcSet p (Icc α β) ⊆
      (⋃ k ∈ Finset.range M, arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) ∪ Epts := by
    rintro z ⟨t, ht, htz⟩
    rw [Icc_eq_biUnion_grid hαβ hM_pos] at ht
    rcases mem_iUnion₂.mp ht with ⟨k, hk, htk⟩
    rw [Finset.mem_range] at hk
    rcases eq_or_lt_of_le htk.1 with rfl | h1
    · exact Or.inr ⟨gridPt α β M k, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (by omega), rfl⟩), htz.symm⟩
    · rcases eq_or_lt_of_le htk.2 with rfl | h2
      · exact Or.inr ⟨gridPt α β M (k + 1), Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩), htz.symm⟩
      · exact Or.inl (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, ⟨t, ⟨h1, h2⟩, htz⟩⟩)
  have hrev : (⋃ k ∈ Finset.range M, arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) ⊆
      arcSet p (Icc α β) :=
    iUnion₂_subset fun k hk z ⟨t, ht, htz⟩ =>
      ⟨t, gridPt_Icc_subset hαβ hM_pos (Finset.mem_range.mp hk) (Ioo_subset_Icc_self ht), htz⟩
  have heq : (μH[1] : Measure ℂ) (arcSet p (Icc α β)) =
      (μH[1] : Measure ℂ) (⋃ k ∈ Finset.range M,
        arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) := by
    refine le_antisymm ?_ (measure_mono hrev)
    calc (μH[1] : Measure ℂ) (arcSet p (Icc α β))
        ≤ (μH[1] : Measure ℂ) ((⋃ k ∈ Finset.range M,
            arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) ∪ Epts) :=
          measure_mono hunion
      _ ≤ (μH[1] : Measure ℂ) (⋃ k ∈ Finset.range M,
            arcSet p (Ioo (gridPt α β M k) (gridPt α β M (k + 1)))) +
            (μH[1] : Measure ℂ) Epts := measure_union_le _ _
      _ = _ := by rw [hEpts_zero, add_zero]
  rw [heq, measure_biUnion_finset hdisj_oo hmeas_oo]
  exact Finset.sum_congr rfl fun k hk => (hpiece_eq k hk).symm

private structure RegularBranchBall (n : ℕ) (a₀ : Fin n → ℂ) (θ : ℝ) where
  U : Set (Fin n → ℂ)
  δ : ℝ
  g : Fin n → (Fin n → ℂ) → ℂ → ℂ
  hU_open : IsOpen U
  ha₀_U : a₀ ∈ U
  hδ_pos : 0 < δ
  hcont : ∀ j, ContinuousOn (fun p : (Fin n → ℂ) × ℝ => g j p.1 (Complex.exp ((p.2 : ℂ) * Complex.I)))
    (U ×ˢ Metric.ball θ δ)
  hinj : ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ, Function.Injective (fun j => g j a (Complex.exp ((t : ℂ) * Complex.I)))
  hev : ∀ j, ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ,
    (monicPoly n a).eval (g j a (Complex.exp ((t : ℂ) * Complex.I))) = Complex.exp ((t : ℂ) * Complex.I)
  hdne : ∀ j, ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ,
    (monicPoly n a).derivative.eval (g j a (Complex.exp ((t : ℂ) * Complex.I))) ≠ 0
  hder : ∀ j, ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ,
    HasDerivAt (g j a) (((monicPoly n a).derivative.eval (g j a (Complex.exp ((t : ℂ) * Complex.I))))⁻¹)
      (Complex.exp ((t : ℂ) * Complex.I))
  hroots : ∀ a ∈ U, ∀ t ∈ Metric.ball θ δ,
    (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).roots =
      Finset.univ.val.map (fun j => g j a (Complex.exp ((t : ℂ) * Complex.I)))

private lemma exists_regularBranchBall {n : ℕ} (hn : 1 ≤ n) (a₀ : Fin n → ℂ) (θ : ℝ)
    (hreg : Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a₀)) :
    Nonempty (RegularBranchBall n a₀ θ) := by
  have hcont_exp : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  obtain ⟨Uθ, Vθ, g, hUo, haU, hVo, hwV, hcont, hinj, hev, hdne, hder, hroots⟩ :=
    exists_local_inverse_branches hn a₀ (Complex.exp ((θ : ℂ) * Complex.I)) hreg
  have hpre_open : IsOpen ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ⁻¹' Vθ) :=
    hVo.preimage hcont_exp
  obtain ⟨δθ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hpre_open θ hwV
  refine ⟨⟨Uθ, δθ, g, hUo, haU, hδ_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    have hmap : Continuous (fun p : (Fin n → ℂ) × ℝ => (p.1, Complex.exp ((p.2 : ℂ) * Complex.I))) :=
      continuous_fst.prodMk (hcont_exp.comp continuous_snd)
    refine (hcont j).comp hmap.continuousOn ?_
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    exact ⟨ha, hball_sub ht⟩
  · intro a ha t ht; exact hinj a ha _ (hball_sub ht)
  · intro j a ha t ht; exact hev j a ha _ (hball_sub ht)
  · intro j a ha t ht; exact hdne j a ha _ (hball_sub ht)
  · intro j a ha t ht; exact hder j a ha _ (hball_sub ht)
  · intro a ha t ht; exact hroots a ha _ (hball_sub ht)

private lemma continuousOn_snd_of_prod {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : α → β → γ} {s : Set α} {t : Set β}
    {a : α} (ha : a ∈ s) (hf : ContinuousOn (fun p : α × β => f p.1 p.2) (s ×ˢ t)) :
    ContinuousOn (f a) t :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hb => ⟨ha, hb⟩

private lemma regular_Icc_continuous_and_reg {n : ℕ} (hn : 1 ≤ n) {a₀ : Fin n → ℂ} {α β : ℝ}
    (B : (θ : Icc α β) → RegularBranchBall n a₀ θ.1)
    {s : Finset (Icc α β)} (hs_cov : Icc α β ⊆ ⋃ θ ∈ s, Metric.ball θ.1 ((B θ).δ / 2)) :
    let U : Set (Fin n → ℂ) := ⋂ θ ∈ s, (B θ).U
    ContinuousOn (fun p : (Fin n → ℂ) × ℝ => circleIntegrand (monicPoly n p.1) p.2) (U ×ˢ Icc α β) ∧
    (∀ a ∈ U, ∀ θ ∈ Icc α β, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a)) := by
  intro U
  have hU_sub : ∀ θ ∈ s, U ⊆ (B θ).U := fun θ hθ => biInter_subset_of_mem hθ
  constructor
  · intro ⟨a, t⟩ ⟨ha, ht⟩
    have ht_cov := hs_cov ht
    simp only [mem_iUnion] at ht_cov
    rcases ht_cov with ⟨θ, hθs, ht_ball⟩
    have ht_ball' : t ∈ Metric.ball θ.1 (B θ).δ :=
      Metric.ball_subset_ball (by linarith [(B θ).hδ_pos]) ht_ball
    let F : (Fin n → ℂ) × ℝ → ℝ := fun p =>
      ∑ j : Fin n, ‖(monicPoly n p.1).derivative.eval ((B θ).g j p.1 (Complex.exp ((p.2 : ℂ) * Complex.I)))‖⁻¹
    have hF_cont : ContinuousOn F ((B θ).U ×ˢ Metric.ball θ.1 (B θ).δ) := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      have h1 : ContinuousOn (fun p : (Fin n → ℂ) × ℝ =>
          (monicPoly n p.1).derivative.eval ((B θ).g j p.1 (Complex.exp ((p.2 : ℂ) * Complex.I))))
          ((B θ).U ×ˢ Metric.ball θ.1 (B θ).δ) :=
        (continuous_monicPoly_deriv_eval n).comp_continuousOn
          (continuous_fst.continuousOn.prodMk ((B θ).hcont j))
      exact h1.norm.inv₀ fun p hp => norm_ne_zero_iff.mpr ((B θ).hdne j p.1 hp.1 p.2 hp.2)
    have heq_on : EqOn (fun p : (Fin n → ℂ) × ℝ => circleIntegrand (monicPoly n p.1) p.2) F
        ((B θ).U ×ˢ Metric.ball θ.1 (B θ).δ) := by
      rintro ⟨a', t'⟩ ⟨ha', ht'⟩
      dsimp only [circleIntegrand, F]
      rw [(B θ).hroots a' ha' t' ht', Multiset.map_map]
      rfl
    have hopen_nbhd : IsOpen ((B θ).U ×ˢ Metric.ball θ.1 (B θ).δ) :=
      (B θ).hU_open.prod Metric.isOpen_ball
    have hmem_nbhd : (a, t) ∈ (B θ).U ×ˢ Metric.ball θ.1 (B θ).δ := ⟨hU_sub θ hθs ha, ht_ball'⟩
    exact ((hF_cont.congr heq_on).continuousAt (hopen_nbhd.mem_nhds hmem_nbhd)).continuousWithinAt
  · intro a ha t ht ⟨ζ, hd0, hevζ⟩
    have ht_cov := hs_cov ht
    simp only [mem_iUnion] at ht_cov
    rcases ht_cov with ⟨θ, hθs, ht_ball⟩
    have ht_ball' : t ∈ Metric.ball θ.1 (B θ).δ :=
      Metric.ball_subset_ball (by linarith [(B θ).hδ_pos]) ht_ball
    have hq_ne : monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I)) ≠ 0 := by
      have hd : (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).natDegree = n := by
        rw [Polynomial.natDegree_sub_C, monicPoly_natDegree]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    have hmem : ζ ∈ (monicPoly n a - C (Complex.exp ((t : ℂ) * Complex.I))).roots :=
      (Polynomial.mem_roots hq_ne).mpr (by simp [hevζ])
    rw [(B θ).hroots a (hU_sub θ hθs ha) t ht_ball'] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨j, _, rfl⟩
    exact (B θ).hdne j a (hU_sub θ hθs ha) t ht_ball' hd0

/-- On a regular compact interval `[α, β] ⊆ (0, 2π)` avoiding critical values of `monicPoly n a₀`,
there is an open neighborhood `U ∋ a₀` where `arcSet` has exact Hausdorff measure equal to
the circle integral, and the integrand is jointly continuous on `U ×ˢ [α, β]`. -/
theorem regular_Icc_measure_and_continuity {n : ℕ} (hn : 1 ≤ n) (a₀ : Fin n → ℂ)
    {α β : ℝ} (hαβ : α ≤ β) (hsub : Icc α β ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    (hreg : ∀ θ ∈ Icc α β, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a₀)) :
    ∃ U : Set (Fin n → ℂ), IsOpen U ∧ a₀ ∈ U ∧
      ContinuousOn (fun p : (Fin n → ℂ) × ℝ => circleIntegrand (monicPoly n p.1) p.2) (U ×ˢ Icc α β) ∧
      (∀ a ∈ U, ∀ θ ∈ Icc α β, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a)) ∧
      (∀ a ∈ U, (μH[1] : Measure ℂ) (arcSet (monicPoly n a) (Icc α β)) =
        ENNReal.ofReal (∫ θ in α..β, circleIntegrand (monicPoly n a) θ)) := by
  obtain ⟨B⟩ : Nonempty ((θ : Icc α β) → RegularBranchBall n a₀ θ.1) :=
    ⟨fun θ => Classical.choice (exists_regularBranchBall hn a₀ θ.1 (hreg θ.1 θ.2))⟩
  have hcov : Icc α β ⊆ ⋃ θ : Icc α β, Metric.ball θ.1 ((B θ).δ / 2) := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (B ⟨t, ht⟩).hδ_pos)⟩
  obtain ⟨s, hs_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun θ : Icc α β => Metric.ball θ.1 ((B θ).δ / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    have hα_mem := hs_cov (left_mem_Icc.mpr hαβ)
    simp only [mem_iUnion] at hα_mem
    rcases hα_mem with ⟨θ, hθs, _⟩
    exact ⟨θ, hθs⟩
  let U : Set (Fin n → ℂ) := ⋂ θ ∈ s, (B θ).U
  have hU_open : IsOpen U := isOpen_biInter_finset fun θ _ => (B θ).hU_open
  have ha₀_U : a₀ ∈ U := mem_iInter₂.mpr fun θ _ => (B θ).ha₀_U
  have hU_sub : ∀ θ ∈ s, U ⊆ (B θ).U := fun θ hθ => biInter_subset_of_mem hθ
  obtain ⟨hci_cont, hreg_U⟩ := regular_Icc_continuous_and_reg hn B hs_cov
  let δmin : ℝ := s.inf' hs_ne (fun θ => (B θ).δ / 2)
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hs_ne).mpr fun θ _ => half_pos (B θ).hδ_pos
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((β - α) / δmin + 1)
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (β - α) / δmin + 1 := by
      have := div_nonneg (sub_nonneg.mpr hαβ) (le_of_lt hδmin_pos); linarith
    exact Nat.cast_pos.mp (this.trans hM_gt)
  have hstep_lt : (β - α) / (M : ℝ) < δmin := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)]
    have h1 : (β - α) / δmin < (M : ℝ) := by linarith
    have := (div_lt_iff₀ hδmin_pos).mp h1
    linarith
  refine ⟨U, hU_open, ha₀_U, hci_cont, hreg_U, ?_⟩
  intro a ha
  have hcell_meas : ∀ k ∈ Finset.range M,
      (μH[1] : Measure ℂ) (arcSet (monicPoly n a) (Icc (gridPt α β M k) (gridPt α β M (k + 1)))) =
        ENNReal.ofReal (∫ t in (gridPt α β M k)..(gridPt α β M (k + 1)), circleIntegrand (monicPoly n a) t) := by
    intro k hk
    have hk' : k < M := Finset.mem_range.mp hk
    have hcell_sub := gridPt_Icc_subset hαβ hM_pos hk'
    have hle : gridPt α β M k ≤ gridPt α β M (k + 1) := gridPt_mono hαβ M (Nat.le_succ k)
    have ht0_cov := hs_cov (hcell_sub (left_mem_Icc.mpr hle))
    simp only [mem_iUnion] at ht0_cov
    rcases ht0_cov with ⟨θ, hθs, ht0_ball⟩
    have hcell_ball : Icc (gridPt α β M k) (gridPt α β M (k + 1)) ⊆ Metric.ball θ.1 (B θ).δ := by
      intro t ht
      have hdt0 : dist t (gridPt α β M k) < δmin := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hlen := gridPt_sub_succ α β M k
        linarith [ht.2, hstep_lt]
      have hdmin_le : δmin ≤ (B θ).δ / 2 := Finset.inf'_le _ hθs
      have htri := dist_triangle t (gridPt α β M k) θ.1
      rw [Metric.mem_ball] at ht0_ball ⊢
      linarith
    have haθ : a ∈ (B θ).U := hU_sub θ hθs ha
    exact arcSet_Icc_eq_integral_of_branch hn a hle (hcell_sub.trans hsub)
      (fun j => (((B θ).hcont j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨haθ, hcell_ball ht⟩))
      (fun t ht => (B θ).hinj a haθ t (hcell_ball ht))
      (fun j t ht => (B θ).hev j a haθ t (hcell_ball ht))
      (fun j t ht => (B θ).hdne j a haθ t (hcell_ball ht))
      (fun j t ht => (B θ).hder j a haθ t (hcell_ball ht))
      (fun t ht => (B θ).hroots a haθ t (hcell_ball ht))
  have htot_meas := arcSet_Icc_grid_sum hn (monicPoly_monic n a) (monicPoly_natDegree n a) hαβ hsub hM_pos
  have hci_nn : ∀ t, 0 ≤ circleIntegrand (monicPoly n a) t := fun t => by
    unfold circleIntegrand
    exact Multiset.sum_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩
      exact inv_nonneg.mpr (norm_nonneg _)
  have hci_cont_a : ContinuousOn (fun t : ℝ => circleIntegrand (monicPoly n a) t) (Icc α β) :=
    continuousOn_snd_of_prod (f := fun a' t => circleIntegrand (monicPoly n a') t) ha hci_cont
  have hint_grid : ∫ t in α..β, circleIntegrand (monicPoly n a) t =
      ∑ k ∈ Finset.range M,
        ∫ t in (gridPt α β M k)..(gridPt α β M (k + 1)), circleIntegrand (monicPoly n a) t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun t => circleIntegrand (monicPoly n a) t) (a := gridPt α β M) (n := M) fun k hk => by
        have hsub_u : uIcc (gridPt α β M k) (gridPt α β M (k + 1)) ⊆ Icc α β := by
          rw [uIcc_of_le (gridPt_mono hαβ M (Nat.le_succ k))]
          exact gridPt_Icc_subset hαβ hM_pos hk
        exact (hci_cont_a.mono hsub_u).intervalIntegrable
    rw [gridPt_zero, gridPt_end α β hM_pos] at h
    exact h.symm
  rw [htot_meas, Finset.sum_congr rfl hcell_meas, ← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
    intervalIntegral.integral_nonneg (gridPt_mono hαβ M (Nat.le_succ k)) fun t _ => hci_nn t),
    ← hint_grid]

-- ============================================================================
-- Section 4: Universal ball-cover bound, circle-integral identity,
--            Eremenko-Hayman Lemma 4 continuity & extremizer existence
-- ============================================================================

private lemma critVals_finite {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) : (critVals p).Finite := by
  have hd_ne : p.derivative ≠ 0 := by
    intro h0
    have hc : p.derivative.coeff (n - 1) = (n : ℂ) := by
      have h1 : n - 1 + 1 = n := by omega
      rw [Polynomial.coeff_derivative, h1, show p.coeff n = 1 from hdeg ▸ hp.coeff_natDegree, one_mul]
      norm_cast
    rw [h0, Polynomial.coeff_zero] at hc
    exact Nat.cast_ne_zero.mpr (by omega) hc.symm
  refine ((p.derivative.roots.toFinset.finite_toSet).image p.eval).subset ?_
  rintro w ⟨z, hz0, rfl⟩
  exact ⟨z, Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd_ne).mpr hz0)), rfl⟩

private lemma badAngles_finite {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ 2 * Real.pi) :
    {θ ∈ Ioo α β | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p}.Finite := by
  let S := {θ ∈ Ioo α β | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p}
  have hS_sub : S ⊆ Ioo (0 : ℝ) (2 * Real.pi) := fun θ ⟨⟨h1, h2⟩, _⟩ =>
    ⟨lt_of_le_of_lt hα h1, lt_of_lt_of_le h2 hβ⟩
  have hImg_sub : (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' S ⊆ critVals p := by
    rintro w ⟨θ, ⟨_, hcrit⟩, rfl⟩; exact hcrit
  exact Set.Finite.of_finite_image ((critVals_finite hn hp hdeg).subset hImg_sub)
    (exp_mul_I_injOn_Ioo.mono hS_sub)

/-- Partition an open interval `(α, β)` minus a finite set `B ⊆ (α, β)` into `m ≥ 1`
adjacent pairwise-disjoint open subintervals `(c 0, c 1), ..., (c (m-1), c m)`. -/
private lemma partition_Ioo_diff_finset :
    ∀ (k : ℕ) (α β : ℝ) (B : Finset ℝ), B.card = k → α < β → (∀ x ∈ B, x ∈ Ioo α β) →
      ∃ (m : ℕ) (c : ℕ → ℝ), 1 ≤ m ∧ c 0 = α ∧ c m = β ∧
        (∀ s < m, c s < c (s + 1)) ∧
        (∀ s < m, Disjoint (Ioo (c s) (c (s + 1))) (B : Set ℝ)) ∧
        Ioo α β \ (B : Set ℝ) = ⋃ s ∈ Finset.range m, Ioo (c s) (c (s + 1)) := by
  intro k
  induction k with
  | zero =>
    intro α β B hcard hαβ _
    have hB : B = ∅ := Finset.card_eq_zero.mp hcard
    subst hB
    refine ⟨1, fun s => if s = 0 then α else β, le_rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro s hs; have : s = 0 := by omega
      subst this; simpa using hαβ
    · intro s _; simp
    · ext x; simp [Finset.range_one]
  | succ k ih =>
    intro α β B hcard hαβ hBsub
    have hne : B.Nonempty := Finset.card_pos.mp (by omega)
    let xmax := B.max' hne
    have hxmax_mem : xmax ∈ B := Finset.max'_mem B hne
    have hxmax_Ioo : xmax ∈ Ioo α β := hBsub xmax hxmax_mem
    let B' := B.erase xmax
    have hB'_card : B'.card = k := by
      rw [Finset.card_erase_of_mem hxmax_mem, hcard]; omega
    have hB'_sub : ∀ x ∈ B', x ∈ Ioo α xmax := by
      intro x hx
      have hxB : x ∈ B := Finset.mem_of_mem_erase hx
      have hxne : x ≠ xmax := Finset.ne_of_mem_erase hx
      have hxle : x ≤ xmax := Finset.le_max' B x hxB
      exact ⟨(hBsub x hxB).1, lt_of_le_of_ne hxle hxne⟩
    obtain ⟨m, c, hm, hc0, hcm, hinc, hdisj, hunion⟩ := ih α xmax B' hB'_card hxmax_Ioo.1 hB'_sub
    let c' : ℕ → ℝ := fun s => if s ≤ m then c s else β
    refine ⟨m + 1, c', by omega, ?_, ?_, ?_, ?_, ?_⟩
    · simp [c', hc0]
    · simp [c']
    · intro s hs
      by_cases hsm : s < m
      · simp only [c', if_pos (le_of_lt hsm), if_pos (show s + 1 ≤ m by omega)]
        exact hinc s hsm
      · have hs_eq : s = m := by omega
        subst s
        simp only [c', le_refl, if_true, if_neg (show ¬ m + 1 ≤ m by omega), hcm]
        exact hxmax_Ioo.2
    · intro s hs
      by_cases hsm : s < m
      · simp only [c', if_pos (le_of_lt hsm), if_pos (show s + 1 ≤ m by omega)]
        rw [Set.disjoint_left]
        intro x hx hxB
        by_cases hxeq : x = xmax
        · subst hxeq
          have hle : c (s + 1) ≤ c m := by
            have hmono : ∀ a b, a ≤ b → b ≤ m → c a ≤ c b := by
              intro a b hab hbm
              induction hab with
              | refl => exact le_rfl
              | @step b' hab' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc b' (by omega)))
            exact hmono (s + 1) m (by omega) le_rfl
          linarith [hx.2, hcm]
        · exact Set.disjoint_left.mp (hdisj s hsm) hx (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxeq, hxB⟩))
      · have hs_eq : s = m := by omega
        subst s
        simp only [c', le_refl, if_true, if_neg (show ¬ m + 1 ≤ m by omega), hcm]
        rw [Set.disjoint_left]
        intro x hx hxB
        have := Finset.le_max' B x hxB
        linarith [hx.1]
    · ext x
      simp only [Set.mem_sdiff, mem_Ioo, mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨hαx, hxβ⟩, hxnotB⟩
        have hne_max : x ≠ xmax := fun h => hxnotB (h ▸ hxmax_mem)
        rcases lt_or_gt_of_ne hne_max with hlt | hgt
        · have hxmem : x ∈ Ioo α xmax \ (B' : Set ℝ) :=
            ⟨⟨hαx, hlt⟩, fun h => hxnotB (Finset.mem_of_mem_erase h)⟩
          rw [hunion] at hxmem
          simp only [mem_iUnion, Finset.mem_range, mem_Ioo] at hxmem
          rcases hxmem with ⟨s, hsm, hs1, hs2⟩
          refine ⟨s, by omega, ?_, ?_⟩ <;> simp [c', le_of_lt hsm, show s + 1 ≤ m by omega, hs1, hs2]
        · refine ⟨m, by omega, ?_, ?_⟩
          · simp [c', hcm, hgt]
          · simp [c', hxβ]
      · rintro ⟨s, hs, hs1, hs2⟩
        by_cases hsm : s < m
        · simp only [c', if_pos (le_of_lt hsm), if_pos (show s + 1 ≤ m by omega)] at hs1 hs2
          have hxmem : x ∈ ⋃ s ∈ Finset.range m, Ioo (c s) (c (s + 1)) :=
            mem_iUnion₂.mpr ⟨s, Finset.mem_range.mpr hsm, ⟨hs1, hs2⟩⟩
          rw [← hunion] at hxmem
          refine ⟨⟨hxmem.1.1, hxmem.1.2.trans hxmax_Ioo.2⟩, fun hxB => ?_⟩
          by_cases hxeq : x = xmax
          · linarith [hxmem.1.2]
          · exact hxmem.2 (Finset.mem_erase.mpr ⟨hxeq, hxB⟩)
        · have hs_eq : s = m := by omega
          subst s
          simp only [c', le_refl, if_true, if_neg (show ¬ m + 1 ≤ m by omega), hcm] at hs1 hs2
          refine ⟨⟨hxmax_Ioo.1.trans hs1, hs2⟩, fun hxB => ?_⟩
          linarith [Finset.le_max' B x hxB]

/-- Split a single regular compact interval `[u, v]` into `Ms` smooth grid branch cells. -/
private lemma regular_Icc_grid_branches {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℂ) {u v : ℝ}
    (huv : u ≤ v)
    (hreg : ∀ θ ∈ Icc u v, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a)) :
    ∃ (Ms : ℕ) (γs : Fin Ms → Fin n → ℝ → ℂ) (γs' : Fin Ms → Fin n → ℝ → ℂ),
      0 < Ms ∧
      (∀ k : Fin Ms, ∀ j : Fin n, ∀ t ∈ Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)),
        HasDerivAt (γs k j) (γs' k j t) t ∧
        (monicPoly n a).eval (γs k j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
        ‖γs' k j t‖ = ‖(monicPoly n a).derivative.eval (γs k j t)‖⁻¹) ∧
      (∀ k : Fin Ms, ∀ j : Fin n, ContinuousOn (γs' k j)
        (Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)))) ∧
      (∀ k : Fin Ms, ∀ t ∈ Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)),
        Function.Injective (fun j => γs k j t)) ∧
      ∫ θ in u..v, circleIntegrand (monicPoly n a) θ =
        ∑ k : Fin Ms, ∑ j : Fin n,
          ∫ t in (gridPt u v Ms k.1)..(gridPt u v Ms (k.1 + 1)), ‖γs' k j t‖ := by
  obtain ⟨B⟩ : Nonempty ((θ : Icc u v) → RegularBranchBall n a θ.1) :=
    ⟨fun θ => Classical.choice (exists_regularBranchBall hn a θ.1 (hreg θ.1 θ.2))⟩
  have hcov : Icc u v ⊆ ⋃ θ : Icc u v, Metric.ball θ.1 ((B θ).δ / 2) := fun t ht =>
    mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (B ⟨t, ht⟩).hδ_pos)⟩
  obtain ⟨sf, hsf_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun θ : Icc u v => Metric.ball θ.1 ((B θ).δ / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hsf_ne : sf.Nonempty := by
    have hmem := hsf_cov (left_mem_Icc.mpr huv)
    simp only [mem_iUnion] at hmem; rcases hmem with ⟨θ, hθ, _⟩; exact ⟨θ, hθ⟩
  let δmin := sf.inf' hsf_ne (fun θ => (B θ).δ / 2)
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hsf_ne).mpr fun θ _ => half_pos (B θ).hδ_pos
  obtain ⟨Ms, hMs_gt⟩ := exists_nat_gt ((v - u) / δmin + 1)
  have hMs_pos : 0 < Ms := by
    have : (0 : ℝ) < (v - u) / δmin + 1 := by
      have := div_nonneg (sub_nonneg.mpr huv) (le_of_lt hδmin_pos); linarith
    exact Nat.cast_pos.mp (this.trans hMs_gt)
  have hstep_lt : (v - u) / (Ms : ℝ) < δmin := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hMs_pos)]
    have h1 : (v - u) / δmin < (Ms : ℝ) := by linarith
    have := (div_lt_iff₀ hδmin_pos).mp h1
    linarith
  have hpick : ∀ k : Fin Ms, ∃ θ ∈ sf,
      Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)) ⊆ Metric.ball θ.1 (B θ).δ := by
    intro k
    have hcell_sub := gridPt_Icc_subset huv hMs_pos k.isLt
    have hle := gridPt_mono huv Ms (Nat.le_succ k.1)
    have hmem := hsf_cov (hcell_sub (left_mem_Icc.mpr hle))
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨θ, hθs, ht0_ball⟩
    refine ⟨θ, hθs, fun t ht => ?_⟩
    have hdt0 : dist t (gridPt u v Ms k.1) < δmin := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hlen := gridPt_sub_succ u v Ms k.1
      linarith [ht.2, hstep_lt]
    have hdmin_le : δmin ≤ (B θ).δ / 2 := Finset.inf'_le _ hθs
    have htri := dist_triangle t (gridPt u v Ms k.1) θ.1
    rw [Metric.mem_ball] at ht0_ball ⊢
    linarith
  choose θk hθk_mem hθk_ball using hpick
  let γs : Fin Ms → Fin n → ℝ → ℂ := fun k j t =>
    (B (θk k)).g j a (Complex.exp ((t : ℂ) * Complex.I))
  let γs' : Fin Ms → Fin n → ℝ → ℂ := fun k j t =>
    ((monicPoly n a).derivative.eval (γs k j t))⁻¹ * (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
  have hγs_der : ∀ k : Fin Ms, ∀ j : Fin n,
      ∀ t ∈ Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)),
        HasDerivAt (γs k j) (γs' k j t) t ∧
        (monicPoly n a).eval (γs k j t) = Complex.exp ((t : ℂ) * Complex.I) ∧
        ‖γs' k j t‖ = ‖(monicPoly n a).derivative.eval (γs k j t)‖⁻¹ := by
    intro k j t ht
    have ht_b := hθk_ball k ht
    have hexp : HasDerivAt (fun τ : ℝ => Complex.exp ((τ : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
    refine ⟨((B (θk k)).hder j a (B (θk k)).ha₀_U t ht_b).comp t hexp,
      (B (θk k)).hev j a (B (θk k)).ha₀_U t ht_b, ?_⟩
    simp only [γs', norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  have hγs'_cont : ∀ k : Fin Ms, ∀ j : Fin n, ContinuousOn (γs' k j)
      (Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1))) := by
    intro k j
    have hcont_g : ContinuousOn (γs k j) (Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1))) :=
      ((B (θk k)).hcont j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨(B (θk k)).ha₀_U, hθk_ball k ht⟩
    have h1 := (monicPoly n a).derivative.continuous.comp_continuousOn hcont_g
    have h2 := h1.inv₀ fun t ht => (B (θk k)).hdne j a (B (θk k)).ha₀_U t (hθk_ball k ht)
    have h3 : ContinuousOn (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * Complex.I)
        (Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1))) :=
      ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
        continuous_const).continuousOn
    exact h2.mul h3
  obtain ⟨hci_cont, _⟩ := regular_Icc_continuous_and_reg hn B hsf_cov
  have hci_cont_a : ContinuousOn (fun t : ℝ => circleIntegrand (monicPoly n a) t) (Icc u v) :=
    continuousOn_snd_of_prod (f := fun a' t => circleIntegrand (monicPoly n a') t)
      (mem_iInter₂.mpr fun θ _ => (B θ).ha₀_U) hci_cont
  refine ⟨Ms, γs, γs', hMs_pos, hγs_der, hγs'_cont,
    fun k t ht => (B (θk k)).hinj a (B (θk k)).ha₀_U t (hθk_ball k ht), ?_⟩
  have hgrid := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t => circleIntegrand (monicPoly n a) t) (a := gridPt u v Ms) (n := Ms) fun k hk => by
      have hsub_u : uIcc (gridPt u v Ms k) (gridPt u v Ms (k + 1)) ⊆ Icc u v := by
        rw [uIcc_of_le (gridPt_mono huv Ms (Nat.le_succ k))]
        exact gridPt_Icc_subset huv hMs_pos hk
      exact (hci_cont_a.mono hsub_u).intervalIntegrable
  rw [gridPt_zero, gridPt_end u v hMs_pos] at hgrid
  rw [← hgrid, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hle := gridPt_mono huv Ms (Nat.le_succ k.1)
  rw [← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hle] at ht
    unfold circleIntegrand
    rw [(B (θk k)).hroots a (B (θk k)).ha₀_U t (hθk_ball k ht), Multiset.map_map]
    change ∑ j : Fin n, ‖(monicPoly n a).derivative.eval (γs k j t)‖⁻¹ = ∑ j : Fin n, ‖γs' k j t‖
    exact Finset.sum_congr rfl fun j _ => (hγs_der k j t ht).2.2.symm
  · intro j _
    have hsub_u : uIcc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)) ⊆
        Icc (gridPt u v Ms k.1) (gridPt u v Ms (k.1 + 1)) := by rw [uIcc_of_le hle]
    exact ((hγs'_cont k j).norm.mono hsub_u).intervalIntegrable

/-- Universal ball-cover projection bound on a finite collection of pairwise-disjoint regular
compact intervals `Icc (u s) (v s) ⊆ Ioo 0 (2π)`. -/
private lemma regular_Icc_finset_ball_bound {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℂ)
    {m : ℕ} {u v : Fin m → ℝ}
    (huv : ∀ s, u s ≤ v s)
    (hsub : ∀ s, Icc (u s) (v s) ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    (hdisj_uv : Pairwise (Function.onFun Disjoint fun s : Fin m => Ioo (u s) (v s)))
    (hreg : ∀ s, ∀ θ ∈ Icc (u s) (v s), Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a))
    {Z : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hcov_ball : ∀ s, ∀ z ∈ arcSet (monicPoly n a) (Icc (u s) (v s)), ∃ i : Fin n, ‖z - Z i‖ ≤ r) :
    ∑ s : Fin m, ∫ θ in (u s)..(v s), circleIntegrand (monicPoly n a) θ ≤ 8 * (n : ℝ) ^ 2 * r := by
  choose Ms γs γs' hMs_pos hγs_der hγs'_cont hγs_inj hγs_sum using
    fun s : Fin m => regular_Icc_grid_branches hn a (huv s) (hreg s)
  -- Assemble all branches into one Fintype ι = (s : Fin m) × (Fin (Ms s) × Fin n)
  let ι := (s : Fin m) × (Fin (Ms s) × Fin n)
  let lo : ι → ℝ := fun idx => gridPt (u idx.1) (v idx.1) (Ms idx.1) idx.2.1.1
  let hi : ι → ℝ := fun idx => gridPt (u idx.1) (v idx.1) (Ms idx.1) (idx.2.1.1 + 1)
  let Γ : ι → ℝ → ℂ := fun idx => γs idx.1 idx.2.1 idx.2.2
  let Γ' : ι → ℝ → ℂ := fun idx => γs' idx.1 idx.2.1 idx.2.2
  have hlohi : ∀ idx : ι, lo idx ≤ hi idx := fun idx => gridPt_mono (huv idx.1) (Ms idx.1) (Nat.le_succ _)
  -- Global injectivity of (idx, t) ↦ Γ idx t on open intervals Ioo (lo idx) (hi idx)
  have hΓ_inj : ∀ idx₁ idx₂ : ι, ∀ t₁ ∈ Ioo (lo idx₁) (hi idx₁), ∀ t₂ ∈ Ioo (lo idx₂) (hi idx₂),
      Γ idx₁ t₁ = Γ idx₂ t₂ → idx₁ = idx₂ ∧ t₁ = t₂ := by
    intro ⟨s₁, k₁, j₁⟩ ⟨s₂, k₂, j₂⟩ t₁ ht₁ t₂ ht₂ heq
    have h1 := (hγs_der s₁ k₁ j₁ t₁ (Ioo_subset_Icc_self ht₁)).2.1
    have h2 := (hγs_der s₂ k₂ j₂ t₂ (Ioo_subset_Icc_self ht₂)).2.1
    have ht1_Ioo : t₁ ∈ Ioo (u s₁) (v s₁) := gridPt_Ioo_subset (huv s₁) (hMs_pos s₁) k₁.isLt ht₁
    have ht2_Ioo : t₂ ∈ Ioo (u s₂) (v s₂) := gridPt_Ioo_subset (huv s₂) (hMs_pos s₂) k₂.isLt ht₂
    dsimp only [Γ] at heq
    rw [heq] at h1
    have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (hsub s₁ (Ioo_subset_Icc_self ht1_Ioo))
      (hsub s₂ (Ioo_subset_Icc_self ht2_Ioo)) (h1.symm.trans h2)
    subst ht_eq
    have hs_eq : s₁ = s₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj_uv hne) ht1_Ioo ht2_Ioo
    subst hs_eq
    have hk_eq : k₁ = k₂ := by
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := gridPt_mono (huv s₁) (Ms s₁) (show k₁.1 + 1 ≤ k₂.1 by omega)
        linarith [ht₁.2, ht₂.1]
      · have := gridPt_mono (huv s₁) (Ms s₁) (show k₂.1 + 1 ≤ k₁.1 by omega)
        linarith [ht₂.2, ht₁.1]
    subst hk_eq
    have hj_eq : j₁ = j₂ := hγs_inj s₁ k₁ t₁ (Ioo_subset_Icc_self ht₁) heq
    subst hj_eq
    exact ⟨rfl, rfl⟩
  have hΓ_lem : ∀ idx : ι, ∀ t ∈ Ioo (lo idx) (hi idx), Γ idx t ∈ Erdos114.lemniscate (monicPoly n a) := by
    intro idx t ht
    change ‖(monicPoly n a).eval (Γ idx t)‖ = 1
    rw [(hγs_der idx.1 idx.2.1 idx.2.2 t (Ioo_subset_Icc_self ht)).2.1, Complex.norm_exp_ofReal_mul_I]
  have hΓ_arc : ∀ idx : ι, ∀ t ∈ Ioo (lo idx) (hi idx),
      Γ idx t ∈ arcSet (monicPoly n a) (Icc (u idx.1) (v idx.1)) := by
    intro idx t ht
    exact ⟨t, gridPt_Icc_subset (huv idx.1) (hMs_pos idx.1) idx.2.1.isLt (Ioo_subset_Icc_self ht),
      (hγs_der idx.1 idx.2.1 idx.2.2 t (Ioo_subset_Icc_self ht)).2.1⟩
  -- Bound Re projection sum
  let Ure : Set ℝ := ⋃ i : Fin n, Icc ((Z i).re - r) ((Z i).re + r)
  have hUre_meas : MeasurableSet Ure := MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hUre_vol : volume Ure ≤ ENNReal.ofReal (2 * (n : ℝ) * r) := by
    calc volume Ure
        ≤ ∑ i : Fin n, volume (Icc ((Z i).re - r) ((Z i).re + r)) := measure_iUnion_fintype_le _ _
      _ = ∑ _i : Fin n, ENNReal.ofReal (2 * r) := by
          refine Finset.sum_congr rfl fun i _ => by rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal (2 * (n : ℝ) * r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1; ring
  have hre_bound : ∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).re| ≤ 4 * (n : ℝ) ^ 2 * r := by
    have h1 := sum_integral_abs_deriv_le (ι := ι) hlohi
      (f := fun idx t => (Γ idx t).re) (f' := fun idx t => (Γ' idx t).re)
      (fun idx t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hγs_der idx.1 idx.2.1 idx.2.2 t ht).1)
      (fun idx => Complex.continuous_re.comp_continuousOn (hγs'_cont idx.1 idx.2.1 idx.2.2))
      hUre_meas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUre_vol) (M := 2 * n)
      (fun idx t ht => by
        obtain ⟨i, hi_r⟩ := hcov_ball idx.1 (Γ idx t) (hΓ_arc idx t ht)
        refine mem_iUnion.mpr ⟨i, ?_⟩
        have habs : |(Γ idx t).re - (Z i).re| ≤ r :=
          (Complex.abs_re_le_norm (Γ idx t - Z i)).trans hi_r
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith⟩)
      (fun x _ => by
        obtain ⟨F, hF_card, hF_sub⟩ := lemniscate_inter_re_subset_finset hn
          (monicPoly_monic n a) (monicPoly_natDegree n a) x
        classical
        let P (z : ℂ) : Prop := ∃ p : ι × ℝ, p.2 ∈ Ioo (lo p.1) (hi p.1) ∧ Γ p.1 p.2 = z
        by_cases hP_ne : ∃ z ∈ F, P z
        · obtain ⟨z₀, _, hz₀⟩ := hP_ne
          let lift' : ℂ → ι × ℝ := fun z => if h : P z then h.choose else hz₀.choose
          refine ⟨F.image lift', Finset.card_image_le.trans hF_card, fun idx t ht htx => ?_⟩
          have hz_mem : Γ idx t ∈ F := hF_sub ⟨hΓ_lem idx t ht, htx⟩
          have hPz : P (Γ idx t) := ⟨(idx, t), ht, rfl⟩
          have heq_p : lift' (Γ idx t) = (idx, t) := by
            dsimp only [lift']; rw [dif_pos hPz]
            have hspec := hPz.choose_spec
            have huniq := hΓ_inj hPz.choose.1 idx hPz.choose.2 hspec.1 t ht hspec.2
            exact Prod.ext huniq.1 huniq.2
          exact Finset.mem_image.mpr ⟨Γ idx t, hz_mem, heq_p⟩
        · refine ⟨∅, by simp, fun idx t ht htx => ?_⟩
          have hz_mem : Γ idx t ∈ F := hF_sub ⟨hΓ_lem idx t ht, htx⟩
          exfalso; exact hP_ne ⟨Γ idx t, hz_mem, ⟨(idx, t), ht, rfl⟩⟩)
    have hvol_tr : (volume Ure).toReal ≤ 2 * (n : ℝ) * r := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUre_vol
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    calc ∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).re|
        ≤ ((2 * n : ℕ) : ℝ) * (volume Ure).toReal := h1
      _ ≤ ((2 * n : ℕ) : ℝ) * (2 * (n : ℝ) * r) := mul_le_mul_of_nonneg_left hvol_tr (Nat.cast_nonneg _)
      _ = 4 * (n : ℝ) ^ 2 * r := by push_cast; ring
  -- Bound Im projection sum identically
  let Uim : Set ℝ := ⋃ i : Fin n, Icc ((Z i).im - r) ((Z i).im + r)
  have hUim_meas : MeasurableSet Uim := MeasurableSet.iUnion fun _ => measurableSet_Icc
  have hUim_vol : volume Uim ≤ ENNReal.ofReal (2 * (n : ℝ) * r) := by
    calc volume Uim
        ≤ ∑ i : Fin n, volume (Icc ((Z i).im - r) ((Z i).im + r)) := measure_iUnion_fintype_le _ _
      _ = ∑ _i : Fin n, ENNReal.ofReal (2 * r) := by
          refine Finset.sum_congr rfl fun i _ => by rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal (2 * (n : ℝ) * r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1; ring
  have him_bound : ∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).im| ≤ 4 * (n : ℝ) ^ 2 * r := by
    have h1 := sum_integral_abs_deriv_le (ι := ι) hlohi
      (f := fun idx t => (Γ idx t).im) (f' := fun idx t => (Γ' idx t).im)
      (fun idx t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hγs_der idx.1 idx.2.1 idx.2.2 t ht).1)
      (fun idx => Complex.continuous_im.comp_continuousOn (hγs'_cont idx.1 idx.2.1 idx.2.2))
      hUim_meas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUim_vol) (M := 2 * n)
      (fun idx t ht => by
        obtain ⟨i, hi_r⟩ := hcov_ball idx.1 (Γ idx t) (hΓ_arc idx t ht)
        refine mem_iUnion.mpr ⟨i, ?_⟩
        have habs : |(Γ idx t).im - (Z i).im| ≤ r :=
          (Complex.abs_im_le_norm (Γ idx t - Z i)).trans hi_r
        rw [abs_le] at habs
        exact ⟨by linarith, by linarith⟩)
      (fun y _ => by
        obtain ⟨F, hF_card, hF_sub⟩ := lemniscate_inter_im_subset_finset hn
          (monicPoly_monic n a) (monicPoly_natDegree n a) y
        classical
        let P (z : ℂ) : Prop := ∃ p : ι × ℝ, p.2 ∈ Ioo (lo p.1) (hi p.1) ∧ Γ p.1 p.2 = z
        by_cases hP_ne : ∃ z ∈ F, P z
        · obtain ⟨z₀, _, hz₀⟩ := hP_ne
          let lift' : ℂ → ι × ℝ := fun z => if h : P z then h.choose else hz₀.choose
          refine ⟨F.image lift', Finset.card_image_le.trans hF_card, fun idx t ht hty => ?_⟩
          have hz_mem : Γ idx t ∈ F := hF_sub ⟨hΓ_lem idx t ht, hty⟩
          have hPz : P (Γ idx t) := ⟨(idx, t), ht, rfl⟩
          have heq_p : lift' (Γ idx t) = (idx, t) := by
            dsimp only [lift']; rw [dif_pos hPz]
            have hspec := hPz.choose_spec
            have huniq := hΓ_inj hPz.choose.1 idx hPz.choose.2 hspec.1 t ht hspec.2
            exact Prod.ext huniq.1 huniq.2
          exact Finset.mem_image.mpr ⟨Γ idx t, hz_mem, heq_p⟩
        · refine ⟨∅, by simp, fun idx t ht hty => ?_⟩
          have hz_mem : Γ idx t ∈ F := hF_sub ⟨hΓ_lem idx t ht, hty⟩
          exfalso; exact hP_ne ⟨Γ idx t, hz_mem, ⟨(idx, t), ht, rfl⟩⟩)
    have hvol_tr : (volume Uim).toReal ≤ 2 * (n : ℝ) * r := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUim_vol
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    calc ∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).im|
        ≤ ((2 * n : ℕ) : ℝ) * (volume Uim).toReal := h1
      _ ≤ ((2 * n : ℕ) : ℝ) * (2 * (n : ℝ) * r) := mul_le_mul_of_nonneg_left hvol_tr (Nat.cast_nonneg _)
      _ = 4 * (n : ℝ) ^ 2 * r := by push_cast; ring
  -- Combine via ‖w‖ ≤ |w.re| + |w.im|
  have hsum_eq : ∑ s : Fin m, ∫ θ in (u s)..(v s), circleIntegrand (monicPoly n a) θ =
      ∑ idx : ι, ∫ t in (lo idx)..(hi idx), ‖Γ' idx t‖ := by
    rw [Finset.sum_congr rfl fun s _ => hγs_sum s]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hsum_eq]
  have hnorm_le : ∀ idx : ι,
      ∫ t in (lo idx)..(hi idx), ‖Γ' idx t‖ ≤
        (∫ t in (lo idx)..(hi idx), |(Γ' idx t).re|) + (∫ t in (lo idx)..(hi idx), |(Γ' idx t).im|) := by
    intro idx
    have hsub_u : uIcc (lo idx) (hi idx) ⊆ Icc (lo idx) (hi idx) := by rw [uIcc_of_le (hlohi idx)]
    have hcont := hγs'_cont idx.1 idx.2.1 idx.2.2
    have hi_norm : IntervalIntegrable (fun t => ‖Γ' idx t‖) volume (lo idx) (hi idx) :=
      (hcont.norm.mono hsub_u).intervalIntegrable
    have hi_re : IntervalIntegrable (fun t => |(Γ' idx t).re|) volume (lo idx) (hi idx) :=
      (((Complex.continuous_re.comp_continuousOn hcont).abs).mono hsub_u).intervalIntegrable
    have hi_im : IntervalIntegrable (fun t => |(Γ' idx t).im|) volume (lo idx) (hi idx) :=
      (((Complex.continuous_im.comp_continuousOn hcont).abs).mono hsub_u).intervalIntegrable
    rw [← intervalIntegral.integral_add hi_re hi_im]
    exact intervalIntegral.integral_mono_on (hlohi idx) hi_norm (hi_re.add hi_im) fun t _ =>
      Complex.norm_le_abs_re_add_abs_im (Γ' idx t)
  calc ∑ idx : ι, ∫ t in (lo idx)..(hi idx), ‖Γ' idx t‖
      ≤ ∑ idx : ι, ((∫ t in (lo idx)..(hi idx), |(Γ' idx t).re|) +
          (∫ t in (lo idx)..(hi idx), |(Γ' idx t).im|)) := Finset.sum_le_sum fun idx _ => hnorm_le idx
    _ = (∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).re|) +
          (∑ idx : ι, ∫ t in (lo idx)..(hi idx), |(Γ' idx t).im|) := Finset.sum_add_distrib
    _ ≤ 4 * (n : ℝ) ^ 2 * r + 4 * (n : ℝ) ^ 2 * r := add_le_add hre_bound him_bound
    _ = 8 * (n : ℝ) ^ 2 * r := by ring

private lemma ofReal_multiset_sum_of_nonneg {s : Multiset ℝ} (hs : ∀ x ∈ s, 0 ≤ x) :
    ENNReal.ofReal s.sum = (s.map ENNReal.ofReal).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
      ENNReal.ofReal_add ha (Multiset.sum_nonneg ht), ih ht]

private lemma circleIntegrandENN_eq_ofReal_of_reg {p : ℂ[X]} {θ : ℝ}
    (hreg : Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p) (hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0) :
    circleIntegrandENN p θ = ENNReal.ofReal (circleIntegrand p θ) := by
  unfold circleIntegrandENN circleIntegrand
  rw [ofReal_multiset_sum_of_nonneg]
  · congr 1
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun z hz => ?_
    have hev : p.eval z = Complex.exp ((θ : ℂ) * Complex.I) := by
      have := (Polynomial.mem_roots hp_ne).mp hz
      simpa [sub_eq_zero] using this
    have hd_ne : p.derivative.eval z ≠ 0 := fun h0 => hreg ⟨z, h0, hev⟩
    exact (ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hd_ne)).symm
  · intro x hx
    rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩
    exact inv_nonneg.mpr (norm_nonneg _)

/-- On a single regular open interval `(c, d) ⊆ (0, 2π)` avoiding `critVals p`,
the Hausdorff measure of `arcSet p (Ioo c d)` equals the `lintegral` of `circleIntegrandENN p`. -/
private lemma arcSet_measure_regular_Ioo_eq_lintegral {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {c d : ℝ} (hcd : c < d)
    (hsub : Ioo c d ⊆ Ioo (0 : ℝ) (2 * Real.pi))
    (hreg : ∀ θ ∈ Ioo c d, Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo c d)) = ∫⁻ θ in Ioo c d, circleIntegrandENN p θ := by
  let a : Fin n → ℂ := fun j => p.coeff (j : ℕ)
  have hp_eq : p = monicPoly n a := eq_monicPoly_of_monic hp hdeg
  let u : ℕ → ℝ := fun k => c + (d - c) / ((k : ℝ) + 3)
  let v : ℕ → ℝ := fun k => d - (d - c) / ((k : ℝ) + 3)
  have huv_lt : ∀ k : ℕ, u k < v k := by
    intro k
    have hk : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep : (d - c) / ((k : ℝ) + 3) ≤ (d - c) / 3 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hcd)) (by norm_num) hk
    dsimp only [u, v]; linarith
  have hJ_sub : ∀ k : ℕ, Icc (u k) (v k) ⊆ Ioo c d := by
    intro k θ hθ
    have hstep : 0 < (d - c) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hcd) (by positivity)
    exact ⟨lt_of_lt_of_le (by dsimp only [u]; linarith) hθ.1,
      lt_of_le_of_lt hθ.2 (by dsimp only [v]; linarith)⟩
  have hJ_mono : Monotone (fun k : ℕ => Icc (u k) (v k)) := by
    intro i j hij θ hθ
    have hle : (d - c) / ((j : ℝ) + 3) ≤ (d - c) / ((i : ℝ) + 3) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hcd)) (by positivity) (by gcongr)
    exact ⟨(by dsimp only [u]; linarith : u j ≤ u i).trans hθ.1,
      hθ.2.trans (by dsimp only [v]; linarith : v i ≤ v j)⟩
  have hJ_union : (⋃ k : ℕ, Icc (u k) (v k)) = Ioo c d := by
    ext θ
    simp only [mem_iUnion, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨k, hk⟩; exact hJ_sub k hk
    · rintro ⟨hcθ, hθd⟩
      let δ := min (θ - c) (d - θ)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hcθ) (sub_pos.mpr hθd)
      obtain ⟨k, hk⟩ := exists_nat_gt ((d - c) / δ)
      refine ⟨k, ?_, ?_⟩
      · have h1 : (d - c) / ((k : ℝ) + 3) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hδ_pos).mp hk
          nlinarith
        have : δ ≤ θ - c := min_le_left _ _
        dsimp only [u]; linarith
      · have h1 : (d - c) / ((k : ℝ) + 3) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hδ_pos).mp hk
          nlinarith
        have : δ ≤ d - θ := min_le_right _ _
        dsimp only [v]; linarith
  have harc_union : arcSet p (Ioo c d) = ⋃ k : ℕ, arcSet p (Icc (u k) (v k)) := by
    ext z; simp only [arcSet, mem_iUnion, mem_ofPred_eq, ← hJ_union]; tauto
  have harc_mono : Monotone (fun k : ℕ => arcSet p (Icc (u k) (v k))) :=
    fun i j hij z ⟨θ, hθ, hz⟩ => ⟨θ, hJ_mono hij hθ, hz⟩
  have hstep_and_cont : ∀ k : ℕ,
      ContinuousOn (circleIntegrand p) (Icc (u k) (v k)) ∧
      (μH[1] : Measure ℂ) (arcSet p (Icc (u k) (v k))) =
        ∫⁻ θ in Icc (u k) (v k), circleIntegrandENN p θ := by
    intro k
    obtain ⟨U, _, ha_U, hci_cont, _, hmeas⟩ := regular_Icc_measure_and_continuity hn a
      (le_of_lt (huv_lt k)) ((hJ_sub k).trans hsub)
      (fun θ hθ => by rw [← hp_eq]; exact hreg θ (hJ_sub k hθ))
    have hci_cont_p : ContinuousOn (circleIntegrand p) (Icc (u k) (v k)) := by
      rw [hp_eq]
      exact continuousOn_snd_of_prod (f := fun a' θ => circleIntegrand (monicPoly n a') θ) ha_U hci_cont
    refine ⟨hci_cont_p, ?_⟩
    rw [hp_eq, hmeas a ha_U, ← hp_eq]
    have hci_nn : ∀ θ, 0 ≤ circleIntegrand p θ := fun θ => by
      unfold circleIntegrand
      exact Multiset.sum_nonneg fun x hx => by
        rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact inv_nonneg.mpr (norm_nonneg _)
    rw [intervalIntegral.integral_of_le (le_of_lt (huv_lt k)),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hci_cont_p.integrableOn_Icc)
        (Filter.Eventually.of_forall hci_nn)]
    refine setLIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
    have hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
      have hd : (p - C (Complex.exp ((θ : ℂ) * Complex.I))).natDegree = n := by
        rw [Polynomial.natDegree_sub_C, hdeg]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    exact (circleIntegrandENN_eq_ofReal_of_reg (hreg θ (hJ_sub k hθ)) hp_ne).symm
  have hmeas_ind : ∀ k : ℕ, AEMeasurable ((Icc (u k) (v k)).indicator (fun θ => ENNReal.ofReal (circleIntegrand p θ))) volume :=
    fun k => (aemeasurable_indicator_iff measurableSet_Icc).mpr
      ((ENNReal.continuous_ofReal.comp_continuousOn (hstep_and_cont k).1).aemeasurable measurableSet_Icc)
  have hlint_iSup : ∫⁻ θ in Ioo c d, circleIntegrandENN p θ =
      ⨆ k : ℕ, ∫⁻ θ in Icc (u k) (v k), circleIntegrandENN p θ := by
    have hmono_ind : ∀ θ : ℝ, Monotone (fun k : ℕ => (Icc (u k) (v k)).indicator (fun τ => ENNReal.ofReal (circleIntegrand p τ)) θ) := by
      intro θ i j hij
      dsimp only
      by_cases hθ : θ ∈ Icc (u i) (v i)
      · rw [indicator_of_mem hθ, indicator_of_mem (hJ_mono hij hθ)]
      · rw [indicator_of_notMem hθ]; exact zero_le
    have hpt_sup : ∀ θ : ℝ,
        (Ioo c d).indicator (circleIntegrandENN p) θ =
          ⨆ k : ℕ, (Icc (u k) (v k)).indicator (fun τ => ENNReal.ofReal (circleIntegrand p τ)) θ := by
      intro θ
      by_cases hθ : θ ∈ Ioo c d
      · rw [indicator_of_mem hθ]
        rw [← hJ_union] at hθ
        rcases mem_iUnion.mp hθ with ⟨k₀, hk₀⟩
        have hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
          have hd : (p - C (Complex.exp ((θ : ℂ) * Complex.I))).natDegree = n := by
            rw [Polynomial.natDegree_sub_C, hdeg]
          intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
        have heq_enn := circleIntegrandENN_eq_ofReal_of_reg (hreg θ (hJ_sub k₀ hk₀)) hp_ne
        refine le_antisymm ?_ ?_
        · refine le_iSup_of_le k₀ ?_
          rw [indicator_of_mem hk₀, heq_enn]
        · refine iSup_le fun k => ?_
          by_cases hk : θ ∈ Icc (u k) (v k)
          · rw [indicator_of_mem hk, heq_enn]
          · rw [indicator_of_notMem hk]; exact zero_le
      · rw [indicator_of_notMem hθ]
        symm
        exact le_antisymm (iSup_le fun k => by rw [indicator_of_notMem (fun hk => hθ (hJ_sub k hk))]) zero_le
    rw [← lintegral_indicator measurableSet_Ioo]
    simp_rw [hpt_sup]
    rw [lintegral_iSup' hmeas_ind (Filter.Eventually.of_forall hmono_ind)]
    refine iSup_congr fun k => ?_
    rw [lintegral_indicator measurableSet_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
    have hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
      have hd : (p - C (Complex.exp ((θ : ℂ) * Complex.I))).natDegree = n := by
        rw [Polynomial.natDegree_sub_C, hdeg]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    exact (circleIntegrandENN_eq_ofReal_of_reg (hreg θ (hJ_sub k hθ)) hp_ne).symm
  rw [harc_union, harc_mono.measure_iUnion, hlint_iSup]
  exact iSup_congr fun k => (hstep_and_cont k).2

/-- For any monic degree-`n` polynomial `p` and any open angle interval `(α, β) ⊆ (0, 2π)`
(even containing critical values!), the Hausdorff measure of `arcSet p (Ioo α β)` equals
the `lintegral` of `circleIntegrandENN p` on `(α, β)`. -/
theorem arcSet_measure_Ioo_eq_lintegral {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ 2 * Real.pi) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) = ∫⁻ θ in Ioo α β, circleIntegrandENN p θ := by
  by_cases hαβ : α < β
  · let Bset := {θ ∈ Ioo α β | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p}
    have hB_fin : Bset.Finite := badAngles_finite hn hp hdeg hα hβ
    let B : Finset ℝ := hB_fin.toFinset
    have hB_sub : ∀ x ∈ B, x ∈ Ioo α β := fun x hx => (hB_fin.mem_toFinset.mp hx).1
    obtain ⟨m, c, hm, hc0, hcm, hinc, hdisjB, hunion⟩ :=
      partition_Ioo_diff_finset B.card α β B rfl hαβ hB_sub
    have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
      intro i j hij hjm
      induction hij with
      | refl => exact le_rfl
      | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
    have hIoo_sub : ∀ s ∈ Finset.range m, Ioo (c s) (c (s + 1)) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := by
      intro s hs θ hθ
      rw [Finset.mem_range] at hs
      have hlo : α ≤ c s := hc0 ▸ hmono_c 0 s (Nat.zero_le s) (by omega)
      have hhi : c (s + 1) ≤ β := hcm ▸ hmono_c (s + 1) m (by omega) le_rfl
      exact ⟨lt_of_le_of_lt (hα.trans hlo) hθ.1, lt_of_lt_of_le hθ.2 (hhi.trans hβ)⟩
    have hreg_s : ∀ s ∈ Finset.range m, ∀ θ ∈ Ioo (c s) (c (s + 1)),
        Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p := by
      intro s hs θ hθ hcrit
      rw [Finset.mem_range] at hs
      have hlo : α ≤ c s := hc0 ▸ hmono_c 0 s (Nat.zero_le s) (by omega)
      have hhi : c (s + 1) ≤ β := hcm ▸ hmono_c (s + 1) m (by omega) le_rfl
      have hmemB : θ ∈ B := hB_fin.mem_toFinset.mpr ⟨⟨lt_of_le_of_lt hlo hθ.1, lt_of_lt_of_le hθ.2 hhi⟩, hcrit⟩
      exact Set.disjoint_left.mp (hdisjB s hs) hθ (Finset.mem_coe.mpr hmemB)
    have hdisj_Ioo : PairwiseDisjoint (Finset.range m : Set ℕ) (fun s => Ioo (c s) (c (s + 1))) := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro x hxi hxj
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := hmono_c (i + 1) j (by omega) (by omega); linarith [hxi.2, hxj.1]
      · have := hmono_c (j + 1) i (by omega) (by omega); linarith [hxj.2, hxi.1]
    have hdisj_arc : PairwiseDisjoint (Finset.range m : Set ℕ)
        (fun s => arcSet p (Ioo (c s) (c (s + 1)))) := by
      intro i hi j hj hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro z ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
      have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo (hIoo_sub i hi ht₁) (hIoo_sub j hj ht₂) (h1.symm.trans h2)
      subst ht_eq
      exact Set.disjoint_left.mp (hdisj_Ioo hi hj hij) ht₁ ht₂
    have hmeas_arc : ∀ s ∈ Finset.range m, MeasurableSet (arcSet p (Ioo (c s) (c (s + 1)))) := by
      intro s hs
      have hcont_exp : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
      have hpre : arcSet p (Ioo (c s) (c (s + 1))) =
          (fun z => p.eval z) ⁻¹' ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' Ioo (c s) (c (s + 1))) := by
        ext z; simp [arcSet, eq_comm]
      rw [hpre]
      have hlt_s : c s < c (s + 1) := hinc s (Finset.mem_range.mp hs)
      -- Express Ioo as countable union of Icc so image is F_sigma (measurable!)
      let u : ℕ → ℝ := fun k => c s + (c (s + 1) - c s) / ((k : ℝ) + 3)
      let v : ℕ → ℝ := fun k => c (s + 1) - (c (s + 1) - c s) / ((k : ℝ) + 3)
      have hJ_u : (⋃ k : ℕ, Icc (u k) (v k)) = Ioo (c s) (c (s + 1)) := by
        ext θ
        simp only [mem_iUnion, mem_Icc, mem_Ioo]
        constructor
        · rintro ⟨k, hk1, hk2⟩
          have hstep : 0 < (c (s + 1) - c s) / ((k : ℝ) + 3) := div_pos (sub_pos.mpr hlt_s) (by positivity)
          exact ⟨lt_of_lt_of_le (by dsimp only [u]; linarith) hk1,
            lt_of_le_of_lt hk2 (by dsimp only [v]; linarith)⟩
        · rintro ⟨h1, h2⟩
          let δ := min (θ - c s) (c (s + 1) - θ)
          have hδ : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
          obtain ⟨k, hk⟩ := exists_nat_gt ((c (s + 1) - c s) / δ)
          have hstep : (c (s + 1) - c s) / ((k : ℝ) + 3) < δ := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hδ).mp hk
            nlinarith
          exact ⟨k, by dsimp only [u]; linarith [min_le_left (θ - c s) (c (s + 1) - θ)],
            by dsimp only [v]; linarith [min_le_right (θ - c s) (c (s + 1) - θ)]⟩
      have himg_u : ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' Ioo (c s) (c (s + 1))) =
          ⋃ k : ℕ, ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' Icc (u k) (v k)) := by
        rw [← hJ_u, image_iUnion]
      have hmeas_img : MeasurableSet ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' Ioo (c s) (c (s + 1))) := by
        rw [himg_u]
        exact MeasurableSet.iUnion fun k => (isCompact_Icc.image hcont_exp).measurableSet
      exact hmeas_img.preimage p.continuous.measurable
    -- Split μH[1] (arcSet p (Ioo α β))
    have hE_zero : (μH[1] : Measure ℂ) (arcSet p (B : Set ℝ)) = 0 := by
      refine hausdorffMeasure_one_finite_eq_zero ?_
      have hsubE : arcSet p (B : Set ℝ) ⊆ {z | p.eval z ∈ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' (B : Set ℝ)} := by
        rintro z ⟨t, ht, hz⟩; exact ⟨t, ht, hz.symm⟩
      exact (finite_preimage_eval hn hp hdeg (B.finite_toSet.image _)).subset hsubE
    have harc_lhs : (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) =
        ∑ s ∈ Finset.range m, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s) (c (s + 1)))) := by
      have hunion_arc : arcSet p (Ioo α β) ⊆
          (⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) ∪ arcSet p (B : Set ℝ) := by
        rintro z ⟨t, ht, hz⟩
        by_cases htB : t ∈ (B : Set ℝ)
        · exact Or.inr ⟨t, htB, hz⟩
        · have ht' : t ∈ Ioo α β \ (B : Set ℝ) := ⟨ht, htB⟩
          rw [hunion] at ht'
          rcases mem_iUnion₂.mp ht' with ⟨s, hs, hts⟩
          exact Or.inl (mem_iUnion₂.mpr ⟨s, hs, ⟨t, hts, hz⟩⟩)
      have hrev_arc : (⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) ⊆ arcSet p (Ioo α β) :=
        iUnion₂_subset fun s hs z ⟨t, ht, hz⟩ => by
          have ht' : t ∈ Ioo α β \ (B : Set ℝ) := by
            rw [hunion]; exact mem_iUnion₂.mpr ⟨s, hs, ht⟩
          exact ⟨t, ht'.1, hz⟩
      have heq_u : (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) =
          (μH[1] : Measure ℂ) (⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) := by
        refine le_antisymm ?_ (measure_mono hrev_arc)
        calc (μH[1] : Measure ℂ) (arcSet p (Ioo α β))
            ≤ (μH[1] : Measure ℂ) ((⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) ∪ arcSet p (B : Set ℝ)) :=
              measure_mono hunion_arc
          _ ≤ (μH[1] : Measure ℂ) (⋃ s ∈ Finset.range m, arcSet p (Ioo (c s) (c (s + 1)))) +
                (μH[1] : Measure ℂ) (arcSet p (B : Set ℝ)) := measure_union_le _ _
          _ = _ := by rw [hE_zero, add_zero]
      rw [heq_u, measure_biUnion_finset hdisj_arc hmeas_arc]
    -- Split lintegral on Ioo α β
    have hlint_rhs : ∫⁻ θ in Ioo α β, circleIntegrandENN p θ =
        ∑ s ∈ Finset.range m, ∫⁻ θ in Ioo (c s) (c (s + 1)), circleIntegrandENN p θ := by
      have hae : (Ioo α β \ (B : Set ℝ) : Set ℝ) =ᵐ[volume] Ioo α β := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨by simp, measure_mono_null (fun x hx => by by_contra h; exact hx.2 ⟨hx.1, h⟩)
          (B.finite_toSet.measure_zero volume)⟩
      rw [← setLIntegral_congr hae, hunion, lintegral_biUnion_finset hdisj_Ioo (fun _ _ => measurableSet_Ioo)]
    rw [harc_lhs, hlint_rhs]
    refine Finset.sum_congr rfl fun s hs =>
      arcSet_measure_regular_Ioo_eq_lintegral hn hp hdeg (hinc s (Finset.mem_range.mp hs))
        (hIoo_sub s hs) (hreg_s s hs)
  · have hemp : Ioo α β = ∅ := Ioo_eq_empty hαβ
    simp [hemp, arcSet]

/-- Universal ball-cover projection bound for ANY open interval `(α, β) ⊆ (0, 2π)` (even containing
critical values of `p`): if `arcSet p (Ioo α β)` is covered by `n` closed balls of radius `r`,
then its 1D Hausdorff measure is at most `8 * n^2 * r`. -/
theorem arcSet_measure_Ioo_le_of_ball_cover {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ 2 * Real.pi)
    {Z : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hcov : ∀ z ∈ arcSet p (Ioo α β), ∃ i : Fin n, ‖z - Z i‖ ≤ r) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) ≤ ENNReal.ofReal (8 * (n : ℝ) ^ 2 * r) := by
  by_cases hαβ : α < β
  · let a : Fin n → ℂ := fun j => p.coeff (j : ℕ)
    have hp_eq : p = monicPoly n a := eq_monicPoly_of_monic hp hdeg
    let Bset := {θ ∈ Ioo α β | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p}
    have hB_fin : Bset.Finite := badAngles_finite hn hp hdeg hα hβ
    let B : Finset ℝ := hB_fin.toFinset
    have hB_sub : ∀ x ∈ B, x ∈ Ioo α β := fun x hx => (hB_fin.mem_toFinset.mp hx).1
    obtain ⟨m, c, hm, hc0, hcm, hinc, hdisjB, hunion⟩ :=
      partition_Ioo_diff_finset B.card α β B rfl hαβ hB_sub
    have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
      intro i j hij hjm
      induction hij with
      | refl => exact le_rfl
      | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
    have hIoo_sub : ∀ s : Fin m, Ioo (c s.1) (c (s.1 + 1)) ⊆ Ioo α β := by
      intro s θ hθ
      have hlo : α ≤ c s.1 := hc0 ▸ hmono_c 0 s.1 (Nat.zero_le s.1) (by omega)
      have hhi : c (s.1 + 1) ≤ β := hcm ▸ hmono_c (s.1 + 1) m (by omega) le_rfl
      exact ⟨lt_of_le_of_lt hlo hθ.1, lt_of_lt_of_le hθ.2 hhi⟩
    have hreg_s : ∀ s : Fin m, ∀ θ ∈ Ioo (c s.1) (c (s.1 + 1)),
        Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p := by
      intro s θ hθ hcrit
      have hmemB : θ ∈ B := hB_fin.mem_toFinset.mpr ⟨hIoo_sub s hθ, hcrit⟩
      exact Set.disjoint_left.mp (hdisjB s.1 s.isLt) hθ (Finset.mem_coe.mpr hmemB)
    -- Shrunk compact intervals u_k s, v_k s inside Ioo (c s) (c (s + 1))
    let uk : ℕ → Fin m → ℝ := fun k s => c s.1 + (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3)
    let vk : ℕ → Fin m → ℝ := fun k s => c (s.1 + 1) - (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3)
    have huk_lt : ∀ k s, uk k s < vk k s := by
      intro k s
      have hcd := hinc s.1 s.isLt
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep : (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) ≤ (c (s.1 + 1) - c s.1) / 3 :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hcd)) (by norm_num) hk3
      dsimp only [uk, vk]; linarith
    have hJ_sub : ∀ k s, Icc (uk k s) (vk k s) ⊆ Ioo (c s.1) (c (s.1 + 1)) := by
      intro k s θ hθ
      have hstep : 0 < (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) :=
        div_pos (sub_pos.mpr (hinc s.1 s.isLt)) (by positivity)
      exact ⟨lt_of_lt_of_le (by dsimp only [uk]; linarith) hθ.1,
        lt_of_le_of_lt hθ.2 (by dsimp only [vk]; linarith)⟩
    have hk_bound : ∀ k : ℕ,
        ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Icc (uk k s) (vk k s))) ≤
          ENNReal.ofReal (8 * (n : ℝ) ^ 2 * r) := by
      intro k
      have hterm : ∀ s : Fin m,
          (μH[1] : Measure ℂ) (arcSet p (Icc (uk k s) (vk k s))) =
            ENNReal.ofReal (∫ θ in (uk k s)..(vk k s), circleIntegrand (monicPoly n a) θ) := by
        intro s
        have hIoo_02 : Ioo (c s.1) (c (s.1 + 1)) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := fun θ hθ =>
          ⟨lt_of_le_of_lt hα (hIoo_sub s hθ).1, lt_of_lt_of_le (hIoo_sub s hθ).2 hβ⟩
        obtain ⟨U, _, ha_U, _, _, hmeas⟩ := regular_Icc_measure_and_continuity hn a
          (le_of_lt (huk_lt k s)) ((hJ_sub k s).trans hIoo_02)
          (fun θ hθ => by rw [← hp_eq]; exact hreg_s s θ (hJ_sub k s hθ))
        rw [hp_eq, hmeas a ha_U]
      rw [Finset.sum_congr rfl fun s _ => hterm s,
        ← ENNReal.ofReal_sum_of_nonneg (fun s _ =>
          intervalIntegral.integral_nonneg (le_of_lt (huk_lt k s)) fun θ _ => by
            unfold circleIntegrand
            exact Multiset.sum_nonneg fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact inv_nonneg.mpr (norm_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      refine regular_Icc_finset_ball_bound hn a (fun s => le_of_lt (huk_lt k s))
        (fun s => (hJ_sub k s).trans fun θ hθ =>
          ⟨lt_of_le_of_lt hα (hIoo_sub s hθ).1, lt_of_lt_of_le (hIoo_sub s hθ).2 hβ⟩)
        (fun s₁ s₂ hne => by
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          intro x hx1 hx2
          have h1 := hJ_sub k s₁ (Ioo_subset_Icc_self hx1)
          have h2 := hJ_sub k s₂ (Ioo_subset_Icc_self hx2)
          have hne_val : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have := hmono_c (s₁.1 + 1) s₂.1 (by omega) (by omega); linarith [h1.2, h2.1]
          · have := hmono_c (s₂.1 + 1) s₁.1 (by omega) (by omega); linarith [h2.2, h1.1])
        (fun s θ hθ => by rw [← hp_eq]; exact hreg_s s θ (hJ_sub k s hθ)) hr
        (fun s z ⟨θ, hθ, hz⟩ => hcov z ⟨θ, hIoo_sub s (hJ_sub k s hθ), by rwa [hp_eq]⟩)
    -- Pass to the limit k → ∞ for each piece and sum over s : Fin m
    have hlim_s : ∀ s : Fin m,
        Tendsto (fun k : ℕ => (μH[1] : Measure ℂ) (arcSet p (Icc (uk k s) (vk k s))))
          atTop (𝓝 ((μH[1] : Measure ℂ) (arcSet p (Ioo (c s.1) (c (s.1 + 1)))))) := by
      intro s
      have hmono_k : Monotone (fun k : ℕ => arcSet p (Icc (uk k s) (vk k s))) := by
        intro i j hij z ⟨θ, hθ, hz⟩
        have hle : (c (s.1 + 1) - c s.1) / ((j : ℝ) + 3) ≤ (c (s.1 + 1) - c s.1) / ((i : ℝ) + 3) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt (hinc s.1 s.isLt))) (by positivity) (by gcongr)
        exact ⟨θ, ⟨(show uk j s ≤ uk i s by dsimp only [uk]; linarith).trans hθ.1,
          hθ.2.trans (show vk i s ≤ vk j s by dsimp only [vk]; linarith)⟩, hz⟩
      have hunion_k : (⋃ k : ℕ, arcSet p (Icc (uk k s) (vk k s))) = arcSet p (Ioo (c s.1) (c (s.1 + 1))) := by
        ext z
        simp only [mem_iUnion, arcSet, mem_ofPred_eq]
        constructor
        · rintro ⟨k, θ, hθ, hz⟩; exact ⟨θ, hJ_sub k s hθ, hz⟩
        · rintro ⟨θ, ⟨h1, h2⟩, hz⟩
          let δ := min (θ - c s.1) (c (s.1 + 1) - θ)
          have hδ : 0 < δ := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
          obtain ⟨k, hk⟩ := exists_nat_gt ((c (s.1 + 1) - c s.1) / δ)
          have hstep : (c (s.1 + 1) - c s.1) / ((k : ℝ) + 3) < δ := by
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hδ).mp hk; nlinarith
          exact ⟨k, θ, ⟨by dsimp only [uk]; linarith [min_le_left (θ - c s.1) (c (s.1 + 1) - θ)],
            by dsimp only [vk]; linarith [min_le_right (θ - c s.1) (c (s.1 + 1) - θ)]⟩, hz⟩
      rw [← hunion_k, hmono_k.measure_iUnion]
      exact tendsto_atTop_iSup (fun i j hij => measure_mono (hmono_k hij))
    have hlim_sum : Tendsto (fun k : ℕ => ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Icc (uk k s) (vk k s))))
        atTop (𝓝 (∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s.1) (c (s.1 + 1)))))) :=
      tendsto_finsetSum _ fun s _ => hlim_s s
    have hsum_le : ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s.1) (c (s.1 + 1)))) ≤
        ENNReal.ofReal (8 * (n : ℝ) ^ 2 * r) :=
      le_of_tendsto hlim_sum (Filter.Eventually.of_forall hk_bound)
    have hE_zero : (μH[1] : Measure ℂ) (arcSet p (B : Set ℝ)) = 0 := by
      refine hausdorffMeasure_one_finite_eq_zero ?_
      have hsubE : arcSet p (B : Set ℝ) ⊆ {z | p.eval z ∈ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' (B : Set ℝ)} := by
        rintro z ⟨t, ht, hz⟩; exact ⟨t, ht, hz.symm⟩
      exact (finite_preimage_eval hn hp hdeg (B.finite_toSet.image _)).subset hsubE
    have hcov_arc : arcSet p (Ioo α β) ⊆
        (⋃ s : Fin m, arcSet p (Ioo (c s.1) (c (s.1 + 1)))) ∪ arcSet p (B : Set ℝ) := by
      rintro z ⟨t, ht, hz⟩
      by_cases htB : t ∈ (B : Set ℝ)
      · exact Or.inr ⟨t, htB, hz⟩
      · have ht' : t ∈ Ioo α β \ (B : Set ℝ) := ⟨ht, htB⟩
        rw [hunion] at ht'
        rcases mem_iUnion₂.mp ht' with ⟨s, hs, hts⟩
        exact Or.inl (mem_iUnion.mpr ⟨⟨s, Finset.mem_range.mp hs⟩, ⟨t, hts, hz⟩⟩)
    calc (μH[1] : Measure ℂ) (arcSet p (Ioo α β))
        ≤ (μH[1] : Measure ℂ) ((⋃ s : Fin m, arcSet p (Ioo (c s.1) (c (s.1 + 1)))) ∪ arcSet p (B : Set ℝ)) :=
          measure_mono hcov_arc
      _ ≤ (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet p (Ioo (c s.1) (c (s.1 + 1)))) +
            (μH[1] : Measure ℂ) (arcSet p (B : Set ℝ)) := measure_union_le _ _
      _ = (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet p (Ioo (c s.1) (c (s.1 + 1)))) := by rw [hE_zero, add_zero]
      _ ≤ ∑ s : Fin m, (μH[1] : Measure ℂ) (arcSet p (Ioo (c s.1) (c (s.1 + 1)))) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ENNReal.ofReal (8 * (n : ℝ) ^ 2 * r) := hsum_le
  · have hemp : Ioo α β = ∅ := Ioo_eq_empty hαβ
    simp [hemp, arcSet]

/-- Uniform small-arc tail bound (independent of the monic degree-`n` polynomial `p`):
if `β - α ≤ δ`, then `μH[1] (arcSet p (Ioo α β)) ≤ 8 * n^2 * δ^(1/n)`. -/
theorem arcSet_measure_Ioo_le {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : β ≤ 2 * Real.pi) (hδ : 0 ≤ δ) (hwidth : β - α ≤ δ) :
    (μH[1] : Measure ℂ) (arcSet p (Ioo α β)) ≤ ENNReal.ofReal (8 * (n : ℝ) ^ 2 * δ ^ ((n : ℝ)⁻¹)) := by
  let θ₀ : ℝ := (α + β) / 2
  let w₀ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  let q := p - C w₀
  have hq_deg : q.natDegree = n := by rw [Polynomial.natDegree_sub_C, hdeg]
  have hq_card : q.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hq_deg]
  obtain ⟨l, hl⟩ := Quotient.exists_rep q.roots
  change (l : Multiset ℂ) = q.roots at hl
  have hlen : l.length = n := by rw [← Multiset.coe_card, hl, hq_card]
  let Z : Fin n → ℂ := fun i => l[i.1]'(by omega)
  have hZ_mem : ∀ r ∈ q.roots, ∃ i : Fin n, Z i = r := by
    intro r hr
    rw [← hl, Multiset.mem_coe] at hr
    rcases List.getElem_of_mem hr with ⟨k, hk, rfl⟩
    exact ⟨⟨k, by omega⟩, rfl⟩
  refine arcSet_measure_Ioo_le_of_ball_cover hn hp hdeg hα hβ (Z := Z) (Real.rpow_nonneg hδ _) ?_
  rintro z ⟨θ, hθ, hz⟩
  have hdist : ‖p.eval z - w₀‖ ≤ δ := by
    rw [hz]
    have hlip : ∀ x y : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ ‖x - y‖ := by
      intro x y
      have hconv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) (C := 1)
        (fun t _ => ((Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t
          (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I)).differentiableAt)
        (fun t _ => by
          have hd : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
              (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t :=
            (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t
              (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I)
          rw [hd.deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
        (mem_univ y) (mem_univ x)
      simpa using hconv
    have h2 : |θ - θ₀| ≤ δ := by
      rw [abs_le]
      dsimp only [θ₀]; constructor <;> linarith [hθ.1, hθ.2]
    exact (hlip θ θ₀).trans (by simpa [Real.norm_eq_abs] using h2)
  obtain ⟨r, hr_mem, hr_le⟩ := monic_sub_eval_le_exists_root hn hp hdeg w₀ hδ hdist
  obtain ⟨i, rfl⟩ := hZ_mem r hr_mem
  exact ⟨i, hr_le⟩

lemma lemniscateLength_eq_arcSet_Ioo {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    Erdos114.lemniscateLength p = (μH[1] : Measure ℂ) (arcSet p (Ioo (0 : ℝ) (2 * Real.pi))) := by
  have h1_zero : (μH[1] : Measure ℂ) {z : ℂ | p.eval z = 1} = 0 := by
    have hfin := finite_preimage_eval hn hp hdeg (Set.finite_singleton (1 : ℂ))
    exact hausdorffMeasure_one_finite_eq_zero (by simpa using hfin)
  have hsub1 : arcSet p (Ioo (0 : ℝ) (2 * Real.pi)) ⊆ Erdos114.lemniscate p := by
    rintro z ⟨θ, _, hz⟩
    change ‖p.eval z‖ = 1
    rw [hz, Complex.norm_exp_ofReal_mul_I]
  have hsub2 : Erdos114.lemniscate p ⊆ arcSet p (Ioo (0 : ℝ) (2 * Real.pi)) ∪ {z : ℂ | p.eval z = 1} := by
    intro z hz
    change ‖p.eval z‖ = 1 at hz
    by_cases h1 : p.eval z = 1
    · exact Or.inr h1
    · left
      have harg := Complex.norm_mul_exp_arg_mul_I (p.eval z)
      rw [hz, Complex.ofReal_one, one_mul] at harg
      have harg_ne0 : Complex.arg (p.eval z) ≠ 0 := by
        intro h0; rw [h0] at harg; simp at harg; exact h1 harg.symm
      by_cases hpos : 0 < Complex.arg (p.eval z)
      · refine ⟨Complex.arg (p.eval z), ⟨hpos, ?_⟩, harg.symm⟩
        linarith [Complex.arg_le_pi (p.eval z), Real.pi_pos]
      · have hneg : Complex.arg (p.eval z) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) harg_ne0
        refine ⟨Complex.arg (p.eval z) + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
        · linarith [Complex.neg_pi_lt_arg (p.eval z), Real.pi_pos]
        · linarith
        · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
            show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring,
            Complex.exp_two_pi_mul_I, mul_one, harg]
  unfold Erdos114.lemniscateLength
  refine le_antisymm ?_ (measure_mono hsub1)
  calc (μH[1] : Measure ℂ) (Erdos114.lemniscate p)
      ≤ (μH[1] : Measure ℂ) (arcSet p (Ioo (0 : ℝ) (2 * Real.pi)) ∪ {z : ℂ | p.eval z = 1}) :=
        measure_mono hsub2
    _ ≤ (μH[1] : Measure ℂ) (arcSet p (Ioo (0 : ℝ) (2 * Real.pi))) +
          (μH[1] : Measure ℂ) {z : ℂ | p.eval z = 1} := measure_union_le _ _
    _ = _ := by rw [h1_zero, add_zero]

/-- Circle-integral identity in `ℝ≥0∞` for every nonconstant monic polynomial `p`. -/
theorem lemniscateLength_eq_lintegral {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    Erdos114.lemniscateLength p =
      ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), circleIntegrandENN p θ := by
  rw [lemniscateLength_eq_arcSet_Ioo hn hp hdeg]
  exact arcSet_measure_Ioo_eq_lintegral hn hp hdeg le_rfl le_rfl

/-- Every nonconstant monic polynomial has finite lemniscate length. -/
theorem lemniscateLength_lt_top {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    Erdos114.lemniscateLength p < ⊤ := by
  rw [lemniscateLength_eq_arcSet_Ioo hn hp hdeg]
  refine lt_of_le_of_lt (arcSet_measure_Ioo_le hn hp hdeg le_rfl le_rfl
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (by linarith)) ENNReal.ofReal_lt_top

/-- Real-valued Bochner circle-integral identity + `IntegrableOn` for every nonconstant monic `p`. -/
theorem lemniscateLength_eq_ofReal_integral {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p.Monic) (hdeg : p.natDegree = n) :
    IntegrableOn (circleIntegrand p) (Ioo (0 : ℝ) (2 * Real.pi)) volume ∧
    Erdos114.lemniscateLength p =
      ENNReal.ofReal (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), circleIntegrand p θ) := by
  let a : Fin n → ℂ := fun j => p.coeff (j : ℕ)
  have hp_eq : p = monicPoly n a := eq_monicPoly_of_monic hp hdeg
  have hB_fin := badAngles_finite hn hp hdeg (le_refl 0) (le_refl (2 * Real.pi))
  have hae_reg : ∀ᵐ (θ : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))),
      Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hnull : volume {θ ∈ Ioo (0 : ℝ) (2 * Real.pi) | Complex.exp ((θ : ℂ) * Complex.I) ∈ critVals p} = 0 :=
      hB_fin.measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ hmem hcrit
    exact hθ ⟨hmem, hcrit⟩
  have hci_nn : ∀ θ, 0 ≤ circleIntegrand p θ := fun θ => by
    unfold circleIntegrand
    exact Multiset.sum_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact inv_nonneg.mpr (norm_nonneg _)
  have hae_eq : (fun θ => ENNReal.ofReal (circleIntegrand p θ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))]
      circleIntegrandENN p := by
    filter_upwards [hae_reg] with θ hreg
    have hp_ne : p - C (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
      have hd : (p - C (Complex.exp ((θ : ℂ) * Complex.I))).natDegree = n := by
        rw [Polynomial.natDegree_sub_C, hdeg]
      intro h0; rw [h0, Polynomial.natDegree_zero] at hd; omega
    exact (circleIntegrandENN_eq_ofReal_of_reg hreg hp_ne).symm
  -- AEStronglyMeasurable of circleIntegrand p on Ioo 0 (2π) via continuity on regular pieces
  have hmeas : AEStronglyMeasurable (circleIntegrand p) (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) := by
    let B : Finset ℝ := hB_fin.toFinset
    have hB_sub : ∀ x ∈ B, x ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun x hx => (hB_fin.mem_toFinset.mp hx).1
    obtain ⟨m, c, _, hc0, hcm, hinc, hdisjB, hunion⟩ :=
      partition_Ioo_diff_finset B.card 0 (2 * Real.pi) B rfl Real.two_pi_pos hB_sub
    have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
      intro i j hij hjm
      induction hij with
      | refl => exact le_rfl
      | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
    have hpiece_cont : ∀ s ∈ Finset.range m,
        ContinuousOn (circleIntegrand p) (Ioo (c s) (c (s + 1))) := by
      intro s hs θ hθ
      rw [Finset.mem_range] at hs
      have hlo : 0 ≤ c s := hc0 ▸ hmono_c 0 s (Nat.zero_le s) (by omega)
      have hhi : c (s + 1) ≤ 2 * Real.pi := hcm ▸ hmono_c (s + 1) m (by omega) le_rfl
      have hθ02 : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) := ⟨lt_of_le_of_lt hlo hθ.1, lt_of_lt_of_le hθ.2 hhi⟩
      have hreg_θ : Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals p := fun hcrit =>
        Set.disjoint_left.mp (hdisjB s hs) hθ (Finset.mem_coe.mpr (hB_fin.mem_toFinset.mpr ⟨hθ02, hcrit⟩))
      obtain ⟨U, _, ha_U, hci_cont, _, _⟩ := regular_Icc_measure_and_continuity hn a
        le_rfl (by simpa using hθ02) (by intro t ht; simp at ht; subst ht; rwa [← hp_eq])
      -- Actually use a tiny open interval around θ inside Ioo (c s) (c (s + 1))
      let η := min (θ - c s) (c (s + 1) - θ) / 2
      have hη_pos : 0 < η := half_pos (lt_min (sub_pos.mpr hθ.1) (sub_pos.mpr hθ.2))
      have hIcc_sub : Icc (θ - η) (θ + η) ⊆ Ioo (c s) (c (s + 1)) := by
        intro t ht
        have h1 : η ≤ (θ - c s) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have h2 : η ≤ (c (s + 1) - θ) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        exact ⟨by linarith [ht.1, hθ.1], by linarith [ht.2, hθ.2]⟩
      obtain ⟨U', _, ha_U', hci_cont', _, _⟩ := regular_Icc_measure_and_continuity hn a
        (by linarith) (hIcc_sub.trans fun t ht => ⟨lt_of_le_of_lt hlo ht.1, lt_of_lt_of_le ht.2 hhi⟩)
        (fun t ht => by
          rw [← hp_eq]
          have ht' := hIcc_sub ht
          exact fun hcrit => Set.disjoint_left.mp (hdisjB s hs) ht'
            (Finset.mem_coe.mpr (hB_fin.mem_toFinset.mpr ⟨⟨lt_of_le_of_lt hlo ht'.1, lt_of_lt_of_le ht'.2 hhi⟩, hcrit⟩)))
      have hc' : ContinuousOn (circleIntegrand p) (Icc (θ - η) (θ + η)) := by
        rw [hp_eq]
        exact continuousOn_snd_of_prod (f := fun a' t => circleIntegrand (monicPoly n a') t) ha_U' hci_cont'
      exact (hc'.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt
    have hcont_diff : ContinuousOn (circleIntegrand p) (Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ)) := by
      rw [hunion]
      intro θ hθ
      rcases mem_iUnion₂.mp hθ with ⟨s, hs, hθs⟩
      exact ((hpiece_cont s hs).continuousAt (isOpen_Ioo.mem_nhds hθs)).continuousWithinAt
    have hmeas_diff : AEStronglyMeasurable (circleIntegrand p)
        (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ))) :=
      hcont_diff.aestronglyMeasurable (measurableSet_Ioo.diff B.finite_toSet.measurableSet)
    have hae_set : (Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ) : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) (2 * Real.pi) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp, measure_mono_null (fun x hx => by by_contra h; exact hx.2 ⟨hx.1, h⟩)
        (B.finite_toSet.measure_zero volume)⟩
    rwa [Measure.restrict_congr_set hae_set] at hmeas_diff
  have hlint_lt : ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (circleIntegrand p θ) < ⊤ := by
    rw [lintegral_congr_ae hae_eq, ← lemniscateLength_eq_lintegral hn hp hdeg]
    exact lemniscateLength_lt_top hn hp hdeg
  have hint : IntegrableOn (circleIntegrand p) (Ioo (0 : ℝ) (2 * Real.pi)) volume := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ θ, ‖circleIntegrand p θ‖ₑ = ENNReal.ofReal (circleIntegrand p θ) := fun θ => by
      rw [Real.enorm_eq_ofReal (hci_nn θ)]
    simpa only [hnorm] using hlint_lt
  refine ⟨hint, ?_⟩
  rw [lemniscateLength_eq_lintegral hn hp hdeg, ← lintegral_congr_ae hae_eq,
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hci_nn)]

private lemma exists_integral_close_nbhd {n : ℕ} {a₀ : Fin n → ℂ} {α β : ℝ} (hαβ : α < β)
    {U : Set (Fin n → ℂ)} (hUo : IsOpen U) (haU : a₀ ∈ U)
    (hci : ContinuousOn (fun p : (Fin n → ℂ) × ℝ => circleIntegrand (monicPoly n p.1) p.2) (U ×ˢ Icc α β))
    {δ_eps : ℝ} (hδ_eps : 0 < δ_eps) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ a₀ ∈ W ∧ W ⊆ U ∧
      ∀ a ∈ W,
        |(∫ θ in α..β, circleIntegrand (monicPoly n a) θ) -
          (∫ θ in α..β, circleIntegrand (monicPoly n a₀) θ)| < δ_eps := by
  let J := Icc α β
  have hJ_le : α ≤ β := le_of_lt hαβ
  have hJ_len_pos : 0 < β - α := sub_pos.mpr hαβ
  let eps0 : ℝ := δ_eps / (2 * (β - α))
  have heps0_pos : 0 < eps0 := div_pos hδ_eps (by positivity)
  have hloc : ∀ θ ∈ J, ∃ (Va : Set (Fin n → ℂ)) (Vt : Set ℝ),
      IsOpen Va ∧ a₀ ∈ Va ∧ Va ⊆ U ∧ IsOpen Vt ∧ θ ∈ Vt ∧
      ∀ a ∈ Va, ∀ t ∈ Vt ∩ J,
        |circleIntegrand (monicPoly n a) t - circleIntegrand (monicPoly n a₀) t| < eps0 := by
    intro θ hθ
    have hc_at : ContinuousWithinAt
        (fun p : (Fin n → ℂ) × ℝ => circleIntegrand (monicPoly n p.1) p.2) (U ×ˢ J) (a₀, θ) :=
      hci (a₀, θ) ⟨haU, hθ⟩
    have hnbhd := Metric.continuousWithinAt_iff.mp hc_at (eps0 / 2) (half_pos heps0_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := hnbhd
    refine ⟨Metric.ball a₀ δ ∩ U, Metric.ball θ δ,
      Metric.isOpen_ball.inter hUo, ⟨Metric.mem_ball_self hδ_pos, haU⟩, inter_subset_right,
      Metric.isOpen_ball, Metric.mem_ball_self hδ_pos, ?_⟩
    intro a ⟨ha_b, ha_U⟩ t ⟨ht_b, ht_J⟩
    have h1 : |circleIntegrand (monicPoly n a) t - circleIntegrand (monicPoly n a₀) θ| < eps0 / 2 := by
      have hd : dist (a, t) (a₀, θ) < δ := max_lt ha_b ht_b
      simpa [Real.dist_eq] using hδ ⟨ha_U, ht_J⟩ hd
    have h2 : |circleIntegrand (monicPoly n a₀) t - circleIntegrand (monicPoly n a₀) θ| < eps0 / 2 := by
      have hd : dist (a₀, t) (a₀, θ) < δ := max_lt (Metric.mem_ball_self hδ_pos) ht_b
      simpa [Real.dist_eq] using hδ ⟨haU, ht_J⟩ hd
    have htri : |circleIntegrand (monicPoly n a) t - circleIntegrand (monicPoly n a₀) t| ≤
        |circleIntegrand (monicPoly n a) t - circleIntegrand (monicPoly n a₀) θ| +
        |circleIntegrand (monicPoly n a₀) t - circleIntegrand (monicPoly n a₀) θ| := by
      have := abs_sub_le (circleIntegrand (monicPoly n a) t)
        (circleIntegrand (monicPoly n a₀) θ) (circleIntegrand (monicPoly n a₀) t)
      rwa [abs_sub_comm (circleIntegrand (monicPoly n a₀) θ)] at this
    linarith
  choose Va Vt hVa_o haVa hVa_sub hVt_o hθVt hdiff using fun (θ : J) => hloc θ.1 θ.2
  obtain ⟨sf, hsf⟩ := isCompact_Icc.elim_finite_subcover (fun θ : J => Vt θ) hVt_o
    fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, hθVt ⟨t, ht⟩⟩
  let W : Set (Fin n → ℂ) := U ∩ ⋂ θ ∈ sf, Va θ
  refine ⟨W, hUo.inter (isOpen_biInter_finset fun θ _ => hVa_o θ),
    ⟨haU, mem_iInter₂.mpr fun θ _ => haVa θ⟩, inter_subset_left, ?_⟩
  intro a ha
  have hpt : ∀ t ∈ J, |circleIntegrand (monicPoly n a) t - circleIntegrand (monicPoly n a₀) t| ≤ eps0 := by
    intro t ht
    have hcov_t := hsf ht
    simp only [mem_iUnion] at hcov_t
    rcases hcov_t with ⟨θ, hθsf, ht_Vt⟩
    exact le_of_lt (hdiff θ a (mem_iInter₂.mp ha.2 θ hθsf) t ⟨ht_Vt, ht⟩)
  have hca : ContinuousOn (fun t => circleIntegrand (monicPoly n a) t) J :=
    continuousOn_snd_of_prod (f := fun a' t => circleIntegrand (monicPoly n a') t) ha.1 hci
  have hc0' : ContinuousOn (fun t => circleIntegrand (monicPoly n a₀) t) J :=
    continuousOn_snd_of_prod (f := fun a' t => circleIntegrand (monicPoly n a') t) haU hci
  have hsub_u : uIcc α β = J := uIcc_of_le hJ_le
  have hi_a : IntervalIntegrable (fun t => circleIntegrand (monicPoly n a) t) volume α β :=
    (hsub_u ▸ hca).intervalIntegrable
  have hi_0 : IntervalIntegrable (fun t => circleIntegrand (monicPoly n a₀) t) volume α β :=
    (hsub_u ▸ hc0').intervalIntegrable
  rw [← intervalIntegral.integral_sub hi_a hi_0]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := eps0) (f := fun t =>
    circleIntegrand (monicPoly n a) t - circleIntegrand (monicPoly n a₀) t) fun t ht => by
      rw [uIoc_of_le hJ_le] at ht
      simpa [Real.norm_eq_abs] using hpt t (Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hJ_le)] at hnorm
  have hcalc : eps0 * (β - α) = δ_eps / 2 := by
    dsimp only [eps0]
    have hne : β - α ≠ 0 := ne_of_gt hJ_len_pos
    field_simp
  linarith

/-- **Eremenko–Hayman Lemma 4 (Continuity in coefficient coordinates):**
For every degree `n ≥ 1`, `a ↦ Erdos114.lemniscateLength (monicPoly n a)` is continuous
from `Fin n → ℂ` to `ℝ≥0∞`. -/
theorem continuous_lemniscateLength_monicPoly (n : ℕ) (hn : 1 ≤ n) :
    Continuous (fun a : Fin n → ℂ => Erdos114.lemniscateLength (monicPoly n a)) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  have hfin0 : Erdos114.lemniscateLength (monicPoly n a₀) < ⊤ :=
    lemniscateLength_lt_top hn (monicPoly_monic n a₀) (monicPoly_natDegree n a₀)
  -- Show Tendsto via toReal since all values are finite
  suffices hreal : Tendsto (fun a : Fin n → ℂ => (Erdos114.lemniscateLength (monicPoly n a)).toReal)
      (𝓝 a₀) (𝓝 (Erdos114.lemniscateLength (monicPoly n a₀)).toReal) by
    have hof := (ENNReal.continuous_ofReal.tendsto _).comp hreal
    have heq : (fun a : Fin n → ℂ => ENNReal.ofReal (Erdos114.lemniscateLength (monicPoly n a)).toReal) =
        fun a => Erdos114.lemniscateLength (monicPoly n a) := by
      funext a
      exact ENNReal.ofReal_toReal (lemniscateLength_lt_top hn (monicPoly_monic n a) (monicPoly_natDegree n a)).ne
    rw [Function.comp_def, heq, ENNReal.ofReal_toReal hfin0.ne] at hof
    exact hof
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Partition (0, 2π) \ badAngles(p₀) into m ≥ 1 open intervals (c 0, c 1), ..., (c (m-1), c m)
  let p₀ := monicPoly n a₀
  have hB_fin := badAngles_finite hn (monicPoly_monic n a₀) (monicPoly_natDegree n a₀)
    (le_refl 0) (le_refl (2 * Real.pi))
  let B : Finset ℝ := hB_fin.toFinset
  have hB_sub : ∀ x ∈ B, x ∈ Ioo (0 : ℝ) (2 * Real.pi) := fun x hx => (hB_fin.mem_toFinset.mp hx).1
  obtain ⟨m, c, hm, hc0, hcm, hinc, hdisjB, hunion⟩ :=
    partition_Ioo_diff_finset B.card 0 (2 * Real.pi) B rfl Real.two_pi_pos hB_sub
  have hmono_c : ∀ i j, i ≤ j → j ≤ m → c i ≤ c j := by
    intro i j hij hjm
    induction hij with
    | refl => exact le_rfl
    | @step j' hij' ih' => exact (ih' (by omega)).trans (le_of_lt (hinc j' (by omega)))
  -- Pick η > 0 small enough that:
  -- (1) 2 * η < c (s + 1) - c s for all s < m
  -- (2) 2 * m * (8 * n^2 * η^(1/n)) < ε / 3
  let minGap : ℝ := (Finset.univ : Finset (Fin m)).inf'
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun s => c (s.1 + 1) - c s.1)
  have hminGap_pos : 0 < minGap :=
    (Finset.lt_inf'_iff _).mpr fun s _ => sub_pos.mpr (hinc s.1 s.isLt)
  let tailC : ℝ := 2 * (m : ℝ) * (8 * (n : ℝ) ^ 2)
  have htailC_pos : 0 < tailC := by positivity
  let η : ℝ := min (minGap / 4) ((ε / (4 * tailC)) ^ n)
  have hη_pos : 0 < η := lt_min (by linarith) (pow_pos (div_pos hε (by linarith)) n)
  have hη_gap : ∀ s : Fin m, 2 * η < c (s.1 + 1) - c s.1 := by
    intro s
    have hle1 : η ≤ minGap / 4 := min_le_left _ _
    have hle2 : minGap ≤ c (s.1 + 1) - c s.1 := Finset.inf'_le _ (Finset.mem_univ s)
    linarith
  have hη_tail : 2 * (m : ℝ) * (8 * (n : ℝ) ^ 2 * η ^ ((n : ℝ)⁻¹)) < ε / 3 := by
    have hle : η ≤ (ε / (4 * tailC)) ^ n := min_le_right _ _
    have hpow : η ^ ((n : ℝ)⁻¹) ≤ ε / (4 * tailC) := by
      calc η ^ ((n : ℝ)⁻¹)
          ≤ ((ε / (4 * tailC)) ^ n) ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (le_of_lt hη_pos) hle (by positivity)
        _ = ε / (4 * tailC) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have hcalc : 2 * (m : ℝ) * (8 * (n : ℝ) ^ 2 * (ε / (4 * tailC))) = ε / 4 := by
      dsimp only [tailC]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hmul : 2 * (m : ℝ) * (8 * (n : ℝ) ^ 2 * η ^ ((n : ℝ)⁻¹)) ≤
        2 * (m : ℝ) * (8 * (n : ℝ) ^ 2 * (ε / (4 * tailC))) := by gcongr
    linarith
  -- Apply regular_Icc_measure_and_continuity to each shrunk compact interval J s = Icc (c s + η) (c (s+1) - η)
  have hreg_J : ∀ s : Fin m, ∃ Us : Set (Fin n → ℂ), IsOpen Us ∧ a₀ ∈ Us ∧
      ContinuousOn (fun p : (Fin n → ℂ) × ℝ => circleIntegrand (monicPoly n p.1) p.2)
        (Us ×ˢ Icc (c s.1 + η) (c (s.1 + 1) - η)) ∧
      (∀ a ∈ Us, (μH[1] : Measure ℂ) (arcSet (monicPoly n a) (Icc (c s.1 + η) (c (s.1 + 1) - η))) =
        ENNReal.ofReal (∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand (monicPoly n a) θ)) := by
    intro s
    have hlo : 0 ≤ c s.1 := hc0 ▸ hmono_c 0 s.1 (Nat.zero_le s.1) (by omega)
    have hhi : c (s.1 + 1) ≤ 2 * Real.pi := hcm ▸ hmono_c (s.1 + 1) m (by omega) le_rfl
    have hJ_Ioo : Icc (c s.1 + η) (c (s.1 + 1) - η) ⊆ Ioo (c s.1) (c (s.1 + 1)) := fun θ hθ =>
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hJ_02 : Icc (c s.1 + η) (c (s.1 + 1) - η) ⊆ Ioo (0 : ℝ) (2 * Real.pi) := fun θ hθ =>
      ⟨lt_of_le_of_lt hlo (hJ_Ioo hθ).1, lt_of_lt_of_le (hJ_Ioo hθ).2 hhi⟩
    have hreg_s : ∀ θ ∈ Icc (c s.1 + η) (c (s.1 + 1) - η),
        Complex.exp ((θ : ℂ) * Complex.I) ∉ critVals (monicPoly n a₀) := by
      intro θ hθ hcrit
      have hmemB : θ ∈ B := hB_fin.mem_toFinset.mpr ⟨hJ_02 hθ, hcrit⟩
      exact Set.disjoint_left.mp (hdisjB s.1 s.isLt) (hJ_Ioo hθ) (Finset.mem_coe.mpr hmemB)
    obtain ⟨Us, hUo, haU, hci, _, hmeas⟩ :=
      regular_Icc_measure_and_continuity hn a₀ (by linarith [hη_gap s]) hJ_02 hreg_s
    exact ⟨Us, hUo, haU, hci, hmeas⟩
  choose Us hUo haU hci_s hmeas_s using hreg_J
  -- For each s, uniform continuity on compact {a₀} ×ˢ J s gives an open nbhd W_s ⊆ U_s where integral varies < ε / (3 * m)
  choose Ws hWo haW hW_sub hW_close using fun s : Fin m =>
    exists_integral_close_nbhd (by linarith [hη_gap s]) (hUo s) (haU s) (hci_s s)
      (div_pos hε (by positivity : (0 : ℝ) < 3 * (m : ℝ)))
  let W : Set (Fin n → ℂ) := ⋂ s : Fin m, Ws s
  have hW_open : IsOpen W := isOpen_iInter_of_finite hWo
  have ha₀_W : a₀ ∈ W := mem_iInter.mpr haW
  -- For EVERY a ∈ W, decompose lemniscateLength (monicPoly n a) = good + tail
  have hdecomp : ∀ a ∈ W,
      (∑ s : Fin m, ∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand (monicPoly n a) θ) ≤
        (Erdos114.lemniscateLength (monicPoly n a)).toReal ∧
      (Erdos114.lemniscateLength (monicPoly n a)).toReal ≤
        (∑ s : Fin m, ∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand (monicPoly n a) θ) +
          ε / 3 := by
    intro a ha
    let pa := monicPoly n a
    have hpa_m := monicPoly_monic n a
    have hpa_d := monicPoly_natDegree n a
    have hfin_a : Erdos114.lemniscateLength pa ≠ ⊤ := (lemniscateLength_lt_top hn hpa_m hpa_d).ne
    have hgood_eq : (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet pa (Icc (c s.1 + η) (c (s.1 + 1) - η))) =
        ENNReal.ofReal (∑ s : Fin m, ∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand pa θ) := by
      have hdisj : Pairwise (Function.onFun Disjoint fun s : Fin m =>
          arcSet pa (Icc (c s.1 + η) (c (s.1 + 1) - η))) := by
        intro s₁ s₂ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        rintro z ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
        have hlo1 : 0 ≤ c s₁.1 := hc0 ▸ hmono_c 0 s₁.1 (Nat.zero_le s₁.1) (by omega)
        have hhi1 : c (s₁.1 + 1) ≤ 2 * Real.pi := hcm ▸ hmono_c (s₁.1 + 1) m (by omega) le_rfl
        have hlo2 : 0 ≤ c s₂.1 := hc0 ▸ hmono_c 0 s₂.1 (Nat.zero_le s₂.1) (by omega)
        have hhi2 : c (s₂.1 + 1) ≤ 2 * Real.pi := hcm ▸ hmono_c (s₂.1 + 1) m (by omega) le_rfl
        have ht1_02 : t₁ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
        have ht2_02 : t₂ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
        have ht_eq : t₁ = t₂ := exp_mul_I_injOn_Ioo ht1_02 ht2_02 (h1.symm.trans h2)
        subst ht_eq
        have hne_v : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_v with hlt | hgt
        · have := hmono_c (s₁.1 + 1) s₂.1 (by omega) (by omega); linarith [ht₁.2, ht₂.1]
        · have := hmono_c (s₂.1 + 1) s₁.1 (by omega) (by omega); linarith [ht₂.2, ht₁.1]
      have hmeas : ∀ s : Fin m, MeasurableSet (arcSet pa (Icc (c s.1 + η) (c (s.1 + 1) - η))) := by
        intro s
        have hcont_exp : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        have hpre : arcSet pa (Icc (c s.1 + η) (c (s.1 + 1) - η)) =
            (fun z => pa.eval z) ⁻¹' ((fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ''
              Icc (c s.1 + η) (c (s.1 + 1) - η)) := by ext z; simp [arcSet, eq_comm]
        rw [hpre]
        exact (isCompact_Icc.image hcont_exp).measurableSet.preimage pa.continuous.measurable
      rw [measure_iUnion hdisj hmeas, tsum_fintype,
        Finset.sum_congr rfl fun s _ => hmeas_s s a (hW_sub s (mem_iInter.mp ha s)),
        ← ENNReal.ofReal_sum_of_nonneg fun s _ =>
          intervalIntegral.integral_nonneg (by linarith [hη_gap s]) fun θ _ => by
            unfold circleIntegrand
            exact Multiset.sum_nonneg fun x hx => by
              rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact inv_nonneg.mpr (norm_nonneg _)]
    have hgood_nn : 0 ≤ ∑ s : Fin m, ∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand pa θ :=
      Finset.sum_nonneg fun s _ => intervalIntegral.integral_nonneg (by linarith [hη_gap s]) fun θ _ => by
        unfold circleIntegrand
        exact Multiset.sum_nonneg fun x hx => by
          rcases Multiset.mem_map.mp hx with ⟨_, _, rfl⟩; exact inv_nonneg.mpr (norm_nonneg _)
    -- Tail: Ioo 0 (2π) ⊆ (⋃ s, J s) ∪ (⋃ s, Ioo (c s) (c s + η)) ∪ (⋃ s, Ioo (c (s+1) - η) (c (s+1))) ∪ B ∪ endpoints
    let Efin : Set ℝ := (B : Set ℝ) ∪
      ((Finset.univ.image (fun s : Fin m => c s.1 + η) : Finset ℝ) : Set ℝ) ∪
      ((Finset.univ.image (fun s : Fin m => c (s.1 + 1) - η) : Finset ℝ) : Set ℝ)
    have hEfin_zero : (μH[1] : Measure ℂ) (arcSet pa Efin) = 0 := by
      have hfin : Efin.Finite := (B.finite_toSet.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
      refine hausdorffMeasure_one_finite_eq_zero ?_
      have hsubE : arcSet pa Efin ⊆ {z | pa.eval z ∈ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) '' Efin} := by
        rintro z ⟨t, ht, hz⟩; exact ⟨t, ht, hz.symm⟩
      exact (finite_preimage_eval hn hpa_m hpa_d (hfin.image _)).subset hsubE
    have hcov_all : arcSet pa (Ioo (0 : ℝ) (2 * Real.pi)) ⊆
        (⋃ s : Fin m, arcSet pa (Icc (c s.1 + η) (c (s.1 + 1) - η))) ∪
        ((⋃ s : Fin m, arcSet pa (Ioo (c s.1) (c s.1 + η))) ∪
          (⋃ s : Fin m, arcSet pa (Ioo (c (s.1 + 1) - η) (c (s.1 + 1))))) ∪
        arcSet pa Efin := by
      rintro z ⟨θ, hθ, hz⟩
      by_cases hθB : θ ∈ (B : Set ℝ)
      · exact Or.inr ⟨θ, Or.inl (Or.inl hθB), hz⟩
      · have hθ' : θ ∈ Ioo (0 : ℝ) (2 * Real.pi) \ (B : Set ℝ) := ⟨hθ, hθB⟩
        rw [hunion] at hθ'
        rcases mem_iUnion₂.mp hθ' with ⟨s, hs, hθs⟩
        let sf : Fin m := ⟨s, Finset.mem_range.mp hs⟩
        by_cases h1 : θ < c sf.1 + η
        · exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨sf, ⟨θ, ⟨hθs.1, h1⟩, hz⟩⟩)))
        · by_cases h2 : c (sf.1 + 1) - η < θ
          · exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨sf, ⟨θ, ⟨h2, hθs.2⟩, hz⟩⟩)))
          · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨sf, ⟨θ, ⟨le_of_not_gt h1, le_of_not_gt h2⟩, hz⟩⟩))
    have htail_le : (μH[1] : Measure ℂ)
        ((⋃ s : Fin m, arcSet pa (Ioo (c s.1) (c s.1 + η))) ∪
          (⋃ s : Fin m, arcSet pa (Ioo (c (s.1 + 1) - η) (c (s.1 + 1))))) ≤
        ENNReal.ofReal (ε / 3) := by
      have h1 : (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet pa (Ioo (c s.1) (c s.1 + η))) ≤
          ∑ _s : Fin m, ENNReal.ofReal (8 * (n : ℝ) ^ 2 * η ^ ((n : ℝ)⁻¹)) := by
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        have hlo : 0 ≤ c s.1 := hc0 ▸ hmono_c 0 s.1 (Nat.zero_le s.1) (by omega)
        have hhi : c s.1 + η ≤ 2 * Real.pi := by
          have := hcm ▸ hmono_c (s.1 + 1) m (by omega) le_rfl
          linarith [hη_gap s]
        exact arcSet_measure_Ioo_le hn hpa_m hpa_d hlo hhi (le_of_lt hη_pos) (by linarith)
      have h2 : (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet pa (Ioo (c (s.1 + 1) - η) (c (s.1 + 1)))) ≤
          ∑ _s : Fin m, ENNReal.ofReal (8 * (n : ℝ) ^ 2 * η ^ ((n : ℝ)⁻¹)) := by
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        have hlo : 0 ≤ c (s.1 + 1) - η := by
          have := hc0 ▸ hmono_c 0 s.1 (Nat.zero_le s.1) (by omega)
          linarith [hη_gap s]
        have hhi : c (s.1 + 1) ≤ 2 * Real.pi := hcm ▸ hmono_c (s.1 + 1) m (by omega) le_rfl
        exact arcSet_measure_Ioo_le hn hpa_m hpa_d hlo hhi (le_of_lt hη_pos) (by linarith)
      have hsum_eq : (∑ _s : Fin m, ENNReal.ofReal (8 * (n : ℝ) ^ 2 * η ^ ((n : ℝ)⁻¹))) +
          (∑ _s : Fin m, ENNReal.ofReal (8 * (n : ℝ) ^ 2 * η ^ ((n : ℝ)⁻¹))) =
          ENNReal.ofReal (2 * (m : ℝ) * (8 * (n : ℝ) ^ 2 * η ^ ((n : ℝ)⁻¹))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← two_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      calc (μH[1] : Measure ℂ) ((⋃ s : Fin m, arcSet pa (Ioo (c s.1) (c s.1 + η))) ∪
              (⋃ s : Fin m, arcSet pa (Ioo (c (s.1 + 1) - η) (c (s.1 + 1)))))
          ≤ (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet pa (Ioo (c s.1) (c s.1 + η))) +
              (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet pa (Ioo (c (s.1 + 1) - η) (c (s.1 + 1)))) :=
            measure_union_le _ _
        _ ≤ _ := add_le_add h1 h2
        _ = ENNReal.ofReal (2 * (m : ℝ) * (8 * (n : ℝ) ^ 2 * η ^ ((n : ℝ)⁻¹))) := hsum_eq
        _ ≤ ENNReal.ofReal (ε / 3) := ENNReal.ofReal_le_ofReal (le_of_lt hη_tail)
    constructor
    · have hsub_good : (⋃ s : Fin m, arcSet pa (Icc (c s.1 + η) (c (s.1 + 1) - η))) ⊆
          arcSet pa (Ioo (0 : ℝ) (2 * Real.pi)) :=
        iUnion_subset fun s z ⟨θ, hθ, hz⟩ => by
          have hlo : 0 ≤ c s.1 := hc0 ▸ hmono_c 0 s.1 (Nat.zero_le s.1) (by omega)
          have hhi : c (s.1 + 1) ≤ 2 * Real.pi := hcm ▸ hmono_c (s.1 + 1) m (by omega) le_rfl
          exact ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hz⟩
      have hle_enn : ENNReal.ofReal (∑ s : Fin m, ∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand pa θ) ≤
          Erdos114.lemniscateLength pa := by
        rw [lemniscateLength_eq_arcSet_Ioo hn hpa_m hpa_d, ← hgood_eq]
        exact measure_mono hsub_good
      have htr := ENNReal.toReal_mono hfin_a hle_enn
      rwa [ENNReal.toReal_ofReal hgood_nn] at htr
    · have hle_enn : Erdos114.lemniscateLength pa ≤
          ENNReal.ofReal ((∑ s : Fin m, ∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand pa θ) + ε / 3) := by
        rw [lemniscateLength_eq_arcSet_Ioo hn hpa_m hpa_d,
          ENNReal.ofReal_add hgood_nn (by positivity), ← hgood_eq]
        calc (μH[1] : Measure ℂ) (arcSet pa (Ioo (0 : ℝ) (2 * Real.pi)))
            ≤ (μH[1] : Measure ℂ) ((⋃ s : Fin m, arcSet pa (Icc (c s.1 + η) (c (s.1 + 1) - η))) ∪
                ((⋃ s : Fin m, arcSet pa (Ioo (c s.1) (c s.1 + η))) ∪
                  (⋃ s : Fin m, arcSet pa (Ioo (c (s.1 + 1) - η) (c (s.1 + 1))))) ∪
                arcSet pa Efin) := measure_mono hcov_all
          _ ≤ (μH[1] : Measure ℂ) ((⋃ s : Fin m, arcSet pa (Icc (c s.1 + η) (c (s.1 + 1) - η))) ∪
                ((⋃ s : Fin m, arcSet pa (Ioo (c s.1) (c s.1 + η))) ∪
                  (⋃ s : Fin m, arcSet pa (Ioo (c (s.1 + 1) - η) (c (s.1 + 1)))))) +
                (μH[1] : Measure ℂ) (arcSet pa Efin) := measure_union_le _ _
          _ ≤ (μH[1] : Measure ℂ) (⋃ s : Fin m, arcSet pa (Icc (c s.1 + η) (c (s.1 + 1) - η))) +
                (μH[1] : Measure ℂ) ((⋃ s : Fin m, arcSet pa (Ioo (c s.1) (c s.1 + η))) ∪
                  (⋃ s : Fin m, arcSet pa (Ioo (c (s.1 + 1) - η) (c (s.1 + 1))))) := by
              rw [hEfin_zero, add_zero]; exact measure_union_le _ _
          _ ≤ _ := by gcongr
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  -- Finish: for all a ∈ W, dist < ε
  filter_upwards [hW_open.mem_nhds ha₀_W] with a ha
  rw [Real.dist_eq]
  have hd_a := hdecomp a ha
  have hd_0 := hdecomp a₀ ha₀_W
  have hsum_diff :
      |(∑ s : Fin m, ∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand (monicPoly n a) θ) -
        (∑ s : Fin m, ∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand (monicPoly n a₀) θ)| <
        ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ s : Fin m, ((∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand (monicPoly n a) θ) -
            (∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand (monicPoly n a₀) θ))|
        ≤ ∑ s : Fin m, |(∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand (monicPoly n a) θ) -
            (∫ θ in (c s.1 + η)..(c (s.1 + 1) - η), circleIntegrand (monicPoly n a₀) θ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _s : Fin m, (ε / (3 * (m : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            fun s _ => hW_close s a (mem_iInter.mp ha s)
      _ = ε / 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
  rw [abs_lt] at hsum_diff ⊢
  constructor <;> linarith

/-- Sequential form of Eremenko–Hayman Lemma 4 continuity: coefficientwise convergence of
monic degree-`n` polynomials implies convergence of Hausdorff lemniscate lengths. -/
theorem tendsto_lemniscateLength_of_tendsto_coeff {n : ℕ} (hn : 1 ≤ n)
    {p : ℕ → ℂ[X]} {p₀ : ℂ[X]}
    (hp : ∀ k, (p k).Monic) (hdeg : ∀ k, (p k).natDegree = n)
    (hp₀ : p₀.Monic) (hdeg₀ : p₀.natDegree = n)
    (hcoeff : ∀ j : Fin n, Tendsto (fun k => (p k).coeff (j : ℕ)) atTop (𝓝 (p₀.coeff (j : ℕ)))) :
    Tendsto (fun k => Erdos114.lemniscateLength (p k)) atTop (𝓝 (Erdos114.lemniscateLength p₀)) := by
  have ha : Tendsto (fun k => (fun j : Fin n => (p k).coeff (j : ℕ))) atTop
      (𝓝 (fun j : Fin n => p₀.coeff (j : ℕ))) :=
    tendsto_pi_nhds.mpr hcoeff
  have hc := ((continuous_lemniscateLength_monicPoly n hn).tendsto _).comp ha
  have h1 : (fun k => Erdos114.lemniscateLength (monicPoly n (fun j : Fin n => (p k).coeff (j : ℕ)))) =
      fun k => Erdos114.lemniscateLength (p k) := by
    funext k; rw [← eq_monicPoly_of_monic (hp k) (hdeg k)]
  have h0 : monicPoly n (fun j : Fin n => p₀.coeff (j : ℕ)) = p₀ :=
    (eq_monicPoly_of_monic hp₀ hdeg₀).symm
  rwa [Function.comp_def, h1, h0] at hc

/-- Root-coordinate polynomial `∏ i : Fin n, (X - C (Z i))` (matches `RootCover.rootPoly`). -/
def rootPoly {n : ℕ} (Z : Fin n → ℂ) : ℂ[X] :=
  ∏ i : Fin n, (X - C (Z i))

lemma continuous_rootPoly_coeff (n : ℕ) (j : ℕ) :
    Continuous (fun Z : Fin n → ℂ => (rootPoly Z).coeff j) := by
  induction n generalizing j with
  | zero =>
    have : (fun Z : Fin 0 → ℂ => (rootPoly Z).coeff j) = fun _ => (1 : ℂ[X]).coeff j := by
      funext Z; simp [rootPoly]
    rw [this]; exact continuous_const
  | succ n ih =>
    have hsplit : ∀ Z : Fin (n + 1) → ℂ,
        rootPoly Z = (X - C (Z 0)) * rootPoly (fun i : Fin n => Z i.succ) := fun Z => by
      simp [rootPoly, Fin.prod_univ_succ]
    have hcoeff : ∀ Z : Fin (n + 1) → ℂ,
        (rootPoly Z).coeff j =
          (if j = 0 then 0 else (rootPoly (fun i : Fin n => Z i.succ)).coeff (j - 1)) -
            Z 0 * (rootPoly (fun i : Fin n => Z i.succ)).coeff j := by
      intro Z
      rw [hsplit Z, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases j with
      | zero => simp
      | succ j' => simp
    simp_rw [hcoeff]
    have htail : Continuous (fun Z : Fin (n + 1) → ℂ => fun i : Fin n => Z i.succ) :=
      continuous_pi fun i => continuous_apply i.succ
    refine Continuous.sub ?_ ((continuous_apply 0).mul ((ih j).comp htail))
    by_cases hj : j = 0
    · simp [hj, continuous_const]
    · simp only [if_neg hj]
      exact (ih (j - 1)).comp htail

/-- Continuity of `Erdos114.lemniscateLength` in root coordinates (exact `hc` hypothesis of
`LemniscateCompactness.extremizer_of_compact_control` in `RootCover.lean`). -/
theorem continuous_lemniscateLength_rootPoly {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun Z : Fin n → ℂ => Erdos114.lemniscateLength (rootPoly Z)) := by
  have heq : (fun Z : Fin n → ℂ => Erdos114.lemniscateLength (rootPoly Z)) =
      fun Z => Erdos114.lemniscateLength (monicPoly n (fun j : Fin n => (rootPoly Z).coeff (j : ℕ))) := by
    funext Z
    have hm : (rootPoly Z).Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    have hd : (rootPoly Z).natDegree = n := by simp [rootPoly]
    rw [← eq_monicPoly_of_monic hm hd]
  rw [heq]
  exact (continuous_lemniscateLength_monicPoly n hn).comp
    (continuous_pi fun j => continuous_rootPoly_coeff n j.1)

/-- The lemniscate of `X ^ n` (`n ≥ 1`) is the unit circle, with exact 1D Hausdorff measure `2π`. -/
theorem lemniscateLength_X_pow {n : ℕ} (hn : 1 ≤ n) :
    Erdos114.lemniscateLength (X ^ n : ℂ[X]) = ENNReal.ofReal (2 * Real.pi) := by
  have hm : (X ^ n : ℂ[X]).Monic := Polynomial.monic_X_pow n
  have hd : (X ^ n : ℂ[X]).natDegree = n := Polynomial.natDegree_X_pow n
  have hlem_eq : Erdos114.lemniscate (X ^ n : ℂ[X]) =
      (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc (0 : ℝ) (2 * Real.pi) := by
    ext z
    change ‖(X ^ n : ℂ[X]).eval z‖ = 1 ↔ _
    rw [Polynomial.eval_pow, Polynomial.eval_X, norm_pow]
    have hnorm1 : ‖z‖ ^ n = 1 ↔ ‖z‖ = 1 := pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)
    rw [hnorm1]
    constructor
    · intro hz
      have harg := Complex.norm_mul_exp_arg_mul_I z
      rw [hz, Complex.ofReal_one, one_mul] at harg
      by_cases hnn : 0 ≤ Complex.arg z
      · exact ⟨Complex.arg z, ⟨hnn, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩, harg⟩
      · refine ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
        dsimp only
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one, harg]
    · rintro ⟨θ, _, rfl⟩
      exact Complex.norm_exp_ofReal_mul_I θ
  -- Apply Section 1 to the two halves [0, π] and [π, 2π] (injective on each!)
  have hinj1 : InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (Icc 0 Real.pi) := by
    intro θ₁ h₁ θ₂ h₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨k, hk⟩
    have hmul : ((θ₁ : ℂ) - (θ₂ : ℂ) - (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I = 0 := by
      push_cast; linear_combination hk
    have h0 := (mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hk0 : k = 0 := by
      by_contra hne
      have hpi := Real.pi_pos
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [h₁.1, h₂.2]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith [h₁.2, h₂.1]
    rw [hk0] at hre; simp at hre; linarith
  have hinj2 : InjOn (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (Icc Real.pi (2 * Real.pi)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    dsimp only at heq
    have h := hinj1 (show θ₁ - Real.pi ∈ Icc 0 Real.pi by constructor <;> linarith [h₁.1, h₁.2])
      (show θ₂ - Real.pi ∈ Icc 0 Real.pi by constructor <;> linarith [h₂.1, h₂.2]) (by
        dsimp only
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq])
    linarith
  have hder : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := fun θ =>
    (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I)
  have hcont' : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const
  have hm1 : (μH[1] : Measure ℂ) ((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc 0 Real.pi) =
      ENNReal.ofReal Real.pi := by
    rw [hausdorffMeasure_one_image_Icc_eq_integral Real.pi_pos.le hinj1 (fun t _ => hder t) hcont'.continuousOn]
    simp [Complex.norm_exp_ofReal_mul_I]
  have hm2 : (μH[1] : Measure ℂ) ((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc Real.pi (2 * Real.pi)) =
      ENNReal.ofReal Real.pi := by
    rw [hausdorffMeasure_one_image_Icc_eq_integral (by linarith [Real.pi_pos]) hinj2 (fun t _ => hder t) hcont'.continuousOn]
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    congr 1; ring
  have hsplit : (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc 0 (2 * Real.pi) =
      ((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc 0 Real.pi) ∪
      ((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc Real.pi (2 * Real.pi)) := by
    rw [← image_union, Icc_union_Icc_eq_Icc Real.pi_pos.le (by linarith [Real.pi_pos])]
  have hinter_sub : ((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc 0 Real.pi) ∩
      ((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc Real.pi (2 * Real.pi)) ⊆ {1, -1} := by
    rintro z ⟨⟨θ₁, h₁, rfl⟩, ⟨θ₂, h₂, h2⟩⟩
    rw [Complex.exp_eq_exp_iff_exists_int] at h2
    rcases h2 with ⟨k, hk⟩
    have hmul : ((θ₂ : ℂ) - (θ₁ : ℂ) - (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I = 0 := by
      push_cast; linear_combination hk
    have h0 := (mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hpi := Real.pi_pos
    rcases le_or_gt k 0 with hk0 | hk1
    · rcases eq_or_lt_of_le hk0 with rfl | hneg
      · have hθ : θ₁ = Real.pi := by simp at hre; linarith [h₁.2, h₂.1]
        right; dsimp only; rw [hθ, Complex.exp_pi_mul_I]; rfl
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
    · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hk1) with hk_eq | hk2
      · have : (k : ℝ) = 1 := by exact_mod_cast hk_eq.symm
        have hθ : θ₁ = 0 := by rw [this] at hre; linarith [h₁.1, h₂.2]
        left; rw [hθ]; simp
      · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hinter_zero : (μH[1] : Measure ℂ) (((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc 0 Real.pi) ∩
      ((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc Real.pi (2 * Real.pi))) = 0 :=
    measure_mono_null hinter_sub (hausdorffMeasure_one_finite_eq_zero ((Set.finite_singleton _).insert _))
  have hmeas2 : MeasurableSet ((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc Real.pi (2 * Real.pi)) :=
    (isCompact_Icc.image (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).measurableSet
  unfold Erdos114.lemniscateLength
  rw [hlem_eq, hsplit]
  have hadd := measure_union_add_inter
    ((fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) '' Icc 0 Real.pi) hmeas2 (μ := (μH[1] : Measure ℂ))
  rw [hinter_zero, add_zero, hm1, hm2, ← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le, ← two_mul] at hadd
  exact hadd

/-- Separated-roots length cutoff (`hcut` hypothesis of `RootCover.extremizer_of_compact_control`):
for `R = 3 * (2 * n^2)^(n - 1)`, any centered root vector `Z` with `Z 0 = 0` and some `‖Z i‖ > R`
has lemniscate length `≤ lemniscateLength (rootPoly 0) = 2π`. -/
theorem lemniscateLength_rootPoly_le_of_far_root {n : ℕ} (hn : 1 ≤ n) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ Z : Fin n → ℂ, Z ⟨0, by omega⟩ = 0 → (∃ i : Fin n, R < ‖Z i‖) →
        Erdos114.lemniscateLength (rootPoly Z) ≤ Erdos114.lemniscateLength (rootPoly (0 : Fin n → ℂ)) := by
  let r : ℝ := (2 * (n : ℝ) ^ 2)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  let R : ℝ := 3 * (2 * (n : ℝ) ^ 2) ^ (n - 1)
  refine ⟨R, by positivity, fun Z hZ0 ⟨i, hiR⟩ => ?_⟩
  have hsep : 2 < dist (Z ⟨0, by omega⟩) (Z i) * r ^ (n - 1) := by
    rw [hZ0, dist_zero_left]
    have hmul : R * r ^ (n - 1) = 3 := by
      dsimp only [R, r]
      rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), mul_one]
    have hlt : R * r ^ (n - 1) < ‖Z i‖ * r ^ (n - 1) :=
      mul_lt_mul_of_pos_right hiR (pow_pos hr_pos _)
    linarith
  have hcover : ∀ z ∈ arcSet (rootPoly Z) (Ioo (0 : ℝ) (2 * Real.pi)), ∃ j : Fin n, ‖z - Z j‖ ≤ r := by
    rintro z ⟨θ, _, hz⟩
    have hnorm1 : ‖∏ j : Fin n, (z - Z j)‖ ≤ 1 := by
      have hev : (rootPoly Z).eval z = ∏ j : Fin n, (z - Z j) := by
        simp [rootPoly, Polynomial.eval_prod]
      rw [← hev, hz, Complex.norm_exp_ofReal_mul_I]
    by_contra hall
    push Not at hall
    have ht := dist_triangle (Z ⟨0, by omega⟩) z (Z i)
    rw [dist_comm (Z ⟨0, by omega⟩) z] at ht
    obtain ⟨k, hk⟩ : ∃ k : Fin n, dist (Z ⟨0, by omega⟩) (Z i) ≤ 2 * dist z (Z k) := by
      rcases le_total (dist z (Z ⟨0, by omega⟩)) (dist z (Z i)) with h | h
      · exact ⟨i, by linarith⟩
      · exact ⟨⟨0, by omega⟩, by linarith⟩
    let S := (Finset.univ : Finset (Fin n)).erase k
    have hcard : S.card = n - 1 := by simp [S, Finset.card_erase_of_mem]
    have hprod : r ^ (n - 1) ≤ ∏ j ∈ S, dist z (Z j) := by
      calc r ^ (n - 1) = ∏ _j ∈ S, r := by simp [hcard]
        _ ≤ ∏ j ∈ S, dist z (Z j) := Finset.prod_le_prod (fun _ _ => hr_pos.le) fun j _ =>
            by rw [dist_eq_norm]; exact le_of_lt (hall j)
    have htot : dist z (Z k) * ∏ j ∈ S, dist z (Z j) ≤ 1 := by
      dsimp only [S]
      rw [Finset.mul_prod_erase Finset.univ (fun j => dist z (Z j)) (Finset.mem_univ k)]
      simpa [dist_eq_norm, norm_prod] using hnorm1
    have t1 := mul_le_mul_of_nonneg_right hk (pow_nonneg hr_pos.le (n - 1))
    have t2 := mul_le_mul_of_nonneg_left hprod (dist_nonneg (x := z) (y := Z k))
    linarith
  have hmZ : (rootPoly Z).Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdZ : (rootPoly Z).natDegree = n := by simp [rootPoly]
  have hle4 : Erdos114.lemniscateLength (rootPoly Z) ≤ ENNReal.ofReal 4 := by
    rw [lemniscateLength_eq_arcSet_Ioo hn hmZ hdZ]
    refine (arcSet_measure_Ioo_le_of_ball_cover hn hmZ hdZ le_rfl le_rfl hr_pos.le hcover).trans ?_
    have hcalc : 8 * (n : ℝ) ^ 2 * r = 4 := by
      dsimp only [r]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp; ring
    rw [hcalc]
  have hzero_poly : rootPoly (0 : Fin n → ℂ) = X ^ n := by
    simp [rootPoly]
  rw [hzero_poly, lemniscateLength_X_pow hn]
  exact hle4.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three]))

/-- **Full Eremenko–Hayman Lemma 4 (Existence of an extremal monic polynomial in every degree `n ≥ 1`):** -/
theorem exists_extremal_monic_poly (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧
      ∀ q : ℂ[X], q.Monic → q.natDegree = n →
        Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength p := by
  obtain ⟨R, hR, hcut⟩ := lemniscateLength_rootPoly_le_of_far_root hn
  have hcont := continuous_lemniscateLength_rootPoly hn
  have htrans : ∀ Z : Fin n → ℂ,
      Erdos114.lemniscateLength (rootPoly (fun i => Z i - Z ⟨0, by omega⟩)) =
        Erdos114.lemniscateLength (rootPoly Z) := by
    intro Z
    let c := Z ⟨0, by omega⟩
    let f : ℂ ≃ᵢ ℂ := IsometryEquiv.addRight c
    have hs : Erdos114.lemniscate (rootPoly (fun i => Z i - c)) = f ⁻¹' Erdos114.lemniscate (rootPoly Z) := by
      ext z
      change ‖(rootPoly _).eval z‖ = 1 ↔ ‖(rootPoly Z).eval (z + c)‖ = 1
      simp only [rootPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hh : ∀ i : Fin n, z - (Z i - c) = z + c - Z i := fun i => by ring
      simp only [hh]
    rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, hs, IsometryEquiv.hausdorffMeasure_preimage]
  let K : Set (Fin n → ℂ) := Metric.closedBall 0 R ∩ {Z : Fin n → ℂ | Z ⟨0, by omega⟩ = 0}
  have hK : IsCompact K := (isCompact_closedBall (0 : Fin n → ℂ) R).inter_right
    (isClosed_eq (continuous_apply (⟨0, by omega⟩ : Fin n)) continuous_const)
  have hz : (0 : Fin n → ℂ) ∈ K := ⟨by simpa [Metric.mem_closedBall] using hR, rfl⟩
  obtain ⟨Z, _, hZmax⟩ := hK.exists_isMaxOn ⟨0, hz⟩ hcont.continuousOn
  have hZall : ∀ W : Fin n → ℂ, Erdos114.lemniscateLength (rootPoly W) ≤ Erdos114.lemniscateLength (rootPoly Z) := by
    intro W
    let V : Fin n → ℂ := fun i => W i - W ⟨0, by omega⟩
    have hv : V ⟨0, by omega⟩ = 0 := sub_self _
    rw [← htrans W]
    change Erdos114.lemniscateLength (rootPoly V) ≤ Erdos114.lemniscateLength (rootPoly Z)
    by_cases hV : V ∈ K
    · exact hZmax hV
    · have hlarge : ∃ i : Fin n, R < ‖V i‖ := by
        by_contra hall; push Not at hall
        apply hV
        refine ⟨?_, hv⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg hR).mpr hall
      exact (hcut V hv hlarge).trans (hZmax hz)
  refine ⟨rootPoly Z, Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _,
    by simp [rootPoly], fun q hqm hqd => ?_⟩
  have hsplit := IsAlgClosed.splits q
  have hcard : q.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hqd]
  obtain ⟨l, hl⟩ := Quotient.exists_rep q.roots
  change (l : Multiset ℂ) = q.roots at hl
  have hlen : l.length = n := by rw [← Multiset.coe_card, hl, hcard]
  let W : Fin n → ℂ := fun i => l[i.1]'(by omega)
  have hWq : rootPoly W = q := by
    have hfac := hsplit.eq_prod_roots_of_monic hqm
    have hlist : rootPoly W = (l.map (fun r => X - C r)).prod := by
      unfold rootPoly
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      simp [W]
    rw [hlist, ← Multiset.prod_coe, ← Multiset.map_coe, hl, ← hfac]
  rw [← hWq]
  exact hZall W

end

end OMA.Erdos114Lemma4
open Polynomial MeasureTheory Set
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n hn hn15 Q hQ hd
  dsimp only
  let f := OMA.Erdos114Lemma4.circleIntegrand Q
  have hf := (OMA.Erdos114Lemma4.lemniscateLength_eq_ofReal_integral (by omega) hQ hd).1
  have hset : volume.restrict (Icc (0:ℝ) (2*Real.pi)) =
      volume.restrict (Ioo (0:ℝ) (2*Real.pi)) := by
    exact restrict_Ioo_eq_restrict_Icc.symm
  change (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ENNReal.ofReal (((Q - C (Complex.exp (Complex.I * (θ : ℂ)))).roots.map
    (fun z => (‖Q.derivative.eval z‖)⁻¹)).sum)) = _
  simp_rw [mul_comm Complex.I]
  change (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ENNReal.ofReal (f θ)) = ENNReal.ofReal (∫ θ in Ioo (0:ℝ) (2*Real.pi), f θ)
  rw [hset, ← ofReal_integral_eq_lintegral_ofReal hf]
  filter_upwards with θ
  exact Multiset.sum_nonneg fun x hx => by
    rcases Multiset.mem_map.mp hx with ⟨z,hz,rfl⟩
    exact inv_nonneg.mpr (norm_nonneg _)
