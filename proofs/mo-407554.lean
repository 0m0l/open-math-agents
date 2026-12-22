import OMAStatements.S_mo_407554
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

open OMA.S_mo_407554
open MeasureTheory Set Matrix
open scoped Matrix NNReal ENNReal BigOperators

namespace OMA.P_mo_407554

lemma entry_inv (n : ℕ) (p : Rest n) (hD : (corner p).det ≠ 0)
    (t : ℝ)
    (ht : t ≠ 1 - ((-upper p) * (corner p)⁻¹ * (-lower p)) () ()) :
    ((1 - gaussianMatrix p t)⁻¹) (Sum.inl ()) (Sum.inl ()) =
      (1 - ((-upper p) * (corner p)⁻¹ * (-lower p)) () () - t)⁻¹ := by
  classical
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1 - t
  let B := -upper p
  let C := -lower p
  let D := corner p
  have he : 1 - gaussianMatrix p t = fromBlocks A B C D := by
    rw [← Matrix.fromBlocks_one, gaussianMatrix]
    ext i j
    rcases i with (i | i) <;> rcases j with (j | j) <;>
      simp [A, B, C, D, corner, Matrix.sub_apply, Matrix.one_apply]
  letI : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr hD)
  have hs : (A - B * ⅟D * C) () () =
      1 - ((-upper p) * (corner p)⁻¹ * (-lower p)) () () - t := by
    rw [Matrix.invOf_eq_nonsing_inv]
    simp only [Matrix.sub_apply, A, Matrix.of_apply, B, C, D]
    ring
  have hd : (A - B * ⅟D * C).det ≠ 0 := by
    rw [Matrix.det_unique]
    change (A - B * ⅟D * C) () () ≠ 0
    rw [hs]
    exact sub_ne_zero.mpr (Ne.symm ht)
  letI : Invertible (A - B * ⅟D * C) :=
    Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hd)
  letI : Invertible (fromBlocks A B C D) := Matrix.fromBlocks₂₂Invertible A B C D
  rw [he, ← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₂₂_eq]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.invOf_eq_nonsing_inv]
  simp only [Matrix.invOf_eq_nonsing_inv] at hs
  rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv, hs]

set_option maxHeartbeats 1000000 in
lemma trace_bound (n : ℕ) (W : Matrix (Idx n) (Idx n) ℝ) :
    ((1-W)⁻¹ (Sum.inl ()) (Sum.inl ())) ^ 2 / (n+1 : ℝ) ≤ normalizedTrace W := by
  classical
  let A : Matrix (Idx n) (Idx n) ℝ := (1-W)⁻¹
  let i : Idx n := Sum.inl ()
  change A i i ^ 2 / (n+1 : ℝ) ≤ (Aᵀ * A).trace / (n+1 : ℝ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
  have h₁ : A i i ^ 2 ≤ ∑ j : Idx n, A j i ^ 2 :=
    Finset.single_le_sum (fun (j : Idx n) _ => sq_nonneg (A j i)) (Finset.mem_univ i)
  have h₂ : (∑ j : Idx n, A j i ^ 2) ≤ ∑ k : Idx n, ∑ j : Idx n, A j k ^ 2 :=
    Finset.single_le_sum (fun (k : Idx n) _ => Finset.sum_nonneg fun j _ => sq_nonneg (A j k))
      (Finset.mem_univ i)
  exact h₁.trans h₂

lemma diverge (f : ℝ → ℝ≥0∞) (a c : ℝ) (hc : 0 < c)
    (h : ∀ t ∈ Ioo a (a+1), ENNReal.ofReal (c / (a-t)^2) ≤ f t) :
    ∫⁻ t, f t = ⊤ := by
  by_contra hn
  let J := (∫⁻ t, f t).toReal
  have hJ : 0 ≤ J := ENNReal.toReal_nonneg
  let e := min 1 (c / (J+1))
  have he : 0 < e := lt_min one_pos (div_pos hc (by linarith))
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ c / (J+1) := min_le_right _ _
  have hb : ENNReal.ofReal (c/e^2) * volume (Ioo a (a+e)) ≤ ∫⁻ t, f t := by
    rw [← lintegral_indicator_const measurableSet_Ioo]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ Ioo a (a+e)
    · rw [indicator_of_mem ht]
      apply le_trans _ (h t ⟨ht.1, by linarith [ht.2]⟩)
      apply ENNReal.ofReal_le_ofReal
      have ht0 : a-t ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht.1)
      apply div_le_div_of_nonneg_left hc.le (sq_pos_of_ne_zero ht0) 
      nlinarith [sq_nonneg (e - (t-a)), mul_nonneg (show 0 ≤ t-a by linarith [ht.1])
        (show 0 ≤ e-(t-a) by linarith [ht.2]), mul_nonneg he.le (show 0 ≤ e-(t-a) by linarith [ht.2])]
    · simp [indicator_of_notMem ht]
  rw [Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)] at hb
  have hb' := (ENNReal.ofReal_le_iff_le_toReal hn).mp hb
  change c / e^2 * e ≤ J at hb'
  have hh : c / e^2 * e = c / e := by field_simp
  rw [hh] at hb'
  have q := (div_le_iff₀ he).mp hb'
  have q' := (le_div_iff₀ (by linarith : 0 < J+1)).mp he2
  nlinarith

lemma inner (n : ℕ) (v : ℝ≥0) (hv : v ≠ 0) (p : Rest n) (hp : (corner p).det ≠ 0) :
    (∫⁻ t : ℝ, ENNReal.ofReal (normalizedTrace (gaussianMatrix p t) *
        density v (gaussianMatrix p t))) = ⊤ := by
  let a := 1 - ((-upper p) * (corner p)⁻¹ * (-lower p)) () ()
  have hd : ∀ t : ℝ, 0 < density v (gaussianMatrix p t) := by
    intro t
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      ProbabilityTheory.gaussianPDFReal_pos _ _ _ hv
  have hcont : Continuous (fun t : ℝ => density v (gaussianMatrix p t)) := by
    unfold density
    apply continuous_finset_prod
    intro i _
    apply continuous_finset_prod
    intro j _
    have hentry : Continuous (fun t : ℝ => gaussianMatrix p t i j) := by
      rcases i with (i | i) <;> rcases j with (j | j) <;>
        simp only [gaussianMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply] <;> fun_prop
    unfold ProbabilityTheory.gaussianPDFReal
    fun_prop
  obtain ⟨d, hd0, hdb⟩ := isCompact_Icc.exists_forall_le' (s := Icc a (a+1))
    hcont.continuousOn (fun t _ => hd t)
  apply diverge _ a (d/(n+1 : ℝ)) (by positivity)
  intro t ht
  have htne : t ≠ a := ne_of_gt ht.1
  have hb := trace_bound n (gaussianMatrix p t)
  rw [entry_inv n p hp t htne, inv_pow] at hb
  change ((a-t)^2)⁻¹ / (n+1 : ℝ) ≤ _ at hb
  have hd1 := hdb t (Ioo_subset_Icc_self ht)
  apply ENNReal.ofReal_le_ofReal
  calc
    d / (n+1 : ℝ) / (a-t)^2 = ((a-t)^2)⁻¹ / (n+1 : ℝ) * d := by ring
    _ ≤ normalizedTrace (gaussianMatrix p t) * density v (gaussianMatrix p t) :=
      mul_le_mul hb hd1 hd0.le (le_trans (by positivity) hb)

end OMA.P_mo_407554

open OMA.P_mo_407554

theorem OMA.solution : type_of% @OMA.S_mo_407554.main := by
  intro n v hv
  let S : Set (Rest n) := {p | (corner p).det ≠ 0}
  have hc : Continuous (fun p : Rest n => (corner p).det) := by
    apply Continuous.matrix_det
    unfold corner
    fun_prop
  have ho : IsOpen S := isOpen_ne.preimage hc
  have hn : S.Nonempty := by
    refine ⟨(0, 0, 0), ?_⟩
    change (1 - Matrix.of (0 : Fin n → Fin n → ℝ)).det ≠ 0
    have hz : Matrix.of (0 : Fin n → Fin n → ℝ) = 0 := rfl
    rw [hz, sub_zero, Matrix.det_one]
    norm_num
  letI : Measure.IsOpenPosMeasure (volume : Measure ℝ) := by infer_instance
  letI : Measure.IsOpenPosMeasure (volume : Measure (Fin n → ℝ)) :=
    Measure.pi.isOpenPosMeasure _
  letI : Measure.IsOpenPosMeasure (volume : Measure (Unit → ℝ)) :=
    Measure.pi.isOpenPosMeasure _
  letI : Measure.IsOpenPosMeasure (volume : Measure (Unit → Fin n → ℝ)) :=
    Measure.pi.isOpenPosMeasure _
  letI : Measure.IsOpenPosMeasure (volume : Measure (Fin n → Unit → ℝ)) :=
    Measure.pi.isOpenPosMeasure _
  letI : Measure.IsOpenPosMeasure (volume : Measure (Fin n → Fin n → ℝ)) :=
    Measure.pi.isOpenPosMeasure _
  letI : Measure.IsOpenPosMeasure
      (volume : Measure ((Fin n → Unit → ℝ) × (Fin n → Fin n → ℝ))) :=
    Measure.prod.instIsOpenPosMeasure
  letI : Measure.IsOpenPosMeasure (volume : Measure (Rest n)) :=
    Measure.prod.instIsOpenPosMeasure
  apply top_unique
  calc
    ⊤ = (∫⁻ p : Rest n, S.indicator (fun _ => ⊤) p) := by
      rw [lintegral_indicator_const ho.measurableSet]
      simp [ho.measure_ne_zero volume hn]
    _ ≤ _ := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp]
        exact le_of_eq (inner n v hv p hp).symm
      · simp [indicator_of_notMem hp]
