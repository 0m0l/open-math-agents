import OMAStatements.S_mo_382443

open OMA.S_mo_382443
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace OMA.P_mo_382443

private theorem ball_volume (k : ℕ) (center : coordinateDomain k) (r : ℝ) (hr : 0 < r) :
    volume (ball k center r) =
      ENNReal.ofReal (2 * r) ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (center.val (Sum.inl i))) := by
  let lower : Coordinates k := Sum.elim
    (fun i => max 0 (center.val (Sum.inl i) - r))
    (fun i => center.val (Sum.inr i) - r)
  let upper : Coordinates k := fun i => center.val i + r
  let inner : Set (Coordinates k) := pi univ (fun i => Ioo (lower i) (upper i))
  have lower_ge (i : Fin k ⊕ Fin k) : center.val i - r ≤ lower i := by
    cases i with
    | inl i => exact le_max_right _ _
    | inr i => exact le_rfl
  have inner_subset : inner ⊆ ball k center r := by
    intro x hx
    have bounds (i : Fin k ⊕ Fin k) : lower i < x i ∧ x i < upper i :=
      (mem_pi.mp hx) i (mem_univ i)
    refine ⟨?_, (pi_norm_le_iff_of_nonneg hr.le).2 ?_⟩
    · intro i
      have hxpos : 0 < x (Sum.inl i) :=
        (le_max_left 0 (center.val (Sum.inl i) - r)).trans_lt (bounds (Sum.inl i)).1
      exact ⟨hxpos.le, fun h => (hxpos.ne' h).elim⟩
    · intro i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
      have hlo := (lower_ge i).trans_lt (bounds i).1
      have hhi : x i < center.val i + r := (bounds i).2
      constructor <;> linarith
  have outer_subset : ball k center r ⊆ Icc lower upper := by
    intro x hx
    have abs_bound (i : Fin k ⊕ Fin k) : |x i - center.val i| ≤ r := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (pi_norm_le_iff_of_nonneg hr.le).1 hx.2 i
    refine ⟨?_, ?_⟩
    · intro i
      cases i with
      | inl i =>
        have hlo := (abs_le.mp (abs_bound (Sum.inl i))).1
        exact max_le (hx.1 i).1 (by linarith)
      | inr i =>
        have hlo := (abs_le.mp (abs_bound (Sum.inr i))).1
        change center.val (Sum.inr i) - r ≤ x (Sum.inr i)
        linarith
    · intro i
      have hhi := (abs_le.mp (abs_bound i)).2
      change x i ≤ center.val i + r
      linarith
  have volume_eq : volume (ball k center r) =
      ∏ i, ENNReal.ofReal (upper i - lower i) := by
    apply le_antisymm
    · exact (measure_mono outer_subset).trans_eq Real.volume_Icc_pi
    · exact Real.volume_pi_Ioo.symm.trans_le (measure_mono inner_subset)
  have intersection_width (i : Fin k) :
      upper (Sum.inl i) - lower (Sum.inl i) = r + min r (center.val (Sum.inl i)) := by
    change center.val (Sum.inl i) + r - max 0 (center.val (Sum.inl i) - r) = _
    rcases le_total r (center.val (Sum.inl i)) with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h]
      ring
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right h]
      ring
  have twist_width (i : Fin k) : upper (Sum.inr i) - lower (Sum.inr i) = 2 * r := by
    change center.val (Sum.inr i) + r - (center.val (Sum.inr i) - r) = _
    ring
  rw [volume_eq, Fintype.prod_sum_type]
  simp only [intersection_width, twist_width, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact mul_comm _ _

theorem ball_measure (k : ℕ) (scale : ℝ≥0∞) (center : coordinateDomain k) (r : ℝ)
    (hr : 0 < r) :
    thurstonMeasure k scale (ball k center r) =
      scale * ENNReal.ofReal (2 * r) ^ k *
        ∏ i : Fin k, ENNReal.ofReal (r + min r (center.val (Sum.inl i))) := by
  have hsub : ball k center r ⊆ coordinateDomain k := fun _ hx => hx.1
  rw [thurstonMeasure, Measure.smul_apply, Measure.restrict_eq_self volume hsub,
    ball_volume k center r hr, smul_eq_mul, mul_assoc]

end OMA.P_mo_382443

theorem OMA.solution : type_of% @OMA.S_mo_382443.main := by
  intro k scale center r _ _ hr
  refine ⟨OMA.P_mo_382443.ball_measure k scale center r hr, ?_⟩
  rw [OMA.P_mo_382443.ball_measure k scale center r hr,
    OMA.P_mo_382443.ball_measure k scale (zeroCenter k) 1 zero_lt_one]
  simp only [zeroCenter, Pi.zero_apply, min_eq_right zero_le_one, add_zero, mul_one,
    ENNReal.ofReal_one, Finset.prod_const_one]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  ac_rfl
