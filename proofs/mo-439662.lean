import OMAStatements.S_mo_439662
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Filter
open scoped Topology

namespace OMA.S_mo_439662

private theorem posDeriv (c t : ℝ) :
    HasDerivAt (peanoPos c) (drift (peanoPos c t)) t := by
  have hleft (ht : t ≤ c) : HasDerivWithinAt (peanoPos c) 0 (Iic c) t :=
    (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
      (fun x hx => if_pos hx) (if_pos ht)
  have hquad : HasDerivAt (fun x : ℝ => (x - c) ^ 2) (2 * (t - c)) t := by
    have hsub : HasDerivAt (fun x : ℝ => x - c) 1 t :=
      (hasDerivAt_id' t).sub_const c
    change HasDerivAt ((fun x : ℝ => x - c) ^ 2) (2 * (t - c)) t
    simpa using HasDerivAt.pow hsub 2
  have hright (ht : c ≤ t) :
      HasDerivWithinAt (peanoPos c) (2 * (t - c)) (Ici c) t := by
    have heq (x : ℝ) (hx : c ≤ x) : peanoPos c x = (x - c) ^ 2 := by
      rcases lt_or_eq_of_le hx with h | rfl
      · exact if_neg h.not_ge
      · simp [peanoPos]
    exact hquad.hasDerivWithinAt.congr heq (heq t ht)
  rcases lt_trichotomy t c with ht | rfl | ht
  · have hl := hleft ht.le
    rw [peanoPos, if_pos ht.le, show drift 0 = 0 by simp [drift]]
    exact hl.hasDerivAt (mem_of_superset (Iio_mem_nhds ht) fun _ hx => mem_Iic.mpr (le_of_lt (mem_Iio.mp hx)))
  · have hr := hright le_rfl
    simp only [sub_self, mul_zero] at hr
    rw [peanoPos, if_pos le_rfl, show drift 0 = 0 by simp [drift]]
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using (hleft le_rfl).union hr
  · have hsub : 0 < t - c := sub_pos.mpr ht
    rw [peanoPos, if_neg ht.not_ge, drift, if_pos (pow_pos hsub 2), Real.sqrt_sq hsub.le]
    exact (hright ht.le).hasDerivAt
      (mem_of_superset (Ioi_mem_nhds ht) fun _ hx => mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx)))

private theorem drift_neg (x : ℝ) : drift (-x) = -drift x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [drift, hx, hx.not_gt]
  · simp [drift]
  · simp [drift, hx, hx.not_gt]

end OMA.S_mo_439662

open OMA.S_mo_439662 in
theorem OMA.solution : type_of% @OMA.S_mo_439662.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    simpa [drift] using hasDerivAt_const t (0 : ℝ)
  · intro c hc
    refine ⟨by simp [peanoPos, hc], by simp [peanoNeg, peanoPos, hc], posDeriv c, ?_⟩
    intro t
    change HasDerivAt (-peanoPos c) (drift (-peanoPos c t)) t
    rw [drift_neg]
    exact HasDerivAt.neg (posDeriv c t)
  · intro c₁ c₂ _ _ hne
    have distinct (a b : ℝ) (hab : a < b) : peanoPos a ≠ peanoPos b := by
      intro h
      have hv := congrFun h b
      rw [peanoPos, if_neg hab.not_ge, peanoPos, if_pos le_rfl] at hv
      exact (pow_pos (sub_pos.mpr hab) 2).ne' hv
    rcases lt_or_gt_of_ne hne with h | h
    · exact distinct c₁ c₂ h
    · exact (distinct c₂ c₁ h).symm
  · intro c₁ c₂ _ _ h
    have hv := congrFun h (c₁ + 1)
    have hlt : c₁ < c₁ + 1 := by linarith
    have hp : 0 < peanoPos c₁ (c₁ + 1) := by
      simpa only [peanoPos, if_neg hlt.not_ge] using pow_pos (sub_pos.mpr hlt) 2
    have hn : 0 ≤ peanoPos c₂ (c₁ + 1) := by
      unfold peanoPos
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
    unfold peanoNeg at hv
    linarith
