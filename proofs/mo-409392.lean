import OMAStatements.S_mo_409392
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_409392.main := by
  intro X Y V F μ ν _ q u a b c f
  have K r t A (h : ν (F (q r)) (u r) (Iic t) = μ (q r) (u r) A) : f r ≤ t ↔ r ∈ A := by
    obtain ⟨s, e⟩ := b r
    rw [show f r = s by simp [f, e]]
    rw [e, a, Measure.dirac_apply, Measure.dirac_apply] at h
    by_cases s ≤ t <;> by_cases r ∈ A <;> simp_all
  have P t : MeasurableSet (f ⁻¹' Iic t) ∧ ∀ x v, ν (F x) v (Iic t) = μ x v (f ⁻¹' Iic t) := by
    obtain ⟨A, m, h⟩ := c t
    rwa [show f ⁻¹' Iic t = A from ext fun r => K r t A (h _ _), and_iff_right m]
  have M := measurable_of_Iic fun t => (P t).1
  refine ⟨M, fun x v => Measure.ext_of_Iic _ _ fun t => ?_, fun g _ h r => ?_⟩
  · rw [Measure.map_apply M measurableSet_Iic, (P t).2]
  · refine le_antisymm ((K r _ _ (h _ _ _)).1 le_rfl) ?_
    cases e : g r with
    | top => exact le_top
    | coe a => exact WithTop.coe_le_coe.2 ((K r a _ (h _ _ _)).2 e.le)
