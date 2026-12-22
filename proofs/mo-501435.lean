import OMAStatements.S_mo_501435

open OMA.S_mo_501435

namespace OMA.P_mo_501435

open Set MeasureTheory

lemma subgrad_const_null (c : ℝ) (E : Set (Point 1)) :
    volume (subgradImage (univ : Set (Point 1)) (fun _ => c) E) = 0 := by
  apply measure_mono_null (t := ({0} : Set (Point 1)))
  · intro p hp
    obtain ⟨x, _, hx⟩ := hp
    have h1 := hx (x + p) (mem_univ _)
    simp only [add_sub_cancel_left] at h1
    have h2 : inner ℝ p p ≤ (0 : ℝ) := by linarith
    have h3 : p = 0 := by
      have := real_inner_self_nonpos.mp h2
      exact this
    simp [h3]
  · exact measure_singleton _

end OMA.P_mo_501435

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501435.main) := by
  intro h
  have key := h 1 one_pos Set.univ isOpen_univ 0 (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
    (convexOn_const _ convex_univ) (convexOn_const _ convex_univ)
    continuousOn_const continuousOn_const
    (by intro x hx; simp at hx)
    0 0 MeasureTheory.volume inferInstance inferInstance inferInstance
    (by intro E _ _; rw [OMA.P_mo_501435.subgrad_const_null]; rfl)
    (by intro E _ _; rw [OMA.P_mo_501435.subgrad_const_null]; rfl)
    (MeasureTheory.Measure.AbsolutelyContinuous.zero _)
    (MeasureTheory.Measure.AbsolutelyContinuous.zero _)
    MeasureTheory.Measure.restrict_le_self.absolutelyContinuous
    (Filter.Eventually.of_forall (fun x => by simp))
    0 (Set.mem_univ _)
  norm_num at key
