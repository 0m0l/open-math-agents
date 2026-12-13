import OMAStatements.S_mo_342173
open MeasureTheory

lemma OMA.aux_memLp (u : Bool → ℝ) : MemLp u 2 (Measure.dirac true) := by
  refine MemLp.of_bound (measurable_of_finite u).aestronglyMeasurable (|u true| + |u false|) ?_
  refine Filter.Eventually.of_forall (fun b => ?_)
  cases b <;> simp [abs_nonneg]

lemma OMA.aux_int (h : Bool × Bool → ℝ) :
    ∫ z, h z ∂((Measure.dirac true + Measure.dirac false).prod (Measure.dirac true + Measure.dirac false))
      = h (true, true) + h (true, false) + h (false, true) + h (false, false) := by
  have hi : ∀ (ν : Measure (Bool × Bool)) [IsFiniteMeasure ν], Integrable h ν := fun ν _ => Integrable.of_finite
  simp only [Measure.prod_add, Measure.add_prod, Measure.dirac_prod_dirac]
  rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
  simp only [integral_dirac]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342173.main) := by
  intro h
  obtain ⟨F, hF⟩ := h Bool (Measure.dirac true + Measure.dirac false) (Measure.dirac true)
    (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
    (fun _ _ => 1) (fun _ _ _ => 1)
    (fun _ => ⟨measurable_const, fun _ => zero_le_one⟩)
    (fun _ _ => ⟨measurable_const, fun _ => zero_le_one⟩)
  let w : Fin 2 → Bool → ℝ := fun i _ => if i = 0 then 1 else 0
  let w' : Fin 2 → Bool → ℝ := fun i b => if i = 0 then (if b then 1 else 0) else 0
  have h1 := hF w (fun i => OMA.aux_memLp _) (by simp [ae_dirac_eq, w])
  have h2 := hF w' (fun i => OMA.aux_memLp _) (by simp [ae_dirac_eq, w'])
  have he : (fun i => (OMA.aux_memLp (w i)).toLp (w i)) = (fun i => (OMA.aux_memLp (w' i)).toLp (w' i)) := by
    funext i
    rw [MemLp.toLp_eq_toLp_iff]
    simp [ae_dirac_eq, Filter.EventuallyEq, w, w']
  rw [he, h2] at h1
  simp only [OMA.S_mo_342173.value, OMA.aux_int, Fin.sum_univ_two] at h1
  norm_num [w, w'] at h1
