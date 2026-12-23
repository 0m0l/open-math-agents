import OMAStatements.S_mo_467493

open OMA.S_mo_467493
open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_467493

lemma good_meas {α : Type*} [MeasurableSpace α] (r : ℝ)
    (l : List (α → Point)) (hl : ∀ g ∈ l, Measurable g)
    (f : α → Point) (hf : Measurable f) :
    MeasurableSet {a | Good r (l.map (fun g => g a)) (f a)} := by
  induction l with
  | nil =>
    simp [Good]
  | cons g l ih =>
    have hg := hl g (by simp)
    have ht : ∀ h ∈ l, Measurable h := fun h hh => hl h (by simp [hh])
    have hne : MeasurableSet {a | f a ≠ g a} :=
      (measurableSet_eq_fun hf hg).compl
    have hsep : MeasurableSet {a | separated r (f a) (g a)} := by
      unfold separated
      apply measurableSet_le measurable_const
      exact ((hf.fst.sub hg.fst).pow_const 2).add ((hf.snd.sub hg.snd).pow_const 2)
    exact (hne.inter hsep).inter (ih ht)

lemma count_meas {α : Type*} [MeasurableSpace α] (r : ℝ) (n : ℕ)
    (l : List (α → Point)) (hl : ∀ g ∈ l, Measurable g)
    (f : α → Samples n) (hf : Measurable f) :
    Measurable (fun a => count r n (l.map (fun g => g a)) (f a)) := by
  classical
  induction n generalizing l with
  | zero =>
    exact measurable_const
  | succ n ih =>
    change @Measurable α (Point × Samples n) _ _ f at hf
    have hfst : Measurable (fun a => (f a).1) := hf.fst
    have hsnd : Measurable (fun a => (f a).2) := hf.snd
    have hc : ∀ g ∈ (fun a => (f a).1) :: l, Measurable g := by
      intro g hg
      rcases List.mem_cons.mp hg with h | h
      · rw [h]
        exact hfst
      · exact hl g h
    have hyes := ih ((fun a => (f a).1) :: l) hc _ hsnd
    have hno := ih l hl _ hsnd
    simpa only [count, List.map_cons, Pi.add_apply] using
      (Measurable.ite (good_meas r l hl _ hfst) (hyes.add measurable_const) hno)

lemma fixed_count_meas (r : ℝ) (n : ℕ) (s : List Point) :
    Measurable (count r n s) := by
  let l : List (Samples n → Point) := s.map (fun p => fun _ => p)
  have hl : ∀ g ∈ l, Measurable g := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
    exact measurable_const
  have he (a : Samples n) : l.map (fun g => g a) = s := by
    dsimp [l]
    rw [List.map_map]
    change s.map id = s
    simp
  simpa only [he, id_eq] using
    (count_meas r n l hl id measurable_id)

lemma law_prob (ν : Measure Point) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (law ν n) := by
  induction n with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac PUnit.unit)
    infer_instance
  | succ n ih =>
    letI := ih
    change IsProbabilityMeasure (ν.prod (law ν n))
    infer_instance

end OMA.P_mo_467493

open OMA.P_mo_467493

theorem OMA.solution : type_of% @OMA.S_mo_467493.main := by
  classical
  constructor
  · constructor
    rw [unitSquareLaw, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Icc]
  intro ν hν r hr s w
  constructor
  · change (∫⁻ _ : PUnit, w 0 ∂(Measure.dirac PUnit.unit)) = w 0
    simp
  intro n
  letI := law_prob ν n
  change (∫⁻ z : Point × Samples n, w (count r (n + 1) s z) ∂(ν.prod (law ν n))) = _
  refine (lintegral_prod (fun z : Point × Samples n => w (count r (n + 1) s z)) ?_).trans ?_
  · exact ((measurable_of_countable w).comp (fixed_count_meas r (n+1) s)).aemeasurable
  apply lintegral_congr
  intro x
  by_cases h : Good r s x
  · simp only [distribution, count, h, if_true]
  · simp only [distribution, count, h, if_false]
