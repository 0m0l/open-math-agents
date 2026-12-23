import OMAStatements.S_mo_184964
import Mathlib
-- ID: mo-184964
-- UTC: 2026-12-23T22:18:15Z
-- SHA: 88736946c78a1b483dbca3a7ecbba14ad93471a7
-- Model: GPT-6

open MeasureTheory Filter Topology OMA.S_mo_184964.RealZeros

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_184964.main := by
  classical
  intro n S v k q hq
  let A := fun m t => ⋃ j, test S (q j) m t
  have ep : ∀ t, 0 < eps t := by intro t; unfold eps; positivity
  have ea : Antitone eps := by
    intro i j h
    unfold eps
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have et : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cx (c : Coeff S) : Continuous (fun x : Fin k → Point n => ‖fun i => system S c (x i)‖) := by
    unfold system
    fun_prop
  have cd (i j : Fin k) : Continuous (fun x : Fin k → Point n => dist (x i) (x j)) := by fun_prop
  have am (m t : ℕ) : MeasurableSet (A m t) := by
    apply MeasurableSet.iUnion
    intro j
    have cc : Continuous (fun c : Coeff S => ‖fun i => system S c (q j i)‖) := by
      unfold system
      fun_prop
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (isOpen_lt cc continuous_const).measurableSet)
  have eq : {c | (k : ℕ∞) ≤ OMA.S_mo_184964.RealZeros.count S c} =
      ⋃ m, ⋂ t, A m t := by
    ext c
    simp only [Set.mem_ofPred_eq, OMA.S_mo_184964.RealZeros.count, Set.mem_iUnion,
      Set.mem_iInter, A]
    have card : (Set.univ : Set (Fin k)).encard = k := by simp
    rw [← card]
    constructor
    · intro h
      obtain ⟨x,hx,hi⟩ := Set.finite_univ.exists_injOn_of_encard_le h
      have sep : ∀ᶠ m in atTop, ∀ i j, i ≠ j → eps m < dist (x i) (x j) := by
        refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
        by_cases e : i = j
        · exact Eventually.of_forall fun _ h => (h e).elim
        exact (et.eventually (gt_mem_nhds (dist_pos.mpr ((Set.injOn_univ.mp hi).ne e)))).mono
          fun _ h _ => h
      obtain ⟨m,hm,hs⟩ := ((tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop ‖x‖)).and sep).exists
      refine ⟨m, fun t => hq.exists_mem_open (s := {y | c ∈ test S y m t}) ?_ ?_⟩
      · change IsOpen {y : Fin k → Point n | ‖y‖ < (m : ℝ) ∧ (∀ i j, i ≠ j → eps m < dist (y i) (y j)) ∧ ‖fun i => system S c (y i)‖ < eps t}
        simp only [Set.ofPred_and, Set.ofPred_forall]
        refine (isOpen_lt continuous_norm continuous_const).inter
          (IsOpen.inter ?_ (isOpen_lt (cx c) continuous_const))
        apply isOpen_iInter_of_finite
        intro i
        apply isOpen_iInter_of_finite
        intro j
        apply isOpen_iInter_of_finite
        intro _
        exact isOpen_lt continuous_const (cd i j)
      · have hz : (fun i => system S c (x i)) = 0 := funext fun i => hx (Set.mem_univ i)
        exact ⟨x,hm,hs,by rw [hz,norm_zero]; exact ep t⟩
    · rintro ⟨m,h⟩
      choose j hj using h
      let y := q ∘ j
      obtain ⟨x,_,φ,hφ,lim⟩ := (isCompact_closedBall (0 : Fin k → Point n) (m : ℝ)).tendsto_subseq
        (x := y) (fun t => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hj t).1.le))
      have hz := le_of_tendsto_of_tendsto' (((cx c).tendsto x).comp lim)
        (et.comp hφ.tendsto_atTop) (fun t => (hj (φ t)).2.2.le)
      have zero := norm_le_zero_iff.mp hz
      apply Set.encard_le_encard_of_injOn (f := x)
      · exact fun i _ => congrFun zero i
      · intro i _ l _ e
        by_contra ne
        have hd := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := eps m))
          (((cd i l).tendsto x).comp lim)
          (fun t => ((hj (φ t)).2.1 i l ne).le)
        exact (dist_pos.mp ((ep m).trans_le hd)) e
  rw [eq]
  refine ⟨MeasurableSet.iUnion fun m => MeasurableSet.iInter (am m), ?_⟩
  have mono : Monotone (fun m => ⋂ t, A m t) := by
    intro a b hab c hc
    apply Set.mem_iInter.mpr
    intro t
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hc t)
    exact Set.mem_iUnion.mpr ⟨j,hj.1.trans_le (Nat.cast_le.mpr hab),
      fun i l h => (ea hab).trans_lt (hj.2.1 i l h),hj.2.2⟩
  have : IsProbabilityMeasure (law S v) := by unfold law; infer_instance
  rw [mono.measure_iUnion]
  apply iSup_congr
  intro m
  have anti : Antitone (A m) := by
    intro a b hab c hc
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hc
    exact Set.mem_iUnion.mpr ⟨j,hj.1,hj.2.1,hj.2.2.trans_le (ea hab)⟩
  rw [anti.measure_iInter (fun t => (am m t).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  apply iInf_congr
  intro t
  exact measure_iUnion_eq_iSup_accumulate
