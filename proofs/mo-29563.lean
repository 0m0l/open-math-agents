import OMAStatements.S_mo_29563

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_29563

-- As in #94632, pass from finite intersections to the two generated sigma-algebras.
theorem OMA.solution : type_of% @OMA.S_mo_29563.main := by
  intro Ω mΩ P _ X c hXm _ _ _ _ hind hA hB1
  classical
  constructor
  · filter_upwards [hA, hB1] with ω ⟨a, ha⟩ ⟨b, hb⟩
    have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_atTop.2 fun m => ⟨m, fun n hn => by omega⟩
    refine ⟨a - b, ((ha.comp h2).sub hb).congr fun n => ?_⟩
    change sA X c (2 * n) ω - sB1 X c n ω = sB2 X c n ω
    rw [sub_eq_iff_eq_add]
    induction n with
    | zero => simp [sA, sB1, sB2]
    | succ n ih =>
      unfold sA sB1 sB2 at ih ⊢
      rw [Nat.mul_succ, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Nat.add_sub_cancel]
      ac_rfl
  · let M := fun i => MeasurableSpace.comap (X i) inferInstance
    let A : Set ℕ := {i | Odd i}
    let B : Set ℕ := {i | Even i ∧ 1 ≤ i}
    have hA' : (⨆ i ∈ A, M i) ≤ mΩ := by
      refine iSup₂_le fun i hi => ?_
      obtain ⟨k, hk⟩ := (hi : Odd i)
      exact (hXm i (by omega)).comap_le
    have hB' : (⨆ i ∈ B, M i) ≤ mΩ :=
      iSup₂_le fun i hi => (hXm i (hi : Even i ∧ 1 ≤ i).2).comap_le
    have piSys : ∀ i, IsPiSystem {s | MeasurableSet[M i] s} :=
      fun i => @MeasurableSpace.isPiSystem_measurableSet Ω (M i)
    have hi : Indep (⨆ i ∈ A, M i) (⨆ i ∈ B, M i) P := by
      refine IndepSets.indep hA' hB' (isPiSystem_piiUnionInter _ piSys A)
        (isPiSystem_piiUnionInter _ piSys B)
        (generateFrom_piiUnionInter_measurableSet M A).symm
        (generateFrom_piiUnionInter_measurableSet M B).symm ?_
      rw [IndepSets_iff]
      rintro _ _ ⟨s, hs, f, hf, rfl⟩ ⟨t, ht, g, hg, rfl⟩
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s his ih =>
        -- The other odd events and all the even events use this same finite vector.
        obtain ⟨k, hk⟩ := (hs (Finset.mem_insert_self i s) : Odd i)
        have eq : 2 * (k + 1) - 1 = i := by omega
        have pos : ∀ j ∈ s ∪ t, 1 ≤ j := by
          intro j hj
          rcases Finset.mem_union.mp hj with h | h
          · obtain ⟨l, hl⟩ := (hs (Finset.mem_insert_of_mem h) : Odd j)
            omega
          · exact (ht h).2
        have h := hind (k + 1) (by omega) (s ∪ t) pos (by
          rw [eq, Finset.mem_union]
          exact fun h => (Nat.not_even_iff_odd.mpr ⟨k, hk⟩) (ht (h.resolve_left his)).1)
        rw [eq] at h
        let V := MeasurableSpace.comap (fun ω (j : ↥(s ∪ t : Finset ℕ)) => X j ω) inferInstance
        have le (j) (hj : j ∈ s ∪ t) : M j ≤ V :=
          MeasurableSpace.comap_le_comap_pi (g := fun l : ↥(s ∪ t : Finset ℕ) => X l) ⟨j, hj⟩
        have hf' := fun j (hj : j ∈ s) => hf j (Finset.mem_insert_of_mem hj)
        have hS : MeasurableSet[V] (⋂ j ∈ s, f j) :=
          Finset.measurableSet_biInter _ fun j hj => le j (Finset.mem_union_left t hj) _ (hf' j hj)
        have hT : MeasurableSet[V] (⋂ j ∈ t, g j) :=
          Finset.measurableSet_biInter _ fun j hj => le j (Finset.mem_union_right s hj) _ (hg j hj)
        have hfi := hf i (Finset.mem_insert_self i s)
        rw [Finset.set_biInter_insert, Set.inter_assoc, h.meas_inter hfi (hS.inter hT),
          h.meas_inter hfi hS, ih (fun _ hj => hs (Finset.mem_insert_of_mem hj)) hf', mul_assoc]
    have meas (S : Set ℕ) (u : ℕ → ℕ) (hu : ∀ j, 1 ≤ j → u j ∈ S) :
        Measurable[⨆ i ∈ S, M i] (fun ω => limUnder atTop (fun n =>
          ∑ j ∈ Finset.Icc 1 n, (c (u j) : ℂ) * X (u j) ω)) := by
      let : MeasurableSpace Ω := ⨆ i ∈ S, M i
      refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
      refine Finset.measurable_sum _ fun j hj => Measurable.const_mul ?_ _
      exact measurable_iff_comap_le.2
        (le_iSup₂ (f := fun i (_ : i ∈ S) => M i) _ (hu j (Finset.mem_Icc.mp hj).1))
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le hi
      (meas A (fun j => 2 * j - 1) fun j hj => ⟨j - 1, by omega⟩).comap_le
      (meas B (fun j => 2 * j) fun j hj => ⟨⟨j, by omega⟩, by omega⟩).comap_le
