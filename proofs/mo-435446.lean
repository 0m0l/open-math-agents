import OMAStatements.S_mo_435446
import Mathlib

open EMetric Metric Filter Set Topology

lemma P435_key {E : Type*} [NormedAddCommGroup E] (A : Set E) (T : E → E) (L : NNReal)
    (hA : A.Nonempty) (hT : LipschitzWith L T) (z : E) :
    infEDist (T z) (T '' A) ≤ (L : ENNReal) * infEDist z A := by
  have h1 : ∀ a ∈ A, infEDist (T z) (T '' A) ≤ (L : ENNReal) * edist z a := fun a ha =>
    (infEDist_le_edist_of_mem (mem_image_of_mem T ha)).trans (hT.edist_le_mul z a)
  rcases eq_or_ne (L : ENNReal) 0 with hL | hL
  · obtain ⟨a, ha⟩ := hA
    have := h1 a ha
    rw [hL, zero_mul] at this ⊢
    exact this
  · refine le_of_forall_gt fun r hr => ?_
    have hr' : infEDist z A < r / L := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hL) (Or.inl ENNReal.coe_ne_top), mul_comm]
      exact hr
    obtain ⟨a, ha, hlt⟩ := infEDist_lt_iff.1 hr'
    calc infEDist (T z) (T '' A) ≤ (L : ENNReal) * edist z a := h1 a ha
      _ < (L : ENNReal) * (r / L) := ENNReal.mul_lt_mul_right hL ENNReal.coe_ne_top hlt
      _ ≤ r := by rw [ENNReal.mul_div_cancel hL ENNReal.coe_ne_top]

theorem OMA.solution : type_of% @OMA.S_mo_435446.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ A T L hA hT hsub
    unfold OMA.S_mo_435446.nonconvexity
    apply hausdorffEDist_le_of_infEDist
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hsub hy
      have h1 : infEDist z A ≤ hausdorffEDist (closure (convexHull ℝ A)) A :=
        infEDist_le_hausdorffEDist_of_mem hz
      exact (P435_key A T L hA hT z).trans (by gcongr)
    · intro x hx
      rw [infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hx))]
      exact bot_le
  · set u : ℕ → ℕ → ℝ := fun n k => 1 / (((k + n : ℕ) : ℝ) + 1) with hu
    refine ⟨univ, id, fun n => insert 0 (range (u n)), mapsTo_univ _ _, ?_, ?_, ?_⟩
    · intro n m hnm x hx
      rcases hx with rfl | ⟨k, rfl⟩
      · exact mem_insert _ _
      · refine mem_insert_of_mem _ ⟨k + (m - n), ?_⟩
        simp only [hu]
        congr 3
        omega
    · intro n
      have hpos : ∀ k, 0 < u n k := fun k => by simp only [hu]; positivity
      refine ⟨subset_univ _, ?_, ?_, mapsTo_id _⟩
      · have ht : Tendsto (u n) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat n)
        exact ht.isCompact_insert_range.isClosed
      · intro hc
        have h0 : u n 0 ∈ insert (0:ℝ) (range (u n)) := mem_insert_of_mem _ ⟨0, rfl⟩
        have h1 : u n 1 ∈ insert (0:ℝ) (range (u n)) := mem_insert_of_mem _ ⟨1, rfl⟩
        have hlt : u n 1 < u n 0 := by
          simp only [hu]; push_cast
          apply one_div_lt_one_div_of_lt (by positivity); linarith
        have hm := hc h1 h0 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num)
        simp only [smul_eq_mul] at hm
        rcases hm with h | ⟨k, hk⟩
        · linarith [hpos 0, hpos 1]
        · rcases Nat.eq_zero_or_pos k with rfl | hk0
          · linarith
          · have : u n k ≤ u n 1 := by
              simp only [hu]; push_cast
              apply one_div_le_one_div_of_le (by positivity)
              have : (1:ℝ) ≤ k := by exact_mod_cast hk0
              linarith
            linarith
    · have hb : ∀ n, OMA.S_mo_435446.nonconvexity (insert (0:ℝ) (range (u n))) ≤
          ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
        intro n
        have hsub : insert (0:ℝ) (range (u n)) ⊆ Icc 0 (1 / ((n:ℝ) + 1)) := by
          rintro x (rfl | ⟨k, rfl⟩)
          · exact ⟨le_refl _, by positivity⟩
          · simp only [hu]; push_cast
            refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
            have : (0:ℝ) ≤ k := Nat.cast_nonneg k
            linarith
        have hcl : closure (convexHull ℝ (insert (0:ℝ) (range (u n)))) ⊆
            Icc 0 (1 / ((n:ℝ) + 1)) :=
          closure_minimal (convexHull_min hsub (convex_Icc _ _)) isClosed_Icc
        unfold OMA.S_mo_435446.nonconvexity
        refine (hausdorffEDist_le_ediam ?_ (insert_nonempty _ _)).trans ?_
        · exact ⟨0, subset_closure (subset_convexHull ℝ _ (mem_insert _ _))⟩
        · refine (ediam_mono (union_subset hcl hsub)).trans ?_
          rw [Real.ediam_Icc, sub_zero]
      have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun n => bot_le) hb
