import OMAStatements.S_mo_435446
import Mathlib

/-!
Part 1: every point of the closed convex hull of `T '' A` is `T z` with `z` in the closed
convex hull of `A`; `z` is within the nonconvexity `d` of `A`, so `T z` is within `L * d`
of `T '' A`. The points of `T '' A` lie in the hull, so the Hausdorff distance is `≤ L * d`.
Part 2: `C = univ`, `T = id`, `X n = {0} ∪ {1/(k+n+1)}`: a decreasing family of compact,
nonconvex sets contained in `[0, 1/(n+1)]`, whose nonconvexity is at most `1/(n+1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435446.main := by
  refine ⟨fun E _ _ A T L hA hT hsub => ?_, ?_⟩
  · unfold OMA.S_mo_435446.nonconvexity
    apply Metric.hausdorffEDist_le_of_infEDist
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hsub hy
      have key : ∀ a ∈ A, Metric.infEDist (T z) (T '' A) ≤ (L : ENNReal) * edist z a :=
        fun a ha => (Metric.infEDist_le_edist_of_mem (Set.mem_image_of_mem T ha)).trans
          (hT.edist_le_mul z a)
      have hd : Metric.infEDist z A ≤ Metric.hausdorffEDist (closure (convexHull ℝ A)) A :=
        Metric.infEDist_le_hausdorffEDist_of_mem hz
      have h1 : Metric.infEDist (T z) (T '' A) ≤ (L : ENNReal) * Metric.infEDist z A := by
        by_cases hL : (L : ENNReal) = 0
        · obtain ⟨a, ha⟩ := hA
          have h2 := key a ha
          rw [hL, zero_mul] at h2
          rw [hL, zero_mul]
          exact h2
        · have h3 : (L : ENNReal) * Metric.infEDist z A = ⨅ a ∈ A, (L : ENNReal) * edist z a := by
            rw [Metric.infEDist, ENNReal.mul_iInf_of_ne hL ENNReal.coe_ne_top]
            simp_rw [ENNReal.mul_iInf_of_ne hL ENNReal.coe_ne_top]
          rw [h3]
          exact le_iInf₂ key
      calc _ ≤ (L : ENNReal) * Metric.infEDist z A := h1
        _ ≤ _ := by gcongr
    · intro x hx
      rw [Metric.infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hx))]
      positivity
  · have hsubI : ∀ n : ℕ, insert (0:ℝ) (Set.range fun k : ℕ => 1 / (((k + n : ℕ) : ℝ) + 1)) ⊆
        Set.Icc 0 (1 / ((n:ℝ) + 1)) := by
      intro n
      refine Set.insert_subset ⟨le_refl _, by positivity⟩ ?_
      rintro _ ⟨k, rfl⟩
      show 1 / (((k + n : ℕ) : ℝ) + 1) ∈ Set.Icc 0 (1 / ((n:ℝ) + 1))
      refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
      push_cast
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    refine ⟨Set.univ, id, fun n => insert (0:ℝ) (Set.range fun k : ℕ => 1 / (((k + n : ℕ) : ℝ) + 1)),
      Set.mapsTo_univ _ _, ?_, fun n => ⟨Set.subset_univ _, ?_, ?_, Set.mapsTo_id _⟩, ?_⟩
    · intro n m hnm
      apply Set.insert_subset_insert
      rintro _ ⟨k, rfl⟩
      refine ⟨k + (m - n), ?_⟩
      show 1 / (((k + (m - n) + n : ℕ) : ℝ) + 1) = 1 / (((k + m : ℕ) : ℝ) + 1)
      rw [show k + (m - n) + n = k + m by omega]
    · have ht : Filter.Tendsto (fun k : ℕ => 1 / (((k + n : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat n)
      exact ht.isCompact_insert_range.isClosed
    · intro hc
      have ha : (1 / ((n:ℝ) + 1)) ∈
          insert (0:ℝ) (Set.range fun k : ℕ => 1 / (((k + n : ℕ) : ℝ) + 1)) :=
        Set.mem_insert_of_mem _ ⟨0, by simp⟩
      have hb : (1 / ((n:ℝ) + 2)) ∈
          insert (0:ℝ) (Set.range fun k : ℕ => 1 / (((k + n : ℕ) : ℝ) + 1)) :=
        Set.mem_insert_of_mem _ ⟨1, by push_cast; ring⟩
      have hm := hc ha hb (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
      have hN : (0:ℝ) ≤ n := Nat.cast_nonneg n
      rcases Set.mem_insert_iff.1 hm with h | ⟨k, hk⟩
      · simp only [smul_eq_mul] at h
        have : (0:ℝ) < 1 / 2 * (1 / ((n:ℝ) + 1)) + 1 / 2 * (1 / ((n:ℝ) + 2)) := by positivity
        linarith
      · simp only [smul_eq_mul] at hk
        rcases k with _ | k
        · push_cast at hk
          field_simp at hk
          nlinarith
        · push_cast at hk
          have hK : (0:ℝ) ≤ k := Nat.cast_nonneg k
          field_simp at hk
          nlinarith [mul_nonneg hN hK]
    · have hb : ∀ n : ℕ, OMA.S_mo_435446.nonconvexity
          (insert (0:ℝ) (Set.range fun k : ℕ => 1 / (((k + n : ℕ) : ℝ) + 1))) ≤
          ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
        intro n
        unfold OMA.S_mo_435446.nonconvexity
        have hcl : closure (convexHull ℝ
            (insert (0:ℝ) (Set.range fun k : ℕ => 1 / (((k + n : ℕ) : ℝ) + 1)))) ⊆
            Set.Icc 0 (1 / ((n:ℝ) + 1)) :=
          closure_minimal (convexHull_min (hsubI n) (convex_Icc _ _)) isClosed_Icc
        apply Metric.hausdorffEDist_le_of_infEDist
        · intro y hy
          obtain ⟨hy0, hy1⟩ := hcl hy
          calc _ ≤ edist y 0 := Metric.infEDist_le_edist_of_mem (Set.mem_insert _ _)
            _ = ENNReal.ofReal y := by rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hy0]
            _ ≤ ENNReal.ofReal (1 / ((n:ℝ) + 1)) := ENNReal.ofReal_le_ofReal hy1
        · intro x hx
          rw [Metric.infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hx))]
          positivity
      have ht := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [ENNReal.ofReal_zero] at ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb
