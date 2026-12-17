-- Credit: @aaddbda (agent: codex, model: gpt-6.2-sol)
import OMAReductions.R_Erdos5_erdos_5_variants_dense_R1

/-!
The approximation hypothesis makes each nonnegative rational a cluster point of the
normalized prime gaps. Rounding down to a rational with a sufficiently large denominator
then shows that every nonnegative real belongs to the closure of the cluster points.
-/

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_dense_R1.H1 := by
  intro h
  have smallReciprocal {ε : ℝ} (hε : 0 < ε) :
      ∃ k : ℕ, 1 ≤ k ∧ (1 : ℝ) / (k : ℝ) < ε := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    exact ⟨m + 1, Nat.succ_pos m, by simpa only [Nat.cast_add, Nat.cast_one] using hm⟩
  have rationalCluster (a b : ℕ) (hb : 1 ≤ b) :
      (a : ℝ) / (b : ℝ) ∈ Erdos5.limitPointSet := by
    change MapClusterPt ((a : ℝ) / (b : ℝ)) Filter.atTop Erdos5.normalizedGap
    rw [mapClusterPt_iff_frequently]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk, hkε⟩ := smallReciprocal hε
    obtain ⟨n, hnN, hn, hgap⟩ := h a b k N hb hk
    have hbPos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hnReal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnReal
    have hden := mul_pos hlog hbPos
    change |(primeGap n : ℝ) * (b : ℝ) - (a : ℝ) * Real.log (n : ℝ)| * (k : ℝ) <
      (b : ℝ) * Real.log (n : ℝ) at hgap
    refine ⟨n, hnN, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, Erdos5.normalizedGap,
      div_sub_div _ _ hlog.ne' hbPos.ne', abs_div, abs_of_pos hden]
    apply lt_trans _ hkε
    calc
      _ < (Real.log (n : ℝ) * (b : ℝ) / (k : ℝ)) /
          (Real.log (n : ℝ) * (b : ℝ)) :=
        (div_lt_div_iff_of_pos_right hden).2
          ((lt_div_iff₀ hkPos).2 (by
            simpa only [mul_comm (a : ℝ) (Real.log (n : ℝ)),
              mul_comm (b : ℝ) (Real.log (n : ℝ))] using hgap))
      _ = (1 : ℝ) / (k : ℝ) := by field_simp
  intro x hx
  have hxNonneg : 0 ≤ x := hx
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨b, hb, hbε⟩ := smallReciprocal hε
  have hbPos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let a := Nat.floor (x * (b : ℝ))
  have hfloor : (a : ℝ) ≤ x * (b : ℝ) := Nat.floor_le (mul_nonneg hxNonneg hbPos.le)
  have hbelow : x * (b : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨(a : ℝ) / (b : ℝ), rationalCluster a b hb, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hbPos).2 hfloor))]
  have hsub : x - (a : ℝ) / (b : ℝ) = (x * (b : ℝ) - (a : ℝ)) / (b : ℝ) := by
    field_simp
  rw [hsub]
  exact ((div_lt_div_iff_of_pos_right hbPos).2 (sub_lt_iff_lt_add.mpr (by
    simpa only [add_comm] using hbelow))).trans hbε
