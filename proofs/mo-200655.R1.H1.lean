import OMAReductions.R_mo_200655_R1

-- Step mo-200655.R1.H1: hypothesis H1 of reduction mo-200655.R1
-- Credit: @Stewasev
-- H1 := (∀ f : ℝ → ℝ,       (∃ g, TendstoUniformlyOn (partialSum f) g atTop (Ioi 0)) ↔         ∀ x > 0, f x = 0)

open Filter Set OMA.S_mo_200655

theorem OMA.solution : OMA.R_mo_200655_R1.H1 := by
  intro f
  constructor
  · rintro ⟨g, hg⟩ z hz
    by_contra hfz
    have hpos : 0 < |f z| := abs_pos.mpr hfz
    obtain ⟨N, hN⟩ := (Metric.uniformCauchySeqOn_iff.mp hg.uniformCauchySeqOn) (|f z|) hpos
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hx : z / ((N : ℝ) + 1) ∈ Ioi (0 : ℝ) := div_pos hz hN1
    have h := hN (N + 1) (by omega) N le_rfl (z / ((N : ℝ) + 1)) hx
    have hz' : ((N : ℝ) + 1) * (z / ((N : ℝ) + 1)) = z := by field_simp
    simp only [partialSum, Finset.sum_range_succ, Real.dist_eq, hz'] at h
    have e : ∀ a b c : ℝ, a + 2 * (b + c) - (a + 2 * b) = 2 * c := by intros; ring
    rw [e, abs_mul] at h
    norm_num at h
    linarith
  · intro h
    refine ⟨fun _ => f 0, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Filter.Eventually.of_forall (fun n x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    have hs : partialSum f n x = f 0 := by
      unfold partialSum
      rw [Finset.sum_eq_zero]
      · ring
      · intro k _
        apply h
        positivity
    rw [hs, dist_self]
    exact hε
