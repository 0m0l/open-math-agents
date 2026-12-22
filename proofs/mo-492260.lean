import OMAStatements.S_mo_492260
import Mathlib

-- Problem: mo-492260
-- Upstream: https://mathoverflow.net/questions/492260
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_492260.main := by
  have gr : ∀ (T C : ℝ) (u : ℝ → ℝ), 0 ≤ T → 0 ≤ C →
      ContinuousOn u (Set.Icc 0 T) → (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ u t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, u t ≤ C * ∫ s in (0 : ℝ)..t, u s) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, u t = 0 := by
    intro T C u hT hC hu hn hb t ht
    let F := fun x => ∫ s in (0 : ℝ)..x, u s
    have hd : ∀ x ∈ Set.Icc 0 T, HasDerivWithinAt F (u x) (Set.Icc 0 T) x := by
      intro x hx
      have : Fact (x ∈ Set.Icc 0 T) := ⟨hx⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right
        (hu.mono (Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ hx) |>.intervalIntegrable)
        (hu.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hu x hx)
    have hz : F t = 0 := by
      apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (f' := u) (K := C) (a := 0) (b := T) _ _ _ _ t ht
      · exact fun x hx => (hd x hx).continuousWithinAt
      · exact fun x hx => (hd x (Set.Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hx)
      · simp [F]
      · intro x hx
        have h := Set.Ico_subset_Icc_self hx
        rw [Real.norm_eq_abs, abs_of_nonneg (hn x h), Real.norm_eq_abs]
        exact (hb x h).trans (mul_le_mul_of_nonneg_left (le_abs_self (F x)) hC)
    exact le_antisymm ((hb t ht).trans (by change C * F t ≤ 0; simp [hz])) (hn t ht)
  refine ⟨gr, ?_, ?_⟩
  · intro E X Y τ hτ he t ht
    obtain ⟨R, hR⟩ := (hτ.eventually (eventually_ge_atTop t)).exists
    simpa only [min_eq_left hR] using he R t ht
  · intro Ω E _ _ μ T L X Y τ hT hL hc hb R
    exact gr T (L R) _ hT (hL R) (hc R)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (hb R)
