import OMAStatements.S_mo_278530

-- Problem: Identifying a Banach space-valued functions' integral notion
-- Upstream: formal-conjectures statements/mo-278530.lean:0 (declaration OMA.S_mo_278530.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s hs
  have hsm : StronglyMeasurable f :=
    stronglyMeasurable_of_tendsto atTop (fun n => (s n).stronglyMeasurable)
      (tendsto_pi_nhds.mpr fun x => hs.tendsto_at x)
  have hsi : ∀ n, Integrable (s n) μ := fun n => (s n).integrable_of_isFiniteMeasure
  have hU := Metric.tendstoUniformly_iff.mp hs
  obtain ⟨N, hN⟩ := (hU 1 one_pos).exists
  have hdiff : Integrable (fun x => f x - s N x) μ :=
    Integrable.of_bound (hsm.aestronglyMeasurable.sub (s N).aestronglyMeasurable) 1
      (ae_of_all _ fun x => by rw [← dist_eq_norm]; exact (hN x).le)
  have hfi : Integrable f μ := by
    have h2 := hdiff.add (hsi N)
    have e : ((fun x => f x - s N x) + ⇑(s N)) = f := by
      funext x
      simp
    rwa [e] at h2
  refine ⟨hfi, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set m := μ.real Set.univ with hmdef
  have hm : 0 ≤ m := measureReal_nonneg
  obtain ⟨N', hN'⟩ := Filter.eventually_atTop.mp (hU (ε / (m + 1)) (by positivity))
  refine ⟨N', fun n hn => ?_⟩
  rw [SimpleFunc.integral_eq_integral _ (hsi n), dist_eq_norm, ← integral_sub (hsi n) hfi]
  calc ‖∫ x, (s n x - f x) ∂μ‖ ≤ ε / (m + 1) * m :=
        norm_integral_le_of_norm_le_const
          (ae_of_all _ fun x => by rw [← dist_eq_norm, dist_comm]; exact (hN' n hn x).le)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
