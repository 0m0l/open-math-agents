import OMAStatements.S_mo_262726

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_262726

theorem OMA.solution : type_of% @OMA.S_mo_262726.main := by
  intro Ω _ P _ B hB hInd
  let M (n : ℕ) (x : Rows) : ℝ := (∑ i : Fin (n + 1), x n i endpoint) / (n + 1 : ℝ)
  let A : Set Rows := {x | ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ M n x}
  let S (w : Ω) (n : ℕ) : ℝ := (∑ i ∈ Finset.range (n + 1), B i 1 w) / (n + 1 : ℝ)
  let E : Set Ω := {w | Tendsto (S w) atTop (𝓝 0)}
  have hEc : P Eᶜ = 0 := by
    have h0 := strong_law_ae_real (fun i => B i 1) ((hB 0).integrable_eval 1)
      (fun _ _ h => (hInd.comp (fun _ f => f 1) fun _ => by fun_prop).indepFun h)
      (fun i => ⟨(hB i).aemeasurable 1, (hB 0).aemeasurable 1,
        ((hB i).hasLaw_eval 1).map_eq.trans ((hB 0).hasLaw_eval 1).map_eq.symm⟩)
    rw [(hB 0).integral_eval 1] at h0
    refine ae_iff.mp (h0.mono fun w hw => ?_)
    simpa [E, S, Function.comp_def] using hw.comp (tendsto_add_atTop_nat 1)
  have hM (d : ℝ) (w : Ω) (n : ℕ) : M n (rows B d w) = S w n + d := by
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    simp [M, S, rows, endpoint, Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => B i 1 w),
      add_div, mul_div_cancel_left₀ d hne]
  refine ⟨A, fun k => ?_, ?_, ?_⟩
  · have hA : A = ⋃ N : ℕ, ⋂ n : ℕ, {x | (1 / 2 : ℝ) ≤ M (n + N + k) x} := by
      ext x
      simp only [A, Set.mem_ofPred_eq, eventually_atTop, Set.mem_iUnion, Set.mem_iInter]
      exact ⟨fun ⟨N, hN⟩ => ⟨N, fun n => hN _ (by omega)⟩,
        fun ⟨N, hN⟩ => ⟨N + k, fun m hm => by simpa [show m - (N + k) + N + k = m by omega] using hN (m - (N + k))⟩⟩
    rw [hA]
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      le_iSup (fun m : {m : ℕ // k ≤ m} => MeasurableSpace.comap (fun x : Rows => x m.1) inferInstance)
        ⟨n + N + k, by omega⟩ _ ⟨_, measurableSet_Ici.preimage (f := fun r : Fin (n + N + k + 1) → Interval → ℝ =>
          (∑ i, r i endpoint) / ((n + N + k : ℕ) + 1 : ℝ)) (by fun_prop), rfl⟩
  · refine measure_mono_null (t := Eᶜ) (fun w hw hlim => ?_) hEc
    have hlt : ∀ᶠ n in atTop, M n (rows B 0 w) < 1 / 2 := by
      simp_rw [hM 0 w, add_zero]
      exact hlim.eventually (gt_mem_nhds (by norm_num))
    exact (hlt.and hw).exists.elim fun _ ⟨h1, h2⟩ => not_lt_of_ge h2 h1
  · have hsub : E ⊆ rows B 1 ⁻¹' A := fun w hlim => by
      change ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ M n (rows B 1 w)
      simp_rw [hM 1 w]
      exact (hlim.add_const 1).eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 0 + 1))
    refine le_antisymm prob_le_one ?_
    simpa [hEc] using (measure_union_le (μ := P) E Eᶜ).trans (add_le_add (measure_mono hsub) le_rfl)
