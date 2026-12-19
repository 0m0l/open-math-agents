import OMAStatements.S_mo_232650
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  have key : ¬ LocallyCompactSpace OMA.S_mo_232650.S := by
    intro hlc
    have ho : ((0 : ℂ), (0 : ℂ)) ∈ OMA.S_mo_232650.S := Or.inr rfl
    obtain ⟨K, hK, hKn⟩ :=
      exists_compact_mem_nhds (⟨((0 : ℂ), (0 : ℂ)), ho⟩ : OMA.S_mo_232650.S)
    rw [mem_nhds_subtype] at hKn
    obtain ⟨V, hV, hVK⟩ := hKn
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    have hK' : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
    have hseq : ∀ k : ℕ, (((ε / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ))
        ∈ Subtype.val '' K := by
      intro k
      have hk2 : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos : (0 : ℝ) < ε / ((k + 2 : ℕ) : ℝ) := div_pos hε (by linarith)
      have hS : (((ε / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ), ((ε / 2 : ℝ) : ℂ))
          ∈ OMA.S_mo_232650.S := by
        left
        show ((ε / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0
        exact_mod_cast hpos.ne'
      have hd : dist ((((ε / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)), ((ε / 2 : ℝ) : ℂ))
          ((0 : ℂ), (0 : ℂ)) < ε := by
        rw [Prod.dist_eq]
        simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, max_lt_iff]
        rw [abs_of_pos hpos, abs_of_pos (by positivity : (0 : ℝ) < ε / 2)]
        exact ⟨div_lt_self hε hk2, by linarith⟩
      exact ⟨⟨_, hS⟩, hVK (hball (Metric.mem_ball.mpr hd)), rfl⟩
    have h1 : Filter.Tendsto (fun k : ℕ => ε / ((k + 2 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ε).comp (Filter.tendsto_add_atTop_nat 2)
    have h2 : Filter.Tendsto (fun k : ℕ => ((ε / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)) Filter.atTop
        (nhds (((0 : ℝ) : ℂ))) := (Complex.continuous_ofReal.tendsto 0).comp h1
    rw [Complex.ofReal_zero] at h2
    have htend : Filter.Tendsto
        (fun k : ℕ => ((((ε / ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ)), ((ε / 2 : ℝ) : ℂ)))
        Filter.atTop (nhds ((0 : ℂ), ((ε / 2 : ℝ) : ℂ))) :=
      h2.prodMk_nhds tendsto_const_nhds
    have hlim := hK'.mem_of_tendsto htend (Filter.Eventually.of_forall hseq)
    obtain ⟨⟨p, hpS⟩, _, hp⟩ := hlim
    have hp' : p = ((0 : ℂ), ((ε / 2 : ℝ) : ℂ)) := hp
    rw [hp'] at hpS
    rcases hpS with h | h
    · exact h rfl
    · have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (ε / 2 : ℝ) ≠ 0)
      exact hne h
  exact ⟨fun h => key h.locallyCompactSpace, key⟩
