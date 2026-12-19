import OMAStatements.S_mo_363506
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363506.main) := by
  rintro ⟨F, g, hdiff, hmaps, hsurj⟩
  have hconst : ∀ (S : Finset ℂ) (f : ℂ → ℂ),
      DifferentiableOn ℂ f (S : Set ℂ)ᶜ →
      (∀ z : ℂ, z ∉ S → ‖f z‖ ≤ 1) →
      ∀ z w : ℂ, z ∉ S → w ∉ S → f z = f w := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro f hf hb z w _ _
      have hdiff_all : Differentiable ℂ f := by
        rw [← differentiableOn_univ]
        simpa using hf
      have hbdd : Bornology.IsBounded (Set.range f) := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
        refine ⟨1, ?_⟩
        rintro _ ⟨x, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right]
        exact hb x (Finset.notMem_empty x)
      exact hdiff_all.apply_eq_apply_of_bounded hbdd z w
    | @insert c S hc ih =>
      intro f hf hb z w hz hw
      have hs_open : IsOpen ((S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
      have hc_mem : c ∈ (S : Set ℂ)ᶜ := hc
      have hs_nhds : (S : Set ℂ)ᶜ ∈ nhds c := hs_open.mem_nhds hc_mem
      have hset_eq : (S : Set ℂ)ᶜ \ {c} = ((insert c S : Finset ℂ) : Set ℂ)ᶜ := by
        ext x
        simp [not_or, and_comm]
      have hf' : DifferentiableOn ℂ f ((S : Set ℂ)ᶜ \ {c}) := by
        rw [hset_eq]
        exact hf
      have hbdd : BddAbove (norm ∘ f '' ((S : Set ℂ)ᶜ \ {c})) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        rw [hset_eq] at hx
        exact hb x hx
      let f' : ℂ → ℂ := Function.update f c (Filter.limUnder (nhdsWithin c {c}ᶜ) f)
      have hf'_diff : DifferentiableOn ℂ f' (S : Set ℂ)ᶜ :=
        Complex.differentiableOn_update_limUnder_of_bddAbove hs_nhds hf' hbdd
      have hf'_eq : ∀ x : ℂ, x ≠ c → f' x = f x := fun x hx =>
        Function.update_of_ne hx _ f
      have hf'_bdd : ∀ x : ℂ, x ∉ S → ‖f' x‖ ≤ 1 := by
        intro x hx
        by_cases hxc : x = c
        · rw [hxc]
          have hcont : ContinuousAt f' c :=
            (hf'_diff.differentiableAt hs_nhds).continuousAt
          have hcont_norm : ContinuousAt (fun t => ‖f' t‖) c := hcont.norm
          have hle_ev : ∀ᶠ t in nhdsWithin c {c}ᶜ, ‖f' t‖ ≤ 1 := by
            have hmem : (S : Set ℂ)ᶜ \ {c} ∈ nhdsWithin c {c}ᶜ := by
              simpa [Set.diff_eq, Set.inter_comm] using inter_mem_nhdsWithin {c}ᶜ hs_nhds
            filter_upwards [hmem] with t ht
            have htc : t ≠ c := ht.2
            rw [hf'_eq t htc]
            rw [hset_eq] at ht
            exact hb t ht
          have hne_bot : (nhdsWithin c {c}ᶜ).NeBot := by
            refine mem_closure_iff_nhdsWithin_neBot.mp (Metric.mem_closure_iff.mpr ?_)
            intro ε hε
            refine ⟨c + ((ε / 2 : ℝ) : ℂ), ?_, ?_⟩
            · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left,
                Complex.ofReal_eq_zero]
              linarith
            · rw [dist_eq_norm]
              have hsub : c - (c + ((ε / 2 : ℝ) : ℂ)) = -((ε / 2 : ℝ) : ℂ) := by ring
              rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
              linarith
          exact le_of_tendsto (hcont_norm.tendsto.mono_left nhdsWithin_le_nhds) hle_ev
        · rw [hf'_eq x hxc]
          exact hb x (by simp [Finset.mem_insert, hxc, hx])
      have hz_ne : z ≠ c := fun h => hz (by simp [Finset.mem_insert, h])
      have hw_ne : w ≠ c := fun h => hw (by simp [Finset.mem_insert, h])
      have hzS : z ∉ S := fun h => hz (Finset.mem_insert_of_mem h)
      have hwS : w ∉ S := fun h => hw (Finset.mem_insert_of_mem h)
      rw [← hf'_eq z hz_ne, ← hf'_eq w hw_ne]
      exact ih f' hf'_diff hf'_bdd z w hzS hwS
  have h0_ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hhalf_ball : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rcases hsurj 0 h0_ball with ⟨z₀, hz₀, hgz₀⟩
  rcases hsurj ((1 / 2 : ℝ) : ℂ) hhalf_ball with ⟨z₁, hz₁, hgz₁⟩
  have hb_g : ∀ z : ℂ, z ∉ F → ‖g z‖ ≤ 1 := fun z hz => by
    have hlt : ‖g z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hmaps z hz
    exact le_of_lt hlt
  have heq : g z₀ = g z₁ := hconst F g hdiff hb_g z₀ z₁ hz₀ hz₁
  rw [hgz₀, hgz₁] at heq
  have hre := congrArg Complex.re heq
  norm_num at hre
