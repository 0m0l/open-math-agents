import OMAStatements.S_mo_284795

open OMA.S_mo_284795
open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_284795.main := by
  let C : Set (ℂ × ℂ) := {p | p.2 ^ 2 = p.1 ^ 3}
  let f : ℂ × ℂ → ℂ := fun p => p.2 / p.1
  have hn (p : ℂ × ℂ) (hp : p ∈ C) (hp0 : p ≠ 0) : p.1 ≠ 0 := by
    intro hx
    have hy : p.2 = 0 := by
      change p.2 ^ 2 = p.1 ^ 3 at hp
      simpa [hx] using hp
    apply hp0
    exact Prod.ext hx hy
  have hs (p : ℂ × ℂ) (hp : p ∈ C) : ‖f p‖ ^ 2 = ‖p.1‖ := by
    have he : (f p) ^ 2 = p.1 := by
      change p.2 ^ 2 = p.1 ^ 3 at hp
      change (p.2 / p.1) ^ 2 = p.1
      by_cases hx : p.1 = 0
      · simp [hx]
      · rw [div_pow, hp]
        field_simp
    rw [← norm_pow, he]
  refine ⟨f, ?_, ?_, ?_⟩
  · change ContinuousOn f C
    intro p hp
    by_cases hp0 : p = 0
    · subst p
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε ^ 2, by positivity, ?_⟩
      intro q hq hdist
      have hqnorm : ‖q.1‖ < ε ^ 2 :=
        (norm_fst_le q).trans_lt (by simpa using hdist)
      have hlt : ‖f q‖ < ε := (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hs q hq ▸ hqnorm)
      simpa [f] using hlt
    · exact (continuous_snd.continuousAt.div continuous_fst.continuousAt
        (hn p hp hp0)).continuousWithinAt
  · intro p hp hp0
    refine ⟨{q : ℂ × ℂ | q.1 ≠ 0}, isOpen_ne_fun continuous_fst continuous_const,
      hn p hp hp0, f, ?_, ?_⟩
    · intro q hq
      have hx : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1) q := differentiableAt_fst
      have hy : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2) q := differentiableAt_snd
      have hi := hx.inv hq
      have hd : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2 * p.1⁻¹) q := hy.mul hi
      simpa only [f, div_eq_mul_inv] using hd.differentiableWithinAt
    · intro q hq
      rfl
  · rintro ⟨U, hU, h0, F, hF, hEq⟩
    let γ : ℂ → ℂ × ℂ := fun t => (t ^ 2, t ^ 3)
    have hγ : HasDerivAt γ 0 0 := by
      have h2 : HasDerivAt (fun t : ℂ => t ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℂ)
      have h3 : HasDerivAt (fun t : ℂ => t ^ 3) 0 0 := by
        simpa using hasDerivAt_pow 3 (0 : ℂ)
      exact h2.prodMk h3
    have hz : γ 0 = 0 := by
      change ((0 : ℂ) ^ 2, (0 : ℂ) ^ 3) = (0, 0)
      simp
    have hFd : DifferentiableAt ℂ F (γ 0) := by
      rw [hz]
      exact hF.differentiableAt (hU.mem_nhds h0)
    have hd : HasDerivAt (F ∘ γ) 0 0 := by
      simpa using hFd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hγ
    have hu : ∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ U :=
      hγ.continuousAt (hU.mem_nhds (by rw [hz]; exact h0))
    have heq : (fun t : ℂ => t) =ᶠ[𝓝 (0 : ℂ)] (F ∘ γ) := by
      filter_upwards [hu] with t ht
      have hc : γ t ∈ C := by
        change (t ^ 3) ^ 2 = (t ^ 2) ^ 3
        ring
      have hf : f (γ t) = t := by
        change t ^ 3 / t ^ 2 = t
        by_cases ht0 : t = 0
        · simp [ht0]
        · field_simp
      change t = F (γ t)
      rw [← hEq (γ t) ⟨ht, hc⟩, hf]
    have hzero := (hd.congr_of_eventuallyEq heq).unique (hasDerivAt_id' (0 : ℂ))
    exact zero_ne_one hzero
