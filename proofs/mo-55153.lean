import OMAStatements.S_mo_55153

open OMA.S_mo_55153

theorem OMA.solution : type_of% @OMA.S_mo_55153.main := by
  rintro ⟨ε, hε, π, hπ, hfix⟩
  let z : ℂ := (ε / 2 : ℝ)
  have hz : z ≠ 0 := by
    change ((ε / 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (show (ε / 2 : ℝ) ≠ 0 by positivity)
  let a : ℂ × ℂ := (0, z⁻¹)
  let b : ℂ × ℂ := (z, z⁻¹)
  have ha : a ∈ V := by simp [V, a]
  have hbprod : b.1 * b.2 = 1 := mul_inv_cancel₀ hz
  have hb : b ∈ V := by
    change b.1 * (b.1 * b.2 - 1) = 0
    rw [hbprod, sub_self, mul_zero]
  have haball : a ∈ Metric.ball a ε := Metric.mem_ball_self hε
  have hbball : b ∈ Metric.ball a ε := by
    change dist b a < ε
    rw [Prod.dist_eq]
    change max (dist z 0) (dist z⁻¹ z⁻¹) < ε
    rw [dist_zero_right, dist_self, max_lt_iff]
    refine ⟨?_, hε⟩
    change ‖((ε / 2 : ℝ) : ℂ)‖ < ε
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hsub : Metric.ball a ε ⊆ tubularNeighborhood ε :=
    fun _ hx => Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨ha, hx⟩⟩
  let j : Metric.ball a ε → tubularNeighborhood ε := fun x => ⟨x, hsub x.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let g : V → ℝ := fun x => ((x : ℂ × ℂ).1 * (x : ℂ × ℂ).2).re
  have hg : Continuous g :=
    Complex.continuous_re.comp
      (continuous_subtype_val.fst.mul continuous_subtype_val.snd)
  let f : Metric.ball a ε → ℝ := g ∘ π ∘ j
  have hf : Continuous f := hg.comp (hπ.comp hj)
  letI : PreconnectedSpace (Metric.ball a ε) :=
    isPreconnected_iff_preconnectedSpace.mp Metric.isPreconnected_ball
  have hzero : (0 : ℝ) ∈ Set.range f := by
    refine ⟨⟨a, haball⟩, ?_⟩
    change g (π ⟨a, hsub haball⟩) = 0
    rw [hfix ⟨a, ha⟩ (hsub haball)]
    simp [g, a]
  have hone : (1 : ℝ) ∈ Set.range f := by
    refine ⟨⟨b, hbball⟩, ?_⟩
    change g (π ⟨b, hsub hbball⟩) = 1
    rw [hfix ⟨b, hb⟩ (hsub hbball)]
    change (b.1 * b.2).re = 1
    simp [hbprod]
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by
    constructor <;> norm_num
  obtain ⟨x, hx⟩ := (isPreconnected_range hf).ordConnected.out hzero hone hmid
  let p : ℂ × ℂ := π (j x)
  have hp : p.1 * (p.1 * p.2 - 1) = 0 := (π (j x)).property
  change (p.1 * p.2).re = 1 / 2 at hx
  rcases mul_eq_zero.mp hp with h | h
  · simp [h] at hx
  · have heq := sub_eq_zero.mp h
    simp [heq] at hx
