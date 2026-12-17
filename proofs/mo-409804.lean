import OMAStatements.S_mo_409804
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.aux_409804_cdf (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c : ℝ, gaussianReal 0 1 (Set.Iic c) = ENNReal.ofReal p := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcont : Continuous (cdf (gaussianReal 0 1)) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [(monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    have h1 : (cdf (gaussianReal 0 1)).measure {x} = 0 := by
      rw [measure_cdf]; exact measure_singleton x
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
    have h2 : Function.leftLim (cdf (gaussianReal 0 1)) x ≤ cdf (gaussianReal 0 1) x :=
      (monotone_cdf _).leftLim_le le_rfl
    linarith
  have hlo : ∃ a, cdf (gaussianReal 0 1) a ≤ p :=
    (((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (gt_mem_nhds hp0)).exists).imp
      (fun a ha => le_of_lt ha)
  have hhi : ∃ b, p ≤ cdf (gaussianReal 0 1) b :=
    (((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (lt_mem_nhds hp1)).exists).imp
      (fun a ha => le_of_lt ha)
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hcont hlo hhi
  exact ⟨c, by rw [← ofReal_cdf, hc]⟩

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_409804.main := by
  intro n k hk ε hε
  refine ⟨?_, ?_⟩
  · intro V A
    apply measure_mono
    intro a ha
    refine ⟨a, ha, 0, V.zero_mem, ?_, by simp⟩
    simpa using hε
  · intro p hp0 hp1
    obtain ⟨c, hc⟩ := OMA.aux_409804_cdf p hp0 hp1
    let j : Fin n := ⟨k, hk⟩
    let b : Fin k → (Fin n → ℝ) := fun i => Pi.single (Fin.castLE hk.le i) (1 : ℝ)
    have hb : LinearIndependent ℝ b := by
      have h := (Pi.basisFun ℝ (Fin n)).linearIndependent.comp (Fin.castLE hk.le)
        (Fin.castLE_injective hk.le)
      convert h using 1
      ext i l
      simp [b, Pi.basisFun_apply]
    have hVj : ∀ v ∈ Submodule.span ℝ (Set.range b), v j = 0 := by
      have hle : Submodule.span ℝ (Set.range b) ≤ LinearMap.ker (LinearMap.proj (R := ℝ) j) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hne : j ≠ Fin.castLE hk.le i := by
          intro h
          have := congrArg Fin.val h
          simp [j] at this
          omega
        simp [b, hne]
      intro v hv
      simpa using hle hv
    have hA : OMA.S_mo_409804.gauss n {x : Fin n → ℝ | x j ≤ c} = ENNReal.ofReal p := by
      have h1 := Measure.pi_map_eval (μ := fun _ : Fin n => gaussianReal 0 1) j
      have h2 : (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (Function.eval j)
          (Set.Iic c) = gaussianReal 0 1 (Set.Iic c) := by
        rw [h1]; simp
      rw [Measure.map_apply (measurable_pi_apply j) measurableSet_Iic] at h2
      rw [← hc, ← h2]
      rfl
    have hexp : OMA.S_mo_409804.expand (Submodule.span ℝ (Set.range b))
        {x : Fin n → ℝ | x j ≤ c} ε = {x : Fin n → ℝ | x j ≤ c} := by
      ext x
      constructor
      · rintro ⟨a, ha, v, hv, _, rfl⟩
        have h0 := hVj v hv
        have ha' : a j ≤ c := ha
        show (v + a) j ≤ c
        rw [Pi.add_apply, h0]; linarith
      · intro hx
        refine ⟨x, hx, 0, Submodule.zero_mem _, ?_, by simp⟩
        simpa using hε
    refine ⟨Submodule.span ℝ (Set.range b), ?_, {x : Fin n → ℝ | x j ≤ c}, ?_, hA, ?_⟩
    · rw [finrank_span_eq_card hb, Fintype.card_fin]
    · exact measurableSet_le (measurable_pi_apply j) measurable_const
    · rw [hexp, hA]
