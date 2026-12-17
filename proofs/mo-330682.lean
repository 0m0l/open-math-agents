import OMAStatements.S_mo_330682
import Mathlib

open MeasureTheory Filter Topology Asymptotics

theorem OMA.L0_330682 (u : ℝ → ℝ) (hu : Differentiable ℝ u) (v : ℝ) :
    {z | deriv u z ≠ 0 ∧ u z = v}.Countable := by
  set S := {z | deriv u z ≠ 0 ∧ u z = v}
  have : DiscreteTopology S := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    have := (hu x).hasDerivAt.eventually_ne (c := v) hx.1
    exact Filter.mem_of_superset this (fun z hz hS => hz hS.2)
  have hc : Countable S := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  exact Set.countable_coe_iff.1 hc

theorem OMA.Ld_330682 (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) : Differentiable ℝ (deriv φ) :=
  ((contDiff_succ_iff_deriv (n := 1)).1 hφ).2.2.differentiable (by norm_num)

theorem OMA.L2_330682 (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) :
    {z | φ z = 0 ∧ (deriv φ z ≠ 0 ∨ deriv (deriv φ) z ≠ 0)}.Countable := by
  have h1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h2 : Differentiable ℝ (deriv φ) := OMA.Ld_330682 φ hφ
  refine ((OMA.L0_330682 φ h1 0).union (OMA.L0_330682 (deriv φ) h2 0)).mono ?_
  rintro z ⟨hz0, hz | hz⟩
  · exact Or.inl ⟨hz, hz0⟩
  · by_cases h : deriv φ z = 0
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl ⟨h, hz0⟩

theorem OMA.L3_330682 (φ : ℝ → ℝ) (hφ : Continuous φ) (w : ℝ) :
    |deriv (fun t => |φ t|) w| ≤ |deriv φ w| := by
  rcases lt_trichotomy (φ w) 0 with h | h | h
  · have he : (fun t => |φ t|) =ᶠ[𝓝 w] fun t => -φ t := by
      filter_upwards [hφ.continuousAt.eventually (gt_mem_nhds h)] with t ht
      exact abs_of_neg ht
    rw [he.deriv_eq]
    have hn : deriv (fun t => -φ t) w = -deriv φ w := deriv.neg
    rw [hn, abs_neg]
  · have : IsLocalMin (fun t => |φ t|) w :=
      Filter.Eventually.of_forall (fun t => by simp [h])
    rw [this.deriv_eq_zero]; simp
  · have he : (fun t => |φ t|) =ᶠ[𝓝 w] φ := by
      filter_upwards [hφ.continuousAt.eventually (lt_mem_nhds h)] with t ht
      exact abs_of_pos ht
    rw [he.deriv_eq]

theorem OMA.L1_330682 (φ : ℝ → ℝ) (hφ : ContDiff ℝ 2 φ) (z : ℝ)
    (hz : ¬(φ z = 0 ∧ (deriv φ z ≠ 0 ∨ deriv (deriv φ) z ≠ 0))) :
    DifferentiableAt ℝ (fun t => |φ t|) z ∧ DifferentiableAt ℝ (deriv fun t => |φ t|) z := by
  have h1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h2 : Differentiable ℝ (deriv φ) := OMA.Ld_330682 φ hφ
  by_cases h0 : φ z = 0
  · have hz' : deriv φ z = 0 ∧ deriv (deriv φ) z = 0 := by
      by_contra hc
      apply hz
      refine ⟨h0, ?_⟩
      by_cases hd : deriv φ z = 0
      · exact Or.inr (fun h' => hc ⟨hd, h'⟩)
      · exact Or.inl hd
    obtain ⟨d1, d2⟩ := hz'
    have e1 : HasDerivAt φ 0 z := by rw [← d1]; exact (h1 z).hasDerivAt
    have e2 : HasDerivAt (deriv φ) 0 z := by rw [← d2]; exact (h2 z).hasDerivAt
    have f1 : HasDerivAt (fun t => |φ t|) 0 z := by
      rw [hasDerivAt_iff_isLittleO] at e1 ⊢
      refine IsBigO.trans_isLittleO (isBigO_of_le _ fun t => ?_) e1
      simp [h0]
    have hz0 : deriv (fun t => |φ t|) z = 0 := f1.deriv
    have f2 : HasDerivAt (deriv fun t => |φ t|) 0 z := by
      rw [hasDerivAt_iff_isLittleO] at e2 ⊢
      refine IsBigO.trans_isLittleO (isBigO_of_le _ fun t => ?_) e2
      simpa [hz0, d1] using OMA.L3_330682 φ hφ.continuous t
    exact ⟨f1.differentiableAt, f2.differentiableAt⟩
  · rcases lt_or_gt_of_ne h0 with h | h
    · have he : (fun t => |φ t|) =ᶠ[𝓝 z] fun t => -φ t := by
        filter_upwards [hφ.continuous.continuousAt.eventually (gt_mem_nhds h)] with t ht
        exact abs_of_neg ht
      have hd : deriv (fun t => |φ t|) =ᶠ[𝓝 z] deriv (fun t => -φ t) := he.deriv
      have hn : deriv (fun t => -φ t) = fun t => -deriv φ t := by
        funext t; exact deriv.neg
      rw [hn] at hd
      exact ⟨((h1 z).neg).congr_of_eventuallyEq he, ((h2 z).neg).congr_of_eventuallyEq hd⟩
    · have he : (fun t => |φ t|) =ᶠ[𝓝 z] φ := by
        filter_upwards [hφ.continuous.continuousAt.eventually (lt_mem_nhds h)] with t ht
        exact abs_of_pos ht
      have hd : deriv (fun t => |φ t|) =ᶠ[𝓝 z] deriv φ := he.deriv
      exact ⟨(h1 z).congr_of_eventuallyEq he, (h2 z).congr_of_eventuallyEq hd⟩

theorem OMA.solution : type_of% @OMA.S_mo_330682.main := by
  intro n f hf hpos _ _ x a c hc
  intro h
  set A : ℝ → ℝ := fun z => Real.log (f (x + c * z)) - Real.log (f x) with hA
  set B : (Fin n → ℝ) → ℝ := fun y => ∑ i, (Real.log (f (y i)) - Real.log (f (a i))) with hB
  set E : ℝ → ℝ := fun z => Real.exp (A z) with hEdef
  have hlog : ContDiff ℝ 3 (fun t => Real.log (f t)) := hf.log (fun t => (hpos t).ne')
  have hE : ContDiff ℝ 2 E := by
    have : ContDiff ℝ 3 A :=
      (hlog.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).sub contDiff_const
    exact (Real.contDiff_exp.comp this).of_le (by norm_num)
  have hφ : ∀ y, ContDiff ℝ 2 (fun z => Real.exp (B y) * E z - 1) :=
    fun y => (contDiff_const.mul hE).sub contDiff_const
  have hd1 : ∀ y, deriv (fun z => Real.exp (B y) * E z - 1) =
      fun z => Real.exp (B y) * deriv E z := by
    intro y; funext z; rw [deriv_sub_const]; exact congrFun (deriv_const_mul_field' _) z
  have hd2 : ∀ y, deriv (deriv (fun z => Real.exp (B y) * E z - 1)) =
      fun z => Real.exp (B y) * deriv (deriv E) z := by
    intro y; rw [hd1]; exact deriv_const_mul_field' _
  have hh : ∀ y, h y = fun z => |Real.exp (B y) * E z - 1| := by
    intro y; funext z; simp only [h, E, A, B]; rw [Real.exp_add, mul_comm]
  have hfm : Measurable f := hf.continuous.measurable
  have hBm : Measurable B := by
    rw [hB]
    exact Finset.measurable_sum _ (fun i _ =>
      (Real.measurable_log.comp (hfm.comp (measurable_pi_apply i))).sub measurable_const)
  have hEm : Measurable E := hE.continuous.measurable
  have hF1 : Measurable fun p : ℝ × (Fin n → ℝ) => Real.exp (B p.2) * E p.1 - 1 :=
    ((Real.measurable_exp.comp (hBm.comp measurable_snd)).mul (hEm.comp measurable_fst)).sub
      measurable_const
  have hF2 : Measurable fun p : ℝ × (Fin n → ℝ) => Real.exp (B p.2) * deriv E p.1 :=
    (Real.measurable_exp.comp (hBm.comp measurable_snd)).mul
      ((measurable_deriv E).comp measurable_fst)
  have hF3 : Measurable fun p : ℝ × (Fin n → ℝ) => Real.exp (B p.2) * deriv (deriv E) p.1 :=
    (Real.measurable_exp.comp (hBm.comp measurable_snd)).mul
      ((measurable_deriv (deriv E)).comp measurable_fst)
  set N : Set (ℝ × (Fin n → ℝ)) := {p | Real.exp (B p.2) * E p.1 - 1 = 0 ∧
    (Real.exp (B p.2) * deriv E p.1 ≠ 0 ∨ Real.exp (B p.2) * deriv (deriv E) p.1 ≠ 0)} with hN
  have hNm : MeasurableSet N :=
    (measurableSet_eq_fun hF1 measurable_const).inter
      ((measurableSet_eq_fun hF2 measurable_const).compl.union
        (measurableSet_eq_fun hF3 measurable_const).compl)
  refine ⟨N, hNm, ?_, ?_⟩
  · rw [Measure.prod_apply_symm hNm]
    have hs : ∀ y, volume ((fun z => (z, y)) ⁻¹' N) = 0 := by
      intro y
      apply Set.Countable.measure_zero
      have := OMA.L2_330682 _ (hφ y)
      rw [hd2, hd1] at this
      exact this
    simp [hs]
  · intro p hp
    rw [hh]
    exact OMA.L1_330682 _ (hφ p.2) p.1 (by rw [hd2, hd1]; exact hp)
