import OMAStatements.S_mo_372520

open Set intervalIntegral OMA.S_mo_372520

namespace OMA.P_mo_372520

/-- The integrand `s ↦ f (φ s)`, extended to all of `ℝ` through the projection onto `[0, 1]`. -/
noncomputable def g (φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (f : Icc (0 : ℝ) 1 → ℝ) (s : ℝ) : ℝ :=
  f (φ (projIcc 0 1 zero_le_one s))

lemma g_cont {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ) {f : Icc (0 : ℝ) 1 → ℝ}
    (hf : Continuous f) : Continuous (g φ f) :=
  hf.comp (hφ.comp continuous_projIcc)

/-- The operator `(K f)(t) = ∫_0^t f (φ s) ds` on `C([0, 1], ℝ)`. -/
noncomputable def K {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ) :
    C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => ∫ s in (0 : ℝ)..t, g φ f s,
        (continuous_primitive
          (fun a b => (g_cont hφ f.continuous).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun f h => by
        ext t
        exact integral_add ((g_cont hφ f.continuous).intervalIntegrable _ _)
          ((g_cont hφ h.continuous).intervalIntegrable _ _)
      map_smul' := fun r f => by
        ext t
        exact integral_const_mul r _ }
    1 (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro t
      have := norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (f := g φ f) (C := ‖f‖)
        (fun s _ => f.norm_coe_le_norm _)
      calc _ ≤ ‖f‖ * |(t : ℝ) - 0| := this
        _ ≤ ‖f‖ := by
          rw [sub_zero, abs_of_nonneg t.2.1]
          exact mul_le_of_le_one_right (norm_nonneg f) t.2.2)

lemma K_apply {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ) (f : C(Icc (0 : ℝ) 1, ℝ))
    (t : Icc (0 : ℝ) 1) : K hφ f t = ∫ s in (0 : ℝ)..t, g φ f s := rfl

lemma K_le {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ) (f : C(Icc (0 : ℝ) 1, ℝ))
    (t : Icc (0 : ℝ) 1) : ‖K hφ f t‖ ≤ ‖f‖ * t := by
  have := norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (f := g φ f) (C := ‖f‖)
    (fun s _ => f.norm_coe_le_norm _)
  rwa [sub_zero, abs_of_nonneg t.2.1] at this

/-- `‖K²‖ ≤ ∫_0^1 φ`. -/
lemma KK_le {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ) :
    ‖K hφ * K hφ‖ ≤ ∫ s in (0 : ℝ)..1, g φ Subtype.val s := by
  have hc : Continuous (g φ Subtype.val) := g_cont hφ continuous_subtype_val
  have h0 : ∀ s, 0 ≤ g φ Subtype.val s := fun s => (φ _).2.1
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg zero_le_one fun s _ => h0 s)
    fun f => ?_
  rw [ContinuousMap.norm_le _ (mul_nonneg (integral_nonneg zero_le_one fun s _ => h0 s)
    (norm_nonneg f))]
  intro t
  have hi : ∀ a b, IntervalIntegrable (fun s => ‖f‖ * g φ Subtype.val s) MeasureTheory.volume a b :=
    fun a b => (hc.const_mul _).intervalIntegrable a b
  calc ‖(K hφ * K hφ) f t‖ = ‖∫ s in (0 : ℝ)..t, g φ (K hφ f) s‖ := rfl
    _ ≤ ∫ s in (0 : ℝ)..t, ‖f‖ * g φ Subtype.val s :=
      norm_integral_le_of_norm_le t.2.1
        (Filter.Eventually.of_forall fun s _ => K_le hφ f _) (hi _ _)
    _ ≤ ∫ s in (0 : ℝ)..1, ‖f‖ * g φ Subtype.val s := by
      rw [← integral_add_adjacent_intervals (hi 0 t) (hi t 1)]
      exact le_add_of_nonneg_right
        (integral_nonneg t.2.2 fun s _ => mul_nonneg (norm_nonneg f) (h0 s))
    _ = (∫ s in (0 : ℝ)..1, g φ Subtype.val s) * ‖f‖ := by
      rw [integral_const_mul, mul_comm]

/-- A solution is continuous and satisfies the integral equation `y - K y = y 0`. -/
lemma sol_int {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ) {y : Icc (0 : ℝ) 1 → ℝ}
    (hy : IsSol φ y) :
    ∃ f : C(Icc (0 : ℝ) 1, ℝ), ⇑f = y ∧ ∀ t, f t - K hφ f t = f ⟨0, by simp⟩ := by
  have hco : ContinuousOn (IccExtend zero_le_one y) (Icc 0 1) := fun t ht =>
    (hy ⟨t, ht⟩).continuousWithinAt
  have hyc : Continuous y :=
    (hco.comp_continuous continuous_subtype_val fun t => t.2).congr fun t => IccExtend_val _ y t
  refine ⟨⟨y, hyc⟩, rfl, fun t => ?_⟩
  have := integral_eq_sub_of_hasDerivAt_of_le (f := IccExtend zero_le_one y) (f' := g φ y) t.2.1
    (hco.mono (Icc_subset_Icc_right t.2.2)) (fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      have := (hy ⟨s, hs'⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le t.2.2))
      rwa [g, projIcc_of_mem _ hs'])
    ((g_cont hφ hyc).intervalIntegrable _ _)
  rw [K_apply]
  change y t - ∫ s in (0 : ℝ)..t, g φ y s = y ⟨0, by simp⟩
  rw [this, IccExtend_val, IccExtend_of_mem _ y (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)]
  ring

/-- Conversely a continuous solution of `f - K f = c` solves the delay equation. -/
lemma int_sol {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ) (f : C(Icc (0 : ℝ) 1, ℝ))
    (c : ℝ) (h : ∀ t, f t - K hφ f t = c) : IsSol φ f := by
  intro t
  have hd : HasDerivAt (fun x : ℝ => c + ∫ s in (0 : ℝ)..x, g φ f s) (g φ f t) t :=
    (integral_hasDerivAt_right ((g_cont hφ f.continuous).intervalIntegrable _ _)
      ((g_cont hφ f.continuous).stronglyMeasurableAtFilter _ _)
      (g_cont hφ f.continuous).continuousAt).const_add c
  have e : g φ f t = f (φ t) := by rw [g, projIcc_val]
  rw [← e]
  refine hd.hasDerivWithinAt.congr (fun x hx => ?_) ?_
  · rw [IccExtend_of_mem _ _ hx]
    have := h ⟨x, hx⟩
    rw [K_apply] at this
    linarith
  · rw [IccExtend_val]
    have := h t
    rw [K_apply] at this
    linarith

/-- The solution set is a line. -/
lemma line {φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1} (hφ : Continuous φ) :
    ∃ y₁ : Icc (0 : ℝ) 1 → ℝ, y₁ ≠ 0 ∧ {y | IsSol φ y} = {y | ∃ c : ℝ, y = c • y₁} := by
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  by_cases hφ1 : ∀ t, (φ t : ℝ) = 1
  · -- `φ ≡ 1`: the solutions are the multiples of `t ↦ t`
    have hφ' : ∀ t, φ t = ⟨1, one⟩ := fun t => Subtype.ext (hφ1 t)
    refine ⟨Subtype.val, fun h0 => by simpa using congrFun h0 ⟨1, one⟩, Set.ext fun y => ⟨?_, ?_⟩⟩
    · intro hy
      obtain ⟨f, rfl, hf⟩ := sol_int hφ hy
      have hg : g φ f = fun _ => f ⟨1, one⟩ := funext fun s => by rw [g, hφ']
      have hf' : ∀ t : Icc (0 : ℝ) 1, f t - t * f ⟨1, one⟩ = f ⟨0, by simp⟩ := fun t => by
        have := hf t
        rwa [K_apply, hg, integral_const, sub_zero, smul_eq_mul] at this
      have h1 := hf' ⟨1, one⟩
      refine ⟨f ⟨1, one⟩, funext fun t => ?_⟩
      have := hf' t
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    · rintro ⟨c, rfl⟩
      refine int_sol hφ (c • ⟨Subtype.val, continuous_subtype_val⟩) 0 fun t => ?_
      have hg : g φ ⇑(c • (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (0 : ℝ) 1, ℝ))) =
          fun _ => c := funext fun s => by simp [g, hφ']
      rw [K_apply, hg, integral_const]
      simp
      ring
  · -- otherwise `∫ φ < 1`, `1 - K` is invertible, and the solutions are the multiples of
    -- `(1 - K)⁻¹ 1`
    push Not at hφ1
    obtain ⟨t₀, ht₀⟩ := hφ1
    have hc : Continuous (g φ Subtype.val) := g_cont hφ continuous_subtype_val
    have hlt : ∫ s in (0 : ℝ)..1, g φ Subtype.val s < 1 := by
      have := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := 0) (b := 1)
        (f := g φ Subtype.val) (g := fun _ => (1 : ℝ)) zero_lt_one hc.continuousOn
        continuous_const.continuousOn (fun s _ => (φ _).2.2)
        ⟨t₀, t₀.2, by rw [g, projIcc_val]; exact lt_of_le_of_ne (φ t₀).2.2 ht₀⟩
      simpa using this
    have hu : IsUnit (1 - K hφ) := by
      have h1 : IsUnit (1 - K hφ * K hφ) :=
        isUnit_one_sub_of_norm_lt_one
          (R := C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)) ((KK_le hφ).trans_lt hlt)
      have h2 : (1 - K hφ) * (1 + K hφ) = 1 - K hφ * K hφ := by
        simp only [sub_mul, mul_add, one_mul, mul_one]
        abel
      rw [← h2] at h1
      exact ((Commute.isUnit_mul_iff (by
        change (1 - K hφ) * (1 + K hφ) = (1 + K hφ) * (1 - K hφ)
        simp only [sub_mul, mul_add, add_mul, mul_sub, one_mul, mul_one]
        abel)).1 h1).1
    obtain ⟨u, hu⟩ := hu
    have l1 : ∀ w, (1 - K hφ) ((↑u⁻¹ : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)) w) = w :=
      fun w => by rw [← hu]; exact congrArg (fun T => T w) u.mul_inv
    have l2 : ∀ w, (↑u⁻¹ : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)) ((1 - K hφ) w) = w :=
      fun w => by rw [← hu]; exact congrArg (fun T => T w) u.inv_mul
    set F : C(Icc (0 : ℝ) 1, ℝ) := (↑u⁻¹ : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)) 1 with hF
    refine ⟨F, fun h0 => ?_, Set.ext fun y => ⟨?_, ?_⟩⟩
    · have hF0 : F = 0 := DFunLike.coe_injective h0
      have := l1 1
      rw [← hF, hF0, map_zero] at this
      simpa using congrArg (fun w : C(Icc (0 : ℝ) 1, ℝ) => w ⟨1, one⟩) this
    · intro hy
      obtain ⟨f, rfl, hf⟩ := sol_int hφ hy
      have e : (1 - K hφ) f = f ⟨0, by simp⟩ • (1 : C(Icc (0 : ℝ) 1, ℝ)) := by
        ext t
        simpa using hf t
      refine ⟨f ⟨0, by simp⟩, ?_⟩
      have := l2 f
      rw [e, map_smul] at this
      exact (congrArg DFunLike.coe this).symm
    · rintro ⟨c, rfl⟩
      refine int_sol hφ (c • F) c fun t => ?_
      have h1 : F t - K hφ F t = 1 := by
        simpa using congrArg (fun w : C(Icc (0 : ℝ) 1, ℝ) => w t) (l1 1)
      rw [map_smul]
      simp only [ContinuousMap.smul_apply, smul_eq_mul]
      linear_combination c * h1

end OMA.P_mo_372520

theorem OMA.solution : type_of% @OMA.S_mo_372520.main := by
  intro φ hφ
  obtain ⟨y₁, hy₁, hS⟩ := OMA.P_mo_372520.line hφ
  have : Submodule.span ℝ {y : Icc (0 : ℝ) 1 → ℝ | IsSol φ y} = Submodule.span ℝ {y₁} := by
    rw [hS]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro y ⟨c, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    · rintro y rfl
      exact ⟨1, (one_smul ℝ y).symm⟩
  rw [this]
  exact finrank_span_singleton hy₁
