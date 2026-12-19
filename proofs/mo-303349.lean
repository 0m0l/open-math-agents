import OMAStatements.S_mo_303349
import Mathlib

open OMA.S_mo_303349 in
theorem OMA.solution : type_of% @OMA.S_mo_303349.main := by
  -- key facts about cusp points
  have hval : ∀ q : Cusp, ∃ z : ℂ, (q : ℂ × ℂ) = (z ^ 2, z ^ 3) := by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩
  have hdiv : ∀ z : ℂ, z ^ 3 / z ^ 2 = z := by
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · field_simp
  set f : Cusp → ℂ := fun q => (q : ℂ × ℂ).2 / (q : ℂ × ℂ).1 with hf
  have hnorm : ∀ q : Cusp, ‖f q‖ = Real.sqrt ‖(q : ℂ × ℂ).1‖ := by
    intro q
    obtain ⟨z, hz⟩ := hval q
    simp only [hf, hz, hdiv, norm_pow]
    rw [Real.sqrt_sq (norm_nonneg z)]
  have horig : ∀ q : Cusp, (q : ℂ × ℂ).1 = 0 → q = origin := by
    intro q hq
    obtain ⟨z, hz⟩ := hval q
    rw [hz] at hq
    have : z = 0 := pow_eq_zero_iff (by norm_num) |>.mp hq
    apply Subtype.ext
    rw [hz, this]
    simp [origin]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : (p : ℂ × ℂ).1 = 0
    · have hf0 : f p = 0 := by simp [hf, hp]
      show Filter.Tendsto f (nhds p) (nhds (f p))
      rw [hf0, tendsto_zero_iff_norm_tendsto_zero]
      have : (fun q => ‖f q‖) = fun q : Cusp => Real.sqrt ‖(q : ℂ × ℂ).1‖ := funext hnorm
      rw [this]
      have hc : Continuous fun q : Cusp => Real.sqrt ‖(q : ℂ × ℂ).1‖ :=
        (continuous_fst.comp continuous_subtype_val).norm.sqrt
      have := hc.tendsto p
      simpa [hp] using this
    · exact ((continuous_snd.comp continuous_subtype_val).continuousAt).div
        ((continuous_fst.comp continuous_subtype_val).continuousAt) hp
  · intro p hp
    refine ⟨{x | x.1 ≠ 0}, fun x => x.2 / x.1, isOpen_ne_fun continuous_fst continuous_const,
      ?_, ?_, ?_⟩
    · intro h
      exact hp (horig p h)
    · intro x hx
      have hx' : x.1 ≠ 0 := hx
      have hd : DifferentiableAt ℂ (fun x : ℂ × ℂ => x.2 / x.1) x := by
        fun_prop (disch := exact hx')
      exact hd.differentiableWithinAt
    · intro q _
      rfl
  · rintro ⟨U, F, hU, h0, hF, hFq⟩
    have h0' : ((0 : ℂ), (0 : ℂ)) ∈ U := h0
    have hFd : DifferentiableAt ℂ F ((0 : ℂ), (0 : ℂ)) :=
      hF.differentiableAt (hU.mem_nhds h0')
    have hparam : HasDerivAt (fun z : ℂ => (z ^ 2, z ^ 3))
        (((2 : ℕ) : ℂ) * 0 ^ (2 - 1), ((3 : ℕ) : ℂ) * 0 ^ (3 - 1)) 0 :=
      (hasDerivAt_pow 2 (0 : ℂ)).prodMk (hasDerivAt_pow 3 (0 : ℂ))
    have hp0 : (fun z : ℂ => (z ^ 2, z ^ 3)) 0 = ((0 : ℂ), (0 : ℂ)) := by simp
    have hcomp := (hp0 ▸ hFd.hasFDerivAt).comp_hasDerivAt (0 : ℂ) hparam
    have hzero : (((2 : ℕ) : ℂ) * 0 ^ (2 - 1), ((3 : ℕ) : ℂ) * 0 ^ (3 - 1)) = (0 : ℂ × ℂ) := by
      simp
    rw [hzero, map_zero] at hcomp
    -- the composite equals the identity near 0
    have hcont : Continuous fun z : ℂ => (z ^ 2, z ^ 3) := by fun_prop
    have hev : (fun z : ℂ => (z ^ 2, z ^ 3)) ⁻¹' U ∈ nhds (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds h0')
    have heq : (F ∘ fun z : ℂ => (z ^ 2, z ^ 3)) =ᶠ[nhds (0 : ℂ)] id := by
      filter_upwards [hev] with z hz
      have := hFq ⟨(z ^ 2, z ^ 3), z, rfl⟩ hz
      simp only [Function.comp_apply, id]
      rw [this]
      simp [hf, hdiv]
    have hid : HasDerivAt (F ∘ fun z : ℂ => (z ^ 2, z ^ 3)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq heq
    have := hcomp.unique hid
    exact zero_ne_one this
