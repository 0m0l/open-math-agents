import OMAStatements.S_mo_368793
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_368793.main := by
  refine ⟨fun p u v hp => ?_, fun u v => analyticAt_const, fun p u => by simp [OMA.S_mo_368793.omega]; ring,
    fun p u hu => ?_, ?_⟩
  · simp only [OMA.S_mo_368793.crossing] at hp
    have h1 : p.1 ≠ 0 := fun h => hp (by rw [h, zero_mul])
    have h2 : p.2 ≠ 0 := fun h => hp (by rw [h, mul_zero])
    simp only [OMA.S_mo_368793.omega]
    field_simp
  · have a := hu (0, 1)
    have b := hu (1, 0)
    simp [OMA.S_mo_368793.omega] at a b
    exact Prod.ext a b
  · rintro (h | ⟨f, L, _, hL, hL0, hz⟩)
    · exact h.self_of_nhds (by simp [OMA.S_mo_368793.crossing])
    · have hline : ∀ w : ℂ × ℂ, (w = (1, 0) ∨ w = (0, 1)) → L w = 0 := by
        intro w hw
        have hγ : HasDerivAt (fun t : ℂ => t • w) w 0 := by
          simpa using (hasDerivAt_id (0:ℂ)).smul_const w
        have hc := hL.comp_hasDerivAt_of_eq (0:ℂ) hγ (by simp)
        have hev : (f ∘ fun t : ℂ => t • w) =ᶠ[𝓝 0] fun _ => 0 := by
          have : Tendsto (fun t : ℂ => t • w) (𝓝 0) (𝓝 0) := by
            have hc0 : Continuous (fun t : ℂ => t • w) := by fun_prop
            simpa using hc0.tendsto (0:ℂ)
          filter_upwards [this hz] with t ht
          simp only [Function.comp]
          apply ht.mp
          rcases hw with rfl | rfl <;> simp [OMA.S_mo_368793.crossing]
        have := hc.congr_of_eventuallyEq hev.symm
        exact (this.unique (hasDerivAt_const 0 0))
      apply hL0
      refine ContinuousLinearMap.ext fun x => ?_
      obtain ⟨a, b⟩ := x
      have : (a, b) = a • ((1:ℂ), (0:ℂ)) + b • ((0:ℂ), (1:ℂ)) := by ext <;> simp
      rw [this, map_add, map_smul, map_smul, hline _ (Or.inl rfl), hline _ (Or.inr rfl)]
      simp
