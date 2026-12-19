import OMAStatements.S_mo_238110
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite

theorem OMA.solution : type_of% @OMA.S_mo_238110.main := by
  intro g hg H0_TC H0_TM H0_NC H1_TC H1_TM H1_NC _ _ _ _ _ _ _ _ _ _ _ _
    f0 f1 δ f2 f3 h0_sub h1_dim hex1 hex2 hex3 hex4 hf3_surj hδ_bij
  have hkerδ : LinearMap.ker δ = ⊥ := LinearMap.ker_eq_bot.mpr hδ_bij.1
  have hrangef1 : LinearMap.range f1 = ⊥ := hex2.symm.trans hkerδ
  have hf1_zero : f1 = 0 := LinearMap.range_eq_bot.mp hrangef1
  have hf0_zero : f0 = 0 := by
    ext x
    have hx : x = 0 := h0_sub.elim x 0
    rw [hx, map_zero, LinearMap.zero_apply]
  have hkerf1_top : LinearMap.ker f1 = ⊤ := by rw [hf1_zero, LinearMap.ker_zero]
  have hrangef0_bot : LinearMap.range f0 = ⊥ := by rw [hf0_zero, LinearMap.range_zero]
  have htop_bot : (⊤ : Submodule ℂ H0_TM) = ⊥ := hkerf1_top.symm.trans (hex1.trans hrangef0_bot)
  have hTM_sub : Subsingleton H0_TM := by
    refine ⟨fun x y => ?_⟩
    have hx : x ∈ (⊥ : Submodule ℂ H0_TM) := htop_bot ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule ℂ H0_TM) := htop_bot ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    exact hx.trans hy.symm
  have hTM_dim : Module.finrank ℂ H0_TM = 0 := by
    rw [← finrank_top ℂ H0_TM, htop_bot, finrank_bot]
  have hH1_nontriv : ∃ y : H1_TC, y ≠ 0 := by
    by_contra hall
    push Not at hall
    have htb : (⊤ : Submodule ℂ H1_TC) = ⊥ := by
      ext y
      simp [hall y]
    have h0 : Module.finrank ℂ H1_TC = 0 := by
      rw [← finrank_top ℂ H1_TC, htb, finrank_bot]
    omega
  obtain ⟨y₀, hy₀⟩ := hH1_nontriv
  obtain ⟨x₀, hx₀⟩ := hδ_bij.2 y₀
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx₀
    exact hy₀ hx₀.symm
  have hδ_ne : δ ≠ 0 := by
    intro h0
    rw [h0, LinearMap.zero_apply] at hx₀
    exact hy₀ hx₀.symm
  have hno_split : ¬ ∃ s : H0_NC →ₗ[ℂ] H0_TM, f1.comp s = LinearMap.id := by
    rintro ⟨s, hs⟩
    have h1 : (f1.comp s) x₀ = x₀ := by rw [hs, LinearMap.id_apply]
    simp only [LinearMap.comp_apply, hf1_zero, LinearMap.zero_apply] at h1
    exact hx₀_ne h1.symm
  have hrangeδ : LinearMap.range δ = ⊤ := LinearMap.range_eq_top.mpr hδ_bij.2
  have hkerf2 : LinearMap.ker f2 = ⊤ := hex3.trans hrangeδ
  have hf2_zero : f2 = 0 := LinearMap.ker_eq_top.mp hkerf2
  have hkerf3 : LinearMap.ker f3 = ⊥ := hex4.trans (by rw [hf2_zero, LinearMap.range_zero])
  have hf3_inj : Function.Injective f3 := LinearMap.ker_eq_bot.mp hkerf3
  exact ⟨hTM_sub, hTM_dim, hδ_ne, hno_split, hf2_zero, hf3_inj, hf3_surj⟩
