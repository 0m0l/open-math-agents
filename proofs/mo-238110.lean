import OMAStatements.S_mo_238110
import Mathlib.LinearAlgebra.Dimension.Finite

open OMA.S_mo_238110

theorem OMA.solution : type_of% @OMA.S_mo_238110.main := by
  intro g hg H0_TC H0_TM H0_NC H1_TC H1_TM H1_NC
    _ _ _ _ _ _ _ _ _ _ _ _ f0 f1 δ f2 f3 hTC hdim h01 h1δ hδ2 h23 hsurj hδ
  have hf0 : f0 = 0 := by
    ext x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  have hf1 : f1 = 0 :=
    LinearMap.range_eq_bot.mp (h1δ.symm.trans (LinearMap.ker_eq_bot.mpr hδ.1))
  haveI : Subsingleton H0_TM := by
    have hker : LinearMap.ker f1 = ⊥ := by
      simpa only [hf0, LinearMap.range_zero] using h01
    have hinj := LinearMap.ker_eq_bot.mp hker
    exact ⟨fun x y => hinj (by simp [hf1])⟩
  have hδne : δ ≠ 0 := by
    intro hz
    haveI : Subsingleton H1_TC := by
      refine ⟨?_⟩
      intro x y
      obtain ⟨a, rfl⟩ := hδ.2 x
      obtain ⟨b, rfl⟩ := hδ.2 y
      simp [hz]
    have hzero : Module.finrank ℂ H1_TC = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hf2 : f2 = 0 :=
    LinearMap.ker_eq_top.mp (hδ2.trans (LinearMap.range_eq_top.mpr hδ.2))
  refine ⟨inferInstance, Module.finrank_zero_of_subsingleton, hδne, ?_, hf2, ?_, hsurj⟩
  · rintro ⟨s, hs⟩
    apply hδne
    have hx (x : H0_NC) : 0 = x := by
      simpa [hf1] using LinearMap.congr_fun hs x
    ext x
    rw [← hx x, map_zero, LinearMap.zero_apply]
  · apply LinearMap.ker_eq_bot.mp
    simpa only [hf2, LinearMap.range_zero] using h23
