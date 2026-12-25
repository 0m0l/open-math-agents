import OMAStatements.S_mo_250721
import Mathlib

open OMA.S_mo_250721

theorem OMA.solution : type_of% @OMA.S_mo_250721.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro KX3 KXc2 chiO hchi hmiy
    exact ⟨by linarith, fun hpos => ⟨by linarith, by linarith⟩⟩
  · intro a KX3 KXc2 hpos hmiy hup
    have h1 : KX3 ≤ 3 * a * KX3 := by linarith
    nlinarith
  · intro g KS2 c2S
    exact ⟨by ring, fun a => by ring⟩
  · intro g KS2 c2S chiS hg hK hchi hnoeth hform
    have hc1 : c2S ≤ 5 * KS2 + 36 := by linarith
    have hc2 : c2S ≤ 41 * KS2 := by linarith
    have heC : 0 < 2 * g - 2 := by omega
    refine ⟨hc1, hc2, fun a ha => ?_⟩
    have hinner : 0 ≤ (3 * a - 1) * KS2 - c2S := by nlinarith
    have h35 : 0 < (3 * 35 - 1) * KS2 - c2S := by nlinarith
    exact ⟨mul_nonneg (le_of_lt heC) hinner, mul_pos heC h35⟩
  · intro g hg
    have heC : 0 < 2 * g - 2 := by omega
    refine ⟨fun a => ?_, by ring⟩
    constructor
    · intro h
      have h' : 0 ≤ (3 * a - 1) * 1 - 11 := by nlinarith
      omega
    · intro ha
      have h' : 0 ≤ (3 * a - 1) * 1 - 11 := by omega
      exact mul_nonneg (le_of_lt heC) h'
  · intro g KS2 c2S hg hbmy hc2
    have heC : 0 < 2 * g - 2 := by omega
    exact ⟨mul_nonneg (le_of_lt heC) (by linarith),
      fun hpos => mul_pos heC (by linarith)⟩
