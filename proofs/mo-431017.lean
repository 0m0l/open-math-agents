import OMAStatements.S_mo_431017
import Mathlib

open OMA.S_mo_431017

theorem OMA.solution : type_of% @OMA.S_mo_431017.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Schoen-Yau pointwise identity for minimal surfaces
    intro K12 Ricν κ₁ κ₂ hmin
    dsimp only
    have hκ : κ₂ = -κ₁ := by linarith
    rw [hκ]
    exact ⟨by ring, by positivity, by ring⟩
  · -- (2) Genus obstruction g = 0 in positive scalar curvature
    intro Rmin Area intR intA2 g hR hA hlo hA2 hstab
    have hpos : 0 < 8 * Real.pi * (1 - (g : ℝ)) := by nlinarith
    have hlt1 : (g : ℝ) < 1 := by
      have : 0 < 1 - (g : ℝ) := pos_of_mul_pos_right hpos (by positivity)
      linarith
    have hg0 : g = 0 := by
      by_contra hne
      have hge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
    exact ⟨hg0, by rw [hg0]; norm_num⟩
  · -- (3) Instability under strictly positive Ric(ν, ν)
    intro Ricν Area hRic hA
    nlinarith
  · -- (4) Equator S² ⊂ S³ instability & ℝP² double cover
    dsimp only
    exact ⟨by norm_num, by nlinarith [Real.pi_pos], rfl⟩
