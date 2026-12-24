import OMAStatements.S_mo_350517
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_350517

theorem OMA.solution : type_of% @OMA.S_mo_350517.main := by
  intro ΩX Ω0 instX inst0 dX del delBar Fp iStar rStar
    delSquare restrict retract sectionId k ω η₁ σ exactω filtered fiber
  let α := iStar (k + 1) η₁ - del k σ
  have closed : del (k + 1) α + delBar (k + 1) α = 0 := by
    dsimp only [α]
    simp only [map_sub]
    calc
      _ = (del (k + 1) (iStar (k + 1) η₁) +
            delBar (k + 1) (iStar (k + 1) η₁)) -
          (del (k + 1) (del k σ) + delBar (k + 1) (del k σ)) := by abel
      _ = 0 := by rw [restrict, exactω, delSquare, fiber, zero_add, sub_self]
  let η := η₁ - rStar (k + 1) α
  have hη : dX (k + 1) η = ω := by
    dsimp only [η]
    rw [map_sub, exactω, retract, closed, map_zero, sub_zero]
  have hrestrict : iStar (k + 1) η = del k σ := by
    dsimp only [η]
    rw [map_sub, sectionId]
    dsimp only [α]
    abel
  have hfiltered : iStar (k + 1) η ∈ Fp (k + 1) := by
    rw [hrestrict]
    exact filtered
  refine ⟨η, hη, hfiltered, hrestrict, ?_⟩
  intro η'
  rw [map_sub (dX (k + 1)) η' η, map_sub (iStar (k + 1)) η' η, hη]
  constructor
  · rintro ⟨hd, hF⟩
    exact ⟨sub_eq_zero.mpr hd, (Fp (k + 1)).sub_mem hF hfiltered⟩
  · rintro ⟨hd, hF⟩
    refine ⟨sub_eq_zero.mp hd, ?_⟩
    have hsum := (Fp (k + 1)).add_mem hF hfiltered
    rwa [sub_add_cancel] at hsum
