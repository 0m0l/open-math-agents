import OMAStatements.S_mo_364689
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_364689

theorem key {G : Type*} [Group G] (x y c : G) (hc : Commute c x) :
    Commute (c * y⁻¹) (x * y) ↔ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y := by
  have hxc : x * c = c * x := hc.eq.symm
  have h1 : x * (c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹) = c * y⁻¹ * (x * y) * (y * c⁻¹) := by
    calc x * (c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹)
        = (x * c) * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ := by group
      _ = (c * x) * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ := by rw [hxc]
      _ = c * y⁻¹ * (x * y) * (y * c⁻¹) := by rw [pow_two]; group
  constructor
  · intro h
    apply mul_left_cancel (a := x)
    rw [h1, h.eq]
    group
  · intro h
    have h3 : x * (c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹) = x * y := by rw [h]
    rw [h1] at h3
    show c * y⁻¹ * (x * y) = x * y * (c * y⁻¹)
    rw [eq_mul_inv_of_mul_eq h3]
    group

open scoped Classical in
theorem solutionAux {G : Type*} [Group G] [Fintype G] (x y : G) :
    (cosetCut x y).card =
      if ∃ c : G, Commute c x ∧ c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ = y
      then (common x y).card else 0 := by
  classical
  split_ifs with h
  · obtain ⟨c0, hc0, e2⟩ := h
    apply Finset.card_nbij' (fun c => c * c0⁻¹) (fun d => d * c0)
    · intro c hc
      simp only [cosetCut, common, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hc ⊢
      obtain ⟨hcx, hcy⟩ := hc
      have e1 := (key x y c hcx).1 hcy
      refine ⟨hcx.mul_left hc0.inv_left, ?_⟩
      show c * c0⁻¹ * y = y * (c * c0⁻¹)
      calc c * c0⁻¹ * y = c * c0⁻¹ * (c0 * (x⁻¹ * y⁻¹ * x * y ^ 2) * c0⁻¹) := by rw [e2]
        _ = c * (x⁻¹ * y⁻¹ * x * y ^ 2) * c⁻¹ * (c * c0⁻¹) := by group
        _ = y * (c * c0⁻¹) := by rw [e1]
    · intro d hd
      simp only [cosetCut, common, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hd ⊢
      obtain ⟨hdx, hdy⟩ := hd
      have hx' : Commute (d * c0) x := hdx.mul_left hc0
      refine ⟨hx', (key x y _ hx').2 ?_⟩
      calc d * c0 * (x⁻¹ * y⁻¹ * x * y ^ 2) * (d * c0)⁻¹
          = d * (c0 * (x⁻¹ * y⁻¹ * x * y ^ 2) * c0⁻¹) * d⁻¹ := by group
        _ = d * y * d⁻¹ := by rw [e2]
        _ = y * d * d⁻¹ := by rw [hdy.eq]
        _ = y := by group
    · intro c _
      simp
    · intro d _
      simp
  · rw [Finset.card_eq_zero, cosetCut, Finset.filter_eq_empty_iff]
    rintro c - ⟨hcx, hcy⟩
    exact h ⟨c, hcx, (key x y c hcx).1 hcy⟩

end OMA.S_mo_364689

theorem OMA.solution : type_of% @OMA.S_mo_364689.main := fun x y => OMA.S_mo_364689.solutionAux x y
