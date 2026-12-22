import OMAStatements.S_mo_221236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (κ → ℕ)
  have hle : Cardinal.mk s ≤ Cardinal.mk κ := hcard ▸ hlt
  obtain ⟨e⟩ := hle
  classical
  let g : κ → ℕ := fun k => if h : ∃ x : s, e x = k then (Classical.choose h).1 k + 1 else 0
  obtain ⟨b, hb, hgb⟩ := hs g
  have hk : ∃ x : s, e x = e ⟨b, hb⟩ := ⟨⟨b, hb⟩, rfl⟩
  have hx : Classical.choose hk = ⟨b, hb⟩ := e.injective (Classical.choose_spec hk)
  have := hgb (e ⟨b, hb⟩)
  simp only [g, dif_pos hk, hx] at this
  omega
