import OMAStatements.S_mo_361594
import Mathlib.Data.Finset.Max

open OMA.S_mo_361594

theorem OMA.solution : type_of% @OMA.S_mo_361594.main := by
  intro n
  refine ⟨fun A => ⟨?_, ?_⟩, fun U => ⟨?_, ?_⟩⟩
  · intro x hx y hxy
    simp only [upClosure, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨z, hz, hzx⟩
    exact ⟨z, hz, hzx.trans hxy⟩
  · ext x
    simp only [minElts, upClosure, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨z, hz, hzx⟩, hmin⟩
      have hz_up : ∃ w ∈ A.1, w ⊆ z := ⟨z, hz, Finset.Subset.rfl⟩
      rw [← hmin z hz_up hzx]
      exact hz
    · intro hx
      refine ⟨⟨x, hx, Finset.Subset.rfl⟩, ?_⟩
      rintro y ⟨z, hz, hzy⟩ hyx
      have hzx : z = x := A.2 z hz x hx (hzy.trans hyx)
      exact hyx.antisymm (hzx ▸ hzy)
  · intro x hx y hy hxy
    simp only [minElts, Finset.mem_filter] at hx hy
    exact hy.2 x hx.1 hxy
  · ext x
    simp only [upClosure, minElts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨hyU, _⟩, hyx⟩
      exact U.2 y hyU x hyx
    · intro hxU
      let S := U.1.filter (· ⊆ x)
      have hS : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hxU, Finset.Subset.rfl⟩⟩
      obtain ⟨y, hyS, hymin⟩ := S.exists_min_image Finset.card hS
      obtain ⟨hyU, hyx⟩ := Finset.mem_filter.mp hyS
      refine ⟨y, ⟨hyU, fun z hzU hzy => ?_⟩, hyx⟩
      have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hzU, hzy.trans hyx⟩
      exact Finset.eq_of_subset_of_card_le hzy (hymin z hzS)
