import OMAStatements.S_mo_361594
import Mathlib.Data.Finset.Max

open OMA.S_mo_361594

theorem OMA.solution : type_of% @OMA.S_mo_361594.main := by
  intro n
  constructor
  · intro A
    refine ⟨?_, ?_⟩
    · intro x hx y hxy
      simp only [upClosure, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨z, hzA, hzx⟩
      exact ⟨z, hzA, hzx.trans hxy⟩
    · ext x
      simp only [minElts, upClosure, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z, hzA, hzx⟩, hmin⟩
        have hzx_eq : z = x := hmin z ⟨z, hzA, Finset.Subset.refl z⟩ hzx
        rwa [← hzx_eq]
      · intro hxA
        refine ⟨⟨x, hxA, Finset.Subset.refl x⟩, ?_⟩
        rintro y ⟨z, hzA, hzy⟩ hyx
        have hzx : z = x := A.2 z hzA x hxA (hzy.trans hyx)
        subst hzx
        exact Finset.Subset.antisymm hyx hzy
  · intro U
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [minElts, Finset.mem_filter] at hx hy
      exact hy.2 x hx.1 hxy
    · ext y
      simp only [upClosure, minElts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, ⟨hxU, _⟩, hxy⟩
        exact U.2 x hxU y hxy
      · intro hyU
        let S : Finset (Finset (Fin n)) := U.1.filter fun z => z ⊆ y
        have hS : S.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨hyU, Finset.Subset.refl y⟩⟩
        obtain ⟨x, hxS, hxmin⟩ := Finset.exists_min_image S Finset.card hS
        have hxU : x ∈ U.1 := (Finset.mem_filter.mp hxS).1
        have hxy : x ⊆ y := (Finset.mem_filter.mp hxS).2
        refine ⟨x, ⟨hxU, ?_⟩, hxy⟩
        intro z hzU hzx
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hzU, hzx.trans hxy⟩
        have hcard : x.card ≤ z.card := hxmin z hzS
        exact Finset.eq_of_subset_of_card_le hzx hcard
