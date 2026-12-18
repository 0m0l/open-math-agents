import OMAStatements.S_mo_481208
import Mathlib

open OMA.S_mo_481208 in
theorem OMA.solution : type_of% @OMA.S_mo_481208.main := by
  intro m n DX DY DG hXu hGX hcomp hunion P W Q V M hclosed A f U T hG hU hUX hT hTY
  classical
  let f' : Space m → Space n := fun x => if x ∈ A then f x else 0
  have hA : DX A := hGX A f hG
  have hgraph : GraphOn f' Set.univ = GraphOn f A ∪ Aᶜ ×ˢ ({0} : Set (Space n)) := by
    ext ⟨x, y⟩
    simp only [GraphOn, f', Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_union,
      Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff]
    by_cases hx : x ∈ A <;> simp [hx]
  have hG' : DG (GraphOn f' Set.univ) := by
    rw [hgraph]; exact hunion _ _ hG (hcomp A hA)
  obtain ⟨C, D, hC, hD, hM⟩ := hclosed Set.univ f' (insert A U) T isClosed_univ hXu hG'
    (hU.insert A) (by
      intro a ha
      rcases Set.mem_insert_iff.1 ha with rfl | ha
      · exact hA
      · exact hUX a ha) hT hTY
  obtain ⟨hCfin, hCunion, hCP, hCW, hCadapt⟩ := hC
  refine ⟨{s ∈ C | s ⊆ A}, D, ⟨hCfin.subset (fun s hs => hs.1), ?_, ?_, ?_, ?_⟩, hD, ?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.1 hx
      exact hs.2 hxs
    · intro x hx
      have : x ∈ ⋃₀ C := by rw [hCunion]; trivial
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.1 this
      rcases hCadapt s hs A (Set.mem_insert _ _) with hsub | hdis
      · exact Set.mem_sUnion.2 ⟨s, ⟨hs, hsub⟩, hxs⟩
      · exact absurd hx (Set.disjoint_left.1 hdis hxs)
  · intro s hs; exact hCP s hs.1
  · intro s hs t ht hst; exact hCW s hs.1 t ht.1 hst
  · intro s hs a ha; exact hCadapt s hs.1 a (Set.mem_insert_of_mem _ ha)
  · intro s hs
    obtain ⟨t, ht, hMt⟩ := hM s hs.1
    refine ⟨t, ht, ?_⟩
    have e : GraphOn f' s = GraphOn f s := by
      ext ⟨x, y⟩
      simp only [GraphOn, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, rfl⟩; exact ⟨hx, by simp [f', hs.2 hx]⟩
      · rintro ⟨hx, rfl⟩; exact ⟨hx, by simp [f', hs.2 hx]⟩
    rw [← e]; exact hMt
