import OMAStatements.S_mo_408829
import Mathlib

open Finset Function

theorem OMA.solution : type_of% @OMA.S_mo_408829.main := by
  intro V _ k D H
  refine Finset.induction_on H (fun _ _ => ⟨fun _ => 0, fun _ h => absurd h (notMem_empty _)⟩) ?_
  intro a s ha ih hk hD
  obtain ⟨c, hc⟩ := ih (fun e he => hk e (mem_insert_of_mem he))
    fun v => (card_le_card (filter_subset_filter _ (subset_insert a s))).trans (hD v)
  have h1 : s.filter (fun f => (a ∩ f).Nonempty) ⊆ a.biUnion (fun v => s.filter (v ∈ ·)) := by
    intro f hf; obtain ⟨v, hv⟩ := (mem_filter.1 hf).2
    exact mem_biUnion.2 ⟨v, (mem_inter.1 hv).1, mem_filter.2 ⟨(mem_filter.1 hf).1, (mem_inter.1 hv).2⟩⟩
  have h2 : ∀ v ∈ a, (s.filter (v ∈ ·)).card ≤ D - 1 := fun v hv => by
    have := hD v
    rw [filter_insert, if_pos hv, card_insert_of_notMem fun h => ha (mem_filter.1 h).1] at this
    omega
  have hN : (s.filter (fun f => (a ∩ f).Nonempty)).card ≤ k * (D - 1) :=
    (card_le_card h1).trans (card_biUnion_le.trans
      ((sum_le_sum h2).trans (by simp [hk a (mem_insert_self a s)])))
  have hU : ((s.filter (fun f => (a ∩ f).Nonempty)).image c).card <
      (univ : Finset (Fin (k * (D - 1) + 1))).card := by
    rw [card_univ, Fintype.card_fin]; exact card_image_le.trans_lt (by omega)
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hU
  have hne' : ∀ g ∈ s, (a ∩ g).Nonempty → x ≠ c g := fun g hg h h' =>
    hx (h' ▸ mem_image_of_mem c (mem_filter.2 ⟨hg, h⟩))
  refine ⟨update c a x, fun e he f hf hef hne => ?_⟩
  rcases mem_insert.1 he with rfl | he' <;> rcases mem_insert.1 hf with rfl | hf'
  · exact (hef rfl).elim
  · simpa [hef.symm] using hne' f hf' hne
  · simpa [hef] using (hne' e he' (by rwa [inter_comm])).symm
  · have h1 : e ≠ a := fun h => ha (h ▸ he')
    have h2 : f ≠ a := fun h => ha (h ▸ hf')
    simpa [h1, h2] using hc e he' f hf' hef hne
