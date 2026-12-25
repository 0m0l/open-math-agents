import OMAReductions.R_mo_408200_R1_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_408200_R1_H4_R1.H1 := by
  intro n R hn hle _ _ hk5 hdeg
  by_cases hn5 : n ≤ 5
  · refine ⟨fun i => ⟨i.val, by omega⟩, ?_⟩
    intro i j hij _ hcol
    apply hij
    exact Fin.ext (Fin.mk.inj hcol)
  · have hn6 : n = 6 := by omega
    subst hn6
    have hall_touch : ∀ a b : Fin 6, a ≠ b → OMA.S_mo_408200.Touch (R a) (R b) := by
      intro a b hab
      obtain ⟨nb, hnb⟩ := hdeg a
      let S : Finset (Fin 6) := Finset.univ.image nb
      have hcardS : S.card = 5 := by
        rw [Finset.card_image_of_injective _ nb.injective, Finset.card_univ, Fintype.card_fin]
      have hsub : S ⊆ Finset.univ.erase a := by
        intro x hx
        rw [Finset.mem_erase]
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact ⟨(hnb k).1, Finset.mem_univ _⟩
      have hcardE : (Finset.univ.erase a : Finset (Fin 6)).card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      have heq : S = Finset.univ.erase a :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hb_mem : b ∈ S := by
        rw [heq, Finset.mem_erase]
        exact ⟨hab.symm, Finset.mem_univ b⟩
      rcases Finset.mem_image.mp hb_mem with ⟨k, _, hk_eq⟩
      rw [← hk_eq]
      exact (hnb k).2
    let emb : Fin 5 ↪ Fin 6 := ⟨Fin.castSucc, Fin.castSucc_injective 5⟩
    obtain ⟨i, j, hij, hnt⟩ := hk5 emb
    exact False.elim (hnt (hall_touch (emb i) (emb j) (fun h => hij (emb.injective h))))
