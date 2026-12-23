import OMAReductions.R_Erdos722_erdos_722_R1

open Finset in
theorem OMA.solution : OMA.R_Erdos722_erdos_722_R1.H4 := fun n k hk _ h => by
  obtain ⟨q, rfl⟩ : k ∣ n := by simpa using h 0 one_pos
  have M (x : Fin (k * q)) j : x ∈ univ.image (fun t => finProdFinEquiv (t, j)) ↔ (finProdFinEquiv.symm x).2 = j := by
    simp only [mem_image, mem_univ, true_and]
    exact ⟨by rintro ⟨t, rfl⟩; simp, fun h => ⟨(finProdFinEquiv.symm x).1, by rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]⟩⟩
  refine ⟨univ.image fun j : Fin q => univ.image fun t : Fin k => finProdFinEquiv (t, j), fun b hb => ?_, fun S hS => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hb
    rw [card_image_of_injective _ fun a b h => by simpa using finProdFinEquiv.injective h]
    simp
  obtain ⟨x, rfl⟩ := card_eq_one.1 hS
  refine ⟨_, ⟨mem_image_of_mem _ (mem_univ (finProdFinEquiv.symm x).2), by simp [M]⟩, ?_⟩
  rintro _ ⟨hb, hs⟩
  obtain ⟨j, -, rfl⟩ := mem_image.1 hb
  rw [singleton_subset_iff, M] at hs
  rw [hs]
