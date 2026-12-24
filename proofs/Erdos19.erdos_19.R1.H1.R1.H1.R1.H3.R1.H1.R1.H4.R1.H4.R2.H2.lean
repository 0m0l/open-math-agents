import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2

open Finset

lemma erdos19_h2_imgInter (e : Equiv.Perm (Fin 13)) (A U : Finset (Fin 13)) :
    (A.image e.symm ∩ U).card = (A ∩ U.image e).card := by
  have hU : U = (U.image e).image e.symm := by
    rw [Finset.image_image]; simp
  rw [hU, ← Finset.image_inter _ _ e.symm.injective, Finset.card_image_of_injective _ e.symm.injective]
  congr 2
  rw [Finset.image_image]; simp

lemma erdos19_h2_elig (e : Equiv.Perm (Fin 13)) (F : Finset (Finset (Fin 13)))
    (A : Finset (Fin 13))
    (hA : A ∈ F.image (fun u => u.image e) ∨
      A.card = 2 ∧ ∀ U ∈ F.image (fun u => u.image e), (A ∩ U).card ≤ 1) :
    A.image e.symm ∈ F ∨ (A.image e.symm).card = 2 ∧
      ∀ U ∈ F, (A.image e.symm ∩ U).card ≤ 1 := by
  rcases hA with hA | ⟨hc, hU⟩
  · left
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hA
    rw [Finset.image_image]
    simpa using hu
  · right
    refine ⟨by rw [Finset.card_image_of_injective _ e.symm.injective]; exact hc, ?_⟩
    intro U hUF
    rw [erdos19_h2_imgInter]
    exact hU _ (Finset.mem_image_of_mem _ hUF)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2.H2 := by
  rintro ⟨S, hS, hW⟩ W ⟨h1, h2, h3⟩ hd
  obtain ⟨F, hF, π, hπ, rfl⟩ := hW W h1 h2 h3 hd
  obtain ⟨c, hc⟩ := hS F hF
  set e : Equiv.Perm (Fin 13) := Equiv.ofBijective π hπ with he
  have hπe : (fun u : Finset (Fin 13) => u.image π) = fun u => u.image e := by
    funext u; rfl
  rw [hπe]
  refine ⟨fun A => c (A.image e.symm), ?_⟩
  intro A B hA hB hAB hAB'
  apply hc _ _ (erdos19_h2_elig e F A hA) (erdos19_h2_elig e F B hB)
  · intro h
    exact hAB (Finset.image_injective e.symm.injective h)
  · obtain ⟨x, hx⟩ := hAB'
    refine ⟨e.symm x, ?_⟩
    rw [Finset.mem_inter] at hx ⊢
    exact ⟨Finset.mem_image_of_mem _ hx.1, Finset.mem_image_of_mem _ hx.2⟩
