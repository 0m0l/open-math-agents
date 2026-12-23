import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2.R1
-- Credit: @idyllize
-- Rotating every triple of A by (x,y,z) -> (y,z,x) is matched by relabelling each 6-tuple f to f o sigma with
-- sigma = (1,2,0,4,5,3): the three incidence triples, the three distinctness conditions and disjointness carry
-- over, and the cross-ratio expression is unchanged (two sign flips cancel). So a family for A gives a family of
-- the same size for the rotated set.

namespace OMA.IdyllizeRot101

theorem cr (a0 a1 a2 a3 a4 a5 : ℝ) :
    ((a5 - a0) / (a5 - a1)) * ((a3 - a1) / (a2 - a3)) / ((a0 - a4) / (a2 - a4)) =
      ((a4 - a2) / (a4 - a0)) * ((a5 - a0) / (a1 - a5)) / ((a2 - a3) / (a1 - a3)) := by
  rw [show a5 - a1 = -(a1 - a5) by ring, show a3 - a1 = -(a1 - a3) by ring,
    show a0 - a4 = -(a4 - a0) by ring, show a2 - a4 = -(a4 - a2) by ring]
  simp only [div_eq_mul_inv, mul_inv, inv_neg, inv_inv]
  ring

end OMA.IdyllizeRot101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1.H2 := by
  classical
  intro V A p k bounded hA F hF hpw hinj
  let σ : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]
  let τ : Fin 6 → Fin 6 := ![2, 0, 1, 5, 3, 4]
  let φ : (Fin 6 → V) → (Fin 6 → V) := fun f => f ∘ σ
  have hφ : Function.Injective φ := by
    intro f g h
    funext i
    have := congrArg (fun u : Fin 6 → V => u (τ i)) h
    fin_cases i <;> exact this
  have hcr : ∀ f : Fin 6 → V,
      ((p (φ f 4)-p (φ f 2))/(p (φ f 4)-p (φ f 0))) * ((p (φ f 5)-p (φ f 0))/(p (φ f 1)-p (φ f 5))) /
          ((p (φ f 2)-p (φ f 3))/(p (φ f 1)-p (φ f 3))) =
        ((p (f 4)-p (f 2))/(p (f 4)-p (f 0))) * ((p (f 5)-p (f 0))/(p (f 1)-p (f 5))) /
          ((p (f 2)-p (f 3))/(p (f 1)-p (f 3))) := by
    intro f
    exact OMA.IdyllizeRot101.cr _ _ _ _ _ _
  rw [← Finset.card_image_of_injective F hφ]
  apply hA
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨h1, h2, h3, d1, d2, d3⟩ := hF f hf
    refine ⟨Finset.mem_map.2 ⟨(f 3, f 1, f 2), h3, rfl⟩, Finset.mem_map.2 ⟨(f 0, f 1, f 5), h1, rfl⟩,
      Finset.mem_map.2 ⟨(f 0, f 4, f 2), h2, rfl⟩, d2, d3, d1⟩
  · intro g hg g' hg' hne i j
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hg hg'
    obtain ⟨f, hf, rfl⟩ := hg
    obtain ⟨f', hf', rfl⟩ := hg'
    have : f ≠ f' := fun h => hne (h ▸ rfl)
    exact hpw hf hf' this (σ i) (σ j)
  · intro g hg g' hg' heq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hg hg'
    obtain ⟨f, hf, rfl⟩ := hg
    obtain ⟨f', hf', rfl⟩ := hg'
    have h := heq
    simp only at h
    rw [hcr f, hcr f'] at h
    rw [hinj hf hf' h]
