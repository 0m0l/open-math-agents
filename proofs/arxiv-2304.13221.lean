import OMAStatements.S_arxiv_2304_13221
import Mathlib

namespace OMA.P_arxiv_2304_13221

open Set

theorem union_eq_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ → E →L[ℝ] E) (K : Set E) (δ : ℝ) :
    (⋃ t ∈ Icc 0 δ, M t '' K) = (fun p : ℝ × E => M p.1 p.2) '' (Icc 0 δ ×ˢ K) := by
  ext x
  constructor
  · intro hx
    simp only [mem_iUnion, mem_image] at hx
    obtain ⟨t, ht, u, hu, rfl⟩ := hx
    exact ⟨(t, u), ⟨ht, hu⟩, rfl⟩
  · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    simp only [mem_iUnion, mem_image]
    exact ⟨t, ht, u, hu, rfl⟩

theorem solution_main : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ hC hcont K hK δ _
  obtain ⟨C, hC⟩ := hC
  rw [union_eq_image]
  apply IsCompact.image_of_continuousOn (isCompact_Icc.prod hK)
  apply continuousOn_prod_of_continuousOn_lipschitzOnWith'
    (fun p : ℝ × E => M p.1 p.2) (Real.toNNReal C)
  · intro a ha
    apply LipschitzWith.lipschitzOnWith
    apply (M a).lipschitz.weaken
    have h1 : ‖M a‖ ≤ C := hC a ha.1
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact h1.trans (Real.le_coe_toNNReal C)
  · intro b _
    exact (hcont b).mono (fun t ht => ht.1)

end OMA.P_arxiv_2304_13221

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main :=
  OMA.P_arxiv_2304_13221.solution_main
