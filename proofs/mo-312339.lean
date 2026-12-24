import OMAStatements.S_mo_312339
import Mathlib.Tactic.NoncommRing

theorem OMA.solution : type_of% @OMA.S_mo_312339.main := by
  intro B _ σ d c hσ hodd hmul hc hdc hsq
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [hsq, hsq, hsq]
    noncomm_ring
  · intro b
    rw [← hsq, hsq (d b)]
  · intro α hα
    dsimp only
    have heven : σ (c + d α + α * α) = c + d α + α * α := by
      simp only [map_add, map_mul, hc, hodd, hα, map_neg, neg_neg, neg_mul_neg]
    refine ⟨?_, ?_, heven, ?_, ?_⟩
    · intro x
      simp only [map_sub, map_add, map_mul, hodd, hα]
      noncomm_ring
    · intro a b
      rw [hmul, map_mul]
      noncomm_ring
    · rw [heven, map_add, map_add, hdc, hsq, hmul, hα]
      noncomm_ring
    · intro b
      simp only [map_sub, map_add, map_mul, hmul, hsq, hodd, hσ, hα]
      noncomm_ring
