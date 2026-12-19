import OMAStatements.S_mo_312339
import Mathlib.Tactic.NoncommRing

theorem OMA.solution : type_of% @OMA.S_mo_312339.main := by
  intro B _ σ d c hσ hσd hleib hσc hdc hcurv
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [hleib a b, map_add, hleib (d a) b, hleib (σ a) (d b), hσd a, hσ a]
    noncomm_ring
  · intro b
    rw [map_sub, hleib c b, hleib b c, hdc, hσc]
    noncomm_ring
  · intro α hσα
    dsimp only
    have hσc' : σ (c + d α + α * α) = c + d α + α * α := by
      rw [map_add, map_add, map_mul, hσc, hσd α, hσα, map_neg, neg_neg]
      noncomm_ring
    refine ⟨?_, ?_, hσc', ?_, ?_⟩
    · intro x
      rw [map_sub, map_add, map_mul, map_mul, hσd x, hσα, hσ x]
      noncomm_ring
    · intro a b
      rw [hleib a b, map_mul]
      noncomm_ring
    · rw [map_add, map_add, hdc, hcurv α, hleib α α, hσα, hσc']
      noncomm_ring
    · intro b
      have h1 : d (d b + α * b - σ b * α) =
          (c * b - b * c) + (d α * b - α * d b) - (d (σ b) * α + b * d α) := by
        rw [map_sub, map_add, hcurv b, hleib α b, hleib (σ b) α, hσα, hσ b]
        noncomm_ring
      have h2 : σ (d b + α * b - σ b * α) = -d (σ b) - α * σ b + b * α := by
        rw [map_sub, map_add, map_mul, map_mul, hσd b, hσα, hσ b]
        noncomm_ring
      rw [h1, h2]
      noncomm_ring
