import OMAStatements.S_arxiv_2510_27142

open OMA.S_arxiv_2510_27142

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27142.main := by
  intro N _ lam μ k u q κ
  have hsinh : ∀ z : ℂˣ, sinhFactor z = -sinhFactor z⁻¹ := by
    intro z
    simp [sinhFactor]
  have hk : -(-k - 1) - 1 = k := by ring
  rw [nekrasov, nekrasov, hk]
  have h1 : (∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u * (boxWeight q κ μ lam box)⁻¹)) =
      (-1 : ℂ) ^ (colorBoxes μ (-k - 1)).card *
        ∏ box ∈ colorBoxes μ (-k - 1), sinhFactor (u⁻¹ * boxWeight q κ μ lam box) := by
    rw [← Finset.prod_neg]
    refine Finset.prod_congr rfl fun box _ => ?_
    rw [hsinh, mul_inv, inv_inv]
  have h2 : (∏ box ∈ colorBoxes lam k, sinhFactor (u * boxWeight q κ lam μ box)) =
      (-1 : ℂ) ^ (colorBoxes lam k).card *
        ∏ box ∈ colorBoxes lam k, sinhFactor (u⁻¹ * (boxWeight q κ lam μ box)⁻¹) := by
    rw [← Finset.prod_neg]
    refine Finset.prod_congr rfl fun box _ => ?_
    rw [hsinh, mul_inv]
  rw [h1, h2, pow_add]
  ring
