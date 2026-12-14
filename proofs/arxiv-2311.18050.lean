import OMAStatements.S_arxiv_2311_18050
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _ hpos S hne γ hγ
  obtain ⟨x0, hx0⟩ := hne
  have hγ0 : γ ≠ 0 := by
    intro h
    have := hγ x0 hx0
    rw [h, map_zero, LinearMap.zero_apply] at this
    exact zero_ne_one this
  have hB : 0 < B γ γ := hpos γ hγ0
  have hBne : B γ γ ≠ 0 := hB.ne'
  rw [convexHull_vadd, Set.mem_vadd_set]
  have hiff : (∃ y ∈ convexHull ℚ (S : Set N), -(B γ γ)⁻¹ • γ +ᵥ y = 0) ↔
      (B γ γ)⁻¹ • γ ∈ convexHull ℚ (S : Set N) := by
    constructor
    · rintro ⟨y, hy, h⟩
      have : y = (B γ γ)⁻¹ • γ := by
        rw [vadd_eq_add] at h
        rw [neg_smul] at h
        exact (neg_add_eq_zero.1 h).symm
      rw [← this]; exact hy
    · intro h
      exact ⟨_, h, by rw [vadd_eq_add, neg_smul, neg_add_cancel]⟩
  rw [hiff, Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw0, hw1, hws⟩
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg hB.le (hw0 x hx), ?_⟩
    simp only [mul_smul]
    rw [← Finset.smul_sum, hws, smul_smul, mul_inv_cancel₀ hBne, one_smul]
  · rintro ⟨c, hc0, hcs⟩
    have hsum : ∑ x ∈ S, c x = B γ γ := by
      have h1 := congrArg (B γ) hcs
      rw [map_sum] at h1
      simp only [map_smul, smul_eq_mul] at h1
      rw [← h1]
      exact Finset.sum_congr rfl (fun x hx => by rw [hγ x hx, mul_one])
    refine ⟨fun x => (B γ γ)⁻¹ * c x, fun x hx => mul_nonneg (inv_nonneg.2 hB.le) (hc0 x hx), ?_, ?_⟩
    · rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hBne]
    · simp only [mul_smul]
      rw [← Finset.smul_sum, hcs]
