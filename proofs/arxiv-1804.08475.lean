import OMAStatements.S_arxiv_1804_08475
import Mathlib

theorem YL {H : Type*} [Group H] (u k L L' d : H) :
    u * k * (L * L'⁻¹) * d⁻¹ = 1 ↔ d * L' = u * k * L := by
  rw [mul_inv_eq_one, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  exact eq_comm

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  have hconj : ∀ s t g, l g * (μ s * a t * (μ s)⁻¹) = (μ s * a t * (μ s)⁻¹) * l g := by
    intro s t g
    have hg : l g = μ s * l ((σ s).symm g) * (μ s)⁻¹ := by
      have h := hcompat s ((σ s).symm g)
      rw [MulEquiv.apply_symm_apply] at h
      rw [h]; group
    rw [hg]
    calc μ s * l ((σ s).symm g) * (μ s)⁻¹ * (μ s * a t * (μ s)⁻¹)
        = μ s * (l ((σ s).symm g) * a t) * (μ s)⁻¹ := by group
      _ = μ s * (a t * l ((σ s).symm g)) * (μ s)⁻¹ := by rw [(hcomm t _).eq]
      _ = μ s * a t * (μ s)⁻¹ * (μ s * l ((σ s).symm g) * (μ s)⁻¹) := by group
  have E : ∀ s t, (a s * l (c s) * μ s) * (a t * l (c t) * μ t) =
      a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
    intro s t
    have h1 : μ s * a t = (μ s * a t * (μ s)⁻¹) * μ s := by group
    calc (a s * l (c s) * μ s) * (a t * l (c t) * μ t)
        = a s * l (c s) * (μ s * a t) * l (c t) * μ t := by simp only [mul_assoc]
      _ = a s * l (c s) * ((μ s * a t * (μ s)⁻¹) * μ s) * l (c t) * μ t := by rw [← h1]
      _ = a s * (l (c s) * (μ s * a t * (μ s)⁻¹)) * (μ s * l (c t)) * μ t := by
          simp only [mul_assoc]
      _ = a s * ((μ s * a t * (μ s)⁻¹) * l (c s)) * (l (σ s (c t)) * μ s) * μ t := by
          rw [hconj, hcompat]
      _ = a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
          rw [map_mul l, map_mul μ]; simp only [mul_assoc]
  have hc : ∀ s t, (a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t) * (c (s * t))⁻¹) *
      (a (s * t))⁻¹ = 1) ↔
      a (s * t) * l (c (s * t)) = a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) := by
    intro s t
    rw [map_mul l (c s * σ s (c t)), map_inv]
    exact YL _ _ _ _ _
  constructor
  · rintro ⟨μ₀, hμ₀⟩ s t
    have := map_mul μ₀ s t
    rw [hμ₀, hμ₀, hμ₀, E] at this
    rw [hc]
    exact mul_right_cancel this
  · intro hcond
    refine ⟨MonoidHom.mk' (fun s => a s * l (c s) * μ s) (fun s t => ?_), fun s => rfl⟩
    rw [E, ← (hc s t).1 (hcond s t)]
