import OMAStatements.S_arxiv_1902_06560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_06560.main := by
  intro G K _ _ H _ μ hμH hidx hμ ρ hρμ
  have hmemμ : ∀ g, g ∉ H → g * μ⁻¹ ∈ H := fun g hg => (hidx g).resolve_left hg
  have hρeq : ∀ (x y : G) (hx : x ∈ H) (hy : y ∈ H), x = y → ρ ⟨x, hx⟩ = ρ ⟨y, hy⟩ := by
    rintro x y hx hy rfl
    rfl
  have hρmul : ∀ (x y : G) (hx : x ∈ H) (hy : y ∈ H),
      ρ ⟨x, hx⟩ * ρ ⟨y, hy⟩ = ρ ⟨x * y, H.mul_mem hx hy⟩ := fun x y hx hy =>
    (map_mul ρ ⟨x, hx⟩ ⟨y, hy⟩).symm
  constructor
  · rintro ⟨F, hF⟩
    have hFH : ∀ (x : G) (hx : x ∈ H), F x = ρ ⟨x, hx⟩ := fun x hx => by rw [← hF]; rfl
    refine ⟨F μ, ?_, fun b => ?_⟩
    · rw [← map_pow, hFH _ hμ, hρμ]
    · have hb : ρ b = F b := (hFH b b.2).symm
      rw [hb, ← map_inv, ← map_mul, ← map_mul, hFH]
  · rintro ⟨A, hA2, hA⟩
    classical
    have hAA : A * A = 1 := by rw [← pow_two]; exact hA2
    have hconj : ∀ (x : G) (hx : x ∈ H), A * ρ ⟨x, hx⟩ =
        ρ ⟨μ * x * μ⁻¹, Subgroup.Normal.conj_mem inferInstance _ hx μ⟩ * A := by
      intro x hx
      rw [← hA ⟨x, hx⟩]
      group
    let f : G → K := fun g =>
      if hg : g ∈ H then ρ ⟨g, hg⟩ else ρ ⟨g * μ⁻¹, hmemμ g hg⟩ * A
    refine ⟨MonoidHom.mk' f ?_, ?_⟩
    · intro g h
      by_cases hg : g ∈ H <;> by_cases hh : h ∈ H
      · have hgh : g * h ∈ H := H.mul_mem hg hh
        simp only [f, dif_pos hg, dif_pos hh, dif_pos hgh]
        rw [hρmul]
      · have hgh : g * h ∉ H := fun h' => hh (by
          have := H.mul_mem (H.inv_mem hg) h'
          simpa using this)
        simp only [f, dif_pos hg, dif_neg hh, dif_neg hgh]
        rw [← mul_assoc, hρmul]
        congr 1
        apply hρeq
        group
      · have hgh : g * h ∉ H := fun h' => hg (by
          have := H.mul_mem h' (H.inv_mem hh)
          simpa using this)
        simp only [f, dif_neg hg, dif_pos hh, dif_neg hgh]
        rw [mul_assoc (ρ _) A (ρ _), hconj, ← mul_assoc (ρ _) (ρ _) A, hρmul]
        congr 1
        apply hρeq
        group
      · have h1 := hmemμ g hg
        have h2 := hmemμ h hh
        have h3 : μ * (h * μ⁻¹) * μ⁻¹ ∈ H := Subgroup.Normal.conj_mem inferInstance _ h2 μ
        have hW : g * μ⁻¹ * (μ * (h * μ⁻¹) * μ⁻¹) ∈ H := H.mul_mem h1 h3
        have hgh : g * h ∈ H := by
          have := H.mul_mem hW hμ
          convert this using 1
          group
        simp only [f, dif_neg hg, dif_neg hh, dif_pos hgh]
        rw [mul_assoc (ρ _) A, ← mul_assoc A, hconj, mul_assoc _ A A, hAA, mul_one, hρmul,
          hρeq (g * h) (g * μ⁻¹ * (μ * (h * μ⁻¹) * μ⁻¹) * μ ^ 2) hgh (H.mul_mem hW hμ) (by group),
          ← hρmul _ _ hW hμ, hρμ, mul_one]
    · ext x
      simp [f, MonoidHom.mk'_apply, x.2]
