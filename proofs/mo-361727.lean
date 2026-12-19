import OMAStatements.S_mo_361727

open OMA.S_mo_361727

theorem OMA.solution : type_of% @OMA.S_mo_361727.main := by
  intro G _ P
  refine ⟨?_, ?_⟩
  · intro g x y
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ((p : G) * x)⁻¹ * y, ?_, by group⟩
      have h2 : ((p : G) * x)⁻¹ * (y * g * y⁻¹) * y
          = ((p : G) * x)⁻¹ * ((p : G) * (x * g * x⁻¹) * (p : G)⁻¹) * y := by
        rw [hp]
      have l : ((p : G) * x)⁻¹ * (y * g * y⁻¹) * y = ((p : G) * x)⁻¹ * y * g := by group
      have r : ((p : G) * x)⁻¹ * ((p : G) * (x * g * x⁻¹) * (p : G)⁻¹) * y
          = g * (((p : G) * x)⁻¹ * y) := by group
      rw [l, r] at h2
      exact h2
    · rintro ⟨p, c, hc, rfl⟩
      refine ⟨p, ?_⟩
      have : c * g * c⁻¹ = g := by rw [hc]; group
      calc (p : G) * (x * g * x⁻¹) * (p : G)⁻¹
          = (p : G) * x * (c * g * c⁻¹) * x⁻¹ * (p : G)⁻¹ := by rw [this]; group
        _ = (p : G) * x * c * g * ((p : G) * x * c)⁻¹ := by group
  · intro Ω ρ
    classical
    refine ⟨fun g => if h : g ∈ P then ρ ⟨g, h⟩ else 1, ?_, ?_⟩
    · intro p
      simp
    · intro p g
      by_cases hg : g ∈ P
      · have hm : (p : G) * g * (p : G)⁻¹ ∈ P :=
          P.mul_mem (P.mul_mem p.2 hg) (P.inv_mem p.2)
        beta_reduce
        rw [dif_pos hm, dif_pos hg, ← map_inv, ← map_mul, ← map_mul]
        congr 1
      · have hm : (p : G) * g * (p : G)⁻¹ ∉ P := by
          intro h
          apply hg
          have : g = ((p : G))⁻¹ * ((p : G) * g * (p : G)⁻¹) * (p : G) := by group
          rw [this]
          exact P.mul_mem (P.mul_mem (P.inv_mem p.2) h) p.2
        beta_reduce
        rw [dif_neg hm, dif_neg hg]
        simp
