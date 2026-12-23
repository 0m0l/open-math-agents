import OMAStatements.S_mo_339031
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_339031

theorem OMA.solution : type_of% @OMA.S_mo_339031.main := by
  intro G _
  have hidem : ∀ x : G, conjOp x x = x := by
    intro x
    simp [conjOp]
  have hbij_op : ∀ x : G, Function.Bijective (conjOp x) := by
    intro x
    refine ⟨?_, ?_⟩
    · intro y₁ y₂ h
      simp only [conjOp] at h
      have h1 : x * y₁ = x * y₂ := mul_right_cancel h
      exact mul_left_cancel h1
    · intro z
      refine ⟨x⁻¹ * z * x, ?_⟩
      simp [conjOp, mul_assoc]
  have hdist : ∀ x y z : G, conjOp x (conjOp y z) = conjOp (conjOp x y) (conjOp x z) := by
    intro x y z
    simp [conjOp, mul_assoc]
  have hbij_braid : Function.Bijective (braidMap (G := G)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      simp only [braidMap, Prod.mk.injEq] at h
      rcases h with ⟨h1, rfl⟩
      exact Prod.ext rfl ((hbij_op x₁).1 h1)
    · rintro ⟨a, b⟩
      refine ⟨(b, b⁻¹ * a * b), ?_⟩
      simp [braidMap, conjOp, mul_assoc]
  have hbraid : ∀ t : G × G × G, sigma1 (sigma2 (sigma1 t)) = sigma2 (sigma1 (sigma2 t)) := by
    rintro ⟨x, y, z⟩
    simp only [sigma1, sigma2, braidMap]
    exact Prod.ext (hdist x y z).symm (Prod.ext rfl rfl)
  exact ⟨hidem, hbij_op, hdist, hbij_braid, hbraid⟩
