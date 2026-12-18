import OMAStatements.S_mo_57042
import Mathlib
open OMA.S_mo_57042

theorem OMA.solution : type_of% @OMA.S_mo_57042.main := by
  intro G S _ _ _ _ _ _ p hp hsur a b _ _ ha hb hQ
  obtain ⟨Q,hQ,hint⟩ := hQ
  have ht := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hd := congrArg Matrix.det ht
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
  have hex : ∃ T : SO, ∀ g, T * p (a g) = p (b g) * T := by
    rcases mul_self_eq_one_iff.mp hd with h|h
    · refine ⟨⟨Q, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hQ,h⟩⟩, fun g => Subtype.ext (hint g)⟩
    · have hn : -Q ∈ Matrix.orthogonalGroup (Fin 15) ℝ := by
        apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
        simpa using ht
      have hnd : (-Q).det = 1 := by norm_num [Matrix.det_neg,h]
      refine ⟨⟨-Q, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hn,hnd⟩⟩, ?_⟩
      intro g
      apply Subtype.ext
      change -Q * _ = _ * -Q
      simp [hint g]
  obtain ⟨T,hT⟩ := hex
  obtain ⟨s, rfl⟩ := hsur T
  refine ⟨s, ?_⟩
  have he : p ∘ (fun g => s * a g * s⁻¹) = p ∘ b := by
    funext g
    change p (s * a g * s⁻¹) = p (b g)
    rw [map_mul, map_mul, map_inv]
    exact mul_inv_eq_iff_eq_mul.mpr (hT g)
  have hh := hp.eq_of_comp_eq (g₁ := fun g => s * a g * s⁻¹) (g₂ := b) (by fun_prop) hb he (1 : G) (by simp)
  exact congrFun hh
