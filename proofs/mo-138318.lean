import OMAStatements.S_mo_138318
import Mathlib.Tactic.Abel

theorem OMA.solution : type_of% @OMA.S_mo_138318.main := by
  intro A _ _ _ _ x y hx hy T
  have hs : star T = x + -(Complex.I • y) := by
    simp [T, star_smul, hx, hy, Complex.star_def]
  have ex : x = (2 : ℂ)⁻¹ • (T + star T) := by
    have h : T + star T = (2 : ℂ) • x := by
      rw [hs, two_smul]
      unfold T
      abel
    rw [h, inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)]
  have ey : y = (-(Complex.I / 2)) • (T - star T) := by
    have h : T - star T = (2 : ℂ) • (Complex.I • y) := by
      rw [hs, two_smul]
      unfold T
      abel
    rw [h, smul_smul, neg_mul, div_mul_cancel₀ _ two_ne_zero, smul_smul,
      neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨ex, ey, le_antisymm (StarAlgebra.adjoin_le ?_) (StarAlgebra.adjoin_le ?_)⟩
  · let S := StarAlgebra.adjoin ℂ ({T} : Set A)
    have ht : T ∈ S := StarAlgebra.subset_adjoin ℂ {T} (by simp)
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact ex.symm ▸ S.smul_mem (add_mem ht (star_mem ht)) (2 : ℂ)⁻¹
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact ey.symm ▸ S.smul_mem (sub_mem ht (star_mem ht)) (-(Complex.I / 2))
  · let S := StarAlgebra.adjoin ℂ ({x, y} : Set A)
    have h₁ : x ∈ S := StarAlgebra.subset_adjoin ℂ {x, y} (by simp)
    have h₂ : y ∈ S := StarAlgebra.subset_adjoin ℂ {x, y} (by simp)
    exact Set.singleton_subset_iff.mpr (add_mem h₁ (S.smul_mem h₂ Complex.I))
