import OMAStatements.S_mo_81214
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81214.main := by
  have hM2 : ∀ (K : Type) [Field K], Module.finrank K (Matrix (Fin 2) (Fin 2) K) = 4 := by
    intro K _
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  have hdiag : ∀ (K : Type) [Field K] (u w : K), u ≠ w →
      ∀ M : Matrix (Fin 2) (Fin 2) K,
        M * !![u, 0; 0, w] = !![u, 0; 0, w] * M ↔ M 0 1 = 0 ∧ M 1 0 = 0 := by
    intro K _ u w huw M
    constructor
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      have h10 := congrFun (congrFun h 1) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
      have e1 : M 0 1 * (w - u) = 0 := by linear_combination h01
      have e2 : M 1 0 * (u - w) = 0 := by linear_combination h10
      exact ⟨(mul_eq_zero.mp e1).resolve_right (sub_ne_zero.mpr (Ne.symm huw)),
             (mul_eq_zero.mp e2).resolve_right (sub_ne_zero.mpr huw)⟩
    · rintro ⟨h01, h10⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ S C
    exact (Submodule.finrank_le C).trans_eq (hM2 K)
  · intro K _ u w huw S C
    have hmem : ∀ M : Matrix (Fin 2) (Fin 2) K,
        M ∈ C ↔ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1 := fun M ↦ by
      constructor
      · intro h
        obtain ⟨h01, h10⟩ := (hdiag K u w huw M).mp (h _ (Or.inl rfl))
        have hs := h _ (Or.inr rfl)
        have h00 := congrFun (congrFun hs 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_two, h01] at h00
        exact ⟨h01, h10, h00⟩
      · rintro ⟨h01, h10, hd⟩ A (rfl | rfl)
        · exact (hdiag K u w huw M).mpr ⟨h01, h10⟩
        · ext i j; fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hd]
    let e : C ≃ₗ[K] K :=
      { toFun := fun M ↦ M.1 0 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨c • 1, (hmem _).mpr ⟨by simp, by simp, by simp⟩⟩
        left_inv := fun ⟨M, hM⟩ ↦ by
          obtain ⟨h01, h10, hd⟩ := (hmem M).mp hM
          ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hd]
        right_inv := fun c ↦ by simp }
    rw [e.finrank_eq, Module.finrank_self]
  · intro K _ u w huw S C
    have hmem : ∀ M : Matrix (Fin 2) (Fin 2) K, M ∈ C ↔ M 0 1 = 0 ∧ M 1 0 = 0 := fun M ↦ by
      constructor
      · intro h; exact (hdiag K u w huw M).mp (h _ rfl)
      · intro hd A hA; rw [Set.mem_singleton_iff.mp hA]; exact (hdiag K u w huw M).mpr hd
    let e : C ≃ₗ[K] (Fin 2 → K) :=
      { toFun := fun M j ↦ M.1 j j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ ⟨Matrix.diagonal f, (hmem _).mpr
          ⟨Matrix.diagonal_apply_ne f (by decide), Matrix.diagonal_apply_ne f (by decide)⟩⟩
        left_inv := fun ⟨M, hM⟩ ↦ by
          obtain ⟨h01, h10⟩ := (hmem M).mp hM
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h01, h10]
        right_inv := fun f ↦ by funext j; simp [Matrix.diagonal] }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · intro K _ S hscal C
    have htop : C = ⊤ := by
      ext M; simp only [Submodule.mem_top, iff_true]
      intro A hA
      obtain ⟨c, rfl⟩ := hscal A hA
      simp
    rw [htop, finrank_top, hM2 K]
