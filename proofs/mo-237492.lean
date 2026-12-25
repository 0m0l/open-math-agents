import OMAStatements.S_mo_237492
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237492.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Upper-triangular characterization of preserving span{e_0}
    intro K _ A
    constructor
    · intro h
      obtain ⟨d, hd⟩ := h 1
      have h1 := congrFun hd 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    · intro h10 c
      refine ⟨A 0 0 * c, ?_⟩
      funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
  · -- 2. Split ordinary φ-module End_{F, Fil} = diagonal matrices of dim 2
    intro K _ u w huw F E
    have hmem : ∀ A : Matrix (Fin 2) (Fin 2) K, A ∈ E ↔ A 0 1 = 0 ∧ A 1 0 = 0 := by
      intro A
      constructor
      · rintro ⟨hcomm, h10⟩
        have h01 := congrFun (congrFun hcomm 0) 1
        simp [F, Matrix.mul_apply, Fin.sum_univ_two] at h01
        have hfac : A 0 1 * (w - u) = 0 := by linear_combination h01
        have h01z : A 0 1 = 0 := (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr (Ne.symm huw))
        exact ⟨h01z, h10⟩
      · rintro ⟨h01, h10⟩
        refine ⟨?_, h10⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [F, Matrix.mul_apply, Fin.sum_univ_two, h01, h10] <;> ring
    refine ⟨hmem, ?_⟩
    let e : E ≃ₗ[K] (Fin 2 → K) :=
      { toFun := fun A j ↦ A.1 j j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun f ↦ ⟨Matrix.diagonal f, (hmem _).mpr
          ⟨Matrix.diagonal_apply_ne f (by decide), Matrix.diagonal_apply_ne f (by decide)⟩⟩
        left_inv := fun ⟨A, hA⟩ ↦ by
          obtain ⟨h01, h10⟩ := (hmem A).mp hA
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h01, h10]
        right_inv := fun f ↦ by funext j; simp [Matrix.diagonal] }
    rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  · -- 3. Tilted filtration span{(1, 1)} forces diagonal matrix to be scalar (a = d)
    intro K _ a d D
    constructor
    · rintro ⟨lam, hlam⟩
      have h0 := congrFun hlam 0
      have h1 := congrFun hlam 1
      simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      exact h0.trans h1.symm
    · rintro rfl
      refine ⟨a, ?_⟩
      funext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · -- 4. Closure of End_{F, Fil} under addition and composition
    intro K V _ _ _ F W A B ⟨hAF, hAW⟩ ⟨hBF, hBW⟩
    refine ⟨⟨?_, fun x hx ↦ W.add_mem (hAW x hx) (hBW x hx)⟩,
            ⟨?_, fun x hx ↦ hAW (B x) (hBW x hx)⟩⟩
    · ext x; simp [LinearMap.add_comp, LinearMap.comp_add, LinearMap.ext_iff.mp hAF x,
        LinearMap.ext_iff.mp hBF x]
    · ext x
      change A (B (F x)) = F (A (B x))
      rw [show B (F x) = F (B x) from LinearMap.ext_iff.mp hBF x,
          show A (F (B x)) = F (A (B x)) from LinearMap.ext_iff.mp hAF (B x)]
