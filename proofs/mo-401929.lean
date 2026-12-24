import OMAStatements.S_mo_401929

-- Same argument as the merged proof.
-- Part 1: expand the shifted Gram matrix; D is a sum of two rank-one matrices, and for u ⊥ e,
-- D u = (Σ x · u) e, so dotting b u = a u + (Σ x · u) e with u gives a = b.
-- Part 2: explicit samples built from (1, 0) and (±3/5, ±4/5); the determinants 896/25 and 320/25
-- of the two Gram matrices differ, so the characteristic polynomials differ.

namespace OMA.MO401929
open Matrix Finset OMA.S_mo_401929

lemma D_eq {T n : ℕ} (x : Fin T → Vec n) (e : Vec n) :
    gram (fun t => x t + e) - gram x =
      vecMulVec ((∑ t, x t) + (T : ℝ) • e) e + vecMulVec e (∑ t, x t) := by
  ext i j
  simp only [OMA.S_mo_401929.gram, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, vecMulVec_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, show (T : ℝ) * e i = ∑ _t : Fin T, e i by simp, add_mul, Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  ring

noncomputable def A6 : Fin 6 → Vec 2 := ![![1, 0], ![1, 0], ![3/5, 4/5], ![3/5, -4/5], ![-3/5, 4/5], ![-3/5, 4/5]]
noncomputable def B6 : Fin 6 → Vec 2 := ![![-3/5, 4/5], ![-3/5, 4/5], ![-3/5, -4/5], ![-3/5, -4/5],
  ![-3/5, -4/5], ![-3/5, -4/5]]
noncomputable def C6 : Fin 6 → Vec 2 := ![![1, 0], ![1, 0], ![3/5, 4/5], ![3/5, 4/5], ![-3/5, -4/5], ![-3/5, -4/5]]
noncomputable def D6 : Fin 6 → Vec 2 := fun _ => ![-3/5, -4/5]

noncomputable def xs : Sample → Vec 2 := fun t => if t.1 = 0 then A6 t.2 else B6 t.2
noncomputable def ys : Sample → Vec 2 := fun t => if t.1 = 0 then C6 t.2 else D6 t.2

end OMA.MO401929

open OMA.MO401929 OMA.S_mo_401929 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_401929.main := by
  refine ⟨?_, ?_⟩
  · intro T n x e
    simp only
    refine ⟨D_eq x e, ?_, fun u hu he a b ha hb => ?_⟩
    · rw [D_eq]; unfold rank; rw [mulVecLin_add]
      exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
        ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          (add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _)))
    · rw [sub_eq_iff_eq_add'.1 (D_eq x e), add_mulVec, add_mulVec, ha, vecMulVec_mulVec, vecMulVec_mulVec,
        dotProduct_comm e u, he] at hb
      have hd := congrArg (fun w => w ⬝ᵥ u) hb
      simp only [MulOpposite.op_zero, zero_smul, zero_add, add_dotProduct, smul_dotProduct,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul] at hd
      rw [dotProduct_comm e u, he, zero_mul, add_zero] at hd
      exact mul_right_cancel₀ (fun h => hu (dotProduct_self_eq_zero.mp h)) hd
  · refine ⟨xs, ys, ?_, ?_, ?_, ?_, ?_, fun h => absurd (?_ : (gram xs).det = (gram ys).det) ?_⟩
    · rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [xs, ys, A6, B6, C6, D6, dotProduct, Fin.sum_univ_succ] <;> norm_num
    on_goal 5 => rw [det_eq_sign_charpoly_coeff, h, ← det_eq_sign_charpoly_coeff]
    on_goal 5 => rw [det_fin_two, det_fin_two]
    all_goals (try (ext i j; fin_cases i <;> fin_cases j)) <;>
      simp [OMA.S_mo_401929.gram, xs, ys, A6, B6, C6, D6, Matrix.sum_apply, vecMulVec_apply,
        Fintype.sum_prod_type, Fin.sum_univ_succ] <;> norm_num
