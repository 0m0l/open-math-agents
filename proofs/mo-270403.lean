import OMAStatements.S_mo_270403
import Mathlib

open OMA.S_mo_270403

theorem OMA.solution : type_of% @OMA.S_mo_270403.main := by
  let j : Torus 2 → Torus 3 := fun t => ![t 0, t 1, 0]
  let L : Coord 2 →L[ℝ] Coord 3 :=
    { toFun := fun x => ![x 0, x 1, 0]
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> simp
      map_smul' := by
        intro a x
        funext i
        fin_cases i <;> simp
      cont := by
        apply continuous_pi
        intro i
        fin_cases i
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_const }
  have hj : Continuous j := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_const
  have hinj : Function.Injective j := by
    intro x y h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have gram : (fun i k : Fin 4 => metric (L (positiveFrame i)) (L (positiveFrame k))) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [metric, L, positiveFrame, Fin.sum_univ_succ, Matrix.one_apply]
  have k : wedgeHalfSquare kahler (fun i => L (positiveFrame i)) = 1 := by
    unfold wedgeHalfSquare
    dsimp only
    rw [show positiveFrame 2 = ![(0,0), (1,0)] from rfl,
        show positiveFrame 3 = ![(0,0), (0,1)] from rfl]
    norm_num [kahler, L, positiveFrame, Fin.sum_univ_succ]
  refine ⟨j, L, hj.isClosedEmbedding hinj,
    (hj.prodMk continuous_const).isClosedEmbedding
      (fun _ _ h => hinj (congrArg Prod.fst h)), ?_, ?_, ?_, ?_⟩
  · intro x y h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
  · intro x
    funext i
    fin_cases i <;> rfl
  · unfold volume
    rw [gram, Matrix.det_one, Real.sqrt_one]
    exact k
  · have hz : ∀ n, metric (0 : Coord n) 0 = 0 := by simp [metric]
    unfold volume cayley
    simp only [hz, add_zero, gram, Matrix.det_one, Real.sqrt_one]
    let M : Matrix (Fin 4) (Fin 4) ℂ := fun i l =>
      let z := Fin.append (L (positiveFrame i)) (0 : Coord 1) l
      Complex.mk z.1 z.2
    have hM : M.det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 3 (fun _ => rfl)
    have hk : kahler (0 : Coord 1) 0 = 0 := by simp [kahler]
    rw [hM, Complex.zero_re, add_zero]
    unfold wedgeHalfSquare at k ⊢
    simp only [hk, add_zero]
    exact k
