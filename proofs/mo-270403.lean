import OMAStatements.S_mo_270403

namespace OMA.P_mo_270403

open OMA.S_mo_270403

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def extend {A : Type} [Zero A] (x : Fin 2 → A) : Fin 3 → A :=
  Fin.append x (0 : Fin 1 → A)

private theorem extend_injective {A : Type} [Zero A] :
    Function.Injective (extend (A := A)) := by
  intro x y h
  funext i
  simpa [extend] using congrFun h (Fin.castAdd 1 i)

private theorem extend_continuous : Continuous (extend (A := AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
  · simpa only [extend, Fin.append_left] using (continuous_apply j)
  · simpa only [extend, Fin.append_right, Pi.zero_apply] using continuous_const

private def lift : Coord 2 →L[ℝ] Coord 3 :=
  ContinuousLinearMap.pi (Fin.append (fun i : Fin 2 => ContinuousLinearMap.proj i)
    (0 : Fin 1 → (Coord 2 →L[ℝ] ℝ × ℝ)))

private theorem lift_apply (x : Coord 2) : lift x = extend x := by
  funext i
  refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
  · simp [lift, extend]
  · simp [lift, extend]

private theorem quotient_lift (x : Coord 2) :
    extend (quotientPoint x) = quotientPoint (lift x) := by
  rw [lift_apply]
  funext i
  refine Fin.addCases (m := 2) (n := 1) (fun j => ?_) (fun j => ?_) i
  · simp [quotientPoint, extend]
  · simp [quotientPoint, extend]
    rfl

private theorem metric_lift (u v : Coord 2) : metric (lift u) (lift v) = metric u v := by
  simp only [lift_apply, metric]
  rw [Fin.sum_univ_add (a := 2) (b := 1)]
  simp [extend]

private theorem kahler_lift (u v : Coord 2) : kahler (lift u) (lift v) = kahler u v := by
  simp only [lift_apply, kahler]
  rw [Fin.sum_univ_add (a := 2) (b := 1)]
  simp [extend]

private theorem metric_frame (i j : Fin 4) :
    metric (positiveFrame i) (positiveFrame j) = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [metric, Fin.sum_univ_succ, positiveFrame, Matrix.one_apply]

private theorem std_volume : volume metric positiveFrame = 1 := by
  unfold volume
  have h : (fun i j => metric (positiveFrame i) (positiveFrame j)) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := funext fun i => funext (metric_frame i)
  rw [h, Matrix.det_one, Real.sqrt_one]

private theorem std_kahler : wedgeHalfSquare kahler positiveFrame = 1 := by
  norm_num [wedgeHalfSquare, kahler, Fin.sum_univ_succ, positiveFrame,
    Matrix.cons_val_two, Matrix.cons_val_three]

private theorem cayley_slice (v : Fin 4 → Coord 3) :
    cayley (fun i => (v i, 0)) = wedgeHalfSquare kahler v := by
  have hdet : Matrix.det (fun j k : Fin 4 =>
      let z := Fin.append (v j) (0 : Coord 1) k
      Complex.mk z.1 z.2) = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (Fin.natAdd 3 (0 : Fin 1))
    intro i
    change (let z := Fin.append (v i) (0 : Coord 1) (Fin.natAdd 3 (0 : Fin 1))
      Complex.mk z.1 z.2) = 0
    simp only [Fin.append_right]
    rfl
  unfold cayley
  rw [hdet]
  simp [wedgeHalfSquare, kahler]

end OMA.P_mo_270403

theorem OMA.solution : type_of% @OMA.S_mo_270403.main := by
  open OMA.S_mo_270403 OMA.P_mo_270403 in
  refine ⟨extend, lift, extend_continuous.isClosedEmbedding extend_injective, ?_, ?_,
    quotient_lift, ?_, ?_⟩
  · apply (extend_continuous.prodMk continuous_const).isClosedEmbedding
    intro x y h
    exact extend_injective (congrArg Prod.fst h)
  · intro x y h
    apply extend_injective
    simpa only [lift_apply] using h
  · simpa only [wedgeHalfSquare, kahler_lift, volume, metric_lift] using std_kahler.trans std_volume.symm
  · rw [cayley_slice]
    have hzero : metric (0 : Coord 1) 0 = 0 := by simp [metric]
    simpa only [wedgeHalfSquare, kahler_lift, volume, metric_lift, hzero, add_zero] using
      std_kahler.trans std_volume.symm
