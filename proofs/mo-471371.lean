import OMAStatements.S_mo_471371

open OMA.S_mo_471371 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471371.main) := by
  intro h
  have evm {n k : ℕ} (x : Point n) (rows : Fin k → Fin n × Fin 3) (cols : Fin k → Fin 6) :
      MvPolynomial.eval x ((stack (MvPolynomial.X (R := ℂ))).submatrix rows cols).det = ((stack x).submatrix rows cols).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]; apply congrArg Matrix.det; ext i j
    simp only [Matrix.map_apply, Matrix.submatrix_apply]
    generalize rows i = row; generalize cols j = c; obtain ⟨b, r⟩ := row
    fin_cases r <;> fin_cases c <;> simp [stack]
  have mK {n : ℕ} {x : Point n} : x ∈ K n ↔ ∀ rows : Fin 6 ↪ Fin n × Fin 3, ((stack x).submatrix rows id).det = 0 := by
    rw [K, MvPolynomial.zeroLocus_span]; simp [MvPolynomial.aeval_eq_eval, evm]
  let sR : Fin 6 → Fin 3 × Fin 3 := ![(0, 2), (0, 0), (0, 1), (1, 0), (2, 0), (1, 1)]
  let r6 : Fin 6 ↪ Fin 3 × Fin 3 := ⟨sR, by decide⟩
  let r5 (i : Fin 5) := sR i.succ; let c5 : Fin 5 → Fin 6 := (2 : Fin 6).succAbove
  let fM (x : Point 3) : ℂ := ((stack x).submatrix r5 c5).det
  let pA : Point 3 := fun (i, j) => (!![(1 : ℂ), 0, 0, -1, 0, 0, 0, 0; 0, 1, 0, 0, 0, 1, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0]) i j
  let pB : Point 3 := fun (i, j) => (!![(0 : ℂ), 1, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0]) i j
  have mk0 (x : Point 3) (j : Fin 6) (hz : ∀ i, stack x i j = 0) : x ∈ K 3 :=
    mK.2 fun rows => Matrix.det_eq_zero_of_column_eq_zero j fun i => hz (rows i)
  have hAm : pA ∈ K 3 := mk0 pA 2 fun ⟨b, r⟩ => by
    fin_cases b <;> fin_cases r <;> first | rfl | (change (1 : ℂ) + (-1) = 0; simp) | (change (0 : ℂ) + 0 = 0; simp)
  have hBm : pB ∈ K 3 := mk0 pB 0 fun ⟨b, r⟩ => by fin_cases b <;> fin_cases r <;> rfl
  have hAmin : fM pA ≠ 0 := by
    have hd : (stack pA).submatrix r5 c5 = Matrix.diagonal ![1, -1, 1, 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix_apply, r5, c5, sR, stack, pA, Matrix.diagonal, Fin.succAbove]
    rw [show fM pA = ((stack pA).submatrix r5 c5).det from rfl, hd, Matrix.det_diagonal]; simp [Fin.prod_univ_succ]
  have hBs : pB (0, 0) + pB (0, 3) ≠ 0 := by change (0 : ℂ) + 1 ≠ 0; simp
  let U : Set (Point 3) := {x | fM x ≠ 0}; let V : Set (Point 3) := {x | x (0, 0) + x (0, 3) ≠ 0}
  have hU : @IsOpen (Point 3) (zariski 3) U := TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨((stack (MvPolynomial.X (R := ℂ))).submatrix r5 c5).det, by ext x; simp only [U, Set.mem_ofPred_eq, evm, fM]⟩
  have hV : @IsOpen (Point 3) (zariski 3) V := TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨MvPolynomial.X (0, 0) + MvPolynomial.X (0, 3), by ext x; simp [V]⟩
  obtain ⟨x, hx, hxU, hxV⟩ := (h 3 (by decide)).2 U V hU hV ⟨pA, hAm, hAmin⟩ ⟨pB, hBm, hBs⟩
  have hdet := mK.1 hx r6
  rw [Matrix.det_succ_column _ (2 : Fin 6), Fin.sum_univ_succ] at hdet
  have hz (i : Fin 5) : ((stack x).submatrix r6 id) i.succ 2 = 0 := by fin_cases i <;> rfl
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hdet
  change (-1 : ℂ) ^ (0 + 2 : ℕ) * (x (0, 0) + x (0, 3)) * fM x = 0 at hdet
  norm_num at hdet; exact hdet.elim hxV hxU
