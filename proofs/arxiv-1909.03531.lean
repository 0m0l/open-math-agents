import OMAStatements.S_arxiv_1909_03531

open Matrix Polynomial OMA.S_arxiv_1909_03531
open scoped BigOperators

private theorem derivative_det_columns {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R[X]) :
    derivative M.det = ∑ j, (M.updateCol j (fun i => derivative (M i j))).det := by
  classical
  conv_lhs => rw [Matrix.det_apply']
  simp_rw [Polynomial.derivative_sum, Polynomial.derivative_intCast_mul,
    Polynomial.derivative_prod_finset, Finset.mul_sum]
  simp_rw [Matrix.det_apply']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Matrix.updateCol_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => (Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)).symm

private theorem derivative_det_eval_columns {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R[X]) :
    (derivative M.det).eval 0 =
      ∑ j, ((M.map (fun p => p.eval 0)).updateCol j (fun i => (derivative (M i j)).eval 0)).det := by
  change (evalRingHom 0) (derivative M.det) = _
  rw [derivative_det_columns, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.map_updateCol (fun p : R[X] => p.eval 0))

private theorem det_updateCol_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (B : Matrix ι ι R) (j : ι) : (B.updateCol j 0).det = 0 := by
  simpa using Matrix.det_updateCol_smul B j (0 : R) (0 : ι → R)

private theorem derivative_hook {R : Type*} [CommRing R] {n : ℕ} (a : Fin n)
    (x θ : Fin n → R) :
    let M := hookMatrix (fun i => C (x i) + X) (fun i => C (θ i)) a.val
    (derivative M.det).eval 0 =
      if a.val + 1 < n then ((a.val + 1 : ℕ) : R) * (hookMatrix x θ (a.val + 1)).det else 0 := by
  classical
  dsimp only
  let M := hookMatrix (fun i => C (x i) + X) (fun i => C (θ i)) a.val
  let B := hookMatrix x θ a.val
  let column (j : Fin n) : Fin n → R := fun i => (derivative (M i j)).eval 0
  change (derivative M.det).eval 0 = _
  have hB : M.map (fun p => p.eval 0) = B := by
    ext i j
    by_cases hj : j.val = 0 <;> simp [M, B, hookMatrix, hj]
  rw [derivative_det_eval_columns, hB]
  change (∑ j, (B.updateCol j (column j)).det) = _
  have hcol (j : Fin n) (hj : j.val ≠ 0) : column j =
      (exponent a.val j.val : R) • fun i => x i ^ (exponent a.val j.val - 1) := by
    funext i
    simp [column, M, hookMatrix, hj, Polynomial.derivative_pow]
  have hzero (j : Fin n) (hj : j.val ≠ a.val + 1) : (B.updateCol j (column j)).det = 0 := by
    by_cases hj₀ : j.val = 0
    · have h : column j = 0 := by
        funext i
        simp [column, M, hookMatrix, hj₀]
      rw [h, det_updateCol_zero]
    rw [hcol j hj₀, Matrix.det_updateCol_smul]
    by_cases hj₁ : j.val = 1
    · have ha : 1 ≤ a.val := by omega
      simp [hj₁, exponent, ha]
    let k : Fin n := ⟨j.val - 1, by omega⟩
    have hkj : k ≠ j := by
      intro h
      have := congrArg Fin.val h
      change j.val - 1 = j.val at this
      omega
    have hk₀ : k.val ≠ 0 := by dsimp [k]; omega
    have hexp : exponent a.val k.val = exponent a.val j.val - 1 := by
      simp only [exponent]
      dsimp [k]
      split_ifs <;> omega
    have hcol_eq : (fun i => x i ^ (exponent a.val j.val - 1)) = fun i => B i k := by
      funext i
      simp [B, hookMatrix, hk₀, hexp]
    rw [hcol_eq, Matrix.det_updateCol_eq_zero hkj, mul_zero]
  split_ifs with ha
  · let j : Fin n := ⟨a.val + 1, ha⟩
    rw [Finset.sum_eq_single j]
    · have hj₀ : j.val ≠ 0 := by dsimp [j]; omega
      have hexp : exponent a.val j.val = a.val + 1 := by
        simp [exponent, j]
      have hmatrix : B.updateCol j (fun i => x i ^ a.val) = hookMatrix x θ (a.val + 1) := by
        ext i k
        by_cases hkj : k = j
        · subst k
          rw [Matrix.updateCol_self]
          simp [hookMatrix, exponent, j]
        · have hk : k.val ≠ a.val + 1 := fun h => hkj (Fin.ext h)
          have hsame : exponent a.val k.val = exponent (a.val + 1) k.val := by
            simp only [exponent]
            split_ifs <;> omega
          rw [Matrix.updateCol_ne hkj]
          simp [B, hookMatrix, hsame]
      rw [hcol j hj₀, Matrix.det_updateCol_smul, hexp, Nat.add_sub_cancel, hmatrix]
    · intro k _ hkj
      exact hzero k (fun h => hkj (Fin.ext h))
    · simp
  · exact Finset.sum_eq_zero (fun j _ => hzero j (by omega))

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_03531.main := by
  intro n a x θ
  exact derivative_hook a x θ
