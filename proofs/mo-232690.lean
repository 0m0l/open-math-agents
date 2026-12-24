import OMAStatements.S_mo_232690
open OMA.S_mo_232690.QGr
open scoped Matrix

private def identModel (m : ℕ) (q : ℝ) : Model m q where
  A := ℂ
  u := 1
  rows := by simp
  cols := by simp
  orth := by
    intro i k
    simp [Matrix.one_apply, eq_comm]
    split <;> simp_all
  row := by
    intro i j l h
    simp only [Matrix.one_apply]
    split_ifs <;> simp_all
  col := by
    intro i k j h
    simp only [Matrix.one_apply]
    split_ifs <;> simp_all
  cross := by intros; exact mul_comm _ _
  rect := by
    intro i k j l h g
    rw [mul_comm, sub_self]
    simp only [Matrix.one_apply]
    split_ifs <;> simp_all; omega

private theorem specializeG (n m : ℕ) (q : ℝ) (p : Param) :
    (total n m q).map (Pi.evalStarAlgHom ℂ (fun _ : Param => Ambient m q) p) =
      fiber n m q p := by
  unfold total fiber
  rw [StarAlgHom.map_adjoin]
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨x, (hx | ⟨ij, rfl⟩), rfl⟩
    · rcases hx with (rfl | hx)
      · exact StarSubalgebra.algebraMap_mem _ _
      · rw [Set.mem_singleton_iff] at hx
        subst x
        exact StarSubalgebra.algebraMap_mem _ _
    · exact StarAlgebra.subset_adjoin ℂ _ ⟨ij, rfl⟩
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨ij, rfl⟩
    exact StarAlgebra.subset_adjoin ℂ _ ⟨_, Or.inr ⟨ij, rfl⟩, rfl⟩

private theorem disjointRows {n m : ℕ} (i k : Fin (rankG n m)) :
    front (n := n) i ≠ back (n := n) k := by
  have hi : i.val < min n (m - n) := i.isLt
  have hk : k.val < min n (m - n) := k.isLt
  simp only [front, back, ne_eq, Fin.mk.injEq]
  omega

private theorem roots (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private theorem unitRows (m : ℕ) (q : ℝ) (i k : Fin m) :
    ∑ j, U m q i j * star (U m q k j) =
      if i = k then 1 else 0 := by
  funext M
  have h := congrArg (fun B : Matrix (Fin m) (Fin m) M.A => B i k) M.rows
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h
  rw [Finset.sum_apply]
  split <;> simp_all [U]

private theorem frameRows (n m : ℕ) (q : ℝ) (p : Param) :
    frame n m q p * (frame n m q p)ᴴ = ((p.c + p.d : ℝ) : ℂ) • 1 := by
  ext i k : 1
  have hf : front (n := n) i = front (n := n) k ↔ i = k := by
    simp [front, Fin.ext_iff]
  have hb : back (n := n) i = back (n := n) k ↔ i = k := by
    have hi : i.val < min n (m - n) := i.isLt
    have hk : k.val < min n (m - n) := k.isLt
    simp only [back, Fin.mk.injEq]
    omega
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, frame, Matrix.add_apply,
    Matrix.smul_apply, Matrix.submatrix_apply, id_eq, star_add, star_smul,
    Complex.star_def, Complex.conj_ofReal, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum, unitRows,
    hf, hb, if_neg (disjointRows i k), if_neg (disjointRows k i).symm,
    Matrix.one_apply]
  split <;> simp [add_smul, add_comm, smul_smul, Real.mul_self_sqrt p.hc, Real.mul_self_sqrt p.hd]

private theorem projective (n : ℕ) (hn : 0 < n) (q : ℝ) (p : Param) :
    fiber n (n+1) q p =
      StarAlgebra.adjoin ℂ (Set.range fun ij : Fin (n+1) × Fin (n+1) =>
        star (z n q p ij.1) * z n q p ij.2) := by
  unfold fiber
  congr 2
  funext ij
  let k : Fin (rankG n (n+1)) := ⟨0, by unfold rankG; omega⟩
  unfold gram
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · rfl
  · intro i _ h
    have hi : i.val < min n (n+1-n) := i.isLt
    have hk : k.val = 0 := rfl
    omega
  · simp

private theorem ortho (m : ℕ) (q : ℝ) (i k : Fin m) :
    ∑ j, wt m q j • (star (U m q i j) * U m q k j) =
      if i = k then algebraMap ℂ (Ambient m q) (wt m q i) else 0 := by
  funext M
  rw [Finset.sum_apply]
  have h := M.orth i k
  split <;> simp_all [U]

private theorem weighted (n m : ℕ) (q : ℝ) (p : Param) :
    ∑ j, wt m q j • gram n m q p j j =
      algebraMap ℂ (Ambient m q) (traceValue n m q p) := by
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.smul_sum, traceValue, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have shift (j : Fin m) (a : ℂ) (x : Ambient m q) :
      wt m q j • a • x = a • wt m q j • x := smul_comm _ _ _
  simp only [frame, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    id_eq, star_add, star_smul, Complex.star_def, Complex.conj_ofReal, add_mul,
    mul_add, smul_mul_assoc, mul_smul_comm, smul_add, shift,
    Finset.sum_add_distrib, ← Finset.smul_sum, ortho,
    if_neg (disjointRows i i), if_neg (disjointRows i i).symm,
    if_true, smul_zero, zero_add, add_zero]
  simp only [Algebra.smul_def, map_add, ← mul_assoc, ← map_mul, roots _ p.hc, roots _ p.hd]

theorem OMA.solution : type_of% @OMA.S_mo_232690.main := by
  intro m q _ _ n hn hm
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨specializeG n m q p, frameRows n m q p, ?_, ?_, weighted n m q p⟩
    · simp [gram]
    · unfold gram
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (frame n m q p), frameRows,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  · let k : Fin (rankG n m) := ⟨0, by unfold rankG; omega⟩
    let a : Fin m := front (n := n) k
    let b : Fin m := back (n := n) k
    let χ : Ambient m q →⋆ₐ[ℂ] ℂ := Pi.evalStarAlgHom ℂ Model.A (identModel m q)
    have ev (i j : Fin m) : χ (U m q i j) = if i = j then 1 else 0 :=
      Matrix.one_apply
    refine ⟨χ, a, b, ?_⟩
    intro p
    have entry (i : Fin (rankG n m)) (j : Fin m) :
        χ (frame n m q p i j) =
          (Real.sqrt p.d : ℂ) * (if front (n := n) i = j then 1 else 0) +
          (Real.sqrt p.c : ℂ) * (if back (n := n) i = j then 1 else 0) := by
      simp only [frame, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
        id_eq, map_add, map_smul, ev, smul_eq_mul]
    have ha (i : Fin (rankG n m)) : front (n := n) i = a ↔ i = k := by
      simp [a, front, Fin.ext_iff]
    have hb (i : Fin (rankG n m)) : back (n := n) i = b ↔ i = k := by
      have hi : i.val < min n (m - n) := i.isLt
      have hk : k.val < min n (m - n) := k.isLt
      simp only [b, back, Fin.mk.injEq]
      omega
    have hab (i : Fin (rankG n m)) : front (n := n) i ≠ b := disjointRows i k
    have hba (i : Fin (rankG n m)) : back (n := n) i ≠ a := (disjointRows k i).symm
    simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul,
      map_star, entry, ha, hb, if_neg (hab _), if_neg (hba _)]
    simp [mul_ite, roots _ p.hc, roots _ p.hd, apply_ite star]
  · intro _ p
    exact projective n hn q p
