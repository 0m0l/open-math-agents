import OMAStatements.S_arxiv_1810_12693

private def matUnop {D : Type*} [Ring D] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) : Matrix (Fin m) (Fin m) D :=
  A.transpose.map MulOpposite.unop

private def matOp {D : Type*} [Ring D] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) D) : Matrix (Fin m) (Fin m) Dᵐᵒᵖ :=
  A.transpose.map MulOpposite.op

private lemma matUnop_one {D : Type*} [Ring D] {m : ℕ} :
    matUnop (1 : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matUnop, Matrix.one_apply, h]

private lemma matOp_one {D : Type*} [Ring D] {m : ℕ} :
    matOp (1 : Matrix (Fin m) (Fin m) D) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matOp, Matrix.one_apply, h]

private lemma matUnop_mul {D : Type*} [Ring D] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) :
    matUnop (A * B) = matUnop B * matUnop A := by
  ext i j
  simp [matUnop, Matrix.mul_apply, MulOpposite.unop_mul]

private lemma matOp_mul {D : Type*} [Ring D] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) D) :
    matOp (A * B) = matOp B * matOp A := by
  ext i j
  simp [matOp, Matrix.mul_apply, MulOpposite.op_mul]

private lemma matOp_matUnop {D : Type*} [Ring D] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) : matOp (matUnop A) = A := by
  ext i j
  simp [matOp, matUnop]

private lemma matUnop_matOp {D : Type*} [Ring D] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) D) : matUnop (matOp A) = A := by
  ext i j
  simp [matOp, matUnop]

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12693.main := by
  intro D _ m
  refine ⟨{
    toFun := fun g =>
      { val := matUnop (↑(g⁻¹) : Matrix (Fin m) (Fin m) Dᵐᵒᵖ)
        inv := matUnop (↑g : Matrix (Fin m) (Fin m) Dᵐᵒᵖ)
        val_inv := by rw [← matUnop_mul, Units.mul_inv, matUnop_one]
        inv_val := by rw [← matUnop_mul, Units.inv_mul, matUnop_one] }
    invFun := fun h =>
      { val := matOp (↑(h⁻¹) : Matrix (Fin m) (Fin m) D)
        inv := matOp (↑h : Matrix (Fin m) (Fin m) D)
        val_inv := by rw [← matOp_mul, Units.mul_inv, matOp_one]
        inv_val := by rw [← matOp_mul, Units.inv_mul, matOp_one] }
    left_inv := fun g => by
      ext i j
      change (matOp (matUnop (↑g : Matrix (Fin m) (Fin m) Dᵐᵒᵖ))) i j = _
      rw [matOp_matUnop]
    right_inv := fun h => by
      ext i j
      change (matUnop (matOp (↑h : Matrix (Fin m) (Fin m) D))) i j = _
      rw [matUnop_matOp]
    map_mul' := fun g₁ g₂ => by
      ext i j
      change (matUnop (↑((g₁ * g₂)⁻¹) : Matrix (Fin m) (Fin m) Dᵐᵒᵖ)) i j =
        (matUnop (↑(g₁⁻¹) : Matrix (Fin m) (Fin m) Dᵐᵒᵖ) *
         matUnop (↑(g₂⁻¹) : Matrix (Fin m) (Fin m) Dᵐᵒᵖ)) i j
      rw [mul_inv_rev, Units.val_mul, matUnop_mul]
  }, fun g => rfl⟩
