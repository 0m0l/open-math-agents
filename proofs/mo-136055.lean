import OMAStatements.S_mo_136055

open Matrix OMA.S_mo_136055

theorem sm136055_sq (n k : ℕ) : signMatrix n k * signMatrix n k = 1 := by
  rw [signMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; split_ifs <;> norm_num

theorem sm136055_sq' (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    A * signMatrix n k * signMatrix n k = A := by
  rw [Matrix.mul_assoc, sm136055_sq, Matrix.mul_one]

theorem sm136055_entry (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (signMatrix n k * A * signMatrix n k) i j =
      (if (i : ℕ) < k then 1 else -1) * (if (j : ℕ) < k then 1 else -1) * A i j := by
  simp only [signMatrix, mul_diagonal, diagonal_mul]; ring

noncomputable def theta136055 (n k : ℕ) :
    SpecialLinearGroup (Fin n) ℂ ≃* SpecialLinearGroup (Fin n) ℂ where
  toFun g := ⟨signMatrix n k * g * signMatrix n k, by
    rw [det_mul, det_mul, g.2, mul_one, ← det_mul, sm136055_sq, det_one]⟩
  invFun g := ⟨signMatrix n k * g * signMatrix n k, by
    rw [det_mul, det_mul, g.2, mul_one, ← det_mul, sm136055_sq, det_one]⟩
  left_inv g := Subtype.ext (by simp [← Matrix.mul_assoc, sm136055_sq, sm136055_sq'])
  right_inv g := Subtype.ext (by simp [← Matrix.mul_assoc, sm136055_sq, sm136055_sq'])
  map_mul' a b := Subtype.ext (by change _ = _ * _ * _ * (_ * _ * _); simp [← Matrix.mul_assoc, sm136055_sq'])

theorem OMA.solution : type_of% @OMA.S_mo_136055.main := by
  intro n k _ _
  have e (g : SpecialLinearGroup (Fin n) ℂ) (i j) :
      ((theta136055 n k g : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j =
        (if (i : ℕ) < k then 1 else -1) * (if (j : ℕ) < k then 1 else -1) * g i j :=
    sm136055_entry n k _ i j
  have hb : blockH n k ⊆ fixedSubgroup (theta136055 n k) := fun g h => by
    ext i j
    rw [e]
    by_cases hij : ((i : ℕ) < k ↔ (j : ℕ) < k)
    · split_ifs <;> simp_all
    · simp [h i j hij]
  refine ⟨theta136055 n k, fun g => rfl, fun g => ?_, ⟨fun i j => MvPolynomial.C
    ((if (i : ℕ) < k then 1 else -1) * (if (j : ℕ) < k then 1 else -1)) * MvPolynomial.X (i, j),
    fun g i j => by simp [e]⟩, fun g h i j hij => ?_, hb.trans (Subgroup.le_normalizer)⟩
  · ext i j; rw [e, e]; split_ifs <;> ring
  · have := congrArg (fun x : SpecialLinearGroup (Fin n) ℂ => (x : Matrix _ _ ℂ) i j) h
    simp only [e] at this
    split_ifs at this <;> simp_all <;> linear_combination -this / 2
