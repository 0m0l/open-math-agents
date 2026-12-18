import OMAStatements.S_mo_209580

namespace BinomialMatrixProof

open OMA.S_mo_209580

private theorem binomInt_natIndex (n k : ℕ) :
    binomInt n (k : ℤ) = (Nat.choose n k : ℤ) := by
  simp only [binomInt, if_pos (Int.natCast_nonneg k), Int.toNat_natCast]

private theorem binomMat_diag {t : ℕ} (a : Fin t → ℕ) (c : ℕ) (i : Fin t) :
    binomMat a c i i = (Nat.choose (a i + c) (a i) : ℤ) := by
  simp only [binomMat, Matrix.of_apply, Int.sub_add_cancel, binomInt_natIndex]

private theorem det_zero_parameter (t : ℕ) (a : Fin t → ℕ) :
    (binomMat a 0).det = 1 := by
  have htri : (binomMat a 0).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij)
    have hindex : (a i : ℤ) - (i.val : ℤ) + (j.val : ℤ) =
        ((a i + (j.val - i.val) : ℕ) : ℤ) := by
      rw [Int.natCast_add, Int.ofNat_sub (Nat.le_of_lt hlt)]
      omega
    have hchoose : Nat.choose (a i) (a i + (j.val - i.val)) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp only [binomMat, Matrix.of_apply, Nat.add_zero, hindex, binomInt_natIndex,
      hchoose, Int.natCast_zero]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [binomMat_diag, Nat.add_zero, Nat.choose_self, Int.natCast_one,
    Finset.prod_const_one]

private theorem choose_succ_mul_int (n k d : ℕ) (h : n - k = d) :
    (Nat.choose n (k + 1) : ℤ) * (k + 1 : ℤ) =
      (Nat.choose n k : ℤ) * (d : ℤ) := by
  have hNat := Nat.choose_succ_right_eq n k
  rw [h] at hNat
  simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] using
    congrArg (fun x : ℕ => (x : ℤ)) hNat

private theorem det_two_formula (a₁ a₂ c : ℕ) (ha₂ : 1 ≤ a₂) :
    ((a₁ + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a₁, a₂] c).det =
      ((Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ)) *
        ((a₁ + 1 : ℤ) * (c + 1 : ℤ) - (c : ℤ) * (a₂ : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a₂ = k + 1 := ⟨a₂ - 1, by omega⟩
  have h01 : binomMat ![a₁, k + 1] c 0 1 = (Nat.choose (a₁ + c) (a₁ + 1) : ℤ) := by
    change binomInt (a₁ + c) ((a₁ : ℤ) - 0 + 1) = _
    have hindex : (a₁ : ℤ) - 0 + 1 = ((a₁ + 1 : ℕ) : ℤ) := by omega
    rw [hindex, binomInt_natIndex]
  have h10 : binomMat ![a₁, k + 1] c 1 0 = (Nat.choose (k + 1 + c) k : ℤ) := by
    change binomInt (k + 1 + c) (((k + 1 : ℕ) : ℤ) - 1 + 0) = _
    have hindex : ((k + 1 : ℕ) : ℤ) - 1 + 0 = (k : ℤ) := by omega
    rw [hindex, binomInt_natIndex]
  have hfirst := choose_succ_mul_int (a₁ + c) a₁ c (Nat.add_sub_cancel_left a₁ c)
  have hsecond := choose_succ_mul_int (k + 1 + c) k (c + 1) (by omega)
  have hcross := congrArg₂ (fun x y : ℤ => x * y) hfirst hsecond.symm
  simp only [Int.natCast_add, Int.natCast_one] at hcross
  simp only [Matrix.det_fin_two, h01, h10, binomMat_diag, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.natCast_add, Int.natCast_one]
  linear_combination -hcross

theorem main_proof :
    (∀ (t : ℕ) (a : Fin t → ℕ), (binomMat a 0).det = 1) ∧
    (∀ (a₁ a₂ c : ℕ), 1 ≤ a₂ →
      ((a₁ + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a₁, a₂] c).det =
        ((Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ)) *
          ((a₁ + 1 : ℤ) * (c + 1 : ℤ) - (c : ℤ) * (a₂ : ℤ))) ∧
    (∀ (a c : ℕ), 1 ≤ a →
      ((a + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a, a] c).det =
        ((Nat.choose (a + c) a : ℤ) ^ 2) * ((a + c + 1 : ℤ))) := by
  refine ⟨det_zero_parameter, det_two_formula, ?_⟩
  intro a c ha
  rw [det_two_formula a a c ha]
  simp (config := { failIfUnchanged := false }) only [Int.natCast_add, Int.natCast_one] <;> ring

end BinomialMatrixProof

theorem OMA.solution : type_of% @OMA.S_mo_209580.main := BinomialMatrixProof.main_proof
