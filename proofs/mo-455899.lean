import OMAStatements.S_mo_455899
import Mathlib

namespace OMA.P_mo_455899

open OMA.S_mo_455899

private lemma affineA8_entry_real (i j : Fin 9) :
    (affineA8 i j : ℝ) =
      if i = j then -2
      else if j = i + 1 ∨ i = j + 1 then 1
      else 0 := by
  fin_cases i <;> fin_cases j <;> simp [affineA8]

private lemma affineA8_qf (x : Fin 9 → ℝ) :
    ∑ i : Fin 9, ∑ j : Fin 9, x i * (affineA8 i j : ℝ) * x j =
    -∑ i : Fin 9, (x i - x (i + 1)) ^ 2 := by
  have hrow : ∀ i : Fin 9, ∑ j : Fin 9, x i * (affineA8 i j : ℝ) * x j =
      -2 * x i ^ 2 + x i * x (i + 1) + x i * x (i - 1) := by
    intro i
    have hsplit : ∀ j : Fin 9, x i * (affineA8 i j : ℝ) * x j =
        (if j = i then -2 * x i ^ 2 else 0) +
        (if j = i + 1 then x i * x j else 0) +
        (if j = i - 1 then x i * x j else 0) := by
      intro j
      rw [affineA8_entry_real]
      have hne1 : i ≠ i + 1 := by fin_cases i <;> decide
      have hne2 : i ≠ i - 1 := by fin_cases i <;> decide
      have hne3 : i + 1 ≠ i - 1 := by fin_cases i <;> decide
      have hiff : i = j + 1 ↔ j = i - 1 := by
        constructor <;> (intro h; subst h; simp)
      by_cases h0 : j = i
      · subst h0; simp [hne1, hne2, sq]; ring
      · by_cases h1 : j = i + 1
        · subst h1; simp [h0, hne1, hne3]
        · by_cases h2 : j = i - 1
          · subst h2; simp [h0, h1, hne2, hiff]
          · have h0' : i ≠ j := Ne.symm h0
            simp [h0, h0', h1, h2, hiff]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  simp_rw [hrow, Finset.sum_add_distrib]
  have hshift : ∑ i : Fin 9, x i * x (i - 1) = ∑ i : Fin 9, x (i + 1) * x i := by
    let e : Fin 9 ≃ Fin 9 := Equiv.addRight (1 : Fin 9)
    simpa [e] using (Equiv.sum_comp e (fun i : Fin 9 => x i * x (i - 1))).symm
  have hsq1 : ∑ i : Fin 9, x (i + 1) ^ 2 = ∑ i : Fin 9, x i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 9)) (fun i : Fin 9 => x i ^ 2)
  have hrhs : -∑ i : Fin 9, (x i - x (i + 1)) ^ 2 =
      -∑ i : Fin 9, x i ^ 2 - ∑ i : Fin 9, x (i + 1) ^ 2 + 2 * ∑ i : Fin 9, x i * x (i + 1) := by
    have : ∀ i : Fin 9, (x i - x (i + 1)) ^ 2 = x i ^ 2 + x (i + 1) ^ 2 - 2 * (x i * x (i + 1)) :=
      fun i => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hshift, hrhs, hsq1]
  have hcomm : ∑ i : Fin 9, x (i + 1) * x i = ∑ i : Fin 9, x i * x (i + 1) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hcomm, ← Finset.mul_sum]
  ring

private lemma det_prepend_tridiag_neg {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (h00 : M 0 0 = -2) (h01 : M 0 1 = 1) (h0r : ∀ j : Fin (n + 2), 2 ≤ j.1 → M 0 j = 0)
    (h10 : M 1 0 = 1) (hr0 : ∀ i : Fin (n + 2), 2 ≤ i.1 → M i 0 = 0) :
    M.det = -2 * (M.submatrix Fin.succ Fin.succ).det -
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ x : Fin n, (-1 : ℤ) ^ x.succ.succ.val * M 0 x.succ.succ *
      (M.submatrix Fin.succ x.succ.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [h0r x.succ.succ (by simp)]; ring
  rw [htail, add_zero]
  have h0 : (-1 : ℤ) ^ (0 : Fin (n + 2)).val * M 0 0 *
      (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      -2 * (M.submatrix Fin.succ Fin.succ).det := by
    simp [h00, Fin.succAbove_zero]
  have h1 : (-1 : ℤ) ^ (1 : Fin (n + 2)).val * M 0 1 *
      (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det =
      -(M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    have hval1 : (1 : Fin (n + 2)).val = 1 := Fin.val_one' (n + 2)
    rw [hval1, pow_one, h01, mul_one, neg_one_mul]
    congr 1
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hz : (1 : Fin (n + 2)).succAbove 0 = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, Fin.val_one'])
    have htail2 : ∑ i : Fin n, (-1 : ℤ) ^ i.succ.val *
        (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove) i.succ 0 *
        ((M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).submatrix i.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [Matrix.submatrix_apply, hz, hr0 i.succ.succ (by simp)]; ring
    rw [htail2, add_zero]
    have hsucc_sa : ∀ j : Fin n, (1 : Fin (n + 2)).succAbove j.succ = j.succ.succ := fun j =>
      Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, Fin.val_one'])
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      hz, h10, Fin.succAbove_zero]
    exact congrArg Matrix.det (by ext i j; simp only [Matrix.submatrix_apply, Function.comp_apply, hsucc_sa])
  rw [Fin.succ_zero_eq_one, h0, h1]; ring

private def pathNeg (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    if i = j then -2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

private lemma pathNeg_det (n : ℕ) : (pathNeg n).det = (-1 : ℤ) ^ n * (n + 1 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Matrix.det_fin_zero]
    | 1 => rw [Matrix.det_fin_one]; simp [pathNeg]
    | m + 2 =>
      have hdet := det_prepend_tridiag_neg (pathNeg (m + 2))
        (by dsimp only [pathNeg]; simp)
        (by dsimp only [pathNeg]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this; omega), if_pos (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))])
        (by intro j hj; dsimp only [pathNeg]; rw [if_neg (by intro e; subst e; simp at hj), if_neg (by dsimp; omega)])
        (by dsimp only [pathNeg]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this; omega), if_pos (Or.inr (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))])
        (by intro i hi; dsimp only [pathNeg]; rw [if_neg (by intro e; subst e; simp at hi), if_neg (by dsimp; omega)])
      have hs1 : (pathNeg (m + 2)).submatrix Fin.succ Fin.succ = pathNeg (m + 1) := by
        ext i j; simp only [Matrix.submatrix_apply, pathNeg, Fin.succ_inj, Fin.val_succ]
        by_cases h : i = j
        · subst h; simp
        · rw [if_neg h, if_neg h]; split_ifs <;> omega
      have hs2 : (pathNeg (m + 2)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) = pathNeg m := by
        ext i j; simp only [Matrix.submatrix_apply, Function.comp_apply, pathNeg, Fin.succ_inj, Fin.val_succ]
        by_cases h : i = j
        · subst h; simp
        · rw [if_neg h, if_neg h]; split_ifs <;> omega
      rw [hdet, hs1, hs2, ih (m + 1) (by omega), ih m (by omega)]
      push_cast; ring

end OMA.P_mo_455899

open OMA.P_mo_455899 OMA.S_mo_455899 in
theorem OMA.solution : type_of% @OMA.S_mo_455899.main := by
  refine ⟨⟨by norm_num [SurfaceInvariants], by norm_num [SurfaceInvariants]⟩,
    fun c1sq c2 sig chih ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
    by norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    affineA8_qf, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [affineA8_qf]
    have hnn : 0 ≤ ∑ i : Fin 9, (x i - x (i + 1)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨by linarith, ?_⟩
    constructor
    · intro h0
      have hs0 : ∑ i : Fin 9, (x i - x (i + 1)) ^ 2 = 0 := by linarith
      have hstep : ∀ i : Fin 9, x i = x (i + 1) := fun i =>
        sub_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hs0 i (Finset.mem_univ i)))
      have h1 : x 1 = x 0 := (hstep 0).symm
      have h2 : x 2 = x 0 := (hstep 1).symm.trans h1
      have h3 : x 3 = x 0 := (hstep 2).symm.trans h2
      have h4 : x 4 = x 0 := (hstep 3).symm.trans h3
      have h5 : x 5 = x 0 := (hstep 4).symm.trans h4
      have h6 : x 6 = x 0 := (hstep 5).symm.trans h5
      have h7 : x 7 = x 0 := (hstep 6).symm.trans h6
      have h8 : x 8 = x 0 := (hstep 7).symm.trans h7
      intro i; fin_cases i
      · rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
    · intro hconst
      rw [Finset.sum_eq_zero fun i _ => by rw [hconst i, hconst (i + 1)]; ring, neg_zero]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, affineA8]
  · have heq : negA8 = pathNeg 8 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [heq, pathNeg_det 8]
    norm_num
  · intro y
    let x : Fin 9 → ℝ := fun i => if h : i.1 < 8 then y ⟨i.1, h⟩ else 0
    have hx_cast : ∀ i : Fin 8, x i.castSucc = y i := fun i => by
      simp [x, i.isLt]
    have hx8 : x 8 = 0 := by simp [x]
    have heq : ∑ i : Fin 8, ∑ j : Fin 8, y i * (negA8 i j : ℝ) * y j =
        ∑ i : Fin 9, ∑ j : Fin 9, x i * (affineA8 i j : ℝ) * x j := by
      symm
      rw [Fin.sum_univ_castSucc]
      have hlast : x (Fin.last 8) = 0 := by simp [x]
      simp only [hlast, zero_mul, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl; intro i _
      rw [Fin.sum_univ_castSucc]
      simp only [hx_cast, hlast, mul_zero, add_zero, negA8, Matrix.submatrix_apply]
    rw [heq, affineA8_qf]
    have hnn : 0 ≤ ∑ i : Fin 9, (x i - x (i + 1)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨by linarith, fun h0 => ?_⟩
    have hs0 : ∑ i : Fin 9, (x i - x (i + 1)) ^ 2 = 0 := by linarith
    have hstep : ∀ i : Fin 9, x i = x (i + 1) := fun i =>
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hs0 i (Finset.mem_univ i)))
    have hx7 : x 7 = 0 := (hstep 7).trans hx8
    have hx6 : x 6 = 0 := (hstep 6).trans hx7
    have hx5 : x 5 = 0 := (hstep 5).trans hx6
    have hx4 : x 4 = 0 := (hstep 4).trans hx5
    have hx3 : x 3 = 0 := (hstep 3).trans hx4
    have hx2 : x 2 = 0 := (hstep 2).trans hx3
    have hx1 : x 1 = 0 := (hstep 1).trans hx2
    have hx0 : x 0 = 0 := (hstep 0).trans hx1
    funext i
    rw [← hx_cast i]
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
    · exact hx4
    · exact hx5
    · exact hx6
    · exact hx7
