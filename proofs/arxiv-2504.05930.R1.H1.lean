import OMAReductions.R_arxiv_2504_05930_R1

/-!
# Proof of Step arxiv-2504.05930.R1.H1

Classifies full-dimensional thick totally equimodular interlaces of sizes `5` (`m = 4`, none)
and `6` (`m = 5`, unique up to equivalence: `M₆`) via the normalized adjugate matrix `W = 4 A⁻¹`,
cofactor descent, `4 × 4` Hadamard orthogonality, and `2`-regular 5-vertex graph classification.

Credit: @josephabickel
-/

namespace Arxiv250405930R1H1

open Matrix

/-! ### Section 1: Basic `±1` algebra, `IsEquivalent`, and `det` divisibility -/

private lemma pm1_abs {x : ℤ} (hx : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases hx with rfl | rfl <;> rfl

private lemma pm1_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> rfl

private lemma pm1_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private lemma pm1_ne_zero {x : ℤ} (hx : x = 1 ∨ x = -1) : x ≠ 0 := by
  rcases hx with rfl | rfl <;> decide

private lemma abs_det_submatrix_equiv {r : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (α β : Equiv.Perm (Fin r)) :
    |(K.submatrix α β).det| = |K.det| := by
  have h1 : K.submatrix α β = (K.submatrix id β).submatrix α id := rfl
  rw [h1, Matrix.det_permute, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign α) with hα | hα <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign β) with hβ | hβ <;>
    simp [hα, hβ]

private lemma abs_det_resigned {r : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (u v : Fin r → ℤ) (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ j, v j = 1 ∨ v j = -1) :
    |(Matrix.of fun i j => u i * v j * K i j).det| = |K.det| := by
  have hmat : (Matrix.of fun i j => u i * v j * K i j) =
      Matrix.diagonal u * K * Matrix.diagonal v := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hpu : |∏ i : Fin r, u i| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun i _ => pm1_abs (hu i)
  have hpv : |∏ j : Fin r, v j| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun j _ => pm1_abs (hv j)
  rw [abs_mul, abs_mul, hpu, hpv, one_mul, mul_one]

/-- Every `(m + 1) × (m + 1)` matrix with `±1` entries has determinant divisible by `2 ^ m`. -/
private lemma two_pow_dvd_det_pm1 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hM : ∀ i j, M i j = 1 ∨ M i j = -1) :
    (2 : ℤ) ^ m ∣ M.det := by
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
  have hE_tri : E.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := by
      intro h0; subst h0; exact Fin.not_lt_zero i hij
    simp [E, hne, hj0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    exact Finset.prod_eq_one fun i _ => by simp [E]
  let D : Fin (m + 1) → ℤ := fun i => if i = 0 then 1 else 2
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => if i = 0 then M 0 j else (M i j - M 0 j) / 2
  have hmul : E * M = Matrix.diagonal D * C := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.of_apply, E, D, C]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp
      · intro k _ hk; simp [hk, hk.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_add (0 : Fin (m + 1)) i]
      · simp only [if_neg hi0, if_true, one_mul, neg_one_mul]
        rcases hM i j with h1 | h1 <;> rcases hM 0 j with h2 | h2 <;>
          rw [h1, h2] <;> norm_num
      · exact Ne.symm hi0
      · intro k _ ⟨hk0, hki⟩
        have : i ≠ k := Ne.symm hki
        simp [this, hk0]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hD_prod : ∏ i : Fin (m + 1), D i = (2 : ℤ) ^ m := by
    rw [Fin.prod_univ_succ]
    simp [D]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hE_det, one_mul, Matrix.det_mul, Matrix.det_diagonal, hD_prod] at hdet
  exact ⟨C.det, hdet⟩

private lemma det_borderedCore {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    |(Matrix.of fun i j : Fin (m + 1) =>
      Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i).det| =
      2 ^ m * |B.det| := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if j = 0 then -1 else 0
  have hE_tri : E.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := by
      intro h0; subst h0; exact Fin.not_lt_zero i hij
    simp [E, hne, hj0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    exact Finset.prod_eq_one fun i _ => by simp [E]
  have hEA_col0 : ∀ i : Fin (m + 1), (E * A) i 0 = if i = 0 then 1 else 0 := by
    intro i
    simp only [Matrix.mul_apply, E, A, Matrix.of_apply]
    by_cases hi0 : i = 0
    · subst hi0
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp
      · intro k _ hk; simp [hk, hk.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_add (0 : Fin (m + 1)) i]
      · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
        simp [Fin.succ_ne_zero]
      · exact Ne.symm hi0
      · intro k _ ⟨hk0, hki⟩
        have : i ≠ k := Ne.symm hki
        simp [this, hk0]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hEA_sub : (E * A).submatrix Fin.succ Fin.succ = (-2 : ℤ) • B := by
    ext i' j'
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, E, A,
      Matrix.of_apply]
    rw [Finset.sum_eq_add (0 : Fin (m + 1)) i'.succ]
    · simp only [Fin.succ_ne_zero, if_false, if_true, Fin.cases_zero, Fin.cases_succ]
      ring
    · exact (Fin.succ_ne_zero i').symm
    · intro k _ ⟨hk0, hki⟩
      have : i'.succ ≠ k := Ne.symm hki
      simp [this, hk0]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdetEA : (E * A).det = (-2 : ℤ) ^ m * B.det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hEA_col0 0, if_true]
      have hsub : (E * A).submatrix (0 : Fin (m + 1)).succAbove Fin.succ = (-2 : ℤ) • B := by
        simpa [Fin.succAbove_zero] using hEA_sub
      rw [hsub, Matrix.det_smul, Fintype.card_fin]
    · intro i _ hi0
      simp [hEA_col0 i, hi0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdetA : A.det = (-2 : ℤ) ^ m * B.det := by
    have h : (E * A).det = A.det := by rw [Matrix.det_mul, hE_det, one_mul]
    rw [← h, hdetEA]
  rw [show (Matrix.of fun i j : Fin (m + 1) =>
      Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i) = A from rfl]
  rw [hdetA, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℤ) < 2)]

/-! ### Section 2: Normalized adjugate `W = 4 A⁻¹`, equimodularity, and cofactor descent -/

private lemma abs_adjugate_eq_abs_submatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i j : Fin (n + 1)) :
    |A.adjugate j i| = |(A.submatrix i.succAbove j.succAbove).det| := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one,
      Matrix.submatrix_updateRow_succAbove]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · intro k _ hk
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma rowsLinIndep_of_det_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hdet : A.det ≠ 0) :
    OMA.S_arxiv_2504_05930.RowsLinIndep A := by
  rw [OMA.S_arxiv_2504_05930.RowsLinIndep, Fintype.linearIndependent_iff]
  intro c hc
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hAQ_det : AQ.det ≠ 0 := by
    have h1 : AQ.det = (A.det : ℚ) := by
      simpa [AQ] using ((Int.castRingHom ℚ).map_det A).symm
    rw [h1]
    exact Int.cast_ne_zero.mpr hdet
  have hcA : c ᵥ* AQ = 0 := by
    ext j
    have hj := congrFun hc j
    simpa [AQ, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
  have hmul : (c ᵥ* AQ) ᵥ* AQ.adjugate = 0 := by rw [hcA, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul
  intro i
  have hi := congrFun hmul i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hAQ_det

private lemma rowsLinIndep_submatrix_rows {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : OMA.S_arxiv_2504_05930.RowsLinIndep A) (f : Fin k → Fin m) (hf : f.Injective) :
    OMA.S_arxiv_2504_05930.RowsLinIndep (A.submatrix f id) := by
  exact hA.comp f hf

private lemma exists_norm_adj_W {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hdet : |A.det| = 2 ^ (m + 1))
    (hTE : OMA.S_arxiv_2504_05930.IsTEInterlace A) :
    ∃ W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      A * W = (4 : ℤ) • 1 ∧
      W * A = (4 : ℤ) • 1 ∧
      (∀ j c, |A.adjugate j c| = 2 ^ (m - 1) * |W j c|) ∧
      (∀ c : Fin (m + 1), ∃ k : ℤ, (k = 1 ∨ k = 2) ∧ ∀ j, W j c = 0 ∨ |W j c| = k) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hdet_cases : A.det = 2 ^ (m' + 2) ∨ A.det = -(2 ^ (m' + 2)) := eq_or_eq_neg_of_abs_eq hdet
  let sgn : ℤ := if A.det = 2 ^ (m' + 2) then 1 else -1
  have hsgn_pm : sgn = 1 ∨ sgn = -1 := by
    by_cases h : A.det = 2 ^ (m' + 2) <;> simp [sgn, h]
  have hdet_eq : A.det = sgn * 2 ^ (m' + 2) := by
    rcases hdet_cases with h | h
    · simp [sgn, h]
    · have hne : A.det ≠ 2 ^ (m' + 2) := by
        have hpos : (0 : ℤ) < 2 ^ (m' + 2) := by positivity
        linarith
      simp [sgn, h]
  have hdiv : ∀ j c : Fin (m' + 2), (2 : ℤ) ^ m' ∣ A.adjugate j c := by
    intro j c
    have hd := two_pow_dvd_det_pm1 (A.submatrix c.succAbove j.succAbove)
      (fun r s => hpm (c.succAbove r) (j.succAbove s))
    have habs := abs_adjugate_eq_abs_submatrix A c j
    rw [← dvd_abs, habs, dvd_abs]
    exact hd
  let W : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℤ :=
    Matrix.of fun j c => (sgn * A.adjugate j c) / 2 ^ m'
  have hW_mul : ∀ j c, 2 ^ m' * W j c = sgn * A.adjugate j c := by
    intro j c
    simp only [W, Matrix.of_apply]
    exact Int.mul_ediv_cancel' (dvd_mul_of_dvd_right (hdiv j c) sgn)
  have h2pos : (0 : ℤ) < 2 ^ m' := by positivity
  have hAW : A * W = (4 : ℤ) • 1 := by
    ext r c
    have h1 := congrArg (fun X => X r c) (Matrix.mul_adjugate A)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1 ⊢
    have h2 : 2 ^ m' * ∑ j, A r j * W j c = sgn * ∑ j, A r j * A.adjugate j c := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc 2 ^ m' * (A r j * W j c) = A r j * (2 ^ m' * W j c) := by ring
        _ = A r j * (sgn * A.adjugate j c) := by rw [hW_mul]
        _ = sgn * (A r j * A.adjugate j c) := by ring
    rw [h1, hdet_eq] at h2
    have hsq := pm1_sq hsgn_pm
    have hpow : (2 : ℤ) ^ (m' + 2) = 2 ^ m' * 4 := by ring
    have h3 : 2 ^ m' * ∑ j, A r j * W j c = 2 ^ m' * (4 * if r = c then (1 : ℤ) else 0) := by
      rw [h2, hpow]
      split_ifs <;> nlinarith
    exact mul_left_cancel₀ h2pos.ne' h3
  have hWA : W * A = (4 : ℤ) • 1 := by
    ext r c
    have h1 := congrArg (fun X => X r c) (Matrix.adjugate_mul A)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1 ⊢
    have h2 : 2 ^ m' * ∑ j, W r j * A j c = sgn * ∑ j, A.adjugate r j * A j c := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc 2 ^ m' * (W r j * A j c) = (2 ^ m' * W r j) * A j c := by ring
        _ = (sgn * A.adjugate r j) * A j c := by rw [hW_mul]
        _ = sgn * (A.adjugate r j * A j c) := by ring
    rw [h1, hdet_eq] at h2
    have hsq := pm1_sq hsgn_pm
    have hpow : (2 : ℤ) ^ (m' + 2) = 2 ^ m' * 4 := by ring
    have h3 : 2 ^ m' * ∑ j, W r j * A j c = 2 ^ m' * (4 * if r = c then (1 : ℤ) else 0) := by
      rw [h2, hpow]
      split_ifs <;> nlinarith
    exact mul_left_cancel₀ h2pos.ne' h3
  have hW_adj : ∀ j c, |A.adjugate j c| = 2 ^ m' * |W j c| := by
    intro j c
    have h := congrArg abs (hW_mul j c)
    rw [abs_mul, abs_mul, abs_of_pos h2pos, pm1_abs hsgn_pm, one_mul] at h
    exact h.symm
  have hW_col : ∀ c : Fin (m' + 2), ∃ k : ℤ, (k = 1 ∨ k = 2) ∧ ∀ j, W j c = 0 ∨ |W j c| = k := by
    intro c
    have hlin_c : OMA.S_arxiv_2504_05930.RowsLinIndep (A.submatrix c.succAbove id) :=
      rowsLinIndep_submatrix_rows A hTE.1.2.1 c.succAbove (Fin.succAbove_right_injective)
    have heq_c := hTE.1.2.2 (m' + 1) c.succAbove (Fin.succAbove_right_injective) hlin_c
    have hex_nz : ∃ j₀ : Fin (m' + 2), W j₀ c ≠ 0 := by
      by_contra hall
      push Not at hall
      have hcc := congrArg (fun X => X c c) hAW
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcc
      have hzero : ∑ j, A c j * W j c = 0 := Finset.sum_eq_zero fun j _ => by simp [hall j]
      omega
    rcases hex_nz with ⟨j₀, hj₀⟩
    set k : ℤ := |W j₀ c|
    have hk_pos : 0 < k := abs_pos.mpr hj₀
    have hall_eq : ∀ j : Fin (m' + 2), W j c = 0 ∨ |W j c| = k := by
      intro j
      by_cases hj : W j c = 0
      · exact Or.inl hj
      · right
        have hdet_j : (A.submatrix c.succAbove j.succAbove).det ≠ 0 := by
          intro h0
          have := abs_adjugate_eq_abs_submatrix A c j
          rw [h0, abs_zero, hW_adj] at this
          have : |W j c| = 0 := by nlinarith
          exact hj (abs_eq_zero.mp this)
        have hdet_j0 : (A.submatrix c.succAbove j₀.succAbove).det ≠ 0 := by
          intro h0
          have := abs_adjugate_eq_abs_submatrix A c j₀
          rw [h0, abs_zero, hW_adj] at this
          have : |W j₀ c| = 0 := by nlinarith
          exact hj₀ (abs_eq_zero.mp this)
        have heq_det := heq_c.2 j.succAbove j₀.succAbove
          Fin.succAbove_right_injective Fin.succAbove_right_injective hdet_j hdet_j0
        change |(A.submatrix c.succAbove j.succAbove).det| =
          |(A.submatrix c.succAbove j₀.succAbove).det| at heq_det
        rw [← abs_adjugate_eq_abs_submatrix, ← abs_adjugate_eq_abs_submatrix,
          hW_adj, hW_adj] at heq_det
        exact mul_left_cancel₀ h2pos.ne' heq_det
    have hkdvd : k ∣ 4 := by
      have hcc := congrArg (fun X => X c c) hAW
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcc
      rw [← hcc]
      apply Finset.dvd_sum
      intro j _
      apply dvd_mul_of_dvd_right
      rcases hall_eq j with hj | hj
      · rw [hj]; exact dvd_zero k
      · rw [← dvd_abs, hj]
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 4 := by
      have hle : k ≤ 4 := Int.le_of_dvd (by norm_num) hkdvd
      rcases hkdvd with ⟨q, hq⟩
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rw [h3] at hq; omega
      · exact Or.inr (Or.inr h4)
    rcases hk_cases with hk1 | hk2 | hk4
    · exact ⟨k, Or.inl hk1, hall_eq⟩
    · exact ⟨k, Or.inr hk2, hall_eq⟩
    · exfalso
      -- Find r ≠ c (exists since m' + 2 ≥ 2)
      let r : Fin (m' + 2) := if c = 0 then ⟨1, by omega⟩ else 0
      have hrc : r ≠ c := by
        by_cases hc0 : c = 0
        · subst hc0; simp only [r, if_true]; intro h; have := congrArg Fin.val h; simp at this
        · simp only [r, if_neg hc0]; exact Ne.symm hc0
      have hcc := congrArg (fun X => X c c) hAW
      have hrc_eq := congrArg (fun X => X r c) hAW
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        if_true, if_neg hrc, mul_one, mul_zero] at hcc hrc_eq
      have hdiff : ∑ j, (A c j - A r j) * W j c = 4 := by
        have : ∑ j, (A c j - A r j) * W j c = (∑ j, A c j * W j c) - ∑ j, A r j * W j c := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [this, hcc, hrc_eq, sub_zero]
      have h8dvd : (8 : ℤ) ∣ ∑ j, (A c j - A r j) * W j c := by
        apply Finset.dvd_sum
        intro j _
        have h2d : (2 : ℤ) ∣ (A c j - A r j) := by
          rcases hpm c j with h1 | h1 <;> rcases hpm r j with h2 | h2 <;>
            rw [h1, h2] <;> decide
        have h4d : (4 : ℤ) ∣ W j c := by
          rcases hall_eq j with hj | hj
          · rw [hj]; exact dvd_zero 4
          · rw [← dvd_abs, hj, hk4]
        rcases h2d with ⟨a, ha⟩
        rcases h4d with ⟨b, hb⟩
        exact ⟨a * b, by rw [ha, hb]; ring⟩
      rw [hdiff] at h8dvd
      omega
  exact ⟨W, hAW, hWA, hW_adj, hW_col⟩

/-- Cofactor descent: an `m × m` cofactor of absolute value `2^m` inside an `(m+1) × (m+1)`
thick te-interlace is itself a thick te-interlace of size `m`. -/
private lemma cofactor_descent {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hTE : OMA.S_arxiv_2504_05930.IsTEInterlace A)
    (c j₀ : Fin (m + 1))
    (hdet_sub : |(A.submatrix c.succAbove j₀.succAbove).det| = 2 ^ m) :
    OMA.S_arxiv_2504_05930.IsTEInterlace (A.submatrix c.succAbove j₀.succAbove) := by
  let A' := A.submatrix c.succAbove j₀.succAbove
  have hA'_pm : ∀ i j, A' i j = 1 ∨ A' i j = -1 := fun i j => hpm _ _
  have hA'_zos : OMA.S_arxiv_2504_05930.IsZeroOneSign A' := fun i j => Or.inr (hA'_pm i j)
  have hA'_det_ne : A'.det ≠ 0 := by
    intro h0
    have hpos : (0 : ℤ) < 2 ^ m := by positivity
    rw [h0, abs_zero] at hdet_sub
    linarith
  have hA'_lin : OMA.S_arxiv_2504_05930.RowsLinIndep A' := rowsLinIndep_of_det_ne_zero A' hA'_det_ne
  have hA'_te : OMA.S_arxiv_2504_05930.IsTotallyEquimodular A' := by
    intro k f hf _
    have hcf_inj : (c.succAbove ∘ f).Injective := Fin.succAbove_right_injective.comp hf
    have hlin_big : OMA.S_arxiv_2504_05930.RowsLinIndep (A.submatrix (c.succAbove ∘ f) id) :=
      rowsLinIndep_submatrix_rows A hTE.1.2.1 (c.succAbove ∘ f) hcf_inj
    have heq_big := hTE.1.2.2 k (c.succAbove ∘ f) hcf_inj hlin_big
    refine ⟨rowsLinIndep_submatrix_rows A' hA'_lin f hf, fun g g' hg hg' hdg hdg' => ?_⟩
    exact heq_big.2 (j₀.succAbove ∘ g) (j₀.succAbove ∘ g')
      (Fin.succAbove_right_injective.comp hg) (Fin.succAbove_right_injective.comp hg') hdg hdg'
  have hA'_not_tu : ¬ OMA.S_arxiv_2504_05930.IsTUSet A' := by
    intro htu
    have h1 := htu.2.2 m id id Function.injective_id Function.injective_id
    rw [Matrix.submatrix_id_id] at h1
    rcases h1 with ⟨s, hs⟩
    have habs : |A'.det| ≤ 1 := by rw [← hs]; cases s <;> decide
    have hge2 : (2 : ℤ) ≤ 2 ^ m := by
      have : (2 : ℤ) ^ 1 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
      simpa using this
    linarith
  have hA'_pairs : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ →
      OMA.S_arxiv_2504_05930.IsTELace (A'.submatrix ![i₁, i₂] id) := by
    intro i₁ i₂ hne
    have hinj2 : Function.Injective ![i₁, i₂] := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hne hxy).elim
      · exact (hne hxy.symm).elim
      · rfl
    have hP_lin : OMA.S_arxiv_2504_05930.RowsLinIndep (A'.submatrix ![i₁, i₂] id) :=
      rowsLinIndep_submatrix_rows A' hA'_lin ![i₁, i₂] hinj2
    refine ⟨⟨fun i j => hA'_zos _ _, hP_lin, ?_⟩, ?_, ?_⟩
    · intro k f hf _
      have hcomp_inj : (![i₁, i₂] ∘ f).Injective := hinj2.comp hf
      exact hA'_te k (![i₁, i₂] ∘ f) hcomp_inj
        (rowsLinIndep_submatrix_rows A' hA'_lin (![i₁, i₂] ∘ f) hcomp_inj)
    · intro htu
      by_cases hprop : ∀ j₁ j₂ : Fin m, A' i₁ j₁ * A' i₂ j₂ = A' i₁ j₂ * A' i₂ j₁
      · let j1 : Fin m := ⟨0, by omega⟩
        let s : ℤ := A' i₁ j1 * A' i₂ j1
        have hrow_eq : ∀ j : Fin m, A' i₂ j = s * A' i₁ j := by
          intro j
          have hp := hprop j1 j
          have hsq := pm1_sq (hA'_pm i₁ j1)
          calc A' i₂ j = (A' i₁ j1 * A' i₁ j1) * A' i₂ j := by rw [hsq, one_mul]
            _ = A' i₁ j1 * (A' i₁ j1 * A' i₂ j) := by ring
            _ = A' i₁ j1 * (A' i₁ j * A' i₂ j1) := by rw [hp]
            _ = s * A' i₁ j := by simp only [s]; ring
        rw [OMA.S_arxiv_2504_05930.RowsLinIndep, Fintype.linearIndependent_iff] at hP_lin
        let coeff : Fin 2 → ℚ := ![(s : ℚ), -1]
        have hzero : ∑ x : Fin 2, coeff x • (fun j : Fin m => ((A'.submatrix ![i₁, i₂] id) x j : ℚ)) = 0 := by
          ext j
          simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, coeff]
          have hj := congrArg (Int.cast : ℤ → ℚ) (hrow_eq j)
          push_cast at hj
          linarith
        have h1 := hP_lin coeff hzero 1
        simp [coeff] at h1
      · push Not at hprop
        rcases hprop with ⟨j₁, j₂, hne_prod⟩
        have hdet2 : |((A'.submatrix ![i₁, i₂] id).submatrix id ![j₁, j₂]).det| = 2 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
          rcases hA'_pm i₁ j₁ with h1 | h1 <;> rcases hA'_pm i₂ j₂ with h2 | h2 <;>
            rcases hA'_pm i₁ j₂ with h3 | h3 <;> rcases hA'_pm i₂ j₁ with h4 | h4 <;>
            simp [h1, h2, h3, h4] at hne_prod ⊢
        have hjne : j₁ ≠ j₂ := fun h => hne_prod (by rw [h])
        have hinj_j : Function.Injective ![j₁, j₂] := by
          intro x y hxy
          fin_cases x <;> fin_cases y
          · rfl
          · exact (hjne hxy).elim
          · exact (hjne hxy.symm).elim
          · rfl
        rcases htu.2.2 2 id ![j₁, j₂] Function.injective_id hinj_j with ⟨s, hs⟩
        have habs : |((A'.submatrix ![i₁, i₂] id).submatrix id ![j₁, j₂]).det| ≤ 1 := by
          rw [← hs]; cases s <;> decide
        omega
    · intro k f hf hk0 hk2
      have hk1 : k = 1 := by omega
      subst hk1
      refine ⟨fun i j => hA'_zos _ _,
        rowsLinIndep_submatrix_rows (A'.submatrix ![i₁, i₂] id) hP_lin f hf, ?_⟩
      intro r p q hp _
      by_cases hr0 : r = 0
      · subst hr0; exact ⟨1, by simp⟩
      · by_cases hr1 : r = 1
        · subst hr1
          rw [Matrix.det_fin_one]
          change A' (![i₁, i₂] (f (p 0))) (q 0) ∈ Set.range SignType.cast
          rcases hA'_pm (![i₁, i₂] (f (p 0))) (q 0) with h | h
          · exact ⟨1, by simpa using h.symm⟩
          · exact ⟨-1, by simpa using h.symm⟩
        · exfalso
          have hcard := Fintype.card_le_of_injective p hp
          simp at hcard
          omega
  exact ⟨⟨hA'_zos, hA'_lin, hA'_te⟩, hA'_not_tu, hA'_pairs⟩

/-! ### Section 3: `4 × 4` Hadamard orthogonality via finite `3 × 3` Boolean check -/

private def detBool9 (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : ℤ :=
  let v (b : Bool) : ℤ := if b then 1 else 0
  v b00 * (v b11 * v b22 - v b12 * v b21) -
  v b01 * (v b10 * v b22 - v b12 * v b20) +
  v b02 * (v b10 * v b21 - v b11 * v b20)

private def isHadamardBool9 (b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool) : Bool :=
  let s (b : Bool) : ℤ := if b then -1 else 1
  let a (i j : Fin 4) : ℤ :=
    match i.val, j.val with
    | 0, _ => 1
    | _, 0 => 1
    | 1, 1 => s b00 | 1, 2 => s b01 | 1, 3 => s b02
    | 2, 1 => s b10 | 2, 2 => s b11 | 2, 3 => s b12
    | 3, 1 => s b20 | 3, 2 => s b21 | 3, 3 => s b22
    | _, _ => 1
  (List.finRange 4).all fun i =>
    (List.finRange 4).all fun j =>
      let dot := a i 0 * a j 0 + a i 1 * a j 1 + a i 2 * a j 2 + a i 3 * a j 3
      decide (dot = if i = j then 4 else 0)

private lemma hadamard_bool9_check :
    ∀ b00 b01 b02 b10 b11 b12 b20 b21 b22 : Bool,
      decide (|detBool9 b00 b01 b02 b10 b11 b12 b20 b21 b22| = 2) = true →
      isHadamardBool9 b00 b01 b02 b10 b11 b12 b20 b21 b22 = true := by
  decide

private lemma hadamard_of_pm1_fin4_det16 (A : Matrix (Fin 4) (Fin 4) ℤ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1) (hdet : |A.det| = 16) :
    A * A.transpose = (4 : ℤ) • 1 ∧ A.transpose * A = (4 : ℤ) • 1 := by
  have hrow_orth : ∀ M : Matrix (Fin 4) (Fin 4) ℤ,
      (∀ i j, M i j = 1 ∨ M i j = -1) → |M.det| = 16 → M * M.transpose = (4 : ℤ) • 1 := by
    intro M hMpm hMdet
    let δ : Fin 4 → ℤ := fun j => M 0 j
    let ε : Fin 4 → ℤ := fun i => M i 0 * M 0 0
    have hδ : ∀ j, δ j = 1 ∨ δ j = -1 := fun j => hMpm 0 j
    have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => pm1_mul (hMpm i 0) (hMpm 0 0)
    let N : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => ε i * δ j * M i j
    have hN_det : |N.det| = 16 := by
      rw [abs_det_resigned M ε δ hε hδ, hMdet]
    have hN_row0 : ∀ j, N 0 j = 1 := by
      intro j
      simp only [N, Matrix.of_apply, ε, δ]
      have h00 := pm1_sq (hMpm 0 0)
      have h0j := pm1_sq (hMpm 0 j)
      calc M 0 0 * M 0 0 * M 0 j * M 0 j = (M 0 0 * M 0 0) * (M 0 j * M 0 j) := by ring
        _ = 1 := by rw [h00, h0j, one_mul]
    have hN_col0 : ∀ i, N i 0 = 1 := by
      intro i
      simp only [N, Matrix.of_apply, ε, δ]
      have h00 := pm1_sq (hMpm 0 0)
      have hi0 := pm1_sq (hMpm i 0)
      calc M i 0 * M 0 0 * M 0 0 * M i 0 = (M i 0 * M i 0) * (M 0 0 * M 0 0) := by ring
        _ = 1 := by rw [hi0, h00, one_mul]
    have hNpm : ∀ i j, N i j = 1 ∨ N i j = -1 := fun i j =>
      pm1_mul (pm1_mul (hε i) (hδ j)) (hMpm i j)
    let C : Fin 3 → Fin 3 → Bool := fun i' j' => decide (N i'.succ j'.succ = -1)
    let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i' j' => if C i' j' then 1 else 0
    have hN_eq : N = Matrix.of fun i j : Fin 4 =>
        Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i := by
      ext i j
      refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
      · simp [hN_row0 j]
      · simp [hN_col0 i'.succ]
      · simp only [Matrix.of_apply, Fin.cases_succ, B, C]
        rcases hNpm i'.succ j'.succ with h | h <;> simp [h]
    have hBdet : |B.det| = 2 := by
      have h := det_borderedCore B
      rw [← hN_eq, hN_det] at h
      omega
    have hdetBool : detBool9 (C 0 0) (C 0 1) (C 0 2) (C 1 0) (C 1 1) (C 1 2) (C 2 0) (C 2 1) (C 2 2) = B.det := by
      rw [Matrix.det_fin_three]
      simp only [detBool9, B, Matrix.of_apply]
      ring
    have hok := hadamard_bool9_check (C 0 0) (C 0 1) (C 0 2) (C 1 0) (C 1 1) (C 1 2) (C 2 0) (C 2 1) (C 2 2)
      (by rw [decide_eq_true_eq, hdetBool]; exact hBdet)
    have hN_orth : N * N.transpose = (4 : ℤ) • 1 := by
      have hNval : ∀ i j : Fin 4, N i j =
          match i.val, j.val with
          | 0, _ => 1
          | _, 0 => 1
          | 1, 1 => if C 0 0 then -1 else 1 | 1, 2 => if C 0 1 then -1 else 1 | 1, 3 => if C 0 2 then -1 else 1
          | 2, 1 => if C 1 0 then -1 else 1 | 2, 2 => if C 1 1 then -1 else 1 | 2, 3 => if C 1 2 then -1 else 1
          | 3, 1 => if C 2 0 then -1 else 1 | 3, 2 => if C 2 1 then -1 else 1 | 3, 3 => if C 2 2 then -1 else 1
          | _, _ => 1 := by
        intro i j
        have hN_ij : N i j = Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i := by
          rw [hN_eq]; rfl
        rw [hN_ij]
        refine Fin.cases ?_ (fun i' => Fin.cases ?_ (fun j' => ?_) j) i
        · simp only [Fin.cases_zero, Fin.val_zero]
        · simp only [Fin.cases_succ, Fin.cases_zero, Fin.val_zero, Fin.val_succ]
        · simp only [Fin.cases_succ, Fin.val_succ]
          have hBval : ∀ a b : Fin 3, (1 : ℤ) - 2 * B a b = if C a b then -1 else 1 := by
            intro a b; simp only [B, Matrix.of_apply]; split_ifs <;> norm_num
          rw [hBval]
          fin_cases i' <;> fin_cases j' <;> rfl
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      have h1 := List.all_eq_true.mp hok i (List.mem_finRange i)
      have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
      rw [decide_eq_true_eq] at h2
      rw [Fin.sum_univ_four]
      simp only [hNval]
      exact h2
    ext i j
    have hij := congrArg (fun X => X i j) hN_orth
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, N, Matrix.of_apply] at hij ⊢
    have hfac : (∑ k : Fin 4, ε i * δ k * M i k * (ε j * δ k * M j k)) =
        ε i * ε j * ∑ k : Fin 4, M i k * M j k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hdk := pm1_sq (hδ k)
      calc ε i * δ k * M i k * (ε j * δ k * M j k)
          = ε i * ε j * ((δ k * δ k) * (M i k * M j k)) := by ring
        _ = ε i * ε j * (M i k * M j k) := by rw [hdk, one_mul]
    rw [hfac] at hij
    by_cases h : i = j
    · subst h
      rw [pm1_sq (hε i), one_mul] at hij
      simpa using hij
    · simp only [if_neg h] at hij ⊢
      have hne : ε i * ε j ≠ 0 := mul_ne_zero (pm1_ne_zero (hε i)) (pm1_ne_zero (hε j))
      exact (mul_eq_zero.mp hij).resolve_left hne
  refine ⟨hrow_orth A hpm hdet, ?_⟩
  have hT := hrow_orth A.transpose (fun i j => hpm j i) (by rw [Matrix.det_transpose]; exact hdet)
  simpa [Matrix.transpose_transpose] using hT

/-! ### Section 4: Impossibility of `m = 4` (`5 × 5` thick te-interlace) -/

private lemma det_updateCol_of_hadamard (H : Matrix (Fin 4) (Fin 4) ℤ)
    (hHT : H.transpose * H = (4 : ℤ) • 1) (hdet : |H.det| = 16)
    (t : Fin 4) (x : Fin 4 → ℤ) :
    |(H.updateCol t x).det| = 4 * |(H.transpose *ᵥ x) t| := by
  have hprod : H.transpose * H.updateCol t x = ((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)).updateCol t (H.transpose *ᵥ x) := by
    ext r u
    by_cases hu : u = t
    · subst hu
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · have h1 := congrArg (fun X => X r u) hHT
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.updateCol_ne hu] at h1 ⊢
      exact h1
  have hdet_rhs : (((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)).updateCol t (H.transpose *ᵥ x)).det =
      64 * (H.transpose *ᵥ x) t := by
    rw [Matrix.det_succ_row _ t]
    rw [Finset.sum_eq_single t]
    · simp only [Matrix.updateCol_self, show (t.val + t.val) = 2 * t.val by omega,
        pow_mul, neg_one_sq, one_pow, one_mul]
      have hsub : (((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)).updateCol t (H.transpose *ᵥ x)).submatrix
          t.succAbove t.succAbove = (4 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
        ext a b
        have hne : t.succAbove b ≠ t := Fin.succAbove_ne t b
        simp only [Matrix.submatrix_apply, Matrix.updateCol_ne hne, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.succAbove_right_inj]
      rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
      ring
    · intro k _ hk
      simp only [Matrix.updateCol_ne hk, Matrix.smul_apply, Matrix.one_apply,
        if_neg (Ne.symm hk), smul_eq_mul, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_eq := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_transpose, hdet_rhs] at hdet_eq
  have habs := congrArg abs hdet_eq
  rw [abs_mul, hdet, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 64)] at habs
  omega

private lemma det_updateRow_of_hadamard (H : Matrix (Fin 4) (Fin 4) ℤ)
    (hHT : H * H.transpose = (4 : ℤ) • 1) (hdet : |H.det| = 16)
    (r : Fin 4) (y : Fin 4 → ℤ) :
    |(H.updateRow r y).det| = 4 * |(H *ᵥ y) r| := by
  have h1 := det_updateCol_of_hadamard H.transpose
    (by simpa [Matrix.transpose_transpose] using hHT)
    (by rw [Matrix.det_transpose]; exact hdet) r y
  rw [Matrix.transpose_transpose] at h1
  have htr : (H.updateRow r y).transpose = H.transpose.updateCol r y := by
    ext i j; by_cases hi : j = r <;> simp [hi]
  rw [← Matrix.det_transpose, htr]
  exact h1

private lemma abs_det_submatrix_fin3_of_hadamard (H : Matrix (Fin 4) (Fin 4) ℤ)
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (_hHH : H * H.transpose = (4 : ℤ) • 1) (hdet : |H.det| = 16)
    (r u : Fin 4) :
    |(H.submatrix r.succAbove u.succAbove).det| = 4 := by
  have h1 : H * H.adjugate = H.det • 1 := Matrix.mul_adjugate H
  have h2 : H.transpose * (H * H.adjugate) = H.transpose * (H.det • 1) := by rw [h1]
  have hHT : H.transpose * H = (4 : ℤ) • 1 := (hadamard_of_pm1_fin4_det16 H hpm hdet).2
  rw [← Matrix.mul_assoc, hHT, smul_mul_assoc, one_mul, Matrix.mul_smul, Matrix.mul_one] at h2
  have hent := congrArg (fun X => X u r) h2
  simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at hent
  have habs := congrArg abs hent
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 4), hdet, pm1_abs (hpm r u), mul_one,
    abs_adjugate_eq_abs_submatrix] at habs
  omega

private lemma no_k_eq_two_fin5 (A : Matrix (Fin 5) (Fin 5) ℤ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hdet : |A.det| = 32)
    (hTE : OMA.S_arxiv_2504_05930.IsTEInterlace A)
    (c j₀ : Fin 5) (hsub_det : |A.adjugate j₀ c| = 16) : False := by
  let H : Matrix (Fin 4) (Fin 4) ℤ := A.submatrix c.succAbove j₀.succAbove
  have hH_pm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j => hpm _ _
  have hH_det : |H.det| = 16 := by
    rw [← abs_adjugate_eq_abs_submatrix]; exact hsub_det
  have ⟨hHH, hHTH⟩ := hadamard_of_pm1_fin4_det16 H hH_pm hH_det
  have hlin_c := rowsLinIndep_submatrix_rows A hTE.1.2.1 c.succAbove Fin.succAbove_right_injective
  have heq_c := hTE.1.2.2 4 c.succAbove Fin.succAbove_right_injective hlin_c
  let x : Fin 4 → ℤ := fun r => A (c.succAbove r) j₀
  have hx_pm : ∀ r, x r = 1 ∨ x r = -1 := fun r => hpm _ _
  -- Every nonzero coordinate of H^T *ᵥ x has abs value 4
  have hHTx_val : ∀ t : Fin 4, (H.transpose *ᵥ x) t = 0 ∨ |(H.transpose *ᵥ x) t| = 4 := by
    intro t
    by_cases h0 : (H.transpose *ᵥ x) t = 0
    · exact Or.inl h0
    · right
      let g : Fin 4 → Fin 5 := Function.update j₀.succAbove t j₀
      have hg_inj : g.Injective := by
        intro a b hab
        by_cases ha : a = t <;> by_cases hb : b = t
        · rw [ha, hb]
        · simp [g, ha, hb] at hab
        · simp [g, ha, hb] at hab
        · simp [g, ha, hb] at hab; exact hab
      have hmat : A.submatrix c.succAbove g = H.updateCol t x := by
        ext r u
        by_cases hu : u = t
        · subst hu; simp [g, x]
        · simp [g, hu, H]
      have hdet_u := det_updateCol_of_hadamard H hHTH hH_det t x
      have hdet_ne : (A.submatrix c.succAbove g).det ≠ 0 := by
        rw [hmat]
        intro hdz
        rw [hdz, abs_zero] at hdet_u
        have : |(H.transpose *ᵥ x) t| = 0 := by omega
        exact h0 (abs_eq_zero.mp this)
      have hH_ne : (A.submatrix c.succAbove j₀.succAbove).det ≠ 0 := by
        intro hdz; change H.det = 0 at hdz; rw [hdz, abs_zero] at hH_det; omega
      have heq := heq_c.2 g j₀.succAbove hg_inj Fin.succAbove_right_injective hdet_ne hH_ne
      change |(A.submatrix c.succAbove g).det| = |H.det| at heq
      rw [hmat, hdet_u, hH_det] at heq
      omega
  -- Sum of squares of H^T *ᵥ x equals 16
  have hHTx_sq : ∑ t : Fin 4, ((H.transpose *ᵥ x) t) ^ 2 = 16 := by
    have hdot : (H.transpose *ᵥ x) ⬝ᵥ (H.transpose *ᵥ x) = x ⬝ᵥ (H *ᵥ (H.transpose *ᵥ x)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have h4x : H *ᵥ (H.transpose *ᵥ x) = (4 : ℤ) • x := by
      rw [Matrix.mulVec_mulVec, hHH, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h4x] at hdot
    have h1 : ∑ t : Fin 4, ((H.transpose *ᵥ x) t) ^ 2 = (H.transpose *ᵥ x) ⬝ᵥ (H.transpose *ᵥ x) := by
      simp [dotProduct, sq]
    rw [h1, hdot]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsum4 : ∑ i : Fin 4, x i * (4 * x i) = 4 * ∑ i : Fin 4, x i * x i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum4]
    have hones : ∑ i : Fin 4, x i * x i = 4 := by
      have : ∀ i : Fin 4, x i * x i = 1 := fun i => pm1_sq (hx_pm i)
      simp [this]
    rw [hones]; norm_num
  -- Hence exactly one t₀ has (H^T *ᵥ x) t₀ = ±4 and all others are 0
  have hex_t0 : ∃ t₀ : Fin 4, |(H.transpose *ᵥ x) t₀| = 4 ∧ ∀ t ≠ t₀, (H.transpose *ᵥ x) t = 0 := by
    have hne : ∃ t₀ : Fin 4, (H.transpose *ᵥ x) t₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ t : Fin 4, ((H.transpose *ᵥ x) t) ^ 2 = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [hall t]
      omega
    rcases hne with ⟨t₀, ht₀⟩
    have ht₀_val : |(H.transpose *ᵥ x) t₀| = 4 := (hHTx_val t₀).resolve_left ht₀
    refine ⟨t₀, ht₀_val, fun t ht => ?_⟩
    by_contra htnz
    have ht_val : |(H.transpose *ᵥ x) t| = 4 := (hHTx_val t).resolve_left htnz
    have hsq1 : ((H.transpose *ᵥ x) t₀) ^ 2 = 16 := by rw [← sq_abs, ht₀_val]; norm_num
    have hsq2 : ((H.transpose *ᵥ x) t) ^ 2 = 16 := by rw [← sq_abs, ht_val]; norm_num
    have hge : ((H.transpose *ᵥ x) t₀) ^ 2 + ((H.transpose *ᵥ x) t) ^ 2 ≤
        ∑ u : Fin 4, ((H.transpose *ᵥ x) u) ^ 2 := by
      have hsub : ({t₀, t} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun u _ _ => sq_nonneg ((H.transpose *ᵥ x) u))
      rw [Finset.sum_pair ht.symm] at hle
      exact hle
    omega
  rcases hex_t0 with ⟨t₀, ht₀_abs, ht₀_others⟩
  let s : ℤ := (H.transpose *ᵥ x) t₀ / 4
  have hs_pm : s = 1 ∨ s = -1 := by
    rcases eq_or_eq_neg_of_abs_eq ht₀_abs with h | h <;> simp [s, h]
  have hx_eq_col : ∀ r : Fin 4, x r = s * H r t₀ := by
    have h4x : (4 : ℤ) • x = H *ᵥ (H.transpose *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, hHH, Matrix.smul_mulVec, Matrix.one_mulVec]
    intro r
    have hr := congrFun h4x r
    simp only [Pi.smul_apply, smul_eq_mul] at hr
    rw [Matrix.mulVec, dotProduct] at hr
    rw [Finset.sum_eq_single t₀] at hr
    · have h4s : (H.transpose *ᵥ x) t₀ = 4 * s := by
        rcases eq_or_eq_neg_of_abs_eq ht₀_abs with h | h <;> simp [s, h]
      rw [h4s] at hr
      linarith
    · intro t _ ht; rw [ht₀_others t ht, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  -- Now inspect row c
  let y : Fin 4 → ℤ := fun u => A c (j₀.succAbove u)
  have hy_pm : ∀ u, y u = 1 ∨ y u = -1 := fun u => hpm _ _
  have hy0_eq : A c j₀ = -(s * y t₀) := by
    have hcol_ne : A c j₀ ≠ s * y t₀ := by
      intro heq
      -- Column j₀ = s * Column (j₀.succAbove t₀) in A, contradicting A.det ≠ 0!
      have hcol_all : ∀ i : Fin 5, A i j₀ = s * A i (j₀.succAbove t₀) := by
        intro i
        by_cases hi : i = c
        · subst hi; exact heq
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
          exact hx_eq_col r
      have hdet0 : A.det = 0 := by
        have hlin := rowsLinIndep_of_det_ne_zero A.transpose (by rw [Matrix.det_transpose]; intro h0; rw [h0, abs_zero] at hdet; omega)
        rw [OMA.S_arxiv_2504_05930.RowsLinIndep, Fintype.linearIndependent_iff] at hlin
        let v : Fin 5 → ℚ := fun j => if j = j₀ then 1 else if j = j₀.succAbove t₀ then -(s : ℚ) else 0
        have hne_jj : j₀ ≠ j₀.succAbove t₀ := (Fin.succAbove_ne j₀ t₀).symm
        have hsum0 : ∑ j : Fin 5, v j • (fun i : Fin 5 => (A.transpose j i : ℚ)) = 0 := by
          ext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.transpose_apply]
          rw [Finset.sum_eq_add j₀ (j₀.succAbove t₀)]
          · simp only [v, if_true, if_neg hne_jj.symm, one_mul]
            have hi := congrArg (Int.cast : ℤ → ℚ) (hcol_all i)
            push_cast at hi
            linarith
          · exact hne_jj
          · intro k _ ⟨hk1, hk2⟩; simp [v, hk1, hk2]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h0 := hlin v hsum0 j₀
        simp [v] at h0
      rw [hdet0, abs_zero] at hdet
      omega
    rcases hpm c j₀ with h1 | h1 <;> rcases pm1_mul hs_pm (hy_pm t₀) with h2 | h2 <;>
      rw [h1, h2] at hcol_ne ⊢ <;> first | rfl | exact (hcol_ne rfl).elim
  -- For EVERY r : Fin 4, the 4 rows excluding c.succAbove r have a minor of abs value 8,
  -- forcing |(H *ᵥ y) r| ∈ {0, 2} and |(H *ᵥ y) r - 2 * y t₀ * H r t₀| ∈ {0, 2}.
  have hHy_bounds : ∀ r : Fin 4,
      ((H *ᵥ y) r = 0 ∨ |(H *ᵥ y) r| = 2) ∧
      ((H *ᵥ y) r - 2 * y t₀ * H r t₀ = 0 ∨ |(H *ᵥ y) r - 2 * y t₀ * H r t₀| = 2) := by
    intro r
    let rowIdx : Fin 4 → Fin 5 := Function.update c.succAbove r c
    have hrow_inj : rowIdx.Injective := by
      intro a b hab
      by_cases ha : a = r <;> by_cases hb : b = r
      · rw [ha, hb]
      · simp [rowIdx, ha, hb] at hab
      · simp [rowIdx, ha, hb] at hab
      · simp [rowIdx, ha, hb] at hab; exact hab
    have hlin_r := rowsLinIndep_submatrix_rows A hTE.1.2.1 rowIdx hrow_inj
    have heq_r := hTE.1.2.2 4 rowIdx hrow_inj hlin_r
    -- Pick u ≠ t₀ (exists in Fin 4)
    let u : Fin 4 := if t₀ = 0 then 1 else 0
    have hut₀ : u ≠ t₀ := by
      by_cases h0 : t₀ = 0
      · subst h0; decide
      · simp [u, h0, Ne.symm h0]
    -- Minor deleting col (j₀.succAbove u) has abs det = 8!
    let g_u : Fin 4 → Fin 5 := Function.update j₀.succAbove u j₀
    have hgu_inj : g_u.Injective := by
      intro a b hab
      by_cases ha : a = u <;> by_cases hb : b = u
      · rw [ha, hb]
      · simp [g_u, ha, hb] at hab
      · simp [g_u, ha, hb] at hab
      · simp [g_u, ha, hb] at hab; exact hab
    have hdet_gu : |(A.submatrix rowIdx g_u).det| = 8 := by
      -- Add (-s) * col t₀ to col u: col u becomes 0 everywhere except row r where it is -2*s*y t₀
      let M := A.submatrix rowIdx g_u
      let M' := M.updateCol u (fun i => M i u - s * M i t₀)
      have hM'_det : M'.det = M.det := by
        have hsub : (fun i => M i u - s * M i t₀) = (fun i => M i u) + (-s) • (fun i => M i t₀) := by
          ext i; simp; ring
        have hEq : M' = M.updateCol u ((fun i => M i u) + (-s) • (fun i => M i t₀)) := by
          simp only [M', hsub]
        rw [hEq]
        exact Matrix.det_updateCol_add_smul_self M hut₀ (-s)
      have hM'_colu : ∀ i : Fin 4, M' i u = if i = r then -(2 * s * y t₀) else 0 := by
        intro i
        simp only [M', Matrix.updateCol_self, M, Matrix.submatrix_apply, g_u,
          Function.update_self, Function.update_of_ne hut₀.symm]
        by_cases hi : i = r
        · subst hi
          simp only [rowIdx, Function.update_self, if_true, hy0_eq, y]
          ring
        · simp only [rowIdx, Function.update_of_ne hi, if_neg hi]
          have hx := hx_eq_col i
          simp only [x, H, Matrix.submatrix_apply] at hx
          linarith
      have hM'_sub : M'.submatrix r.succAbove u.succAbove = H.submatrix r.succAbove u.succAbove := by
        ext a b
        have har : r.succAbove a ≠ r := Fin.succAbove_ne r a
        have hbu : u.succAbove b ≠ u := Fin.succAbove_ne u b
        simp [M', Matrix.submatrix_apply, hbu, M, rowIdx, g_u, har, H]
      have hdet_M' : |M'.det| = 8 := by
        rw [Matrix.det_succ_column M' u]
        rw [Finset.sum_eq_single r]
        · rw [hM'_colu r, if_pos rfl, hM'_sub]
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2),
            pm1_abs hs_pm, pm1_abs (hy_pm t₀), mul_one, mul_one,
            abs_det_submatrix_fin3_of_hadamard H hH_pm hHH hH_det r u]
          norm_num
        · intro i _ hir; simp [hM'_colu i, hir]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [← hM'_det]; exact hdet_M'
    have hgu_ne : (A.submatrix rowIdx g_u).det ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hdet_gu; omega
    constructor
    · -- Minor with g = j₀.succAbove is H.updateRow r y
      by_cases h0 : (H *ᵥ y) r = 0
      · exact Or.inl h0
      · right
        have hmat1 : A.submatrix rowIdx j₀.succAbove = H.updateRow r y := by
          ext i j
          by_cases hi : i = r
          · subst hi; simp [rowIdx, y]
          · simp [rowIdx, hi, H]
        have hdet1 := det_updateRow_of_hadamard H hHH hH_det r y
        have hne1 : (A.submatrix rowIdx j₀.succAbove).det ≠ 0 := by
          rw [hmat1]; intro hdz; rw [hdz, abs_zero] at hdet1
          exact h0 (abs_eq_zero.mp (by omega))
        have heq := heq_r.2 j₀.succAbove g_u Fin.succAbove_right_injective hgu_inj hne1 hgu_ne
        change |(A.submatrix rowIdx j₀.succAbove).det| = |(A.submatrix rowIdx g_u).det| at heq
        rw [hmat1, hdet1, hdet_gu] at heq
        omega
    · -- Minor with g = Function.update j₀.succAbove t₀ j₀:
      -- Resigning col t₀ by s turns it into H.updateRow r (Function.update y t₀ (-y t₀))!
      let y' : Fin 4 → ℤ := Function.update y t₀ (-y t₀)
      have hHy'_eq : (H *ᵥ y') r = (H *ᵥ y) r - 2 * y t₀ * H r t₀ := by
        simp only [Matrix.mulVec, dotProduct]
        have hsub : (∑ j : Fin 4, H r j * y' j) - ∑ j : Fin 4, H r j * y j =
            ∑ j : Fin 4, H r j * (y' j - y j) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
        have hsing : ∑ j : Fin 4, H r j * (y' j - y j) = -(2 * y t₀ * H r t₀) := by
          rw [Finset.sum_eq_single t₀]
          · simp only [y', Function.update_self]; ring
          · intro j _ hj; simp [y', hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        linarith
      rw [← hHy'_eq]
      by_cases h0 : (H *ᵥ y') r = 0
      · exact Or.inl h0
      · right
        let g_t0 : Fin 4 → Fin 5 := Function.update j₀.succAbove t₀ j₀
        have hgt0_inj : g_t0.Injective := by
          intro a b hab
          by_cases ha : a = t₀ <;> by_cases hb : b = t₀
          · rw [ha, hb]
          · simp [g_t0, ha, hb] at hab
          · simp [g_t0, ha, hb] at hab
          · simp [g_t0, ha, hb] at hab; exact hab
        have hmat2_abs : |(A.submatrix rowIdx g_t0).det| = |(H.updateRow r y').det| := by
          let v : Fin 4 → ℤ := fun j => if j = t₀ then s else 1
          have hv : ∀ j, v j = 1 ∨ v j = -1 := fun j => by
            by_cases h : j = t₀ <;> simp [v, h, hs_pm]
          have hres : A.submatrix rowIdx g_t0 =
              Matrix.of fun i j => (1 : ℤ) * v j * (H.updateRow r y') i j := by
            ext i j
            simp only [Matrix.submatrix_apply, Matrix.of_apply, one_mul]
            by_cases hi : i = r
            · subst hi
              by_cases hj : j = t₀
              · subst hj
                simp only [rowIdx, g_t0, v, y', Function.update_self, if_true,
                  Matrix.updateRow_self, hy0_eq]
                ring
              · simp [rowIdx, g_t0, v, y', hj, y]
            · by_cases hj : j = t₀
              · subst hj
                simp only [rowIdx, g_t0, v, Function.update_of_ne hi, Function.update_self,
                  if_true, Matrix.updateRow_ne hi]
                exact hx_eq_col i
              · simp [rowIdx, g_t0, v, hi, hj, H]
          rw [hres, abs_det_resigned (H.updateRow r y') (fun _ => 1) v (fun _ => Or.inl rfl) hv]
        have hdet2 := det_updateRow_of_hadamard H hHH hH_det r y'
        have hne2 : (A.submatrix rowIdx g_t0).det ≠ 0 := by
          intro hdz; rw [hdz, abs_zero] at hmat2_abs
          rw [← hmat2_abs] at hdet2
          exact h0 (abs_eq_zero.mp (by omega))
        have heq := heq_r.2 g_t0 g_u hgt0_inj hgu_inj hne2 hgu_ne
        change |(A.submatrix rowIdx g_t0).det| = |(A.submatrix rowIdx g_u).det| at heq
        rw [hmat2_abs, hdet2, hdet_gu] at heq
        omega
  -- Sum of squares of H *ᵥ y is 16, so every |(H *ᵥ y) r| = 2
  have hHy_sq : ∑ r : Fin 4, ((H *ᵥ y) r) ^ 2 = 16 := by
    have hdot : (H *ᵥ y) ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ (H.transpose *ᵥ (H *ᵥ y)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have h4y : H.transpose *ᵥ (H *ᵥ y) = (4 : ℤ) • y := by
      rw [Matrix.mulVec_mulVec, hHTH, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h4y] at hdot
    have h1 : ∑ r : Fin 4, ((H *ᵥ y) r) ^ 2 = (H *ᵥ y) ⬝ᵥ (H *ᵥ y) := by
      simp [dotProduct, sq]
    rw [h1, hdot]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsum4 : ∑ i : Fin 4, y i * (4 * y i) = 4 * ∑ i : Fin 4, y i * y i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum4]
    have hones : ∑ i : Fin 4, y i * y i = 4 := by
      have : ∀ i : Fin 4, y i * y i = 1 := fun i => pm1_sq (hy_pm i)
      simp [this]
    rw [hones]; norm_num
  have hHy_eq2 : ∀ r : Fin 4, |(H *ᵥ y) r| = 2 := by
    intro r
    rcases (hHy_bounds r).1 with h0 | h2
    · exfalso
      have hle4 : ∀ i : Fin 4, ((H *ᵥ y) i) ^ 2 ≤ 4 := by
        intro i
        rcases (hHy_bounds i).1 with hi0 | hi2
        · rw [hi0]; norm_num
        · rw [← sq_abs, hi2]; norm_num
      have hsum_le : ∑ i : Fin 4, ((H *ᵥ y) i) ^ 2 ≤ 12 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), h0, zero_pow (by norm_num), zero_add]
        have h1 := Finset.sum_le_sum (s := Finset.univ.erase r) (fun i _ => hle4 i)
        have hc : (Finset.univ.erase r).card = 3 := by simp
        rw [Finset.sum_const, hc] at h1
        exact le_trans h1 (by decide)
      omega
    · exact h2
  -- Therefore for EVERY r, (H *ᵥ y) r * (y t₀ * H r t₀) = 2!
  have hprod_eq2 : ∀ r : Fin 4, (H *ᵥ y) r * (y t₀ * H r t₀) = 2 := by
    intro r
    have h1 := hHy_eq2 r
    have h2 := (hHy_bounds r).2
    have hassoc : (H *ᵥ y) r - 2 * y t₀ * H r t₀ = (H *ᵥ y) r - 2 * (y t₀ * H r t₀) := by ring
    rw [hassoc] at h2
    have hp := pm1_mul (hy_pm t₀) (hH_pm r t₀)
    rcases eq_or_eq_neg_of_abs_eq h1 with hr | hr <;> rcases hp with hq | hq
    · rw [hr, hq]; norm_num
    · rw [hr, hq] at h2
      rcases h2 with h2 | h2 <;> norm_num at h2
    · rw [hr, hq] at h2
      rcases h2 with h2 | h2 <;> norm_num at h2
    · rw [hr, hq]; norm_num
  -- Sum over r : Fin 4 gives 8, while H^T * (H *ᵥ y) = 4 • y gives 4!
  have hsum8 : ∑ r : Fin 4, (H *ᵥ y) r * (y t₀ * H r t₀) = 8 := by
    simp [hprod_eq2]
  have hsum4 : ∑ r : Fin 4, (H *ᵥ y) r * (y t₀ * H r t₀) = 4 := by
    have h1 : (H.transpose *ᵥ (H *ᵥ y)) t₀ = 4 * y t₀ := by
      have h := congrFun (show H.transpose *ᵥ (H *ᵥ y) = (4 : ℤ) • y by
        rw [Matrix.mulVec_mulVec, hHTH, Matrix.smul_mulVec, Matrix.one_mulVec]) t₀
      simpa using h
    have h2 : ∑ r : Fin 4, (H *ᵥ y) r * (y t₀ * H r t₀) =
        y t₀ * (H.transpose *ᵥ (H *ᵥ y)) t₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [h2, h1]
    have := pm1_sq (hy_pm t₀)
    linarith
  omega

private lemma dot_pm1_fin4_zero_sum_mod4 (u v : Fin 4 → ℤ)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ i, v i = 1 ∨ v i = -1)
    (hus : ∑ i : Fin 4, u i = 0) (hvs : ∑ i : Fin 4, v i = 0) :
    (4 : ℤ) ∣ ∑ i : Fin 4, u i * v i := by
  have hstep : ∀ i : Fin 4, (u i - 1) * (v i - 1) = u i * v i - u i - v i + 1 := by
    intro i; ring
  have hsum : ∑ i : Fin 4, (u i - 1) * (v i - 1) = (∑ i : Fin 4, u i * v i) + 4 := by
    calc ∑ i : Fin 4, (u i - 1) * (v i - 1)
        = ∑ i : Fin 4, (u i * v i - u i - v i + 1) := Finset.sum_congr rfl fun i _ => hstep i
      _ = (∑ i : Fin 4, u i * v i) - (∑ i : Fin 4, u i) - (∑ i : Fin 4, v i) + ∑ _ : Fin 4, (1 : ℤ) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i : Fin 4, u i * v i) + 4 := by rw [hus, hvs]; simp
  have hdvd : (4 : ℤ) ∣ ∑ i : Fin 4, (u i - 1) * (v i - 1) := by
    apply Finset.dvd_sum
    intro i _
    rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> rw [h1, h2] <;> decide
  rw [hsum] at hdvd
  have h4 : (4 : ℤ) ∣ 4 := dvd_refl 4
  have := dvd_sub hdvd h4
  simpa using this

private lemma no_m4 (A : Matrix (Fin 5) (Fin 5) ℤ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hdet : |A.det| = 32)
    (hTE : OMA.S_arxiv_2504_05930.IsTEInterlace A) : False := by
  rcases exists_norm_adj_W (by norm_num : 1 ≤ 4) A hpm hdet hTE with ⟨W, hAW, _, hW_adj, hW_col⟩
  have hW_le1 : ∀ j c : Fin 5, W j c = 0 ∨ |W j c| = 1 := by
    intro j c
    rcases hW_col c with ⟨k, hk1 | hk2, hkall⟩
    · subst hk1; exact hkall j
    · subst hk2
      exfalso
      have hex : ∃ j₀ : Fin 5, W j₀ c ≠ 0 := by
        by_contra hall; push Not at hall
        have hcc := congrArg (fun X => X c c) hAW
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcc
        have : ∑ j, A c j * W j c = 0 := Finset.sum_eq_zero fun j _ => by simp [hall j]
        omega
      rcases hex with ⟨j₀, hj₀⟩
      have h2 : |W j₀ c| = 2 := (hkall j₀).resolve_left hj₀
      have hadj : |A.adjugate j₀ c| = 16 := by
        rw [hW_adj j₀ c, h2]; norm_num
      exact no_k_eq_two_fin5 A hpm hdet hTE c j₀ hadj
  -- For every c : Fin 5, there is a unique zero j = φ c in col c, and W j c = A c j for j ≠ φ c
  have hcol_struct : ∀ c : Fin 5, ∃ j₀ : Fin 5, W j₀ c = 0 ∧ ∀ j ≠ j₀, W j c = A c j := by
    intro c
    have hcc := congrArg (fun X => X c c) hAW
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcc
    -- Pick r ≠ c to prove parity of support
    let r : Fin 5 := if c = 0 then 1 else 0
    have hrc : r ≠ c := by
      by_cases h : c = 0
      · simp [r, h]
      · simp [r, h, Ne.symm h]
    have hrc_eq := congrArg (fun X => X r c) hAW
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hrc, smul_eq_mul, mul_zero] at hrc_eq
    have hex0 : ∃ j₀ : Fin 5, W j₀ c = 0 := by
      by_contra hnz
      push Not at hnz
      have hodd : ¬ (2 : ℤ) ∣ ∑ j : Fin 5, A r j * W j c := by
        have hmod : ∀ j : Fin 5, A r j * W j c ≡ 1 [ZMOD 2] := by
          intro j
          have hw := (hW_le1 j c).resolve_left (hnz j)
          rcases hpm r j with h1 | h1 <;> rcases eq_or_eq_neg_of_abs_eq hw with h2 | h2 <;>
            rw [h1, h2] <;> decide
        have hsum_mod : (∑ j : Fin 5, A r j * W j c) ≡ ∑ _ : Fin 5, (1 : ℤ) [ZMOD 2] :=
          Int.ModEq.sum fun j _ => hmod j
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum_mod
        intro hd
        have : (0 : ℤ) ≡ 5 [ZMOD 2] := (Int.modEq_zero_iff_dvd.mpr hd).symm.trans (by simpa using hsum_mod)
        revert this; decide
      rw [hrc_eq] at hodd
      exact hodd (dvd_zero 2)
    rcases hex0 with ⟨j₀, hj₀⟩
    refine ⟨j₀, hj₀, fun j hj => ?_⟩
    have hterm_le : ∀ k : Fin 5, A c k * W k c ≤ 1 := by
      intro k
      rcases hpm c k with h1 | h1 <;> rcases hW_le1 k c with h2 | h2
      · rw [h1, h2]; norm_num
      · rcases eq_or_eq_neg_of_abs_eq h2 with h2' | h2' <;> rw [h1, h2'] <;> norm_num
      · rw [h1, h2]; norm_num
      · rcases eq_or_eq_neg_of_abs_eq h2 with h2' | h2' <;> rw [h1, h2'] <;> norm_num
    have hsum_er : ∑ k ∈ Finset.univ.erase j₀, A c k * W k c = 4 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, mul_zero, zero_add] at hcc
      exact hcc
    have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    have hj_eq1 : A c j * W j c = 1 := by
      by_contra hne1
      have hj_le0 : A c j * W j c ≤ 0 := by
        have := hterm_le j; omega
      have hrest : ∑ k ∈ (Finset.univ.erase j₀).erase j, A c k * W k c ≤ 3 := by
        have hle := Finset.sum_le_sum (s := (Finset.univ.erase j₀).erase j) (fun k _ => hterm_le k)
        simp only [Finset.sum_const, Finset.card_erase_of_mem hj_mem,
          Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin] at hle
        norm_num at hle
        exact hle
      rw [← Finset.add_sum_erase _ _ hj_mem] at hsum_er
      omega
    have hsq := pm1_sq (hpm c j)
    calc W j c = (A c j * A c j) * W j c := by rw [hsq, one_mul]
      _ = A c j * (A c j * W j c) := by ring
      _ = A c j := by rw [hj_eq1, mul_one]
  -- Hence for all r ≠ c, |(∑ j, A r j * A c j)| = 1, and specifically equals A r j₀ * A c j₀
  have hdot_off : ∀ r c : Fin 5, r ≠ c →
      ∃ j₀ : Fin 5, (∑ j : Fin 5, A r j * A c j) = A r j₀ * A c j₀ := by
    intro r c hrc
    rcases hcol_struct c with ⟨j₀, hj₀, hrest⟩
    refine ⟨j₀, ?_⟩
    have hrc_eq := congrArg (fun X => X r c) hAW
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hrc, smul_eq_mul, mul_zero] at hrc_eq
    have hsum : ∑ j : Fin 5, A r j * W j c = (∑ j : Fin 5, A r j * A c j) - A r j₀ * A c j₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀, mul_zero, zero_add]
      rw [← Finset.add_sum_erase Finset.univ (fun j => A r j * A c j) (Finset.mem_univ j₀)]
      have heq : ∑ j ∈ Finset.univ.erase j₀, A r j * W j c =
          ∑ j ∈ Finset.univ.erase j₀, A r j * A c j :=
        Finset.sum_congr rfl fun j hj => by rw [hrest j (Finset.ne_of_mem_erase hj)]
      rw [heq]; ring
    linarith
  -- Use c = 0 to pick j₀ := φ 0, resign rows and cols so row 0 = 1 and col j₀ = 1
  rcases hcol_struct 0 with ⟨j₀, hj₀_0, hrest_0⟩
  let δ : Fin 5 → ℤ := fun j => A 0 j
  let ε : Fin 5 → ℤ := fun r => A r j₀ * A 0 j₀
  have hδ : ∀ j, δ j = 1 ∨ δ j = -1 := fun j => hpm 0 j
  have hε : ∀ r, ε r = 1 ∨ ε r = -1 := fun r => pm1_mul (hpm r j₀) (hpm 0 j₀)
  let N : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun r j => ε r * δ j * A r j
  have hNpm : ∀ r j, N r j = 1 ∨ N r j = -1 := fun r j =>
    pm1_mul (pm1_mul (hε r) (hδ j)) (hpm r j)
  have hN_row0 : ∀ j, N 0 j = 1 := by
    intro j; simp only [N, Matrix.of_apply, ε, δ]
    have h1 := pm1_sq (hpm 0 j₀); have h2 := pm1_sq (hpm 0 j)
    calc A 0 j₀ * A 0 j₀ * A 0 j * A 0 j = (A 0 j₀ * A 0 j₀) * (A 0 j * A 0 j) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hN_col0 : ∀ r, N r j₀ = 1 := by
    intro r; simp only [N, Matrix.of_apply, ε, δ]
    have h1 := pm1_sq (hpm r j₀); have h2 := pm1_sq (hpm 0 j₀)
    calc A r j₀ * A 0 j₀ * A 0 j₀ * A r j₀ = (A r j₀ * A r j₀) * (A 0 j₀ * A 0 j₀) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  -- On the 4 columns j₀.succAbove, rows 1..4 of N have sum 0
  have hN_sum4 : ∀ r : Fin 4, ∑ k : Fin 4, N r.succ (j₀.succAbove k) = 0 := by
    intro r
    have hrc_eq := congrArg (fun X => X r.succ 0) hAW
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      if_neg (Fin.succ_ne_zero r), smul_eq_mul, mul_zero] at hrc_eq
    have h1 : ∑ j : Fin 5, N r.succ j = 1 := by
      have hfac : ∑ j : Fin 5, N r.succ j = ε r.succ * ∑ j : Fin 5, A r.succ j * A 0 j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        simp only [N, Matrix.of_apply, δ]; ring
      have hdot0 : ∑ j : Fin 5, A r.succ j * A 0 j = A r.succ j₀ * A 0 j₀ := by
        have hs : ∑ j : Fin 5, A r.succ j * W j 0 = (∑ j : Fin 5, A r.succ j * A 0 j) - A r.succ j₀ * A 0 j₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀_0, mul_zero, zero_add]
          rw [← Finset.add_sum_erase Finset.univ (fun j => A r.succ j * A 0 j) (Finset.mem_univ j₀)]
          have heq : ∑ j ∈ Finset.univ.erase j₀, A r.succ j * W j 0 =
              ∑ j ∈ Finset.univ.erase j₀, A r.succ j * A 0 j :=
            Finset.sum_congr rfl fun j hj => by rw [hrest_0 j (Finset.ne_of_mem_erase hj)]
          rw [heq]; ring
        linarith
      rw [hfac, hdot0]
      exact pm1_sq (hε r.succ)
    rw [Fin.sum_univ_succAbove _ j₀, hN_col0] at h1
    linarith
  -- Pairwise dot products of the 4 rows N r.succ on j₀.succAbove are 0!
  have hN_orth4 : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ →
      ∑ k : Fin 4, N r₁.succ (j₀.succAbove k) * N r₂.succ (j₀.succAbove k) = 0 := by
    intro r₁ r₂ hne
    have hne5 : r₁.succ ≠ r₂.succ := fun h => hne (Fin.succ_injective _ h)
    rcases hdot_off r₁.succ r₂.succ hne5 with ⟨j₁, hj₁⟩
    have hdotN : ∑ j : Fin 5, N r₁.succ j * N r₂.succ j =
        ε r₁.succ * ε r₂.succ * (A r₁.succ j₁ * A r₂.succ j₁) := by
      have hfac : ∑ j : Fin 5, N r₁.succ j * N r₂.succ j =
          ε r₁.succ * ε r₂.succ * ∑ j : Fin 5, A r₁.succ j * A r₂.succ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        simp only [N, Matrix.of_apply]
        have hdj := pm1_sq (hδ j)
        calc ε r₁.succ * δ j * A r₁.succ j * (ε r₂.succ * δ j * A r₂.succ j)
            = ε r₁.succ * ε r₂.succ * ((δ j * δ j) * (A r₁.succ j * A r₂.succ j)) := by ring
          _ = ε r₁.succ * ε r₂.succ * (A r₁.succ j * A r₂.succ j) := by rw [hdj, one_mul]
      rw [hfac, hj₁]
    have hpm_dot : ∑ j : Fin 5, N r₁.succ j * N r₂.succ j = 1 ∨
        ∑ j : Fin 5, N r₁.succ j * N r₂.succ j = -1 := by
      rw [hdotN]
      exact pm1_mul (pm1_mul (hε r₁.succ) (hε r₂.succ)) (pm1_mul (hpm r₁.succ j₁) (hpm r₂.succ j₁))
    rw [Fin.sum_univ_succAbove _ j₀, hN_col0, hN_col0, mul_one] at hpm_dot
    have hdvd4 := dot_pm1_fin4_zero_sum_mod4
      (fun k => N r₁.succ (j₀.succAbove k)) (fun k => N r₂.succ (j₀.succAbove k))
      (fun k => hNpm _ _) (fun k => hNpm _ _) (hN_sum4 r₁) (hN_sum4 r₂)
    rcases hdvd4 with ⟨q, hq⟩
    rcases hpm_dot with h | h <;> omega
  -- 5 mutually orthogonal nonzero vectors in Fin 4 → ℚ!
  let vecs : Fin 5 → (Fin 4 → ℚ) := fun i k => (N i (j₀.succAbove k) : ℚ)
  have hvecs_orth : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → dotProduct (vecs i₁) (vecs i₂) = 0 := by
    intro i₁ i₂
    refine Fin.cases ?_ (fun r₁ => ?_) i₁ <;> refine Fin.cases ?_ (fun r₂ => ?_) i₂ <;> intro hne
    · exact (hne rfl).elim
    · simp only [dotProduct, vecs, hN_row0, Int.cast_one, one_mul]
      have h := congrArg (Int.cast : ℤ → ℚ) (hN_sum4 r₂)
      simpa using h
    · simp only [dotProduct, vecs, hN_row0, Int.cast_one, mul_one]
      have h := congrArg (Int.cast : ℤ → ℚ) (hN_sum4 r₁)
      simpa using h
    · have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
      have h := congrArg (Int.cast : ℤ → ℚ) (hN_orth4 r₁ r₂ hrne)
      simpa [dotProduct, vecs] using h
  have hvecs_sq : ∀ i : Fin 5, dotProduct (vecs i) (vecs i) = 4 := by
    intro i
    simp only [dotProduct, vecs]
    have h1 : ∀ k : Fin 4, (N i (j₀.succAbove k) : ℚ) * (N i (j₀.succAbove k) : ℚ) = 1 := by
      intro k
      have := congrArg (Int.cast : ℤ → ℚ) (pm1_sq (hNpm i (j₀.succAbove k)))
      simpa using this
    simp [h1]
  have hlin5 : LinearIndependent ℚ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : dotProduct (∑ j : Fin 5, c j • vecs j) (vecs i) = 0 := by
      rw [hc, zero_dotProduct]
    rw [sum_dotProduct] at hdot
    rw [Finset.sum_eq_single i] at hdot
    · rw [smul_dotProduct, hvecs_sq i, smul_eq_mul] at hdot
      linarith
    · intro j _ hji
      rw [smul_dotProduct, hvecs_orth j i hji, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcard := LinearIndependent.fintype_card_le_finrank hlin5
  simp at hcard

/-! ### Section 5: `m = 5` (`6 × 6` thick te-interlace is equivalent to `M₆`) -/

private lemma no_hamming1_of_W_le1 {n : ℕ} (A W : Matrix (Fin n) (Fin n) ℤ)
    (hAW : A * W = (4 : ℤ) • 1)
    (hW_le1 : ∀ j c, |W j c| ≤ 1)
    (r₁ r₂ : Fin n) (hne : r₁ ≠ r₂) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (j_star : Fin n) (hagree : ∀ j ≠ j_star, A r₁ j = σ * A r₂ j)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1) : False := by
  have h1 := congrArg (fun X => X r₁ r₁) hAW
  have h2 := congrArg (fun X => X r₂ r₁) hAW
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, if_true, if_neg hne.symm,
    smul_eq_mul, mul_one, mul_zero] at h1 h2
  have hdiff : ∑ j : Fin n, (A r₁ j - σ * A r₂ j) * W j r₁ = 4 := by
    have : ∑ j : Fin n, (A r₁ j - σ * A r₂ j) * W j r₁ =
        (∑ j : Fin n, A r₁ j * W j r₁) - σ * ∑ j : Fin n, A r₂ j * W j r₁ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [this, h1, h2, mul_zero, sub_zero]
  rw [Finset.sum_eq_single j_star] at hdiff
  · have habs : |(A r₁ j_star - σ * A r₂ j_star) * W j_star r₁| ≤ 2 := by
      rw [abs_mul]
      have ha : |A r₁ j_star - σ * A r₂ j_star| ≤ 2 := by
        rcases hpm r₁ j_star with h | h <;> rcases pm1_mul hσ (hpm r₂ j_star) with h' | h' <;>
          rw [h, h'] <;> decide
      have hw := hW_le1 j_star r₁
      nlinarith [abs_nonneg (A r₁ j_star - σ * A r₂ j_star), abs_nonneg (W j_star r₁)]
    rw [hdiff] at habs
    norm_num at habs
  · intro j _ hj; rw [hagree j hj, sub_self, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma block_elim_fin6_ne_64 (M : Matrix (Fin 6) (Fin 6) ℤ)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1)
    (hM_det : |M.det| = 64)
    (σ₁₂ σ₃₄ : ℤ)
    (hrow0 : ∀ j : Fin 4, M 0 (finSumFinEquiv (m := 4) (n := 2) (Sum.inl j)) = 1)
    (hrow1 : ∀ j : Fin 4, M 1 (finSumFinEquiv (m := 4) (n := 2) (Sum.inl j)) = M 1 0 * (if j = 0 ∨ j = 1 then 1 else -1))
    (hrow2 : ∀ j : Fin 4, M 2 (finSumFinEquiv (m := 4) (n := 2) (Sum.inl j)) = M 2 0 * (if j = 0 ∨ j = 2 then 1 else -1))
    (hrow3 : ∀ j : Fin 4, M 3 (finSumFinEquiv (m := 4) (n := 2) (Sum.inl j)) = M 3 0 * (if j = 0 ∨ j = 3 then 1 else -1))
    (h4_lt : ∀ j : Fin 4, M 4 (finSumFinEquiv (m := 4) (n := 2) (Sum.inl j)) = σ₁₂ * M 1 (finSumFinEquiv (m := 4) (n := 2) (Sum.inl j)))
    (h5_lt : ∀ j : Fin 4, M 5 (finSumFinEquiv (m := 4) (n := 2) (Sum.inl j)) = σ₃₄ * M 2 (finSumFinEquiv (m := 4) (n := 2) (Sum.inl j)))
    (h44 : M 4 4 = -(σ₁₂ * M 1 4)) (h45 : M 4 5 = -(σ₁₂ * M 1 5))
    (h54 : M 5 4 = -(σ₃₄ * M 2 4)) (h55 : M 5 5 = -(σ₃₄ * M 2 5)) : False := by
  let E : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.of fun i j => if i = j then 1 else if i = 4 ∧ j = 1 then -σ₁₂ else if i = 5 ∧ j = 2 then -σ₃₄ else 0
  have hE_tri : E.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have h41 : ¬ (i = 4 ∧ j = 1) := by intro ⟨h1, h2⟩; subst h1; subst h2; revert hij; decide
    have h52 : ¬ (i = 5 ∧ j = 2) := by intro ⟨h1, h2⟩; subst h1; subst h2; revert hij; decide
    simp only [E, Matrix.of_apply, if_neg hne, if_neg h41, if_neg h52]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    exact Finset.prod_eq_one fun i _ => by simp [E]
  let N := E * M
  have hN_det : |N.det| = 64 := by rw [Matrix.det_mul, hE_det, one_mul, hM_det]
  have hN_row4 : ∀ j : Fin 6, N 4 j = M 4 j - σ₁₂ * M 1 j := by
    intro j
    have h0 : E 4 0 = 0 := by simp [E]
    have h1 : E 4 1 = -σ₁₂ := by simp [E]
    have h2 : E 4 2 = 0 := by simp [E]
    have h3 : E 4 3 = 0 := by simp [E]
    have h4 : E 4 4 = 1 := by simp [E]
    have h5 : E 4 5 = 0 := by simp [E]
    rw [show N 4 j = ∑ k : Fin 6, E 4 k * M k j from rfl, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    ring
  have hN_row5 : ∀ j : Fin 6, N 5 j = M 5 j - σ₃₄ * M 2 j := by
    intro j
    have h0 : E 5 0 = 0 := by simp [E]
    have h1 : E 5 1 = 0 := by simp [E]
    have h2 : E 5 2 = -σ₃₄ := by simp [E]
    have h3 : E 5 3 = 0 := by simp [E]
    have h4 : E 5 4 = 0 := by simp [E]
    have h5 : E 5 5 = 1 := by simp [E]
    rw [show N 5 j = ∑ k : Fin 6, E 5 k * M k j from rfl, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
    ring
  let e42 : Fin 4 ⊕ Fin 2 ≃ Fin 6 := finSumFinEquiv
  let Nblk := N.submatrix e42 e42
  have hNblk_det : |Nblk.det| = 64 := by
    rw [Matrix.det_submatrix_equiv_self, hN_det]
  let N11 : Matrix (Fin 4) (Fin 4) ℤ := fun a b => Nblk (Sum.inl a) (Sum.inl b)
  let N12 : Matrix (Fin 4) (Fin 2) ℤ := fun a b => Nblk (Sum.inl a) (Sum.inr b)
  let N22 : Matrix (Fin 2) (Fin 2) ℤ := fun a b => Nblk (Sum.inr a) (Sum.inr b)
  have hNblk_eq : Nblk = Matrix.fromBlocks N11 N12 0 N22 := by
    ext i j
    cases i with
    | inl a => cases j with
      | inl b => rfl
      | inr b => rfl
    | inr a => cases j with
      | inl b =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Nblk, Matrix.submatrix_apply]
        fin_cases a
        · change N 4 (e42 (Sum.inl b)) = 0
          rw [hN_row4, h4_lt b]; ring
        · change N 5 (e42 (Sum.inl b)) = 0
          rw [hN_row5, h5_lt b]; ring
      | inr b => rfl
  have hN_split : Nblk.det = N11.det * N22.det := by
    rw [hNblk_eq, Matrix.det_fromBlocks_zero₂₁]
  have hN11_val : ∀ a b : Fin 4, N11 a b = M (e42 (Sum.inl a)) (e42 (Sum.inl b)) := by
    intro a b
    have hE_lt4 : ∀ k : Fin 6, E (e42 (Sum.inl a)) k = if k = e42 (Sum.inl a) then 1 else 0 := by
      intro k
      have ha4 : e42 (Sum.inl a) ≠ 4 := by fin_cases a <;> decide
      have ha5 : e42 (Sum.inl a) ≠ 5 := by fin_cases a <;> decide
      by_cases hka : k = e42 (Sum.inl a)
      · subst hka; simp [E]
      · simp [E, Ne.symm hka, ha4, ha5, hka]
    show ∑ k : Fin 6, E (e42 (Sum.inl a)) k * M k (e42 (Sum.inl b)) = M (e42 (Sum.inl a)) (e42 (Sum.inl b))
    rw [Finset.sum_eq_single (e42 (Sum.inl a))]
    · rw [hE_lt4, if_pos rfl, one_mul]
    · intro k _ hk; rw [hE_lt4, if_neg hk, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hN11_orth : N11 * N11.transpose = (4 : ℤ) • 1 := by
    have h0 : ∀ b : Fin 4, N11 0 b = 1 := fun b => (hN11_val 0 b).trans (hrow0 b)
    have h1 : ∀ b : Fin 4, N11 1 b = M 1 0 * (if b = 0 ∨ b = 1 then 1 else -1) := fun b => (hN11_val 1 b).trans (hrow1 b)
    have h2 : ∀ b : Fin 4, N11 2 b = M 2 0 * (if b = 0 ∨ b = 2 then 1 else -1) := fun b => (hN11_val 2 b).trans (hrow2 b)
    have h3 : ∀ b : Fin 4, N11 3 b = M 3 0 * (if b = 0 ∨ b = 3 then 1 else -1) := fun b => (hN11_val 3 b).trans (hrow3 b)
    let d : Fin 4 → ℤ := ![1, M 1 0, M 2 0, M 3 0]
    let H4 : Matrix (Fin 4) (Fin 4) ℤ :=
      !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]
    have hH4 : H4 * H4.transpose = (4 : ℤ) • 1 := by decide
    have h0_eq : ∀ b : Fin 4, (1 : ℤ) = 1 * H4 0 b := by decide
    have h1_eq : ∀ b : Fin 4, (if b = 0 ∨ b = 1 then (1 : ℤ) else -1) = H4 1 b := by decide
    have h2_eq : ∀ b : Fin 4, (if b = 0 ∨ b = 2 then (1 : ℤ) else -1) = H4 2 b := by decide
    have h3_eq : ∀ b : Fin 4, (if b = 0 ∨ b = 3 then (1 : ℤ) else -1) = H4 3 b := by decide
    have hN11_eq : N11 = Matrix.diagonal d * H4 := by
      ext a b
      rw [Matrix.diagonal_mul]
      fin_cases a
      · exact (h0 b).trans (h0_eq b)
      · exact (h1 b).trans (congrArg (M 1 0 * ·) (h1_eq b))
      · exact (h2 b).trans (congrArg (M 2 0 * ·) (h2_eq b))
      · exact (h3 b).trans (congrArg (M 3 0 * ·) (h3_eq b))
    have hd_sq : Matrix.diagonal d * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · subst h; fin_cases i
        · norm_num [d]
        · exact pm1_sq (hpm 1 0)
        · exact pm1_sq (hpm 2 0)
        · exact pm1_sq (hpm 3 0)
      · rfl
    rw [hN11_eq, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc H4, hH4, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hd_sq]
  have hN11_det : |N11.det| = 16 := by
    have hdet2 := congrArg Matrix.det hN11_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin, Matrix.det_one] at hdet2
    have hsq : |N11.det| * |N11.det| = 256 := by
      rw [← abs_mul]; rw [hdet2]; norm_num
    have hnn := abs_nonneg N11.det
    nlinarith only [hsq, hnn]
  have hN22_det : |N22.det| = 0 ∨ |N22.det| = 8 := by
    have h00 : N22 0 0 = 2 * M 4 4 := by
      change N 4 4 = 2 * M 4 4; rw [hN_row4]; linarith
    have h01 : N22 0 1 = 2 * M 4 5 := by
      change N 4 5 = 2 * M 4 5; rw [hN_row4]; linarith
    have h10 : N22 1 0 = 2 * M 5 4 := by
      change N 5 4 = 2 * M 5 4; rw [hN_row5]; linarith
    have h11 : N22 1 1 = 2 * M 5 5 := by
      change N 5 5 = 2 * M 5 5; rw [hN_row5]; linarith
    rw [Matrix.det_fin_two, h00, h01, h10, h11]
    rcases hpm 4 4 with a | a <;> rcases hpm 4 5 with b | b <;>
      rcases hpm 5 4 with c' | c' <;> rcases hpm 5 5 with d | d <;>
      simp [a, b, c', d]
  rw [hN_split, abs_mul, hN11_det] at hNblk_det
  rcases hN22_det with h0 | h8 <;> omega

private lemma no_zero_entry_W_fin6 (A W : Matrix (Fin 6) (Fin 6) ℤ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hdet : |A.det| = 64)
    (hAW : A * W = (4 : ℤ) • 1)
    (hW_le1 : ∀ j c, |W j c| ≤ 1) :
    ∀ j c : Fin 6, W j c ≠ 0 := by
  intro j₀ c hW0
  -- Resign cols of A by A c j so row c is all 1s
  let δ : Fin 6 → ℤ := fun j => A c j
  have hδ : ∀ j, δ j = 1 ∨ δ j = -1 := fun j => hpm c j
  let A₁ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun r j => δ j * A r j
  let W₁ : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun j r => δ j * W j r
  have hA₁_pm : ∀ r j, A₁ r j = 1 ∨ A₁ r j = -1 := fun r j => pm1_mul (hδ j) (hpm r j)
  have hA₁_rowc : ∀ j, A₁ c j = 1 := fun j => pm1_sq (hδ j)
  have hA₁_det : |A₁.det| = 64 := by
    have h1 : A₁ = Matrix.of fun r j => (1 : ℤ) * δ j * A r j := by ext r j; simp [A₁]
    rw [h1, abs_det_resigned A (fun _ => 1) δ (fun _ => Or.inl rfl) hδ, hdet]
  have hA₁W₁ : A₁ * W₁ = (4 : ℤ) • 1 := by
    ext r s
    have h := congrArg (fun X => X r s) hAW
    simp only [Matrix.mul_apply, A₁, W₁, Matrix.of_apply] at h ⊢
    rw [← h]
    apply Finset.sum_congr rfl; intro j _
    have hdj := pm1_sq (hδ j)
    calc δ j * A r j * (δ j * W j s) = (δ j * δ j) * (A r j * W j s) := by ring
      _ = A r j * W j s := by rw [hdj, one_mul]
  have hW₁_le1 : ∀ j r, |W₁ j r| ≤ 1 := by
    intro j r; simp only [W₁, Matrix.of_apply, abs_mul, pm1_abs (hδ j), one_mul]; exact hW_le1 j r
  -- Support S of col c of W₁ has card 4 (since even, ≥ 4, and j₀ ∉ S)
  let S : Finset (Fin 6) := Finset.univ.filter fun j => W₁ j c ≠ 0
  have hj₀_notS : j₀ ∉ S := by simp [S, W₁, hW0]
  have hS_lt6 : S.card < 6 := by
    have h1 : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h => hj₀_notS (h ▸ Finset.mem_univ j₀)
    simpa using Finset.card_lt_card h1
  have hW₁_cc : ∑ j : Fin 6, W₁ j c = 4 := by
    have h := congrArg (fun X => X c c) hA₁W₁
    simpa [Matrix.mul_apply, hA₁_rowc] using h
  have hS_ge4 : 4 ≤ S.card := by
    have hle : ∑ j : Fin 6, W₁ j c ≤ (S.card : ℤ) := by
      have h1 : ∑ j : Fin 6, W₁ j c = ∑ j ∈ S, W₁ j c := by
        symm; apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj; simp [S] at hj; exact hj
      rw [h1]
      have h2 := Finset.sum_le_sum (s := S) (fun j _ => le_trans (le_abs_self _) (hW₁_le1 j c))
      simpa using h2
    omega
  -- Also S.card is even (pick r ≠ c, sum on S of A₁ r j * W₁ j c = 0 with ±1 terms!)
  let r_any : Fin 6 := if c = 0 then 1 else 0
  have hr_any_ne : r_any ≠ c := by
    by_cases h : c = 0
    · simp [r_any, h]
    · simp [r_any, h, Ne.symm h]
  have hS_even : Even S.card := by
    have hrc := congrArg (fun X => X r_any c) hA₁W₁
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hr_any_ne,
      smul_eq_mul, mul_zero] at hrc
    have h1 : ∑ j ∈ S, A₁ r_any j * W₁ j c = 0 := by
      rw [← hrc]; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj; simp [S] at hj; simp [hj]
    have hmod : (∑ j ∈ S, A₁ r_any j * W₁ j c) ≡ (S.card : ℤ) [ZMOD 2] := by
      have hterm : ∀ j ∈ S, A₁ r_any j * W₁ j c ≡ 1 [ZMOD 2] := by
        intro j hj
        have hnz : W₁ j c ≠ 0 := (Finset.mem_filter.mp hj).2
        have hw1 : |W₁ j c| = 1 := by
          have := hW₁_le1 j c; have := abs_pos.mpr hnz; omega
        rcases hA₁_pm r_any j with h1 | h1 <;> rcases eq_or_eq_neg_of_abs_eq hw1 with h2 | h2 <;>
          rw [h1, h2] <;> decide
      have hs := Int.ModEq.sum hterm
      simpa using hs
    rw [h1] at hmod
    have hdvd : (2 : ℤ) ∣ (S.card : ℤ) := Int.modEq_zero_iff_dvd.mp hmod.symm
    rcases hdvd with ⟨k, hk⟩
    exact ⟨k.toNat, by omega⟩
  have hS_card : S.card = 4 := by
    rcases hS_even with ⟨k, hk⟩; omega
  have hW₁_on_S : ∀ j ∈ S, W₁ j c = 1 := by
    intro j hj
    have hsumS : ∑ k ∈ S, W₁ k c = 4 := by
      rw [← hW₁_cc]; apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk; simp [S] at hk; exact hk
    by_contra hne1
    have hj_le0 : W₁ j c ≤ 0 := by have := le_trans (le_abs_self _) (hW₁_le1 j c); omega
    have hrest : ∑ k ∈ S.erase j, W₁ k c ≤ 3 := by
      have hle := Finset.sum_le_sum (s := S.erase j) (fun k _ => le_trans (le_abs_self _) (hW₁_le1 k c))
      simp only [Finset.sum_const, Finset.card_erase_of_mem hj, hS_card] at hle
      norm_num at hle; exact hle
    rw [← Finset.add_sum_erase _ _ hj] at hsumS
    omega
  have hrow_sumS : ∀ r : Fin 6, r ≠ c → ∑ j ∈ S, A₁ r j = 0 := by
    intro r hr
    have hrc := congrArg (fun X => X r c) hA₁W₁
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hr, smul_eq_mul, mul_zero] at hrc
    have h1 : ∑ j ∈ S, A₁ r j * W₁ j c = 0 := by
      rw [← hrc]; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj; simp [S] at hj; simp [hj]
    rw [← h1]
    exact Finset.sum_congr rfl fun j hj => by rw [hW₁_on_S j hj, mul_one]
  -- Pick s₀ ∈ S and let S' = S.erase s₀ (card 3); T = Sᶜ (card 2)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hSne with ⟨s₀, hs₀⟩
  let S' := S.erase s₀
  have hS'_card : S'.card = 3 := by rw [Finset.card_erase_of_mem hs₀, hS_card]
  let T : Finset (Fin 6) := Sᶜ
  have hT_card : T.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hS_card]
  obtain ⟨t₁, t₂, htne, hT_eq⟩ := Finset.card_eq_two.mp hT_card
  -- For every r ≠ c, there is a unique partner f r ∈ S' with A₁ r (f r) = A₁ r s₀
  have hex_partner : ∀ r : Fin 6, r ≠ c →
      ∃ p ∈ S', A₁ r p = A₁ r s₀ ∧ ∀ q ∈ S', q ≠ p → A₁ r q = -A₁ r s₀ := by
    intro r hr
    let P := S'.filter fun q => A₁ r q = A₁ r s₀
    have hsumS' : ∑ q ∈ S', A₁ r q = -A₁ r s₀ := by
      have h := hrow_sumS r hr
      rw [← Finset.add_sum_erase _ _ hs₀] at h
      linarith
    have hsumP : ∑ q ∈ S', A₁ r q = ((P.card : ℤ) - ((S'.card - P.card : ℕ) : ℤ)) * A₁ r s₀ := by
      have hsplit : ∑ q ∈ S', A₁ r q = (∑ q ∈ P, A₁ r q) + ∑ q ∈ S' \ P, A₁ r q := by
        rw [add_comm, Finset.sum_sdiff (Finset.filter_subset _ _)]
      have h1 : ∑ q ∈ P, A₁ r q = (P.card : ℤ) * A₁ r s₀ := by
        rw [Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ q ∈ S' \ P, A₁ r q = ((S' \ P).card : ℤ) * (-A₁ r s₀) := by
        have hneg : ∀ q ∈ S' \ P, A₁ r q = -A₁ r s₀ := by
          intro q hq
          have hqS' : q ∈ S' := (Finset.mem_sdiff.mp hq).1
          have hqnot : A₁ r q ≠ A₁ r s₀ := fun heq => (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hqS', heq⟩)
          rcases hA₁_pm r q with h | h <;> rcases hA₁_pm r s₀ with h' | h' <;>
            rw [h, h'] at hqnot ⊢ <;> first | rfl | exact (hqnot rfl).elim
        rw [Finset.sum_congr rfl hneg, Finset.sum_const, nsmul_eq_mul]
      rw [hsplit, h1, h2, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      ring
    have hPcard : P.card = 1 := by
      have hle : P.card ≤ 3 := by rw [← hS'_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
      rw [hsumS'] at hsumP
      rcases hA₁_pm r s₀ with h | h <;> rw [h] at hsumP <;> omega
    rcases Finset.card_eq_one.mp hPcard with ⟨p, hp⟩
    have hpP : p ∈ P := hp ▸ Finset.mem_singleton_self p
    refine ⟨p, (Finset.mem_filter.mp hpP).1, (Finset.mem_filter.mp hpP).2, fun q hqS' hqp => ?_⟩
    have hqnot : q ∉ P := by rw [hp, Finset.mem_singleton]; exact hqp
    have hqne : A₁ r q ≠ A₁ r s₀ := fun heq => hqnot (Finset.mem_filter.mpr ⟨hqS', heq⟩)
    rcases hA₁_pm r q with h | h <;> rcases hA₁_pm r s₀ with h' | h' <;>
      rw [h, h'] at hqne ⊢ <;> first | rfl | exact (hqne rfl).elim
  -- Choose partner function f : Fin 6 → Fin 6
  choose f hf_mem hf_eq hf_other using hex_partner
  -- Two distinct rows r₁, r₂ ≠ c with the same partner MUST be opposite on BOTH t₁ and t₂
  -- (after aligning their sign on s₀)!
  have hsame_fiber : ∀ r₁ r₂ : Fin 6, (hr₁ : r₁ ≠ c) → (hr₂ : r₂ ≠ c) → r₁ ≠ r₂ →
      f r₁ hr₁ = f r₂ hr₂ →
      let σ := A₁ r₁ s₀ * A₁ r₂ s₀
      (∀ j ∈ S, A₁ r₁ j = σ * A₁ r₂ j) ∧
      A₁ r₁ t₁ = -(σ * A₁ r₂ t₁) ∧ A₁ r₁ t₂ = -(σ * A₁ r₂ t₂) := by
    intro r₁ r₂ hr₁ hr₂ hne hfeq
    dsimp only
    set σ := A₁ r₁ s₀ * A₁ r₂ s₀
    have hσ_pm : σ = 1 ∨ σ = -1 := pm1_mul (hA₁_pm r₁ s₀) (hA₁_pm r₂ s₀)
    have hS_agree : ∀ j ∈ S, A₁ r₁ j = σ * A₁ r₂ j := by
      intro j hj
      have hsq2 := pm1_sq (hA₁_pm r₂ s₀)
      by_cases hjs₀ : j = s₀
      · rw [hjs₀]
        calc A₁ r₁ s₀ = A₁ r₁ s₀ * (A₁ r₂ s₀ * A₁ r₂ s₀) := by rw [hsq2, mul_one]
          _ = σ * A₁ r₂ s₀ := by simp only [σ]; ring
      · have hjS' : j ∈ S' := Finset.mem_erase.mpr ⟨hjs₀, hj⟩
        by_cases hjp : j = f r₁ hr₁
        · rw [hjp, hf_eq r₁ hr₁, hfeq, hf_eq r₂ hr₂]
          calc A₁ r₁ s₀ = A₁ r₁ s₀ * (A₁ r₂ s₀ * A₁ r₂ s₀) := by rw [hsq2, mul_one]
            _ = σ * A₁ r₂ s₀ := by simp only [σ]; ring
        · have hjp2 : j ≠ f r₂ hr₂ := hfeq ▸ hjp
          rw [hf_other r₁ hr₁ j hjS' hjp, hf_other r₂ hr₂ j hjS' hjp2]
          calc -A₁ r₁ s₀ = -(A₁ r₁ s₀ * (A₁ r₂ s₀ * A₁ r₂ s₀)) := by rw [hsq2, mul_one]
            _ = σ * -A₁ r₂ s₀ := by simp only [σ]; ring
    have hT_ne : ∀ t ∈ T, A₁ r₁ t ≠ σ * A₁ r₂ t := by
      intro t ht heq_t
      -- If they agree on t ∈ {t₁, t₂}, let t' be the other element of T:
      -- they either agree on all 6 cols (det = 0) or agree on 5 cols and differ only on t' (no_hamming1)!
      have ht_other : ∃ t' : Fin 6, ∀ j ≠ t', A₁ r₁ j = σ * A₁ r₂ j := by
        rw [hT_eq] at ht
        rcases Finset.mem_insert.mp ht with rfl | ht2
        · refine ⟨t₂, fun j hj => ?_⟩
          by_cases hjS : j ∈ S
          · exact hS_agree j hjS
          · have hjT : j ∈ T := Finset.mem_compl.mpr hjS
            rw [hT_eq] at hjT
            rcases Finset.mem_insert.mp hjT with rfl | hj2
            · exact heq_t
            · exact (hj (Finset.mem_singleton.mp hj2)).elim
        · have hte : t = t₂ := Finset.mem_singleton.mp ht2
          subst hte
          refine ⟨t₁, fun j hj => ?_⟩
          by_cases hjS : j ∈ S
          · exact hS_agree j hjS
          · have hjT : j ∈ T := Finset.mem_compl.mpr hjS
            rw [hT_eq] at hjT
            rcases Finset.mem_insert.mp hjT with rfl | hj2
            · exact (hj rfl).elim
            · rw [Finset.mem_singleton.mp hj2]; exact heq_t
      rcases ht_other with ⟨t', hagree5⟩
      exact no_hamming1_of_W_le1 A₁ W₁ hA₁W₁ hW₁_le1 r₁ r₂ hne σ hσ_pm t' hagree5 hA₁_pm
    have hopp : ∀ t ∈ T, A₁ r₁ t = -(σ * A₁ r₂ t) := by
      intro t ht
      have hne_t := hT_ne t ht
      rcases hA₁_pm r₁ t with h1 | h1 <;> rcases pm1_mul hσ_pm (hA₁_pm r₂ t) with h2 | h2 <;>
        rw [h1, h2] at hne_t ⊢ <;> first | rfl | exact (hne_t rfl).elim
    exact ⟨hS_agree, hopp t₁ (by rw [hT_eq]; simp), hopp t₂ (by rw [hT_eq]; simp)⟩
  -- Enumerate S' = {s₁, s₂, s₃}
  obtain ⟨s₁, s₂, s₃, hs12, hs13, hs23, hS'_eq⟩ := Finset.card_eq_three.mp hS'_card
  -- No fiber in Finset.univ.erase c can have card ≥ 3!
  let R := Finset.univ.erase c
  have hR_card : R.card = 5 := by simp [R]
  let fib (p : Fin 6) : Finset (Fin 6) :=
    R.filter fun r => ∃ hr : r ≠ c, f r hr = p
  have hfib_le2 : ∀ p : Fin 6, (fib p).card ≤ 2 := by
    intro p
    by_contra hgt
    push Not at hgt
    obtain ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    rcases (Finset.mem_filter.mp hr₁).2 with ⟨hc₁, hf₁⟩
    rcases (Finset.mem_filter.mp hr₂).2 with ⟨hc₂, hf₂⟩
    rcases (Finset.mem_filter.mp hr₃).2 with ⟨hc₃, hf₃⟩
    have h12_opp := (hsame_fiber r₁ r₂ hc₁ hc₂ h12 (hf₁.trans hf₂.symm)).2.1
    have h13_opp := (hsame_fiber r₁ r₃ hc₁ hc₃ h13 (hf₁.trans hf₃.symm)).2.1
    have h23_opp := (hsame_fiber r₂ r₃ hc₂ hc₃ h23 (hf₂.trans hf₃.symm)).2.1
    -- Contradiction on signs at s₀ and t₁!
    rcases hA₁_pm r₁ s₀ with a1 | a1 <;> rcases hA₁_pm r₂ s₀ with a2 | a2 <;>
      rcases hA₁_pm r₃ s₀ with a3 | a3 <;>
      rcases hA₁_pm r₁ t₁ with b1 | b1 <;> rcases hA₁_pm r₂ t₁ with b2 | b2 <;>
      rcases hA₁_pm r₃ t₁ with b3 | b3 <;>
      simp [a1, a2, a3, b1, b2, b3] at h12_opp h13_opp h23_opp
  have hfib_sum : (fib s₁).card + (fib s₂).card + (fib s₃).card = 5 := by
    have hpart : R = fib s₁ ∪ fib s₂ ∪ fib s₃ := by
      ext r
      simp only [Finset.mem_union, fib, Finset.mem_filter]
      constructor
      · intro hr
        have hrc : r ≠ c := Finset.ne_of_mem_erase hr
        have hmem := hf_mem r hrc
        rw [hS'_eq] at hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · exact Or.inl (Or.inl ⟨hr, hrc, h⟩)
        · rcases Finset.mem_insert.mp h with h | h
          · exact Or.inl (Or.inr ⟨hr, hrc, h⟩)
          · exact Or.inr ⟨hr, hrc, Finset.mem_singleton.mp h⟩
      · rintro ((⟨hr, _⟩ | ⟨hr, _⟩) | ⟨hr, _⟩) <;> exact hr
    have hd12 : Disjoint (fib s₁) (fib s₂) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hc1, hf1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hc2, hf2⟩
      exact hs12 (hf1.symm.trans hf2)
    have hd13 : Disjoint (fib s₁ ∪ fib s₂) (fib s₃) := by
      rw [Finset.disjoint_left]; intro r h12 h3
      rcases (Finset.mem_filter.mp h3).2 with ⟨hc3, hf3⟩
      rcases Finset.mem_union.mp h12 with h1 | h2
      · rcases (Finset.mem_filter.mp h1).2 with ⟨hc1, hf1⟩; exact hs13 (hf1.symm.trans hf3)
      · rcases (Finset.mem_filter.mp h2).2 with ⟨hc2, hf2⟩; exact hs23 (hf2.symm.trans hf3)
    have hcard := congrArg Finset.card hpart
    rw [hR_card, Finset.card_union_of_disjoint hd13, Finset.card_union_of_disjoint hd12] at hcard
    exact hcard.symm
  -- Hence two of {s₁, s₂, s₃} have fiber card 2 and the third has fiber card 1!
  have h221 : ∃ p₁ p₂ p₃ : Fin 6, ({p₁, p₂, p₃} : Finset (Fin 6)) = S' ∧
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      (fib p₁).card = 2 ∧ (fib p₂).card = 2 ∧ (fib p₃).card = 1 := by
    have c1 := hfib_le2 s₁; have c2 := hfib_le2 s₂; have c3 := hfib_le2 s₃
    by_cases h1 : (fib s₁).card = 1
    · refine ⟨s₂, s₃, s₁, ?_, hs23, hs12.symm, hs13.symm, by omega, by omega, h1⟩
      rw [hS'_eq]; ext x; simp; tauto
    · by_cases h2 : (fib s₂).card = 1
      · refine ⟨s₁, s₃, s₂, ?_, hs13, hs12, hs23.symm, by omega, by omega, h2⟩
        rw [hS'_eq]; ext x; simp; tauto
      · refine ⟨s₁, s₂, s₃, hS'_eq.symm, hs12, hs13, hs23, by omega, by omega, by omega⟩
  rcases h221 with ⟨p₁, p₂, p₃, hP_eq, hp12, hp13, hp23, hfp1, hfp2, hfp3⟩
  obtain ⟨r₁, r₂, hr12, hfib1_eq⟩ := Finset.card_eq_two.mp hfp1
  obtain ⟨r₃, r₄, hr34, hfib2_eq⟩ := Finset.card_eq_two.mp hfp2
  obtain ⟨r₅, hfib3_eq⟩ := Finset.card_eq_one.mp hfp3
  have get_info : ∀ r p, r ∈ fib p → ∃ hr : r ≠ c, f r hr = p := fun r p h => (Finset.mem_filter.mp h).2
  rcases get_info r₁ p₁ (by rw [hfib1_eq]; simp) with ⟨hc1, hfr1⟩
  rcases get_info r₂ p₁ (by rw [hfib1_eq]; simp) with ⟨hc2, hfr2⟩
  rcases get_info r₃ p₂ (by rw [hfib2_eq]; simp) with ⟨hc3, hfr3⟩
  rcases get_info r₄ p₂ (by rw [hfib2_eq]; simp) with ⟨hc4, hfr4⟩
  rcases get_info r₅ p₃ (by rw [hfib3_eq]; simp) with ⟨hc5, hfr5⟩
  -- Build explicit row permutation ρ and col permutation τ:
  -- ρ : ![c, r₁, r₃, r₅, r₂, r₄], τ : ![s₀, p₁, p₂, p₃, t₁, t₂]
  let ρf : Fin 6 → Fin 6 := ![c, r₁, r₃, r₅, r₂, r₄]
  let τf : Fin 6 → Fin 6 := ![s₀, p₁, p₂, p₃, t₁, t₂]
  have hr_disj : ∀ a b, a ≠ b → ρf a ≠ ρf b := by
    have h13 : r₁ ≠ r₃ := fun h => hp12 (hfr1.symm.trans (h ▸ hfr3))
    have h14 : r₁ ≠ r₄ := fun h => hp12 (hfr1.symm.trans (h ▸ hfr4))
    have h15 : r₁ ≠ r₅ := fun h => hp13 (hfr1.symm.trans (h ▸ hfr5))
    have h23 : r₂ ≠ r₃ := fun h => hp12 (hfr2.symm.trans (h ▸ hfr3))
    have h24 : r₂ ≠ r₄ := fun h => hp12 (hfr2.symm.trans (h ▸ hfr4))
    have h25 : r₂ ≠ r₅ := fun h => hp13 (hfr2.symm.trans (h ▸ hfr5))
    have h35 : r₃ ≠ r₅ := fun h => hp23 (hfr3.symm.trans (h ▸ hfr5))
    have h45 : r₄ ≠ r₅ := fun h => hp23 (hfr4.symm.trans (h ▸ hfr5))
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [ρf] at hab ⊢ <;>
      first | exact hc1.symm | exact hc2.symm | exact hc3.symm | exact hc4.symm | exact hc5.symm
            | exact hc1 | exact hc2 | exact hc3 | exact hc4 | exact hc5
            | exact hr12 | exact hr12.symm | exact hr34 | exact hr34.symm
            | exact h13 | exact h13.symm | exact h14 | exact h14.symm | exact h15 | exact h15.symm
            | exact h23 | exact h23.symm | exact h24 | exact h24.symm | exact h25 | exact h25.symm
            | exact h35 | exact h35.symm | exact h45 | exact h45.symm
  have hτ_disj : ∀ a b, a ≠ b → τf a ≠ τf b := by
    have hs0_not : ∀ p ∈ S', s₀ ≠ p := fun p hp h => (Finset.mem_erase.mp hp).1 h.symm
    have hp1S' : p₁ ∈ S' := hP_eq ▸ by simp
    have hp2S' : p₂ ∈ S' := hP_eq ▸ by simp
    have hp3S' : p₃ ∈ S' := hP_eq ▸ by simp
    have hS_not_T : ∀ s ∈ S, ∀ t ∈ T, s ≠ t := fun s hs t ht h => (Finset.mem_compl.mp ht) (h ▸ hs)
    have ht1T : t₁ ∈ T := hT_eq ▸ by simp
    have ht2T : t₂ ∈ T := hT_eq ▸ by simp
    have hp1S : p₁ ∈ S := Finset.mem_of_mem_erase hp1S'
    have hp2S : p₂ ∈ S := Finset.mem_of_mem_erase hp2S'
    have hp3S : p₃ ∈ S := Finset.mem_of_mem_erase hp3S'
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [τf] at hab ⊢ <;>
      first | exact hs0_not p₁ hp1S' | exact (hs0_not p₁ hp1S').symm
            | exact hs0_not p₂ hp2S' | exact (hs0_not p₂ hp2S').symm
            | exact hs0_not p₃ hp3S' | exact (hs0_not p₃ hp3S').symm
            | exact hp12 | exact hp12.symm | exact hp13 | exact hp13.symm | exact hp23 | exact hp23.symm
            | exact htne | exact htne.symm
            | exact hS_not_T s₀ hs₀ t₁ ht1T | exact (hS_not_T s₀ hs₀ t₁ ht1T).symm
            | exact hS_not_T s₀ hs₀ t₂ ht2T | exact (hS_not_T s₀ hs₀ t₂ ht2T).symm
            | exact hS_not_T p₁ hp1S t₁ ht1T | exact (hS_not_T p₁ hp1S t₁ ht1T).symm
            | exact hS_not_T p₁ hp1S t₂ ht2T | exact (hS_not_T p₁ hp1S t₂ ht2T).symm
            | exact hS_not_T p₂ hp2S t₁ ht1T | exact (hS_not_T p₂ hp2S t₁ ht1T).symm
            | exact hS_not_T p₂ hp2S t₂ ht2T | exact (hS_not_T p₂ hp2S t₂ ht2T).symm
            | exact hS_not_T p₃ hp3S t₁ ht1T | exact (hS_not_T p₃ hp3S t₁ ht1T).symm
            | exact hS_not_T p₃ hp3S t₂ ht2T | exact (hS_not_T p₃ hp3S t₂ ht2T).symm
  let ρ : Equiv.Perm (Fin 6) := Equiv.ofBijective ρf (Finite.injective_iff_bijective.mp fun a b h => by_contra fun hne => hr_disj a b hne h)
  let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp fun a b h => by_contra fun hne => hτ_disj a b hne h)
  let M : Matrix (Fin 6) (Fin 6) ℤ := A₁.submatrix ρ τ
  have hM_det : |M.det| = 64 := by rw [abs_det_submatrix_equiv, hA₁_det]
  -- Eliminate rows 4 (r₂) using row 1 (r₁), and row 5 (r₄) using row 2 (r₃)!
  let σ₁₂ : ℤ := A₁ r₂ s₀ * A₁ r₁ s₀
  let σ₃₄ : ℤ := A₁ r₄ s₀ * A₁ r₃ s₀
  have h12_info := hsame_fiber r₂ r₁ hc2 hc1 hr12.symm (hfr2.trans hfr1.symm)
  have h34_info := hsame_fiber r₄ r₃ hc4 hc3 hr34.symm (hfr4.trans hfr3.symm)
  have hp1S' : p₁ ∈ S' := by rw [← hP_eq]; simp
  have hp2S' : p₂ ∈ S' := by rw [← hP_eq]; simp
  have hp3S' : p₃ ∈ S' := by rw [← hP_eq]; simp
  have hp1S : p₁ ∈ S := Finset.mem_of_mem_erase hp1S'
  have hp2S : p₂ ∈ S := Finset.mem_of_mem_erase hp2S'
  have hp3S : p₃ ∈ S := Finset.mem_of_mem_erase hp3S'
  apply block_elim_fin6_ne_64 M (fun i j => hA₁_pm (ρ i) (τ j)) hM_det σ₁₂ σ₃₄
  · intro j; exact hA₁_rowc _
  · intro j; fin_cases j
    · change A₁ r₁ s₀ = A₁ r₁ s₀ * 1; ring
    · change A₁ r₁ p₁ = A₁ r₁ s₀ * 1; rw [← hfr1, hf_eq r₁ hc1]; ring
    · change A₁ r₁ p₂ = A₁ r₁ s₀ * -1; rw [hf_other r₁ hc1 p₂ hp2S' (hfr1.symm ▸ hp12.symm)]; ring
    · change A₁ r₁ p₃ = A₁ r₁ s₀ * -1; rw [hf_other r₁ hc1 p₃ hp3S' (hfr1.symm ▸ hp13.symm)]; ring
  · intro j; fin_cases j
    · change A₁ r₃ s₀ = A₁ r₃ s₀ * 1; ring
    · change A₁ r₃ p₁ = A₁ r₃ s₀ * -1; rw [hf_other r₃ hc3 p₁ hp1S' (hfr3.symm ▸ hp12)]; ring
    · change A₁ r₃ p₂ = A₁ r₃ s₀ * 1; rw [← hfr3, hf_eq r₃ hc3]; ring
    · change A₁ r₃ p₃ = A₁ r₃ s₀ * -1; rw [hf_other r₃ hc3 p₃ hp3S' (hfr3.symm ▸ hp23.symm)]; ring
  · intro j; fin_cases j
    · change A₁ r₅ s₀ = A₁ r₅ s₀ * 1; ring
    · change A₁ r₅ p₁ = A₁ r₅ s₀ * -1; rw [hf_other r₅ hc5 p₁ hp1S' (hfr5.symm ▸ hp13)]; ring
    · change A₁ r₅ p₂ = A₁ r₅ s₀ * -1; rw [hf_other r₅ hc5 p₂ hp2S' (hfr5.symm ▸ hp23)]; ring
    · change A₁ r₅ p₃ = A₁ r₅ s₀ * 1; rw [← hfr5, hf_eq r₅ hc5]; ring
  · intro j; fin_cases j
    · exact h12_info.1 s₀ hs₀
    · exact h12_info.1 p₁ hp1S
    · exact h12_info.1 p₂ hp2S
    · exact h12_info.1 p₃ hp3S
  · intro j; fin_cases j
    · exact h34_info.1 s₀ hs₀
    · exact h34_info.1 p₁ hp1S
    · exact h34_info.1 p₂ hp2S
    · exact h34_info.1 p₃ hp3S
  · exact h12_info.2.1
  · exact h12_info.2.2
  · exact h34_info.2.1
  · exact h34_info.2.2

/-- Any `5 × 5` `0-1` matrix with all row sums `= 2`, all col sums `= 2`, and distinct rows
is permutation-equivalent to the `C₅` adjacency-incidence matrix of `M₆`. -/
private lemma regular2_fin5_is_C5 (G : Matrix (Fin 5) (Fin 5) ℤ)
    (h01 : ∀ i j, G i j = 0 ∨ G i j = 1)
    (hrow : ∀ i : Fin 5, ∑ j : Fin 5, G i j = 2)
    (hcol : ∀ j : Fin 5, ∑ i : Fin 5, G i j = 2)
    (hdist : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → ∃ j : Fin 5, G i₁ j ≠ G i₂ j) :
    ∃ (e v : Equiv.Perm (Fin 5)), ∀ i j : Fin 5,
      G (e i) (v j) = if j = i ∨ j = i + 1 then 1 else 0 := by
  have row_two_ones : ∀ i : Fin 5,
      ∃ j₁ j₂ : Fin 5, j₁ ≠ j₂ ∧ G i j₁ = 1 ∧ G i j₂ = 1 ∧ ∀ j, G i j = 1 → j = j₁ ∨ j = j₂ := by
    intro i
    let S := Finset.univ.filter fun j : Fin 5 => G i j = 1
    have hcard : S.card = 2 := by
      have hs : ∑ j : Fin 5, G i j = (S.card : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 5 => G i j = 1)]
        have h1 : ∑ j ∈ S, G i j = (S.card : ℤ) := by
          rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => ¬ G i j = 1), G i j = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hne := (Finset.mem_filter.mp hj).2
          exact (h01 i j).resolve_right hne
        rw [h1, h2, add_zero]
      have := hrow i; omega
    obtain ⟨j₁, j₂, hne, hSeq⟩ := Finset.card_eq_two.mp hcard
    have hj1S : j₁ ∈ S := hSeq ▸ Finset.mem_insert_self j₁ {j₂}
    have hj2S : j₂ ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
    refine ⟨j₁, j₂, hne, (Finset.mem_filter.mp hj1S).2, (Finset.mem_filter.mp hj2S).2, fun j hj => ?_⟩
    · have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hSeq] at this; simpa using this
  have col_two_ones : ∀ j : Fin 5,
      ∃ i₁ i₂ : Fin 5, i₁ ≠ i₂ ∧ G i₁ j = 1 ∧ G i₂ j = 1 ∧ ∀ i, G i j = 1 → i = i₁ ∨ i = i₂ := by
    intro j
    let S := Finset.univ.filter fun i : Fin 5 => G i j = 1
    have hcard : S.card = 2 := by
      have hs : ∑ i : Fin 5, G i j = (S.card : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 5 => G i j = 1)]
        have h1 : ∑ i ∈ S, G i j = (S.card : ℤ) := by
          rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => ¬ G i j = 1), G i j = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          exact (h01 i j).resolve_right (Finset.mem_filter.mp hi).2
        rw [h1, h2, add_zero]
      have := hcol j; omega
    obtain ⟨i₁, i₂, hne, hSeq⟩ := Finset.card_eq_two.mp hcard
    have hi1S : i₁ ∈ S := hSeq ▸ Finset.mem_insert_self i₁ {i₂}
    have hi2S : i₂ ∈ S := hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
    refine ⟨i₁, i₂, hne, (Finset.mem_filter.mp hi1S).2, (Finset.mem_filter.mp hi2S).2, fun i hi => ?_⟩
    · have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hSeq] at this; simpa using this
  have row_other : ∀ i j : Fin 5, G i j = 1 →
      ∃ j' : Fin 5, j' ≠ j ∧ G i j' = 1 ∧ ∀ k, G i k = 1 → k = j ∨ k = j' := by
    intro i j hij
    rcases row_two_ones i with ⟨a, b, hab, ha, hb, hall⟩
    rcases hall j hij with rfl | rfl
    · exact ⟨b, hab.symm, hb, hall⟩
    · exact ⟨a, hab, ha, fun k hk => (hall k hk).symm⟩
  have col_other : ∀ i j : Fin 5, G i j = 1 →
      ∃ i' : Fin 5, i' ≠ i ∧ G i' j = 1 ∧ ∀ k, G k j = 1 → k = i ∨ k = i' := by
    intro i j hij
    rcases col_two_ones j with ⟨a, b, hab, ha, hb, hall⟩
    rcases hall i hij with rfl | rfl
    · exact ⟨b, hab.symm, hb, hall⟩
    · exact ⟨a, hab, ha, fun k hk => (hall k hk).symm⟩
  -- Walk the 5-cycle starting at v₀ = 0
  let v₀ : Fin 5 := 0
  rcases col_two_ones v₀ with ⟨e₀, e₄, he04, hGe0v0, hGe4v0, hcol_v0⟩
  rcases row_other e₀ v₀ hGe0v0 with ⟨v₁, hv10, hGe0v1, hrow_e0⟩
  rcases row_other e₄ v₀ hGe4v0 with ⟨v₄, hv40, hGe4v4, hrow_e4⟩
  have hv14 : v₁ ≠ v₄ := by
    intro heq; subst heq
    rcases hdist e₀ e₄ he04 with ⟨j, hj⟩
    rcases h01 e₀ j with h0 | h1 <;> rcases h01 e₄ j with h0' | h1'
    · exact hj (h0.trans h0'.symm)
    · rcases hrow_e4 j h1' with rfl | rfl
      · exact hj (hGe0v0.trans hGe4v0.symm)
      · exact hj (hGe0v1.trans hGe4v4.symm)
    · rcases hrow_e0 j h1 with rfl | rfl
      · exact hj (hGe0v0.trans hGe4v0.symm)
      · exact hj (hGe0v1.trans hGe4v4.symm)
    · exact hj (h1.trans h1'.symm)
  rcases col_other e₀ v₁ hGe0v1 with ⟨e₁, he10, hGe1v1, hcol_v1⟩
  have he14 : e₁ ≠ e₄ := by
    intro heq; subst heq
    rcases hrow_e4 v₁ hGe1v1 with h | h
    · exact hv10 h
    · exact hv14 h
  rcases row_other e₁ v₁ hGe1v1 with ⟨v₂, hv21, hGe1v2, hrow_e1⟩
  have hv20 : v₂ ≠ v₀ := by
    intro heq; subst heq
    rcases hcol_v0 e₁ hGe1v2 with h | h
    · exact he10 h
    · exact he14 h
  -- v₂ ≠ v₄ (otherwise {v₀, v₁, v₄} is a C₃, forcing the remaining 2 rows to be equal!)
  have hv24 : v₂ ≠ v₄ := by
    intro heq; subst heq
    -- Remaining 2 rows outside {e₀, e₁, e₄}
    let E3 : Finset (Fin 5) := {e₀, e₁, e₄}
    have hE3_card : E3.card = 3 := by
      simp [E3, Finset.card_insert_of_notMem, he10.symm, he04, he14]
    have hEc_card : E3ᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hE3_card]
    obtain ⟨ea, eb, heab, hEc_eq⟩ := Finset.card_eq_two.mp hEc_card
    have hnot_in_V3 : ∀ r ∈ E3ᶜ, G r v₀ = 0 ∧ G r v₁ = 0 ∧ G r v₂ = 0 := by
      intro r hr
      have hrE3 : r ∉ E3 := Finset.mem_compl.mp hr
      have hne0 : r ≠ e₀ := fun h => hrE3 (by simp [E3, h])
      have hne1 : r ≠ e₁ := fun h => hrE3 (by simp [E3, h])
      have hne4 : r ≠ e₄ := fun h => hrE3 (by simp [E3, h])
      refine ⟨(h01 r v₀).resolve_right fun h => ?_,
              (h01 r v₁).resolve_right fun h => ?_,
              (h01 r v₂).resolve_right fun h => ?_⟩
      · rcases hcol_v0 r h with h' | h' <;> first | exact hne0 h' | exact hne4 h'
      · rcases hcol_v1 r h with h' | h' <;> first | exact hne0 h' | exact hne1 h'
      · -- col v₂ (= v₄) already has 1s at e₄ and e₁!
        rcases col_other e₄ v₂ hGe4v4 with ⟨e', he'4, hGe'v2, hcol_v2⟩
        have he'1 : e' = e₁ := ((hcol_v2 e₁ hGe1v2).resolve_left he14).symm
        subst he'1
        rcases hcol_v2 r h with h' | h' <;> first | exact hne4 h' | exact hne1 h'
    let V3 : Finset (Fin 5) := {v₀, v₁, v₂}
    have hV3_card : V3.card = 3 := by
      simp [V3, Finset.card_insert_of_notMem, hv10.symm, hv20.symm, hv21.symm]
    have hVc_card : V3ᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hV3_card]
    obtain ⟨u, w, huw, hVc_eq⟩ := Finset.card_eq_two.mp hVc_card
    have hboth1 : ∀ r ∈ E3ᶜ, ∀ j ∈ V3ᶜ, G r j = 1 := by
      intro r hr j hj
      have hz := hnot_in_V3 r hr
      have hsum : ∑ k ∈ V3ᶜ, G r k = 2 := by
        have htot := hrow r
        rw [← Finset.sum_compl_add_sum V3 (fun k => G r k)] at htot
        have hV3z : ∑ k ∈ V3, G r k = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          simp only [V3, Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl <;> tauto
        linarith
      rw [hVc_eq, Finset.sum_pair huw] at hsum
      rw [hVc_eq] at hj
      rcases Finset.mem_insert.mp hj with hj1 | hj2
      · rw [hj1]
        rcases h01 r u with h | h <;> rcases h01 r w with h' | h' <;> omega
      · rw [Finset.mem_singleton.mp hj2]
        rcases h01 r u with h | h <;> rcases h01 r w with h' | h' <;> omega
    rcases hdist ea eb heab with ⟨j, hj⟩
    by_cases hjV : j ∈ V3
    · have ha := hnot_in_V3 ea (by rw [hEc_eq]; simp)
      have hb := hnot_in_V3 eb (by rw [hEc_eq]; simp)
      simp only [V3, Finset.mem_insert, Finset.mem_singleton] at hjV
      rcases hjV with rfl | rfl | rfl <;> omega
    · have hjVc : j ∈ V3ᶜ := Finset.mem_compl.mpr hjV
      have ha := hboth1 ea (by rw [hEc_eq]; simp) j hjVc
      have hb := hboth1 eb (by rw [hEc_eq]; simp) j hjVc
      omega
  -- Now walk from v₄ via e₃ to v₃
  rcases col_other e₄ v₄ hGe4v4 with ⟨e₃, he34, hGe3v4, hcol_v4⟩
  have he30 : e₃ ≠ e₀ := by
    intro heq; subst heq
    rcases hrow_e0 v₄ hGe3v4 with h | h
    · exact hv40 h
    · exact hv14 h.symm
  have he31 : e₃ ≠ e₁ := by
    intro heq; subst heq
    rcases hrow_e1 v₄ hGe3v4 with h | h
    · exact hv14 h.symm
    · exact hv24 h.symm
  rcases row_other e₃ v₄ hGe3v4 with ⟨v₃, hv34, hGe3v3, hrow_e3⟩
  have hv30 : v₃ ≠ v₀ := by
    intro heq; subst heq
    rcases hcol_v0 e₃ hGe3v3 with h | h <;> first | exact he30 h | exact he34 h
  have hv31 : v₃ ≠ v₁ := by
    intro heq; subst heq
    rcases hcol_v1 e₃ hGe3v3 with h | h <;> first | exact he30 h | exact he31 h
  -- v₃ ≠ v₂ (else {v₀, v₁, v₂, v₄} is a C₄, leaving the 5th row with weight ≤ 1!)
  have hv32 : v₃ ≠ v₂ := by
    intro heq
    let E4 : Finset (Fin 5) := {e₀, e₁, e₃, e₄}
    have hE4_card : E4.card = 4 := by
      simp [E4, Finset.card_insert_of_notMem, he10.symm, he30.symm, he04, he31.symm, he14, he34]
    have hEc_card : E4ᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hE4_card]
    obtain ⟨e2, he2_eq⟩ := Finset.card_eq_one.mp hEc_card
    have he2_not : e2 ∉ E4 := Finset.mem_compl.mp (he2_eq ▸ Finset.mem_singleton_self e2)
    have hne0 : e2 ≠ e₀ := fun h => he2_not (by simp [E4, h])
    have hne1 : e2 ≠ e₁ := fun h => he2_not (by simp [E4, h])
    have hne3 : e2 ≠ e₃ := fun h => he2_not (by simp [E4, h])
    have hne4 : e2 ≠ e₄ := fun h => he2_not (by simp [E4, h])
    let V4 : Finset (Fin 5) := {v₀, v₁, v₂, v₄}
    have hV4_card : V4.card = 4 := by
      simp [V4, Finset.card_insert_of_notMem, hv10.symm, hv20.symm, hv40.symm, hv21.symm, hv14, hv24]
    have hV4z : ∀ j ∈ V4, G e2 j = 0 := by
      intro j hj
      simp only [V4, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | hj | hj | hj
      · rw [hj]; exact (h01 e2 v₀).resolve_right fun h => by rcases hcol_v0 e2 h with h' | h' <;> first | exact hne0 h' | exact hne4 h'
      · rw [hj]; exact (h01 e2 v₁).resolve_right fun h => by rcases hcol_v1 e2 h with h' | h' <;> first | exact hne0 h' | exact hne1 h'
      · rw [hj]; exact (h01 e2 v₂).resolve_right fun h => by
          rcases col_other e₁ v₂ hGe1v2 with ⟨e', he'1, _, hcol_v2⟩
          have he'3 : e' = e₃ := ((hcol_v2 e₃ (heq ▸ hGe3v3)).resolve_left he31).symm
          subst he'3
          rcases hcol_v2 e2 h with h' | h' <;> first | exact hne1 h' | exact hne3 h'
      · rw [hj]; exact (h01 e2 v₄).resolve_right fun h => by rcases hcol_v4 e2 h with h' | h' <;> first | exact hne4 h' | exact hne3 h'
    have hsum := hrow e2
    rw [← Finset.sum_compl_add_sum V4 (fun j => G e2 j)] at hsum
    have hz4 : ∑ j ∈ V4, G e2 j = 0 := Finset.sum_eq_zero hV4z
    have hVc_card : V4ᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hV4_card]
    have hle1 : ∑ j ∈ V4ᶜ, G e2 j ≤ 1 := by
      have h1 := Finset.sum_le_sum (s := V4ᶜ) (fun j _ => by rcases h01 e2 j with h | h <;> omega : ∀ j ∈ V4ᶜ, G e2 j ≤ 1)
      simpa [hVc_card] using h1
    omega
  -- Unique 5th row e₂ outside {e₀, e₁, e₃, e₄}
  let E4 : Finset (Fin 5) := {e₀, e₁, e₃, e₄}
  have hE4_card : E4.card = 4 := by
    simp [E4, Finset.card_insert_of_notMem, he10.symm, he30.symm, he04, he31.symm, he14, he34]
  have hEc_card : E4ᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hE4_card]
  obtain ⟨e₂, he2_eq⟩ := Finset.card_eq_one.mp hEc_card
  have he2_not : e₂ ∉ E4 := Finset.mem_compl.mp (he2_eq ▸ Finset.mem_singleton_self e₂)
  have he20 : e₂ ≠ e₀ := fun h => he2_not (by simp [E4, h])
  have he21 : e₂ ≠ e₁ := fun h => he2_not (by simp [E4, h])
  have he23 : e₂ ≠ e₃ := fun h => he2_not (by simp [E4, h])
  have he24 : e₂ ≠ e₄ := fun h => he2_not (by simp [E4, h])
  -- Build bijections ef = ![e₀, e₁, e₂, e₃, e₄] and vf = ![v₀, v₁, v₂, v₃, v₄]
  let ef : Fin 5 → Fin 5 := ![e₀, e₁, e₂, e₃, e₄]
  let vf : Fin 5 → Fin 5 := ![v₀, v₁, v₂, v₃, v₄]
  have hef_inj : ef.Injective := by
    intro a b hab
    by_contra hne
    fin_cases a <;> fin_cases b <;> simp [ef] at hne hab <;>
      first | exact he10 hab.symm | exact he10 hab
            | exact he20 hab.symm | exact he20 hab
            | exact he30 hab.symm | exact he30 hab
            | exact he04 hab | exact he04 hab.symm
            | exact he21 hab.symm | exact he21 hab
            | exact he31 hab.symm | exact he31 hab
            | exact he14 hab | exact he14 hab.symm
            | exact he23 hab | exact he23 hab.symm
            | exact he24 hab | exact he24 hab.symm
            | exact he34 hab | exact he34 hab.symm
  have hvf_inj : vf.Injective := by
    intro a b hab
    by_contra hne
    fin_cases a <;> fin_cases b <;> simp [vf] at hne hab <;>
      first | exact hv10 hab.symm | exact hv10 hab
            | exact hv20 hab.symm | exact hv20 hab
            | exact hv30 hab.symm | exact hv30 hab
            | exact hv40 hab.symm | exact hv40 hab
            | exact hv21 hab.symm | exact hv21 hab
            | exact hv31 hab.symm | exact hv31 hab
            | exact hv14 hab | exact hv14 hab.symm
            | exact hv32 hab.symm | exact hv32 hab
            | exact hv24 hab | exact hv24 hab.symm
            | exact hv34 hab | exact hv34 hab.symm
  let ePerm : Equiv.Perm (Fin 5) := Equiv.ofBijective ef (Finite.injective_iff_bijective.mp hef_inj)
  let vPerm : Equiv.Perm (Fin 5) := Equiv.ofBijective vf (Finite.injective_iff_bijective.mp hvf_inj)
  -- Determine row e₂: it has 0 at v₀, v₁, v₄, hence 1 at v₂ and v₃!
  have hGe2_z0 : G e₂ v₀ = 0 := (h01 e₂ v₀).resolve_right fun h => by rcases hcol_v0 e₂ h with h' | h' <;> first | exact he20 h' | exact he24 h'
  have hGe2_z1 : G e₂ v₁ = 0 := (h01 e₂ v₁).resolve_right fun h => by rcases hcol_v1 e₂ h with h' | h' <;> first | exact he20 h' | exact he21 h'
  have hGe2_z4 : G e₂ v₄ = 0 := (h01 e₂ v₄).resolve_right fun h => by rcases hcol_v4 e₂ h with h' | h' <;> first | exact he24 h' | exact he23 h'
  have hGe2_12 : G e₂ v₂ = 1 ∧ G e₂ v₃ = 1 := by
    have hsum : ∑ k : Fin 5, G e₂ (vPerm k) = 2 := by
      rw [Equiv.sum_comp vPerm]; exact hrow e₂
    rw [Fin.sum_univ_five] at hsum
    change G e₂ v₀ + G e₂ v₁ + G e₂ v₂ + G e₂ v₃ + G e₂ v₄ = 2 at hsum
    rw [hGe2_z0, hGe2_z1, hGe2_z4] at hsum
    rcases h01 e₂ v₂ with h | h <;> rcases h01 e₂ v₃ with h' | h' <;> omega
  refine ⟨ePerm, vPerm, fun i j => ?_⟩
  have hzero_of_not : ∀ (r : Fin 5) (a b : Fin 5), (∀ k, G r k = 1 → k = a ∨ k = b) →
      ∀ c, c ≠ a → c ≠ b → G r c = 0 := fun r a b hall c hca hcb =>
    (h01 r c).resolve_right fun h => by rcases hall c h with rfl | rfl <;> first | exact hca rfl | exact hcb rfl
  fin_cases i <;> fin_cases j <;>
    simp only [ePerm, vPerm, Equiv.ofBijective_apply, ef, vf] <;>
    first
    | exact hGe0v0 | exact hGe0v1 | exact hGe1v1 | exact hGe1v2
    | exact hGe2_12.1 | exact hGe2_12.2 | exact hGe3v3 | exact hGe3v4
    | exact hGe4v4 | exact hGe4v0
    | exact hGe2_z0 | exact hGe2_z1 | exact hGe2_z4
    | exact hzero_of_not e₀ v₀ v₁ hrow_e0 _ hv20 hv21
    | exact hzero_of_not e₀ v₀ v₁ hrow_e0 _ hv30 hv31
    | exact hzero_of_not e₀ v₀ v₁ hrow_e0 _ hv40 hv14.symm
    | exact hzero_of_not e₁ v₁ v₂ hrow_e1 _ hv10.symm hv20.symm
    | exact hzero_of_not e₁ v₁ v₂ hrow_e1 _ hv31 hv32
    | exact hzero_of_not e₁ v₁ v₂ hrow_e1 _ hv14.symm hv24.symm
    | exact hzero_of_not e₃ v₄ v₃ hrow_e3 _ hv40.symm hv30.symm
    | exact hzero_of_not e₃ v₄ v₃ hrow_e3 _ hv14 hv31.symm
    | exact hzero_of_not e₃ v₄ v₃ hrow_e3 _ hv24 hv32.symm
    | exact hzero_of_not e₄ v₀ v₄ hrow_e4 _ hv10 hv14
    | exact hzero_of_not e₄ v₀ v₄ hrow_e4 _ hv20 hv24
    | exact hzero_of_not e₄ v₀ v₄ hrow_e4 _ hv30 hv34

private lemma m5_equiv_M6 (A : Matrix (Fin 6) (Fin 6) ℤ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hdet : |A.det| = 64)
    (hTE : OMA.S_arxiv_2504_05930.IsTEInterlace A) :
    OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₆ A := by
  rcases exists_norm_adj_W (by norm_num : 1 ≤ 5) A hpm hdet hTE with ⟨W, hAW, hWA, hW_adj, hW_col⟩
  -- Step 1: No column has k_c = 2 (by cofactor_descent + no_m4)
  have hW_le1 : ∀ j c : Fin 6, |W j c| ≤ 1 := by
    intro j c
    rcases hW_col c with ⟨k, hk1 | hk2, hkall⟩
    · subst hk1
      rcases hkall j with h0 | h1
      · simp [h0]
      · simp [h1]
    · subst hk2
      exfalso
      have hex : ∃ j₀ : Fin 6, W j₀ c ≠ 0 := by
        by_contra hall; push Not at hall
        have hcc := congrArg (fun X => X c c) hAW
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcc
        have : ∑ j, A c j * W j c = 0 := Finset.sum_eq_zero fun j _ => by simp [hall j]
        omega
      rcases hex with ⟨j₀, hj₀⟩
      have h2 : |W j₀ c| = 2 := (hkall j₀).resolve_left hj₀
      have hsub_det : |(A.submatrix c.succAbove j₀.succAbove).det| = 32 := by
        rw [← abs_adjugate_eq_abs_submatrix, hW_adj j₀ c, h2]; norm_num
      have hTE5 := cofactor_descent (by norm_num : 1 ≤ 5) A hpm hTE c j₀ hsub_det
      exact no_m4 (A.submatrix c.succAbove j₀.succAbove) (fun i j => hpm _ _) hsub_det hTE5
  -- Step 2: Every entry of W is nonzero (hence ±1)
  have hW_nz : ∀ j c : Fin 6, W j c ≠ 0 := no_zero_entry_W_fin6 A W hpm hdet hAW hW_le1
  have hW_pm : ∀ j c : Fin 6, W j c = 1 ∨ W j c = -1 := by
    intro j c
    have h1 := hW_le1 j c
    have h2 := hW_nz j c
    have : |W j c| = 1 := by have := abs_pos.mpr h2; omega
    exact eq_or_eq_neg_of_abs_eq this
  -- Step 3: Find the unique j₀ with A 0 j₀ * W j₀ 0 = -1
  have h00 := congrArg (fun X => X 0 0) hAW
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hex_j0 : ∃ j₀ : Fin 6, A 0 j₀ * W j₀ 0 = -1 ∧ ∀ j ≠ j₀, A 0 j * W j 0 = 1 := by
    have hex : ∃ j₀ : Fin 6, A 0 j₀ * W j₀ 0 = -1 := by
      by_contra hall; push Not at hall
      have hall1 : ∀ j : Fin 6, A 0 j * W j 0 = 1 := fun j =>
        (pm1_mul (hpm 0 j) (hW_pm j 0)).resolve_right (hall j)
      have : ∑ j : Fin 6, A 0 j * W j 0 = 6 := by simp [hall1]
      omega
    rcases hex with ⟨j₀, hj₀⟩
    refine ⟨j₀, hj₀, fun j hj => ?_⟩
    by_contra hne1
    have hj_m1 : A 0 j * W j 0 = -1 := (pm1_mul (hpm 0 j) (hW_pm j 0)).resolve_left hne1
    have hrest : ∑ k ∈ (Finset.univ.erase j₀).erase j, A 0 k * W k 0 ≤ 4 := by
      have hle := Finset.sum_le_sum (s := (Finset.univ.erase j₀).erase j)
        (fun k _ => by rcases pm1_mul (hpm 0 k) (hW_pm k 0) with h | h <;> omega :
          ∀ k ∈ (Finset.univ.erase j₀).erase j, A 0 k * W k 0 ≤ 1)
      have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      simp only [Finset.sum_const, Finset.card_erase_of_mem hj_mem,
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin] at hle
      norm_num at hle; exact hle
    have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ hj_mem, hj₀, hj_m1] at h00
    omega
  rcases hex_j0 with ⟨j₀, hj₀_m1, hj₀_rest⟩
  -- Resign A into A' with row 0 = 1, col j₀ = 1
  let δ : Fin 6 → ℤ := fun j => A 0 j
  let ε : Fin 6 → ℤ := fun r => A r j₀ * A 0 j₀
  have hδ : ∀ j, δ j = 1 ∨ δ j = -1 := fun j => hpm 0 j
  have hε : ∀ r, ε r = 1 ∨ ε r = -1 := fun r => pm1_mul (hpm r j₀) (hpm 0 j₀)
  let A' : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun r j => ε r * δ j * A r j
  let W' : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun j r => δ j * ε r * W j r
  have hA'_pm : ∀ r j, A' r j = 1 ∨ A' r j = -1 := fun r j => pm1_mul (pm1_mul (hε r) (hδ j)) (hpm r j)
  have hW'_le1 : ∀ j r, |W' j r| ≤ 1 := by
    intro j r
    simp only [W', Matrix.of_apply, abs_mul, pm1_abs (hδ j), pm1_abs (hε r), one_mul]
    exact hW_le1 j r
  have hA'_det : |A'.det| = 64 := by rw [abs_det_resigned A ε δ hε hδ, hdet]
  have hA'W' : A' * W' = (4 : ℤ) • 1 := by
    ext r c
    have h := congrArg (fun X => X r c) hAW
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, A', W', Matrix.of_apply] at h ⊢
    have hfac : ∑ j : Fin 6, ε r * δ j * A r j * (δ j * ε c * W j c) =
        ε r * ε c * ∑ j : Fin 6, A r j * W j c := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      have hdj := pm1_sq (hδ j)
      calc ε r * δ j * A r j * (δ j * ε c * W j c)
          = ε r * ε c * ((δ j * δ j) * (A r j * W j c)) := by ring
        _ = ε r * ε c * (A r j * W j c) := by rw [hdj, one_mul]
    rw [hfac, h]
    by_cases hrc : r = c
    · subst hrc
      have hsq := pm1_sq (hε r)
      simp only [if_true, mul_one]
      rw [hsq, one_mul]
    · simp [hrc]
  have hW'A' : W' * A' = (4 : ℤ) • 1 := by
    ext r c
    have h := congrArg (fun X => X r c) hWA
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, A', W', Matrix.of_apply] at h ⊢
    have hfac : ∑ j : Fin 6, δ r * ε j * W r j * (ε j * δ c * A j c) =
        δ r * δ c * ∑ j : Fin 6, W r j * A j c := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      have hej := pm1_sq (hε j)
      calc δ r * ε j * W r j * (ε j * δ c * A j c)
          = δ r * δ c * ((ε j * ε j) * (W r j * A j c)) := by ring
        _ = δ r * δ c * (W r j * A j c) := by rw [hej, one_mul]
    rw [hfac, h]
    by_cases hrc : r = c
    · subst hrc
      have hsq := pm1_sq (hδ r)
      simp only [if_true, mul_one]
      rw [hsq, one_mul]
    · simp [hrc]
  have hA'_row0 : ∀ j, A' 0 j = 1 := by
    intro j; simp only [A', Matrix.of_apply, ε, δ]
    have h1 := pm1_sq (hpm 0 j₀); have h2 := pm1_sq (hpm 0 j)
    calc A 0 j₀ * A 0 j₀ * A 0 j * A 0 j = (A 0 j₀ * A 0 j₀) * (A 0 j * A 0 j) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hA'_col0 : ∀ r, A' r j₀ = 1 := by
    intro r; simp only [A', Matrix.of_apply, ε, δ]
    have h1 := pm1_sq (hpm r j₀); have h2 := pm1_sq (hpm 0 j₀)
    calc A r j₀ * A 0 j₀ * A 0 j₀ * A r j₀ = (A r j₀ * A r j₀) * (A 0 j₀ * A 0 j₀) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  have hW'_col0 : ∀ j : Fin 6, W' j 0 = if j = j₀ then -1 else 1 := by
    intro j
    simp only [W', Matrix.of_apply, ε, δ, pm1_sq (hpm 0 j₀), mul_one]
    by_cases hj : j = j₀
    · subst hj; simpa using hj₀_m1
    · simp only [if_neg hj]; exact hj₀_rest j hj
  -- Define 5×5 0-1 matrix G on rows i.succ and cols j₀.succAbove k
  let G : Matrix (Fin 5) (Fin 5) ℤ :=
    Matrix.of fun i k => if A' i.succ (j₀.succAbove k) = -1 then 1 else 0
  have hG01 : ∀ i k, G i k = 0 ∨ G i k = 1 := fun i k => by
    simp only [G, Matrix.of_apply]; split_ifs <;> simp
  have hA'_from_G : ∀ i k : Fin 5, A' i.succ (j₀.succAbove k) = 1 - 2 * G i k := by
    intro i k
    simp only [G, Matrix.of_apply]
    rcases hA'_pm i.succ (j₀.succAbove k) with h | h <;> rw [h] <;> decide
  have hG_row : ∀ i : Fin 5, ∑ k : Fin 5, G i k = 2 := by
    intro i
    have hi0 := congrArg (fun X => X i.succ 0) hA'W'
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      if_neg (Fin.succ_ne_zero i), smul_eq_mul, mul_zero] at hi0
    rw [Fin.sum_univ_succAbove _ j₀] at hi0
    rw [hA'_col0, hW'_col0 j₀, if_pos rfl, mul_neg_one] at hi0
    have hrest : ∑ k : Fin 5, A' i.succ (j₀.succAbove k) * W' (j₀.succAbove k) 0 =
        ∑ k : Fin 5, (1 - 2 * G i k) := by
      apply Finset.sum_congr rfl; intro k _
      rw [hW'_col0 (j₀.succAbove k), if_neg (Fin.succAbove_ne j₀ k), mul_one, hA'_from_G]
    rw [hrest, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum] at hi0
    norm_num at hi0
    omega
  have hG_dist : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → ∃ k : Fin 5, G i₁ k ≠ G i₂ k := by
    intro i₁ i₂ hne
    by_contra hall; push Not at hall
    have hrow_eq : A' i₁.succ = A' i₂.succ := by
      ext j
      by_cases hj : j = j₀
      · subst hj; rw [hA'_col0, hA'_col0]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [hA'_from_G, hA'_from_G, hall k]
    have hdet0 : A'.det = 0 := Matrix.det_zero_of_row_eq (fun h => hne (Fin.succ_injective _ h)) hrow_eq
    rw [hdet0, abs_zero] at hA'_det
    omega
  have hG_col_ge2 : ∀ k : Fin 5, 2 ≤ ∑ i : Fin 5, G i k := by
    intro k
    have hge0 : ∀ i : Fin 5, 0 ≤ G i k := fun i => by rcases hG01 i k with h | h <;> omega
    by_contra hlt
    push Not at hlt
    have h01_sum : ∑ i : Fin 5, G i k = 0 ∨ ∑ i : Fin 5, G i k = 1 := by
      have : 0 ≤ ∑ i : Fin 5, G i k := Finset.sum_nonneg fun i _ => hge0 i
      omega
    rcases h01_sum with h0 | h1
    · have hall0 : ∀ i : Fin 5, G i k = 0 := fun i => by
        have := Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hge0 r) |>.mp h0 i (Finset.mem_univ i)
        exact this
      have hcol_eq : ∀ r : Fin 6, A' r (j₀.succAbove k) = A' r j₀ := by
        intro r
        refine Fin.cases ?_ (fun i => ?_) r
        · rw [hA'_row0, hA'_row0]
        · rw [hA'_col0, hA'_from_G, hall0 i]; norm_num
      have hdet0 : A'.det = 0 :=
        Matrix.det_zero_of_column_eq (Fin.succAbove_ne j₀ k) hcol_eq
      rw [hdet0, abs_zero] at hA'_det; omega
    · have hex1 : ∃ i₀ : Fin 5, G i₀ k = 1 ∧ ∀ i ≠ i₀, G i k = 0 := by
        have hex : ∃ i₀ : Fin 5, G i₀ k = 1 := by
          by_contra hall; push Not at hall
          have hz : ∀ i : Fin 5, G i k = 0 := fun i => (hG01 i k).resolve_right (hall i)
          have : ∑ i : Fin 5, G i k = 0 := Finset.sum_eq_zero fun i _ => hz i
          omega
        rcases hex with ⟨i₀, hi₀⟩
        refine ⟨i₀, hi₀, fun i hi => ?_⟩
        by_contra hnz
        have hi1 : G i k = 1 := (hG01 i k).resolve_left hnz
        have hge2 : G i₀ k + G i k ≤ ∑ r : Fin 5, G r k := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ ({i₀, i} : Finset (Fin 5))) (fun r _ _ => hge0 r)
          rw [Finset.sum_pair hi.symm] at hle; exact hle
        omega
      rcases hex1 with ⟨i₀, _, hi_others⟩
      -- Apply no_hamming1_of_W_le1 to A'ᵀ and W'ᵀ on rows (j₀.succAbove k) and j₀, differing only at i₀.succ!
      have hATWT : A'.transpose * W'.transpose = (4 : ℤ) • 1 := by
        rw [← Matrix.transpose_mul, hW'A', Matrix.transpose_smul, Matrix.transpose_one]
      have hagree : ∀ r ≠ i₀.succ, A'.transpose (j₀.succAbove k) r = (1 : ℤ) * A'.transpose j₀ r := by
        intro r
        refine Fin.cases ?_ (fun i => ?_) r <;> intro hr
        · simp only [Matrix.transpose_apply, one_mul, hA'_row0]
        · have hi_ne : i ≠ i₀ := fun h => hr (by rw [h])
          simp only [Matrix.transpose_apply, one_mul]
          rw [hA'_col0, hA'_from_G, hi_others i hi_ne]; norm_num
      exact no_hamming1_of_W_le1 A'.transpose W'.transpose hATWT
        (fun j r => hW'_le1 r j) (j₀.succAbove k) j₀ (Fin.succAbove_ne j₀ k)
        1 (Or.inl rfl) i₀.succ hagree (fun i j => hA'_pm j i)
  have hG_col : ∀ k : Fin 5, ∑ i : Fin 5, G i k = 2 := by
    have htot : ∑ k : Fin 5, ∑ i : Fin 5, G i k = 10 := by
      rw [Finset.sum_comm]
      simp [hG_row]
    intro k
    by_contra hne
    have hge3 : 3 ≤ ∑ i : Fin 5, G i k := by have := hG_col_ge2 k; omega
    have hrest : 8 ≤ ∑ j ∈ Finset.univ.erase k, ∑ i : Fin 5, G i j := by
      have hle := Finset.sum_le_sum (s := Finset.univ.erase k) (fun j _ => hG_col_ge2 j)
      have hc : (Finset.univ.erase k).card = 4 := by simp
      rw [Finset.sum_const, hc] at hle
      exact le_trans (by decide) hle
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at htot
    omega
  -- Apply C₅ classification to G
  rcases regular2_fin5_is_C5 G hG01 hG_row hG_col hG_dist with ⟨eP, vP, hC5⟩
  -- Build explicit permutations σ, τ : Fin 6 ≃ Fin 6 sending A' to M₆!
  let m6Row : Fin 5 → Fin 5 := ![3, 2, 1, 0, 4]
  have hm6Row_inv : ∀ i : Fin 5, m6Row (m6Row i) = i := by intro i; fin_cases i <;> decide
  let m6RowPerm : Equiv.Perm (Fin 5) := ⟨m6Row, m6Row, hm6Row_inv, hm6Row_inv⟩
  let σA : Fin 6 ≃ Fin 6 :=
    Equiv.ofBijective
      (fun r : Fin 6 => Fin.cases (0 : Fin 6) (fun i => (m6RowPerm (eP.symm i)).succ) r)
      (Finite.injective_iff_bijective.mp fun r₁ r₂ => by
        refine Fin.cases ?_ (fun i₁ => ?_) r₁ <;> refine Fin.cases ?_ (fun i₂ => ?_) r₂ <;> intro h
        · rfl
        · simp only [Fin.cases_zero, Fin.cases_succ] at h
          exact (Fin.succ_ne_zero _ h.symm).elim
        · simp only [Fin.cases_zero, Fin.cases_succ] at h
          exact (Fin.succ_ne_zero _ h).elim
        · simp only [Fin.cases_succ, Fin.succ_inj] at h
          exact congrArg Fin.succ (eP.symm.injective (m6RowPerm.injective h)))
  let τA_inv : Fin 6 ≃ Fin 6 :=
    Equiv.ofBijective
      (fun j : Fin 6 => Fin.cases j₀ (fun k => j₀.succAbove (vP k)) j)
      (Finite.injective_iff_bijective.mp fun j₁ j₂ => by
        refine Fin.cases ?_ (fun k₁ => ?_) j₁ <;> refine Fin.cases ?_ (fun k₂ => ?_) j₂ <;> intro h
        · rfl
        · simp only [Fin.cases_zero, Fin.cases_succ] at h
          exact (Fin.succAbove_ne j₀ (vP k₂) h.symm).elim
        · simp only [Fin.cases_zero, Fin.cases_succ] at h
          exact (Fin.succAbove_ne j₀ (vP k₁) h).elim
        · simp only [Fin.cases_succ] at h
          exact congrArg Fin.succ (vP.injective (Fin.succAbove_right_injective h)))
  let τA : Fin 6 ≃ Fin 6 := τA_inv.symm
  have hM6_C5 : ∀ i k : Fin 5,
      OMA.S_arxiv_2504_05930.M₆ (m6Row i).succ k.succ = if k = i ∨ k = i + 1 then -1 else 1 := by
    decide
  refine ⟨σA, τA, ε, δ, hε, hδ, fun r j => ?_⟩
  have hA_from_A' : A r j = ε r * δ j * A' r j := by
    simp only [A', Matrix.of_apply]
    have h1 := pm1_sq (hε r); have h2 := pm1_sq (hδ j)
    calc A r j = (ε r * ε r) * (δ j * δ j) * A r j := by rw [h1, h2, one_mul, one_mul]
      _ = ε r * δ j * (ε r * δ j * A r j) := by ring
  rw [hA_from_A']
  congr 1
  refine Fin.cases ?_ (fun i => ?_) r
  · rw [hA'_row0 j]
    have hσ0 : σA 0 = 0 := rfl
    rw [hσ0]
    have hM6_0 : ∀ c : Fin 6, OMA.S_arxiv_2504_05930.M₆ 0 c = 1 := by decide
    exact (hM6_0 _).symm
  · by_cases hj : j = j₀
    · rw [hj, hA'_col0]
      have hτ0 : τA j₀ = 0 := by
        show τA_inv.symm j₀ = 0
        rw [Equiv.symm_apply_eq]; rfl
      rw [hτ0]
      have hM6_c0 : ∀ x : Fin 6, OMA.S_arxiv_2504_05930.M₆ x 0 = 1 := by decide
      exact (hM6_c0 _).symm
    · obtain ⟨k, hk_eq⟩ := Fin.exists_succAbove_eq hj
      rw [← hk_eq]
      have hσi : σA i.succ = (m6Row (eP.symm i)).succ := rfl
      have hτk : τA (j₀.succAbove k) = (vP.symm k).succ := by
        show τA_inv.symm (j₀.succAbove k) = (vP.symm k).succ
        rw [Equiv.symm_apply_eq]
        change j₀.succAbove k = j₀.succAbove (vP (vP.symm k))
        rw [Equiv.apply_symm_apply]
      rw [hσi, hτk, hM6_C5, hA'_from_G]
      have hG_ik : G i k = if vP.symm k = eP.symm i ∨ vP.symm k = eP.symm i + 1 then 1 else 0 := by
        have h := hC5 (eP.symm i) (vP.symm k)
        simpa using h
      rw [hG_ik]
      split_ifs <;> norm_num

end Arxiv250405930R1H1

theorem OMA.solution : OMA.R_arxiv_2504_05930_R1.H1 := by
  intro m hm B hB01 hBdet hTE
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j => Fin.cases (1 : ℤ) (fun i' => Fin.cases (1 : ℤ) (fun j' => 1 - 2 * B i' j') j) i
  have hpm : ∀ i j : Fin (m + 1), A i j = 1 ∨ A i j = -1 := by
    intro i j
    refine Fin.cases (Or.inl rfl) (fun i' => Fin.cases (Or.inl rfl) (fun j' => ?_) j) i
    simp only [A, Matrix.of_apply, Fin.cases_succ]
    rcases hB01 i' j' with h | h <;> rw [h] <;> simp
  have hdet : |A.det| = 2 ^ (m + 1) := by
    rw [Arxiv250405930R1H1.det_borderedCore B, hBdet, pow_succ]
  rcases hm with rfl | rfl
  · exact (Arxiv250405930R1H1.no_m4 A hpm hdet hTE).elim
  · exact Arxiv250405930R1H1.m5_equiv_M6 A hpm hdet hTE
