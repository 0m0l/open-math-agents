import OMAStatements.S_mo_208366

namespace Mo208366Proof

open Matrix Polynomial LaurentPolynomial OMA.S_mo_208366
open scoped MatrixGroups

noncomputable section

/-- Construct an element of `SL(2, R)` from its four entries and determinant `1`. -/
private def slMk {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) : SL(2, R) :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

private lemma slMk_apply_00 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    (slMk a b c d h) 0 0 = a := rfl

private lemma slMk_apply_01 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    (slMk a b c d h) 0 1 = b := rfl

private lemma slMk_apply_10 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    (slMk a b c d h) 1 0 = c := rfl

private lemma slMk_apply_11 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    (slMk a b c d h) 1 1 = d := rfl

private lemma evalA_apply (u : (LaurentSeries ℂ)ˣ) (A : SL(2, LaurentPolynomial ℂ)) (i j : Fin 2) :
    (evalA u A) i j = LaurentPolynomial.eval₂ HahnSeries.C u (A i j) := rfl

private lemma evalP_apply (u : (LaurentSeries ℂ)ˣ) (P : SL(2, Polynomial ℂ)) (i j : Fin 2) :
    (evalP u P) i j = Polynomial.eval₂RingHom HahnSeries.C (u : LaurentSeries ℂ) (P i j) := rfl

private lemma inv_sl2_val {R : Type*} [CommRing R] (M : SL(2, R)) :
    (M⁻¹ : SL(2, R)).1 = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

private lemma inv_transpose_sl2 {R : Type*} [CommRing R] (M : SL(2, R)) :
    ((M⁻¹ : SL(2, R)).transpose : SL(2, R)).1 = !![M 1 1, -M 1 0; -M 0 1, M 0 0] := by
  ext i j
  change (M⁻¹ : SL(2, R)).1 j i = _
  rw [inv_sl2_val]
  fin_cases i <;> fin_cases j <;> rfl

private lemma neg_t_inv_pow (n : ℕ) :
    (((-t)⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) ^ n =
      (-1 : LaurentSeries ℂ) ^ n * ((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) ^ n := by
  have h1 : (((-t)⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      (-1 : LaurentSeries ℂ) * ((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) := by
    have hu : (-t)⁻¹ = -(t⁻¹) := by
      have h : (-t : (LaurentSeries ℂ)ˣ) * (-(t⁻¹) : (LaurentSeries ℂ)ˣ) = 1 := by
        apply Units.ext
        simp
      exact inv_eq_of_mul_eq_one_right h
    rw [hu]
    simp only [Units.val_neg]
    ring
  rw [h1, mul_pow]

private lemma neg_t_pow (n : ℕ) :
    (((-t : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ)) ^ n =
      (-1 : LaurentSeries ℂ) ^ n * ((t : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) ^ n := by
  have h1 : ((-t : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      (-1 : LaurentSeries ℂ) * ((t : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) := by
    simp only [Units.val_neg]
    ring
  rw [h1, mul_pow]

private lemma evalA_T_neg (u : (LaurentSeries ℂ)ˣ) (n : ℕ) :
    LaurentPolynomial.eval₂ HahnSeries.C u (T (-(n : ℤ))) =
      ((u⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) ^ n := by
  rw [LaurentPolynomial.eval₂_T, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, ← inv_pow, ← Units.val_inv_eq_inv_val]

private lemma evalA_T_nat (u : (LaurentSeries ℂ)ˣ) (n : ℕ) :
    LaurentPolynomial.eval₂ HahnSeries.C u (T (n : ℤ)) =
      ((u : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) ^ n := by
  rw [LaurentPolynomial.eval₂_T, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Part 1: Explicit compatible triple `(A, B, C)` violating both proposed factor identities. -/
private lemma part1 :
    ∃ (A : SL(2, LaurentPolynomial ℂ)) (B C : SL(2, Polynomial ℂ)),
      compatible A B C ∧
      evalP t⁻¹ B * ((evalP ((-t)⁻¹) B)⁻¹).transpose ≠ 1 ∧
      ((evalP (-t) C)⁻¹).transpose * evalP t C ≠ 1 := by
  let A : SL(2, LaurentPolynomial ℂ) := slMk 1 (T (-1)) 0 1 (by simp)
  let B : SL(2, Polynomial ℂ) := slMk (1 - X * (X - 1)) (X - 1) (-X) 1 (by ring)
  let C : SL(2, Polynomial ℂ) := slMk 1 1 0 1 (by ring)
  refine ⟨A, B, C, ?_, ?_, ?_⟩
  · unfold compatible
    apply Subtype.ext
    apply Matrix.ext; intro i j
    change (evalA t A) i j =
      ((evalP t⁻¹ B).1 * (((evalA (-t) A)⁻¹).transpose).1 * (evalP t C).1) i j
    rw [inv_transpose_sl2]
    have hAt : (evalA t A).1 = !![(1 : LaurentSeries ℂ), (t⁻¹ : (LaurentSeries ℂ)ˣ); 0, 1] := by
      apply Matrix.ext; intro r c
      rw [evalA_apply]
      fin_cases r <;> fin_cases c <;>
        simp [A, slMk, LaurentPolynomial.eval₂_T]
    have hAmt : (evalA (-t) A).1 = !![(1 : LaurentSeries ℂ), -((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ); 0, 1] := by
      apply Matrix.ext; intro r c
      rw [evalA_apply]
      fin_cases r <;> fin_cases c
      · simp [A, slMk]
      · change LaurentPolynomial.eval₂ HahnSeries.C (-t) (T (-1)) =
            -((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ)
        have h1 := evalA_T_neg (-t) 1
        have h2 := neg_t_inv_pow 1
        simp only [Nat.cast_one, pow_one] at h1 h2
        rw [h1, h2]
        ring
      · simp [A, slMk]
      · simp [A, slMk]
    have hBt : (evalP t⁻¹ B).1 =
        !![(1 : LaurentSeries ℂ) - (t⁻¹ : (LaurentSeries ℂ)ˣ) * ((t⁻¹ : (LaurentSeries ℂ)ˣ) - 1),
           (t⁻¹ : (LaurentSeries ℂ)ˣ) - 1;
           -((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ), 1] := by
      apply Matrix.ext; intro r c
      rw [evalP_apply]
      fin_cases r <;> fin_cases c <;> simp [B, slMk]
    have hCt : (evalP t C).1 = !![(1 : LaurentSeries ℂ), 1; 0, 1] := by
      apply Matrix.ext; intro r c
      rw [evalP_apply]
      fin_cases r <;> fin_cases c <;> simp [C, slMk]
    have hAmt00 : (evalA (-t) A) 0 0 = 1 := by rw [hAmt]; rfl
    have hAmt01 : (evalA (-t) A) 0 1 = -((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) := by
      rw [hAmt]; rfl
    have hAmt10 : (evalA (-t) A) 1 0 = 0 := by rw [hAmt]; rfl
    have hAmt11 : (evalA (-t) A) 1 1 = 1 := by rw [hAmt]; rfl
    rw [hBt, hCt, hAmt00, hAmt01, hAmt10, hAmt11]
    change (evalA t A).1 i j = _
    rw [hAt]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro heq
    have h10 : (evalP t⁻¹ B * ((evalP ((-t)⁻¹) B)⁻¹).transpose) 1 0 = (1 : SL(2, LaurentSeries ℂ)) 1 0 :=
      congr_fun (congr_fun (congr_arg Subtype.val heq) 1) 0
    change ((evalP t⁻¹ B).1 * (((evalP ((-t)⁻¹) B)⁻¹).transpose).1) 1 0 = 0 at h10
    rw [inv_transpose_sl2] at h10
    have hB10 : (evalP t⁻¹ B) 1 0 = -((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) := by
      rw [evalP_apply]; simp [B, slMk]
    have hB11 : (evalP t⁻¹ B) 1 1 = 1 := by
      rw [evalP_apply]; simp [B, slMk]
    have hBm01 : (evalP ((-t)⁻¹) B) 0 1 = -((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) - 1 := by
      rw [evalP_apply]
      have h1 := neg_t_inv_pow 1
      simp only [pow_one] at h1
      simp [B, slMk, h1]
      ring
    have hBm11 : (evalP ((-t)⁻¹) B) 1 1 = 1 := by
      rw [evalP_apply]; simp [B, slMk]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    change (evalP t⁻¹ B) 1 0 * (evalP ((-t)⁻¹) B) 1 1 +
        (evalP t⁻¹ B) 1 1 * -((evalP ((-t)⁻¹) B) 0 1) = 0 at h10
    rw [hB10, hB11, hBm01, hBm11] at h10
    have h1eq0 : (1 : LaurentSeries ℂ) = 0 := by linear_combination h10
    exact one_ne_zero h1eq0
  · intro heq
    have h01 : (((evalP (-t) C)⁻¹).transpose * evalP t C) 0 1 = (1 : SL(2, LaurentSeries ℂ)) 0 1 :=
      congr_fun (congr_fun (congr_arg Subtype.val heq) 0) 1
    change ((((evalP (-t) C)⁻¹).transpose).1 * (evalP t C).1) 0 1 = 0 at h01
    rw [inv_transpose_sl2] at h01
    have hCm10 : (evalP (-t) C) 1 0 = 0 := by rw [evalP_apply]; simp [C, slMk]
    have hCm11 : (evalP (-t) C) 1 1 = 1 := by rw [evalP_apply]; simp [C, slMk]
    have hC01 : (evalP t C) 0 1 = 1 := by rw [evalP_apply]; simp [C, slMk]
    have hC11 : (evalP t C) 1 1 = 1 := by rw [evalP_apply]; simp [C, slMk]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    change (evalP (-t) C) 1 1 * (evalP t C) 0 1 +
        -((evalP (-t) C) 1 0) * (evalP t C) 1 1 = 0 at h01
    rw [hCm10, hCm11, hC01, hC11] at h01
    have h1eq0 : (1 : LaurentSeries ℂ) = 0 := by linear_combination h01
    exact one_ne_zero h1eq0

/-- Part 2a: Compatible `(A, B, 1)` of arbitrary degree `n` with `(A(t)⁻¹) 0 1 = -t⁻ⁿ`. -/
private lemma part2a (n : ℕ) :
    ∃ (A : SL(2, LaurentPolynomial ℂ)) (B : SL(2, Polynomial ℂ)),
      compatible A B 1 ∧ (B 0 1).natDegree = n ∧
      ((evalA t A)⁻¹) 0 1 = -((↑(t⁻¹) : LaurentSeries ℂ) ^ n) := by
  let A : SL(2, LaurentPolynomial ℂ) := slMk 1 (T (-(n : ℤ))) 0 1 (by simp)
  let B : SL(2, Polynomial ℂ) :=
    slMk (1 + (-1 : Polynomial ℂ) ^ n * X ^ (2 * n)) (X ^ n)
      ((-1 : Polynomial ℂ) ^ n * X ^ n) 1 (by
        have h : X ^ n * ((-1 : Polynomial ℂ) ^ n * X ^ n) = (-1 : Polynomial ℂ) ^ n * X ^ (2 * n) := by
          rw [two_mul, pow_add]; ring
        linear_combination -h)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · unfold compatible
    rw [map_one, mul_one]
    apply Subtype.ext
    apply Matrix.ext; intro i j
    change (evalA t A) i j = ((evalP t⁻¹ B).1 * (((evalA (-t) A)⁻¹).transpose).1) i j
    rw [inv_transpose_sl2]
    set u : LaurentSeries ℂ := ((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ)
    have hAt : (evalA t A).1 = !![(1 : LaurentSeries ℂ), u ^ n; 0, 1] := by
      apply Matrix.ext; intro r c
      rw [evalA_apply]
      fin_cases r <;> fin_cases c
      · simp [A, slMk]
      · change LaurentPolynomial.eval₂ HahnSeries.C t (T (-(n : ℤ))) = u ^ n
        exact evalA_T_neg t n
      · simp [A, slMk]
      · simp [A, slMk]
    have hAmt00 : (evalA (-t) A) 0 0 = 1 := by rw [evalA_apply]; simp [A, slMk]
    have hAmt01 : (evalA (-t) A) 0 1 = (-1 : LaurentSeries ℂ) ^ n * u ^ n := by
      rw [evalA_apply]
      change LaurentPolynomial.eval₂ HahnSeries.C (-t) (T (-(n : ℤ))) = _
      rw [evalA_T_neg (-t) n, neg_t_inv_pow n]
    have hAmt10 : (evalA (-t) A) 1 0 = 0 := by rw [evalA_apply]; simp [A, slMk]
    have hAmt11 : (evalA (-t) A) 1 1 = 1 := by rw [evalA_apply]; simp [A, slMk]
    have hBt : (evalP t⁻¹ B).1 =
        !![1 + (-1 : LaurentSeries ℂ) ^ n * u ^ (2 * n), u ^ n;
           (-1 : LaurentSeries ℂ) ^ n * u ^ n, 1] := by
      apply Matrix.ext; intro r c
      rw [evalP_apply]
      fin_cases r <;> fin_cases c <;> simp [B, slMk, u, Polynomial.eval₂_pow]
    rw [hBt, hAmt00, hAmt01, hAmt10, hAmt11]
    change (evalA t A).1 i j = _
    rw [hAt]
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two, two_mul, pow_add]; try ring)
  · change (X ^ n : Polynomial ℂ).natDegree = n
    exact Polynomial.natDegree_X_pow n
  · rw [inv_sl2_val]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [evalA_apply]
    change -(LaurentPolynomial.eval₂ HahnSeries.C t (T (-(n : ℤ)))) = _
    rw [evalA_T_neg t n]

/-- Part 2b: Compatible `(A, 1, C)` of arbitrary degree `n`. -/
private lemma part2b (n : ℕ) :
    ∃ (A : SL(2, LaurentPolynomial ℂ)) (C : SL(2, Polynomial ℂ)),
      compatible A 1 C ∧ (C 0 1).natDegree = n := by
  let A : SL(2, LaurentPolynomial ℂ) := slMk 1 (T (n : ℤ)) 0 1 (by simp)
  let C : SL(2, Polynomial ℂ) :=
    slMk 1 (X ^ n) ((-1 : Polynomial ℂ) ^ n * X ^ n)
      (1 + (-1 : Polynomial ℂ) ^ n * X ^ (2 * n)) (by
        have h : X ^ n * ((-1 : Polynomial ℂ) ^ n * X ^ n) = (-1 : Polynomial ℂ) ^ n * X ^ (2 * n) := by
          rw [two_mul, pow_add]; ring
        linear_combination -h)
  refine ⟨A, C, ?_, ?_⟩
  · unfold compatible
    rw [map_one, one_mul]
    apply Subtype.ext
    apply Matrix.ext; intro i j
    change (evalA t A) i j = ((((evalA (-t) A)⁻¹).transpose).1 * (evalP t C).1) i j
    rw [inv_transpose_sl2]
    set u : LaurentSeries ℂ := ((t : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ)
    have hAt : (evalA t A).1 = !![(1 : LaurentSeries ℂ), u ^ n; 0, 1] := by
      apply Matrix.ext; intro r c
      rw [evalA_apply]
      fin_cases r <;> fin_cases c
      · simp [A, slMk]
      · change LaurentPolynomial.eval₂ HahnSeries.C t (T (n : ℤ)) = u ^ n
        exact evalA_T_nat t n
      · simp [A, slMk]
      · simp [A, slMk]
    have hAmt00 : (evalA (-t) A) 0 0 = 1 := by rw [evalA_apply]; simp [A, slMk]
    have hAmt01 : (evalA (-t) A) 0 1 = (-1 : LaurentSeries ℂ) ^ n * u ^ n := by
      rw [evalA_apply]
      change LaurentPolynomial.eval₂ HahnSeries.C (-t) (T (n : ℤ)) = _
      rw [evalA_T_nat (-t) n, neg_t_pow n]
    have hAmt10 : (evalA (-t) A) 1 0 = 0 := by rw [evalA_apply]; simp [A, slMk]
    have hAmt11 : (evalA (-t) A) 1 1 = 1 := by rw [evalA_apply]; simp [A, slMk]
    have hCt : (evalP t C).1 =
        !![1, u ^ n;
           (-1 : LaurentSeries ℂ) ^ n * u ^ n, 1 + (-1 : LaurentSeries ℂ) ^ n * u ^ (2 * n)] := by
      apply Matrix.ext; intro r c
      rw [evalP_apply]
      fin_cases r <;> fin_cases c <;> simp [C, slMk, u, Polynomial.eval₂_pow]
    rw [hCt, hAmt00, hAmt01, hAmt10, hAmt11]
    change (evalA t A).1 i j = _
    rw [hAt]
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two, two_mul, pow_add]; try ring)
  · change (X ^ n : Polynomial ℂ).natDegree = n
    exact Polynomial.natDegree_X_pow n

/-- Part 3: Compatible `(A, B, C)` where every degree-`k` coefficient matrix of `A(t)⁻¹` is singular. -/
private lemma part3 :
    ∃ (A : SL(2, LaurentPolynomial ℂ)) (B C : SL(2, Polynomial ℂ)),
      compatible A B C ∧
      ∀ k : ℤ, (Matrix.of fun i j => (((evalA t A)⁻¹) i j).coeff k).det = 0 := by
  let A : SL(2, LaurentPolynomial ℂ) :=
    slMk (T 1) 0 0 (T (-1)) (by rw [← LaurentPolynomial.T_add]; simp)
  let B : SL(2, Polynomial ℂ) := slMk 0 (-1) 1 0 (by ring)
  let C : SL(2, Polynomial ℂ) := slMk 0 (-1) 1 0 (by ring)
  refine ⟨A, B, C, ?_, ?_⟩
  · unfold compatible
    apply Subtype.ext
    apply Matrix.ext; intro i j
    change (evalA t A) i j =
      ((evalP t⁻¹ B).1 * (((evalA (-t) A)⁻¹).transpose).1 * (evalP t C).1) i j
    rw [inv_transpose_sl2]
    have hAt : (evalA t A).1 =
        !![((t : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ), 0; 0, (t⁻¹ : (LaurentSeries ℂ)ˣ)] := by
      apply Matrix.ext; intro r c
      rw [evalA_apply]
      fin_cases r <;> fin_cases c <;> simp [A, slMk, LaurentPolynomial.eval₂_T]
    have hAmt00 : (evalA (-t) A) 0 0 = -((t : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) := by
      rw [evalA_apply]
      change LaurentPolynomial.eval₂ HahnSeries.C (-t) (T 1) = _
      simp [LaurentPolynomial.eval₂_T]
    have hAmt01 : (evalA (-t) A) 0 1 = 0 := by rw [evalA_apply]; simp [A, slMk]
    have hAmt10 : (evalA (-t) A) 1 0 = 0 := by rw [evalA_apply]; simp [A, slMk]
    have hAmt11 : (evalA (-t) A) 1 1 = -((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) := by
      rw [evalA_apply]
      change LaurentPolynomial.eval₂ HahnSeries.C (-t) (T (-1)) = _
      have h1 := evalA_T_neg (-t) 1
      have h2 := neg_t_inv_pow 1
      simp only [Nat.cast_one, pow_one] at h1 h2
      rw [h1, h2]
      ring
    have hBt : (evalP t⁻¹ B).1 = !![(0 : LaurentSeries ℂ), -1; 1, 0] := by
      apply Matrix.ext; intro r c; rw [evalP_apply]; fin_cases r <;> fin_cases c <;> simp [B, slMk]
    have hCt : (evalP t C).1 = !![(0 : LaurentSeries ℂ), -1; 1, 0] := by
      apply Matrix.ext; intro r c; rw [evalP_apply]; fin_cases r <;> fin_cases c <;> simp [C, slMk]
    rw [hBt, hCt, hAmt00, hAmt01, hAmt10, hAmt11]
    change (evalA t A).1 i j = _
    rw [hAt]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro k
    rw [Matrix.det_fin_two]
    have hinv : ((evalA t A)⁻¹ : SL(2, LaurentSeries ℂ)).1 =
        !![((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ), 0; 0, (t : (LaurentSeries ℂ)ˣ)] := by
      rw [inv_sl2_val]
      apply Matrix.ext; intro r c
      fin_cases r <;> fin_cases c
      · change (evalA t A) 1 1 = _; rw [evalA_apply]; simp [A, slMk, LaurentPolynomial.eval₂_T]
      · change -((evalA t A) 0 1) = 0; rw [evalA_apply]; simp [A, slMk]
      · change -((evalA t A) 1 0) = 0; rw [evalA_apply]; simp [A, slMk]
      · change (evalA t A) 0 0 = _; rw [evalA_apply]; simp [A, slMk, LaurentPolynomial.eval₂_T]
    have h00 : ((evalA t A)⁻¹) 0 0 = (t⁻¹ : (LaurentSeries ℂ)ˣ) := by rw [hinv]; rfl
    have h01 : ((evalA t A)⁻¹) 0 1 = 0 := by rw [hinv]; rfl
    have h10 : ((evalA t A)⁻¹) 1 0 = 0 := by rw [hinv]; rfl
    have h11 : ((evalA t A)⁻¹) 1 1 = (t : (LaurentSeries ℂ)ˣ) := by rw [hinv]; rfl
    simp only [Matrix.of_apply, h00, h01, h10, h11, HahnSeries.coeff_zero, mul_zero, sub_zero]
    have ht_eq : ((t : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = HahnSeries.single 1 1 := rfl
    have ht_inv_eq : ((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = HahnSeries.single (-1) 1 := by
      have hmul : (HahnSeries.single (1 : ℤ) (1 : ℂ)) * (HahnSeries.single (-1 : ℤ) (1 : ℂ)) = 1 := by
        rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
      have h1 : (t : LaurentSeries ℂ) * ((t⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = 1 := by
        exact_mod_cast Units.mul_inv t
      have h2 : (t : LaurentSeries ℂ) * HahnSeries.single (-1) 1 = 1 := hmul
      exact mul_left_cancel₀ t.ne_zero (h1.trans h2.symm)
    rw [ht_eq, ht_inv_eq, HahnSeries.coeff_single, HahnSeries.coeff_single]
    by_cases hk : k = 1
    · subst hk; simp
    · simp [hk]

private lemma main_proof :
    (∃ (A : SL(2, LaurentPolynomial ℂ)) (B C : SL(2, Polynomial ℂ)),
      compatible A B C ∧
      evalP t⁻¹ B * ((evalP ((-t)⁻¹) B)⁻¹).transpose ≠ 1 ∧
      ((evalP (-t) C)⁻¹).transpose * evalP t C ≠ 1) ∧
    (∀ n : ℕ,
      (∃ (A : SL(2, LaurentPolynomial ℂ)) (B : SL(2, Polynomial ℂ)),
        compatible A B 1 ∧ (B 0 1).natDegree = n ∧
        ((evalA t A)⁻¹) 0 1 = -((↑(t⁻¹) : LaurentSeries ℂ) ^ n)) ∧
      (∃ (A : SL(2, LaurentPolynomial ℂ)) (C : SL(2, Polynomial ℂ)),
        compatible A 1 C ∧ (C 0 1).natDegree = n)) ∧
    (∃ (A : SL(2, LaurentPolynomial ℂ)) (B C : SL(2, Polynomial ℂ)),
      compatible A B C ∧
      ∀ k : ℤ, (Matrix.of fun i j => (((evalA t A)⁻¹) i j).coeff k).det = 0) :=
  ⟨part1, fun n => ⟨part2a n, part2b n⟩, part3⟩

end

end Mo208366Proof

theorem OMA.solution : type_of% @OMA.S_mo_208366.main :=
  Mo208366Proof.main_proof
