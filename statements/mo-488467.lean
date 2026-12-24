import Mathlib

/-!
# Double-cover isomorphisms SL(2, R) / {+-1} iso SO^+(2, 1) and SL(2, C) / {+-1} iso SO^+(3, 1)

Source: https://mathoverflow.net/questions/488467 (comment [8] stating the low-dimensional
local isomorphisms between `SL_2(R)` and `SO(2, 1)` and between `SL_2(C)` and `SO(3, 1)` up to
finite covering)
Credit: @yhay81

Claim:
1. The conjugation action of `SL(2, ℝ)` on `2 × 2` real symmetric matrices (identified with
   Minkowski space `ℝ^{2,1}` via `det [[t+z, x], [x, t-z]] = t² - x² - z²`) defines a surjective
   group homomorphism `φ₂ : SL(2, ℝ) →* SO⁺(2, 1)` with kernel `{1, -1}`, inducing a group
   isomorphism `SL(2, ℝ) ⧸ {1, -1} ≃* SO⁺(2, 1)`.
2. The conjugation action `g · H = g H gᴴ` of `SL(2, ℂ)` on `2 × 2` complex Hermitian matrices
   (identified with Minkowski space `ℝ^{3,1}` via `det [[t+z, x-iy], [x+iy, t-z]] = t² - x² - y² - z²`)
   defines a surjective group homomorphism `φ₃ : SL(2, ℂ) →* SO⁺(3, 1)` with kernel `{1, -1}`,
   inducing a group isomorphism `SL(2, ℂ) ⧸ {1, -1} ≃* SO⁺(3, 1)`.

Conventions:
- `Q21 v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2` and `Q31 v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2`.
- `SOplus21` (resp. `SOplus31`) is the subgroup of `Matrix.GeneralLinearGroup (Fin 3) ℝ`
  (resp. `Fin 4`) consisting of matrices preserving `Q21` (resp. `Q31`), having determinant `1`,
  and having strictly positive `(0, 0)` entry (orthochronous).
- `SL2R := Matrix.SpecialLinearGroup (Fin 2) ℝ`, `SL2C := Matrix.SpecialLinearGroup (Fin 2) ℂ`.
- The quotient is by `Subgroup.center SL2R` (resp. `Subgroup.center SL2C`), which is explicitly
  shown to equal `{1, -1}`.

Not stated here: the quaternionic isomorphism `SL(2, ℍ) → SO⁺(5, 1)`, the Lie-group/topological
covering-map structure, the exceptional group `F_{4(-20)}`, and the full classification of
noncompact real simple Lie groups of rank 1 (Helgason Table V).
-/

namespace OMA.S_mo_488467

/-- The Minkowski quadratic form of signature `(1, 2)` on `ℝ³`. -/
def Q21 (v : Fin 3 → ℝ) : ℝ := (v 0) ^ 2 - (v 1) ^ 2 - (v 2) ^ 2

/-- The Minkowski quadratic form of signature `(1, 3)` on `ℝ⁴`. -/
def Q31 (v : Fin 4 → ℝ) : ℝ := (v 0) ^ 2 - (v 1) ^ 2 - (v 2) ^ 2 - (v 3) ^ 2

/-- The restricted Lorentz group `SO⁺(2, 1)`. -/
def SOplus21 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) ℝ) where
  carrier := {M | (∀ v, Q21 (M.1.mulVec v) = Q21 v) ∧ M.1.det = 1 ∧ 0 < M.1 0 0}
  one_mem' := ⟨fun _ => by simp, by simp, by simp⟩
  mul_mem' := fun {A B} hA hB => ⟨
    fun v => by
      change Q21 ((A.1 * B.1).mulVec v) = Q21 v
      rw [← Matrix.mulVec_mulVec, hA.1, hB.1],
    by change (A.1 * B.1).det = 1; rw [Matrix.det_mul, hA.2.1, hB.2.1, mul_one],
    by
      have hBpol : ∀ u v : Fin 3 → ℝ,
          A.1.mulVec u 0 * A.1.mulVec v 0 - A.1.mulVec u 1 * A.1.mulVec v 1 - A.1.mulVec u 2 * A.1.mulVec v 2 =
          u 0 * v 0 - u 1 * v 1 - u 2 * v 2 := fun u v => by
        have h1 := hA.1 (u + v); have h2 := hA.1 u; have h3 := hA.1 v
        rw [Matrix.mulVec_add] at h1
        unfold Q21 at h1 h2 h3
        simp only [Pi.add_apply] at h1
        linarith
      let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, -1]
      have hAJA : A.1.transpose * J * A.1 = J := by
        ext i j
        have hb := hBpol (Pi.single i 1) (Pi.single j 1)
        have hl : (A.1.transpose * J * A.1) i j =
            A.1.mulVec (Pi.single i 1) 0 * A.1.mulVec (Pi.single j 1) 0 -
            A.1.mulVec (Pi.single i 1) 1 * A.1.mulVec (Pi.single j 1) 1 -
            A.1.mulVec (Pi.single i 1) 2 * A.1.mulVec (Pi.single j 1) 2 := by
          simp [J, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Matrix.diagonal_apply, Pi.single_apply]; ring
        have hr : J i j =
            (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 0 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 0 -
            (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 1 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 1 -
            (Pi.single i (1 : ℝ) : Fin 3 → ℝ) 2 * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) 2 := by
          fin_cases i <;> fin_cases j <;> simp [J, Matrix.diagonal_apply, Pi.single_apply]
        rw [hl, hr, hb]
      have hJJ : J * J = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_three]
      have hA_rinv : A.1 * (J * A.1.transpose * J) = 1 :=
        mul_eq_one_comm.mp (by
          calc J * A.1.transpose * J * A.1 = J * (A.1.transpose * J * A.1) := by simp [Matrix.mul_assoc]
            _ = J * J := by rw [hAJA]
            _ = 1 := hJJ)
      have hrow : (A.1 0 0) ^ 2 - (A.1 0 1) ^ 2 - (A.1 0 2) ^ 2 = 1 := by
        have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hA_rinv
        simp [J, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] at h00
        linarith
      have hcol : (B.1 0 0) ^ 2 - (B.1 1 0) ^ 2 - (B.1 2 0) ^ 2 = 1 := by
        have h := hB.1 ![1, 0, 0]
        simp [Q21, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
        linarith
      have hsum : (A * B).1 0 0 = A.1 0 0 * B.1 0 0 + (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0) := by
        change (A.1 * B.1) 0 0 = _
        simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
      have hcs : (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0) ^ 2 ≤
          ((A.1 0 1) ^ 2 + (A.1 0 2) ^ 2) * ((B.1 1 0) ^ 2 + (B.1 2 0) ^ 2) := by
        nlinarith [sq_nonneg (A.1 0 1 * B.1 2 0 - A.1 0 2 * B.1 1 0)]
      have hlt : (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0) ^ 2 < (A.1 0 0 * B.1 0 0) ^ 2 := by
        nlinarith [sq_nonneg (A.1 0 0), sq_nonneg (B.1 0 0)]
      have hp : 0 < A.1 0 0 * B.1 0 0 := mul_pos hA.2.2 hB.2.2
      have habs : |A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0| < A.1 0 0 * B.1 0 0 := by
        nlinarith [sq_abs (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0),
          abs_nonneg (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0)]
      linarith [neg_abs_le (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0)]⟩
  inv_mem' := fun {A} hA => ⟨
    fun v => by
      have h := hA.1 ((A⁻¹).1.mulVec v)
      have hmul : A.1.mulVec ((A⁻¹).1.mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, show A.1 * (A⁻¹).1 = 1 from congrArg Units.val (mul_inv_cancel A),
          Matrix.one_mulVec]
      rw [hmul] at h; exact h.symm,
    by
      have hmul : A.1.det * (A⁻¹).1.det = 1 := by
        rw [← Matrix.det_mul, show A.1 * (A⁻¹).1 = 1 from congrArg Units.val (mul_inv_cancel A),
          Matrix.det_one]
      rw [hA.2.1, one_mul] at hmul; exact hmul,
    by
      have hmul : A.1.mulVec ((A⁻¹).1.mulVec ![1, 0, 0]) = ![1, 0, 0] := by
        rw [Matrix.mulVec_mulVec, show A.1 * (A⁻¹).1 = 1 from congrArg Units.val (mul_inv_cancel A),
          Matrix.one_mulVec]
      let u : Fin 3 → ℝ := (A⁻¹).1.mulVec ![1, 0, 0]
      let e0 : Fin 3 → ℝ := ![1, 0, 0]
      have h1 := hA.1 (u + e0); have h2 := hA.1 u; have h3 := hA.1 e0
      rw [Matrix.mulVec_add, show A.1.mulVec u = e0 from hmul] at h1
      rw [show A.1.mulVec u = e0 from hmul] at h2
      unfold Q21 at h1 h2 h3
      simp only [Pi.add_apply, e0, u, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
      linarith [hA.2.2]⟩

/-- The restricted Lorentz group `SO⁺(3, 1)`. -/
def SOplus31 : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ) where
  carrier := {M | (∀ v, Q31 (M.1.mulVec v) = Q31 v) ∧ M.1.det = 1 ∧ 0 < M.1 0 0}
  one_mem' := ⟨fun _ => by simp, by simp, by simp⟩
  mul_mem' := fun {A B} hA hB => ⟨
    fun v => by
      change Q31 ((A.1 * B.1).mulVec v) = Q31 v
      rw [← Matrix.mulVec_mulVec, hA.1, hB.1],
    by change (A.1 * B.1).det = 1; rw [Matrix.det_mul, hA.2.1, hB.2.1, mul_one],
    by
      have hBpol : ∀ u v : Fin 4 → ℝ,
          A.1.mulVec u 0 * A.1.mulVec v 0 - A.1.mulVec u 1 * A.1.mulVec v 1 -
          A.1.mulVec u 2 * A.1.mulVec v 2 - A.1.mulVec u 3 * A.1.mulVec v 3 =
          u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := fun u v => by
        have h1 := hA.1 (u + v); have h2 := hA.1 u; have h3 := hA.1 v
        rw [Matrix.mulVec_add] at h1
        unfold Q31 at h1 h2 h3
        simp only [Pi.add_apply] at h1
        linarith
      let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]
      have hAJA : A.1.transpose * J * A.1 = J := by
        ext i j
        have hb := hBpol (Pi.single i 1) (Pi.single j 1)
        have hl : (A.1.transpose * J * A.1) i j =
            A.1.mulVec (Pi.single i 1) 0 * A.1.mulVec (Pi.single j 1) 0 -
            A.1.mulVec (Pi.single i 1) 1 * A.1.mulVec (Pi.single j 1) 1 -
            A.1.mulVec (Pi.single i 1) 2 * A.1.mulVec (Pi.single j 1) 2 -
            A.1.mulVec (Pi.single i 1) 3 * A.1.mulVec (Pi.single j 1) 3 := by
          simp [J, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            Matrix.diagonal_apply, Pi.single_apply]; ring
        have hr : J i j =
            (Pi.single i (1 : ℝ) : Fin 4 → ℝ) 0 * (Pi.single j (1 : ℝ) : Fin 4 → ℝ) 0 -
            (Pi.single i (1 : ℝ) : Fin 4 → ℝ) 1 * (Pi.single j (1 : ℝ) : Fin 4 → ℝ) 1 -
            (Pi.single i (1 : ℝ) : Fin 4 → ℝ) 2 * (Pi.single j (1 : ℝ) : Fin 4 → ℝ) 2 -
            (Pi.single i (1 : ℝ) : Fin 4 → ℝ) 3 * (Pi.single j (1 : ℝ) : Fin 4 → ℝ) 3 := by
          fin_cases i <;> fin_cases j <;> simp [J, Matrix.diagonal_apply, Pi.single_apply]
        rw [hl, hr, hb]
      have hJJ : J * J = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_four]
      have hA_rinv : A.1 * (J * A.1.transpose * J) = 1 :=
        mul_eq_one_comm.mp (by
          calc J * A.1.transpose * J * A.1 = J * (A.1.transpose * J * A.1) := by simp [Matrix.mul_assoc]
            _ = J * J := by rw [hAJA]
            _ = 1 := hJJ)
      have hrow : (A.1 0 0) ^ 2 - (A.1 0 1) ^ 2 - (A.1 0 2) ^ 2 - (A.1 0 3) ^ 2 = 1 := by
        have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) hA_rinv
        simp [J, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] at h00
        linarith
      have hcol : (B.1 0 0) ^ 2 - (B.1 1 0) ^ 2 - (B.1 2 0) ^ 2 - (B.1 3 0) ^ 2 = 1 := by
        have h := hB.1 ![1, 0, 0, 0]
        simp [Q31, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h
        linarith
      have hsum : (A * B).1 0 0 =
          A.1 0 0 * B.1 0 0 + (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0 + A.1 0 3 * B.1 3 0) := by
        change (A.1 * B.1) 0 0 = _
        simp [Matrix.mul_apply, Fin.sum_univ_four]; ring
      have hcs : (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0 + A.1 0 3 * B.1 3 0) ^ 2 ≤
          ((A.1 0 1) ^ 2 + (A.1 0 2) ^ 2 + (A.1 0 3) ^ 2) *
          ((B.1 1 0) ^ 2 + (B.1 2 0) ^ 2 + (B.1 3 0) ^ 2) := by
        nlinarith [sq_nonneg (A.1 0 1 * B.1 2 0 - A.1 0 2 * B.1 1 0),
          sq_nonneg (A.1 0 1 * B.1 3 0 - A.1 0 3 * B.1 1 0),
          sq_nonneg (A.1 0 2 * B.1 3 0 - A.1 0 3 * B.1 2 0)]
      have hlt : (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0 + A.1 0 3 * B.1 3 0) ^ 2 <
          (A.1 0 0 * B.1 0 0) ^ 2 := by
        nlinarith [sq_nonneg (A.1 0 0), sq_nonneg (B.1 0 0)]
      have hp : 0 < A.1 0 0 * B.1 0 0 := mul_pos hA.2.2 hB.2.2
      have habs : |A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0 + A.1 0 3 * B.1 3 0| <
          A.1 0 0 * B.1 0 0 := by
        nlinarith [sq_abs (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0 + A.1 0 3 * B.1 3 0),
          abs_nonneg (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0 + A.1 0 3 * B.1 3 0)]
      linarith [neg_abs_le (A.1 0 1 * B.1 1 0 + A.1 0 2 * B.1 2 0 + A.1 0 3 * B.1 3 0)]⟩
  inv_mem' := fun {A} hA => ⟨
    fun v => by
      have h := hA.1 ((A⁻¹).1.mulVec v)
      have hmul : A.1.mulVec ((A⁻¹).1.mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, show A.1 * (A⁻¹).1 = 1 from congrArg Units.val (mul_inv_cancel A),
          Matrix.one_mulVec]
      rw [hmul] at h; exact h.symm,
    by
      have hmul : A.1.det * (A⁻¹).1.det = 1 := by
        rw [← Matrix.det_mul, show A.1 * (A⁻¹).1 = 1 from congrArg Units.val (mul_inv_cancel A),
          Matrix.det_one]
      rw [hA.2.1, one_mul] at hmul; exact hmul,
    by
      have hmul : A.1.mulVec ((A⁻¹).1.mulVec ![1, 0, 0, 0]) = ![1, 0, 0, 0] := by
        rw [Matrix.mulVec_mulVec, show A.1 * (A⁻¹).1 = 1 from congrArg Units.val (mul_inv_cancel A),
          Matrix.one_mulVec]
      let u : Fin 4 → ℝ := (A⁻¹).1.mulVec ![1, 0, 0, 0]
      let e0 : Fin 4 → ℝ := ![1, 0, 0, 0]
      have h1 := hA.1 (u + e0); have h2 := hA.1 u; have h3 := hA.1 e0
      rw [Matrix.mulVec_add, show A.1.mulVec u = e0 from hmul] at h1
      rw [show A.1.mulVec u = e0 from hmul] at h2
      unfold Q31 at h1 h2 h3
      simp only [Pi.add_apply, e0, u, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
      linarith [hA.2.2]⟩

/-- The real special linear group `SL(2, ℝ)`. -/
abbrev SL2R : Type := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The complex special linear group `SL(2, ℂ)`. -/
abbrev SL2C : Type := Matrix.SpecialLinearGroup (Fin 2) ℂ

theorem main :
    (∀ g : SL2R, g ∈ Subgroup.center SL2R ↔ g = 1 ∨ g = -1) ∧
    Nonempty ((SL2R ⧸ Subgroup.center SL2R) ≃* SOplus21) ∧
    (∀ g : SL2C, g ∈ Subgroup.center SL2C ↔ g = 1 ∨ g = -1) ∧
    Nonempty ((SL2C ⧸ Subgroup.center SL2C) ≃* SOplus31) := by
  sorry

end OMA.S_mo_488467
