import OMAReductions.R_opg_waring_rank_of_determinant_R2

/-!
# Proof of `opg-waring-rank-of-determinant.R2.H1`

Constructs an explicit 18-term complex Waring power-sum decomposition of the generic `3 × 3`
determinant using the primitive cube root of unity `ω = -1/2 + (√3/2) i`, where the `3(x^3+y^3+z^3)`
terms cancel between the three even permutations and the three odd permutations.
-/

-- Step opg-waring-rank-of-determinant.R2.H1
-- Credit: @GusEllerm

namespace OMA.Proof_opg_waring_rank_of_determinant_R2_H1

open OMA.S_opg_waring_rank_of_determinant
open scoped BigOperators

/-- Primitive cube root of unity `ω = -1/2 + (√3/2) i`, satisfying `ω^2 + ω + 1 = 0`. -/
private noncomputable def ω : ℂ :=
  Complex.mk (-1 / 2) (Real.sqrt 3 / 2)

private lemma ω_sq_add_ω_add_one : ω ^ 2 + ω + 1 = 0 := by
  apply Complex.ext
  · simp only [ω, sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp only [ω, sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
    ring

private lemma cube_sum_identity {R : Type*} [CommRing R] (w : R)
    (hw : w ^ 2 + w + 1 = 0) (x y z : R) :
    (x + y + z) ^ 3 + (x + w * y + w ^ 2 * z) ^ 3 + (x + w ^ 2 * y + w * z) ^ 3 =
      3 * (x ^ 3 + y ^ 3 + z ^ 3) + 18 * (x * y * z) := by
  have hw2 : w ^ 2 = -w - 1 := by linear_combination hw
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by rw [show w ^ 4 = w * w ^ 3 by ring, hw3, mul_one]
  have hw5 : w ^ 5 = -w - 1 := by rw [show w ^ 5 = w ^ 2 * w ^ 3 by ring, hw3, mul_one, hw2]
  have hw6 : w ^ 6 = 1 := by rw [show w ^ 6 = (w ^ 3) ^ 2 by ring, hw3, one_pow]
  have lhs_eq :
      (x + y + z) ^ 3 + (x + w * y + w ^ 2 * z) ^ 3 + (x + w ^ 2 * y + w * z) ^ 3 =
        3 * x ^ 3 + (1 + w ^ 3 + w ^ 6) * y ^ 3 + (1 + w ^ 6 + w ^ 3) * z ^ 3 +
        3 * (1 + w + w ^ 2) * x ^ 2 * y + 3 * (1 + w ^ 2 + w) * x ^ 2 * z +
        3 * (1 + w ^ 2 + w ^ 4) * x * y ^ 2 + 3 * (1 + w ^ 4 + w ^ 2) * x * z ^ 2 +
        3 * (1 + w ^ 4 + w ^ 5) * y ^ 2 * z + 3 * (1 + w ^ 5 + w ^ 4) * y * z ^ 2 +
        6 * (1 + w ^ 3 + w ^ 3) * (x * y * z) := by ring
  rw [lhs_eq, hw6, hw5, hw4, hw3, hw2]
  ring

private noncomputable def scale : ℂ :=
  ((18 : ℝ) ^ (-(1 : ℝ) / 3) : ℝ)

private lemma scale_cube : scale ^ 3 = (18 : ℂ)⁻¹ := by
  have h18 : (0 : ℝ) < 18 := by norm_num
  have hreal : ((18 : ℝ) ^ (-(1 : ℝ) / 3)) ^ (3 : ℕ) = (18 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h18.le]
    have hexp : (-(1 : ℝ) / 3) * (3 : ℕ) = -1 := by norm_num
    rw [hexp]
    exact Real.rpow_neg_one 18
  have hcast : (((18 : ℝ) ^ (-(1 : ℝ) / 3) : ℝ) : ℂ) ^ 3 = ((18 : ℝ)⁻¹ : ℂ) := by
    exact_mod_cast hreal
  simpa [scale] using hcast

private noncomputable def tripleForm (s : ℂ) (a b c : Entry) (w1 w2 : ℂ) : Entry → ℂ :=
  fun e =>
    s * ((if e = a then (1 : ℂ) else 0) + (if e = b then w1 else 0) + (if e = c then w2 else 0))

private lemma linearForm_tripleForm (s : ℂ) (a b c : Entry) (w1 w2 : ℂ) :
    linearForm (tripleForm s a b c w1 w2) =
      MvPolynomial.C s * (MvPolynomial.X a + MvPolynomial.C w1 * MvPolynomial.X b +
        MvPolynomial.C w2 * MvPolynomial.X c) := by
  unfold linearForm tripleForm
  simp only [map_mul, map_add, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [add_mul, Finset.sum_add_distrib, apply_ite MvPolynomial.C, map_zero, map_one,
    ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private noncomputable def waringCoeffs (k : Fin 18) : Entry → ℂ :=
  match k.val with
  | 0  => tripleForm scale (0, 0) (1, 1) (2, 2) 1 1
  | 1  => tripleForm scale (0, 0) (1, 1) (2, 2) ω (ω ^ 2)
  | 2  => tripleForm scale (0, 0) (1, 1) (2, 2) (ω ^ 2) ω
  | 3  => tripleForm scale (0, 1) (1, 2) (2, 0) 1 1
  | 4  => tripleForm scale (0, 1) (1, 2) (2, 0) ω (ω ^ 2)
  | 5  => tripleForm scale (0, 1) (1, 2) (2, 0) (ω ^ 2) ω
  | 6  => tripleForm scale (0, 2) (1, 0) (2, 1) 1 1
  | 7  => tripleForm scale (0, 2) (1, 0) (2, 1) ω (ω ^ 2)
  | 8  => tripleForm scale (0, 2) (1, 0) (2, 1) (ω ^ 2) ω
  | 9  => tripleForm (-scale) (0, 0) (1, 2) (2, 1) 1 1
  | 10 => tripleForm (-scale) (0, 0) (1, 2) (2, 1) ω (ω ^ 2)
  | 11 => tripleForm (-scale) (0, 0) (1, 2) (2, 1) (ω ^ 2) ω
  | 12 => tripleForm (-scale) (0, 1) (1, 0) (2, 2) 1 1
  | 13 => tripleForm (-scale) (0, 1) (1, 0) (2, 2) ω (ω ^ 2)
  | 14 => tripleForm (-scale) (0, 1) (1, 0) (2, 2) (ω ^ 2) ω
  | 15 => tripleForm (-scale) (0, 2) (1, 1) (2, 0) 1 1
  | 16 => tripleForm (-scale) (0, 2) (1, 1) (2, 0) ω (ω ^ 2)
  | _  => tripleForm (-scale) (0, 2) (1, 1) (2, 0) (ω ^ 2) ω

theorem solution_aux : OMA.R_opg_waring_rank_of_determinant_R2.H1 := by
  refine ⟨waringCoeffs, ?_⟩
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, waringCoeffs,
    Fin.val_zero, Fin.val_succ, linearForm_tripleForm, map_one, one_mul, map_pow, map_neg, mul_pow]
  have hcw1 : (MvPolynomial.C ω : MvPolynomial Entry ℂ) ^ 2 + MvPolynomial.C ω + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one MvPolynomial.C, ← map_add, ω_sq_add_ω_add_one, map_zero]
  have hsc3 : (MvPolynomial.C scale : MvPolynomial Entry ℂ) ^ 3 = MvPolynomial.C (18 : ℂ)⁻¹ := by
    rw [← map_pow, scale_cube]
  have hneg3 : (-MvPolynomial.C scale : MvPolynomial Entry ℂ) ^ 3 = -MvPolynomial.C (18 : ℂ)⁻¹ := by
    rw [show (-MvPolynomial.C scale : MvPolynomial Entry ℂ) ^ 3 = -(MvPolynomial.C scale) ^ 3 by ring, hsc3]
  have h18 : (MvPolynomial.C (18 : ℂ)⁻¹ : MvPolynomial Entry ℂ) * 18 = 1 := by
    rw [show (18 : MvPolynomial Entry ℂ) = MvPolynomial.C (18 : ℂ) from (map_ofNat MvPolynomial.C 18).symm,
      ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have hid := fun x y z : MvPolynomial Entry ℂ => cube_sum_identity (MvPolynomial.C ω) hcw1 x y z
  have hdet : genericDeterminant =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2) +
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 0) +
      MvPolynomial.X (0, 2) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 2) -
      MvPolynomial.X (0, 2) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 0) := by
    let M : Matrix (Fin 3) (Fin 3) (MvPolynomial Entry ℂ) := fun i j => MvPolynomial.X (i, j)
    change M.det = _
    rw [Matrix.det_fin_three]
    dsimp only [M]
    ring
  rw [hdet, hsc3, hneg3]
  have he1 := hid (MvPolynomial.X (0, 0)) (MvPolynomial.X (1, 1)) (MvPolynomial.X (2, 2))
  have he2 := hid (MvPolynomial.X (0, 1)) (MvPolynomial.X (1, 2)) (MvPolynomial.X (2, 0))
  have he3 := hid (MvPolynomial.X (0, 2)) (MvPolynomial.X (1, 0)) (MvPolynomial.X (2, 1))
  have ho1 := hid (MvPolynomial.X (0, 0)) (MvPolynomial.X (1, 2)) (MvPolynomial.X (2, 1))
  have ho2 := hid (MvPolynomial.X (0, 1)) (MvPolynomial.X (1, 0)) (MvPolynomial.X (2, 2))
  have ho3 := hid (MvPolynomial.X (0, 2)) (MvPolynomial.X (1, 1)) (MvPolynomial.X (2, 0))
  linear_combination
    -(MvPolynomial.C (18 : ℂ)⁻¹) * (he1 + he2 + he3 - ho1 - ho2 - ho3) -
    (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2) +
     MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 0) +
     MvPolynomial.X (0, 2) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
     MvPolynomial.X (0, 0) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 1) -
     MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 2) -
     MvPolynomial.X (0, 2) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 0)) * h18

end OMA.Proof_opg_waring_rank_of_determinant_R2_H1

theorem OMA.solution : OMA.R_opg_waring_rank_of_determinant_R2.H1 :=
  OMA.Proof_opg_waring_rank_of_determinant_R2_H1.solution_aux
