import OMAReductions.R_opg_waring_rank_of_determinant_R2
import Mathlib

namespace OMA.R_opg_waring_rank_of_determinant_R2

open OMA.S_opg_waring_rank_of_determinant

private noncomputable def omega : ℂ :=
  (-1 + Complex.I * ↑(Real.sqrt 3)) / 2

private lemma omega_quad : 1 + omega + omega ^ 2 = 0 := by
  unfold omega
  have hsq : (↑(Real.sqrt 3) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  linear_combination (1 / 4 : ℂ) * hsq * Complex.I ^ 2 + (3 / 4 : ℂ) * hI

private noncomputable def scale : ℂ :=
  (((18 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)⁻¹

private lemma scale_cube : scale ^ 3 = (18 : ℂ)⁻¹ := by
  unfold scale
  rw [inv_pow]
  congr 1
  have hr : ((18 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 18 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 18)]
    norm_num
  exact_mod_cast hr

private lemma three_cube_identity {R : Type*} [CommRing R] (z u v w : R)
    (hz : 1 + z + z ^ 2 = 0) :
    (u + v + w) ^ 3 + (u + z * v + z ^ 2 * w) ^ 3 + (u + z ^ 2 * v + z * w) ^ 3 =
      3 * (u ^ 3 + v ^ 3 + w ^ 3) + 18 * (u * v * w) := by
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hz4 : z ^ 4 = z := by linear_combination z * hz3
  have hz5 : z ^ 5 = z ^ 2 := by linear_combination z ^ 2 * hz3
  have hz6 : z ^ 6 = 1 := by linear_combination (z ^ 3 + 1) * hz3
  linear_combination
    (3 * u ^ 2 * v + 3 * u ^ 2 * w + 3 * u * v ^ 2 + 3 * u * w ^ 2 +
      3 * v ^ 2 * w + 3 * v * w ^ 2) * hz +
    (v ^ 3 + w ^ 3 + 12 * u * v * w) * hz3 +
    (3 * u * v ^ 2 + 3 * u * w ^ 2 + 3 * v ^ 2 * w + 3 * v * w ^ 2) * hz4 +
    (3 * v ^ 2 * w + 3 * v * w ^ 2) * hz5 +
    (v ^ 3 + w ^ 3) * hz6

private def tripleCoeff (e0 e1 e2 : Entry) (c0 c1 c2 : ℂ) : Entry → ℂ :=
  fun e => (if e = e0 then c0 else 0) + (if e = e1 then c1 else 0) + (if e = e2 then c2 else 0)

private lemma linearForm_tripleCoeff (e0 e1 e2 : Entry) (c0 c1 c2 : ℂ) :
    linearForm (tripleCoeff e0 e1 e2 c0 c1 c2) =
      MvPolynomial.C c0 * MvPolynomial.X e0 +
      MvPolynomial.C c1 * MvPolynomial.X e1 +
      MvPolynomial.C c2 * MvPolynomial.X e2 := by
  unfold linearForm tripleCoeff
  have hterm : ∀ e : Entry,
      MvPolynomial.C ((if e = e0 then c0 else 0) + (if e = e1 then c1 else 0) +
        (if e = e2 then c2 else 0)) * MvPolynomial.X e =
      (if e = e0 then MvPolynomial.C c0 * MvPolynomial.X e else 0) +
      (if e = e1 then MvPolynomial.C c1 * MvPolynomial.X e else 0) +
      (if e = e2 then MvPolynomial.C c2 * MvPolynomial.X e else 0) := by
    intro e
    split_ifs <;> simp [add_mul]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma block_sum (ε : ℂ) (e0 e1 e2 : Entry) :
    linearForm (tripleCoeff e0 e1 e2 (ε * scale) (ε * scale) (ε * scale)) ^ 3 +
    linearForm (tripleCoeff e0 e1 e2 (ε * scale) (ε * scale * omega) (ε * scale * omega ^ 2)) ^ 3 +
    linearForm (tripleCoeff e0 e1 e2 (ε * scale) (ε * scale * omega ^ 2) (ε * scale * omega)) ^ 3 =
      MvPolynomial.C (ε ^ 3 * (3 / 18 : ℂ)) *
        (MvPolynomial.X e0 ^ 3 + MvPolynomial.X e1 ^ 3 + MvPolynomial.X e2 ^ 3) +
      MvPolynomial.C (ε ^ 3) * (MvPolynomial.X e0 * MvPolynomial.X e1 * MvPolynomial.X e2) := by
  rw [linearForm_tripleCoeff, linearForm_tripleCoeff, linearForm_tripleCoeff]
  set s : MvPolynomial Entry ℂ := MvPolynomial.C (ε * scale)
  set z : MvPolynomial Entry ℂ := MvPolynomial.C omega
  set u : MvPolynomial Entry ℂ := MvPolynomial.X e0
  set v : MvPolynomial Entry ℂ := MvPolynomial.X e1
  set w : MvPolynomial Entry ℂ := MvPolynomial.X e2
  have hz : 1 + z + z ^ 2 = 0 := by
    change 1 + MvPolynomial.C omega + MvPolynomial.C omega ^ 2 = 0
    rw [← map_one MvPolynomial.C, ← map_pow, ← map_add, ← map_add, omega_quad, map_zero]
  have hs3 : s ^ 3 = MvPolynomial.C (ε ^ 3 * (18 : ℂ)⁻¹) := by
    change MvPolynomial.C (ε * scale) ^ 3 = _
    rw [← map_pow, mul_pow, scale_cube]
  have hfactor :
      (s * u + s * v + s * w) ^ 3 +
      (s * u + MvPolynomial.C (ε * scale * omega) * v +
        MvPolynomial.C (ε * scale * omega ^ 2) * w) ^ 3 +
      (s * u + MvPolynomial.C (ε * scale * omega ^ 2) * v +
        MvPolynomial.C (ε * scale * omega) * w) ^ 3 =
      s ^ 3 * ((u + v + w) ^ 3 + (u + z * v + z ^ 2 * w) ^ 3 +
        (u + z ^ 2 * v + z * w) ^ 3) := by
    simp only [s, z, map_mul, map_pow]
    ring
  rw [hfactor, three_cube_identity z u v w hz, hs3]
  have h1 : MvPolynomial.C (ε ^ 3 * (18 : ℂ)⁻¹) * (3 : MvPolynomial Entry ℂ) =
      MvPolynomial.C (ε ^ 3 * (3 / 18 : ℂ)) := by
    rw [← map_ofNat MvPolynomial.C 3, ← map_mul]
    congr 1
    ring
  have h2 : MvPolynomial.C (ε ^ 3 * (18 : ℂ)⁻¹) * (18 : MvPolynomial Entry ℂ) =
      MvPolynomial.C (ε ^ 3) := by
    rw [← map_ofNat MvPolynomial.C 18, ← map_mul]
    congr 1
    ring
  calc
    MvPolynomial.C (ε ^ 3 * (18 : ℂ)⁻¹) * (3 * (u ^ 3 + v ^ 3 + w ^ 3) + 18 * (u * v * w))
      = (MvPolynomial.C (ε ^ 3 * (18 : ℂ)⁻¹) * 3) * (u ^ 3 + v ^ 3 + w ^ 3) +
        (MvPolynomial.C (ε ^ 3 * (18 : ℂ)⁻¹) * 18) * (u * v * w) := by ring
    _ = MvPolynomial.C (ε ^ 3 * (3 / 18 : ℂ)) * (u ^ 3 + v ^ 3 + w ^ 3) +
        MvPolynomial.C (ε ^ 3) * (u * v * w) := by rw [h1, h2]

private noncomputable def detCoeffs (k : Fin 18) : Entry → ℂ :=
  match k.val with
  | 0 => tripleCoeff (0, 0) (1, 1) (2, 2) (1 * scale) (1 * scale) (1 * scale)
  | 1 => tripleCoeff (0, 0) (1, 1) (2, 2) (1 * scale) (1 * scale * omega) (1 * scale * omega ^ 2)
  | 2 => tripleCoeff (0, 0) (1, 1) (2, 2) (1 * scale) (1 * scale * omega ^ 2) (1 * scale * omega)
  | 3 => tripleCoeff (0, 1) (1, 2) (2, 0) (1 * scale) (1 * scale) (1 * scale)
  | 4 => tripleCoeff (0, 1) (1, 2) (2, 0) (1 * scale) (1 * scale * omega) (1 * scale * omega ^ 2)
  | 5 => tripleCoeff (0, 1) (1, 2) (2, 0) (1 * scale) (1 * scale * omega ^ 2) (1 * scale * omega)
  | 6 => tripleCoeff (0, 2) (1, 0) (2, 1) (1 * scale) (1 * scale) (1 * scale)
  | 7 => tripleCoeff (0, 2) (1, 0) (2, 1) (1 * scale) (1 * scale * omega) (1 * scale * omega ^ 2)
  | 8 => tripleCoeff (0, 2) (1, 0) (2, 1) (1 * scale) (1 * scale * omega ^ 2) (1 * scale * omega)
  | 9 => tripleCoeff (0, 0) (1, 2) (2, 1) ((-1) * scale) ((-1) * scale) ((-1) * scale)
  | 10 => tripleCoeff (0, 0) (1, 2) (2, 1) ((-1) * scale) ((-1) * scale * omega) ((-1) * scale * omega ^ 2)
  | 11 => tripleCoeff (0, 0) (1, 2) (2, 1) ((-1) * scale) ((-1) * scale * omega ^ 2) ((-1) * scale * omega)
  | 12 => tripleCoeff (0, 1) (1, 0) (2, 2) ((-1) * scale) ((-1) * scale) ((-1) * scale)
  | 13 => tripleCoeff (0, 1) (1, 0) (2, 2) ((-1) * scale) ((-1) * scale * omega) ((-1) * scale * omega ^ 2)
  | 14 => tripleCoeff (0, 1) (1, 0) (2, 2) ((-1) * scale) ((-1) * scale * omega ^ 2) ((-1) * scale * omega)
  | 15 => tripleCoeff (0, 2) (1, 1) (2, 0) ((-1) * scale) ((-1) * scale) ((-1) * scale)
  | 16 => tripleCoeff (0, 2) (1, 1) (2, 0) ((-1) * scale) ((-1) * scale * omega) ((-1) * scale * omega ^ 2)
  | _ => tripleCoeff (0, 2) (1, 1) (2, 0) ((-1) * scale) ((-1) * scale * omega ^ 2) ((-1) * scale * omega)

private lemma sum_fin18 {M : Type*} [AddCommMonoid M] (f : Fin 18 → M) :
    (∑ k : Fin 18, f k) =
      (f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩) +
      (f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩) +
      (f ⟨6, by decide⟩ + f ⟨7, by decide⟩ + f ⟨8, by decide⟩) +
      (f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩) +
      (f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩) +
      (f ⟨15, by decide⟩ + f ⟨16, by decide⟩ + f ⟨17, by decide⟩) := by
  rw [Finset.sum_fin_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [show (0 : ℕ) < 18 by decide, show (1 : ℕ) < 18 by decide,
    show (2 : ℕ) < 18 by decide, show (3 : ℕ) < 18 by decide,
    show (4 : ℕ) < 18 by decide, show (5 : ℕ) < 18 by decide,
    show (6 : ℕ) < 18 by decide, show (7 : ℕ) < 18 by decide,
    show (8 : ℕ) < 18 by decide, show (9 : ℕ) < 18 by decide,
    show (10 : ℕ) < 18 by decide, show (11 : ℕ) < 18 by decide,
    show (12 : ℕ) < 18 by decide, show (13 : ℕ) < 18 by decide,
    show (14 : ℕ) < 18 by decide, show (15 : ℕ) < 18 by decide,
    show (16 : ℕ) < 18 by decide, show (17 : ℕ) < 18 by decide, dif_pos]
  ac_rfl

end OMA.R_opg_waring_rank_of_determinant_R2

theorem OMA.solution : OMA.R_opg_waring_rank_of_determinant_R2.H1 := by
  open OMA.S_opg_waring_rank_of_determinant OMA.R_opg_waring_rank_of_determinant_R2 in
  refine ⟨detCoeffs, ?_⟩
  rw [sum_fin18]
  simp only [detCoeffs]
  rw [block_sum 1 (0, 0) (1, 1) (2, 2),
      block_sum 1 (0, 1) (1, 2) (2, 0),
      block_sum 1 (0, 2) (1, 0) (2, 1),
      block_sum (-1) (0, 0) (1, 2) (2, 1),
      block_sum (-1) (0, 1) (1, 0) (2, 2),
      block_sum (-1) (0, 2) (1, 1) (2, 0)]
  have hdet : genericDeterminant =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2) -
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 2) +
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 0) +
      MvPolynomial.X (0, 2) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) -
      MvPolynomial.X (0, 2) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 0) :=
    Matrix.det_fin_three (fun i j => MvPolynomial.X (i, j) :
      Matrix (Fin 3) (Fin 3) (MvPolynomial Entry ℂ))
  rw [hdet]
  have h1 : (1 : ℂ) ^ 3 = 1 := by norm_num
  have h2 : (-1 : ℂ) ^ 3 = -1 := by norm_num
  simp only [h1, h2, one_mul, neg_mul, map_one, map_neg]
  ring
