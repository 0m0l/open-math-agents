import OMAStatements.S_mo_63555
import Mathlib

open Matrix Finset OMA.S_mo_63555

private lemma cut {n} (i : Fin n) (f : Fin n → ℝ) (h : ∀ k, i < k → f k = 0) :
    ∑ k, f k = f i + ∑ k ∈ Iio i, f k := by
  rw [← sum_insert (a := i) (s := Iio i) (by simp)]
  symm
  refine Fintype.sum_subset ?_
  intro k hk
  rw [Finset.Iio_insert, mem_Iic]
  exact le_of_not_gt (fun hh => hk (h k hh))

private noncomputable def coeff {n} (z d : Fin n → ℝ) (i : Fin n) : ℝ :=
  z i * (1 - ∑ k : {k // k ∈ Iio i}, coeff z d k.val ^ 2) / d i
termination_by i.val
decreasing_by exact (show k.val < i from Finset.mem_Iio.mp k.property)

private lemma ceq {n} (z d : Fin n → ℝ) (i : Fin n) :
    coeff z d i = z i * (1 - ∑ k ∈ Iio i, coeff z d k ^ 2) / d i := by
  rw [coeff]
  have e := Finset.sum_attach (Iio i) (fun k => coeff z d k ^ 2)
  simpa only [attach_eq_univ] using congrArg (fun a : ℝ => z i * (1-a) / d i) e

private lemma unitdet {n} {A : Matrix (Fin n) (Fin n) ℝ} (h : lower A) (hp : ∀ i, 0 < A i i) : IsUnit A.det := by
  rw [A.det_of_lowerTriangular h, isUnit_iff_ne_zero]
  exact prod_ne_zero_iff.mpr fun i _ => (hp i).ne'

 theorem OMA.solution : type_of% @OMA.S_mo_63555.main := by
  intro n L J D v hl hj pl pj hh
  dsimp only
  let A := J⁻¹ * L
  let z := J⁻¹ *ᵥ v
  let d := fun i => L i i / J i i
  have uj := unitdet hj pj
  have ul := unitdet hl pl
  have ja : J * A = L := by simp [A, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv J uj]
  have row (i j : Fin n) : L i j = J i i * A i j + ∑ k ∈ Iio i, J i k * A k j := by
    rw [← congrFun (congrFun ja i) j, Matrix.mul_apply]
    apply cut
    intro k h
    simp [hj h]
  have az (i : Fin n) : ∀ j, i < j → A i j = 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro j hij
      have e := row i j
      rw [hl hij, sum_eq_zero (fun k hk => by rw [ih k (mem_Iio.mp hk) j (lt_trans (mem_Iio.mp hk) hij), mul_zero]), add_zero] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (pj i).ne'
  have ad (i) : A i i = d i := by
    apply (eq_div_iff (pj i).ne').2
    have e := row i i
    rw [sum_eq_zero (fun k hk => by rw [az k i (mem_Iio.mp hk), mul_zero]), add_zero] at e
    linarith
  have gram : A * Aᵀ = 1 + vecMulVec z z := by
    dsimp [A,z]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L, hh, Matrix.add_mul, Matrix.mul_add, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, Matrix.vecMul_transpose]
    congr 1
    rw [Matrix.mul_assoc J, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul J uj, Matrix.transpose_one, mul_one, Matrix.nonsing_inv_mul J uj]
  let c := coeff z d
  have ac (j : Fin n) : ∀ i, j < i → A i j = z i * c j := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro i hij
      have e := congrFun (congrFun gram i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply_ne hij.ne', zero_add, vecMulVec_apply] at e
      rw [cut j _ (fun k hk => by simp [az j k hk]), ad] at e
      have es : (∑ k ∈ Iio j, A i k * A j k) = (z i * z j) * ∑ k ∈ Iio j, c k ^ 2 := by
        rw [mul_sum]; apply sum_congr rfl; intro k hk
        rw [ih k (mem_Iio.mp hk) i (lt_trans (mem_Iio.mp hk) hij), ih k (mem_Iio.mp hk) j (mem_Iio.mp hk)]; ring
      rw [es] at e
      change A i j = z i * coeff z d j
      rw [ceq, ← mul_div_assoc, eq_div_iff (div_ne_zero (pl j).ne' (pj j).ne')]
      change A i j * d j = z i * (z j * (1 - ∑ k ∈ Iio j, c k ^ 2))
      linarith only [e]
  have act (M : Matrix (Fin n) (Fin n) ℝ) : applyUpdate d z c M = A * M := by
    ext i j
    rw [Matrix.mul_apply, cut i _ (fun k hk => by simp [az i k hk]), ad]
    unfold applyUpdate
    rw [mul_sum]; congr 1; apply sum_congr rfl; intro k hk
    rw [ac k i (mem_Iio.mp hk)]; ring
  refine ⟨c, ceq z d, ?_⟩
  change _ = (applyUpdate d z c (applyUpdate d z c _)ᵀ)ᵀ
  rw [act, act, Matrix.transpose_mul, Matrix.transpose_transpose]
  have ai : A * L⁻¹ = J⁻¹ := by simp [A, Matrix.mul_assoc, Matrix.mul_nonsing_inv L ul]
  rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, ai, Matrix.mul_assoc (_ * D), ← Matrix.transpose_mul, ai]
