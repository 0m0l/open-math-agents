import OMAStatements.S_mo_219106
import Mathlib

-- Credit: @longvvy
open Matrix OMA.S_mo_219106
open scoped Kronecker

namespace OMA.WalshBoost

private abbrev I2 := Fin 2
private abbrev I4 := I2 × I2
private abbrev I16 := I4 × I4
private abbrev I256 := I16 × I16

private noncomputable def walsh2 : Matrix I2 I2 ℝ := !![1, 1; 1, -1]

private lemma walsh2_symm : walsh2ᵀ = walsh2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma walsh2_sq : walsh2 * walsh2 = (2 : ℝ) • (1 : Matrix I2 I2 ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma walsh2_abs (i j : I2) : |walsh2 i j| = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [walsh2]

private lemma tensor_symm {ι : Type} (A : Matrix ι ι ℝ) (h : Aᵀ = A) :
    (A ⊗ₖ A)ᵀ = A ⊗ₖ A := by
  change (kroneckerMap (· * ·) A A)ᵀ = _
  rw [← kroneckerMap_transpose, h]

private lemma tensor_sq {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (a : ℝ) (h : A * A = a • (1 : Matrix ι ι ℝ)) :
    (A ⊗ₖ A) * (A ⊗ₖ A) = (a * a) • (1 : Matrix (ι × ι) (ι × ι) ℝ) := by
  rw [← mul_kronecker_mul, h, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]

private lemma tensor_abs {ι : Type} (A : Matrix ι ι ℝ) (h : ∀ i j, |A i j| = 1)
    (i j : ι × ι) : |(A ⊗ₖ A) i j| = 1 := by
  change |A i.1 j.1 * A i.2 j.2| = 1
  rw [abs_mul, h, h, one_mul]

private noncomputable def walsh4 : Matrix I4 I4 ℝ := walsh2 ⊗ₖ walsh2
private noncomputable def walsh16 : Matrix I16 I16 ℝ := walsh4 ⊗ₖ walsh4
private noncomputable def walsh256 : Matrix I256 I256 ℝ := walsh16 ⊗ₖ walsh16

private lemma walsh256_symm : walsh256ᵀ = walsh256 :=
  tensor_symm _ (tensor_symm _ (tensor_symm _ walsh2_symm))

private lemma walsh256_sq : walsh256 * walsh256 = (256 : ℝ) • (1 : Matrix I256 I256 ℝ) := by
  have h4 : walsh4 * walsh4 = (4 : ℝ) • (1 : Matrix I4 I4 ℝ) := by
    simpa only [walsh4, show (2 : ℝ) * 2 = 4 by norm_num] using tensor_sq walsh2 2 walsh2_sq
  have h16 : walsh16 * walsh16 = (16 : ℝ) • (1 : Matrix I16 I16 ℝ) := by
    simpa only [walsh16, show (4 : ℝ) * 4 = 16 by norm_num] using tensor_sq walsh4 4 h4
  simpa only [walsh256, show (16 : ℝ) * 16 = 256 by norm_num] using tensor_sq walsh16 16 h16

private lemma walsh256_abs (i j : I256) : |walsh256 i j| = 1 :=
  tensor_abs _ (tensor_abs _ (tensor_abs _ walsh2_abs)) i j

private noncomputable def index : I256 ≃ Fin 256 :=
  Fintype.equivFinOfCardEq (by norm_num [Fintype.card_prod])

private noncomputable def walsh : Matrix (Fin 256) (Fin 256) ℝ :=
  reindexAlgEquiv ℝ ℝ index ((1 / 16 : ℝ) • walsh256)

private lemma walsh_sq : walsh * walsh = 1 := by
  unfold walsh
  rw [← map_mul, smul_mul_assoc, mul_smul_comm, walsh256_sq, smul_smul, smul_smul]
  norm_num

private lemma walsh_symm : walshᵀ = walsh := by
  ext i j
  change (1 / 16 : ℝ) * walsh256 (index.symm j) (index.symm i) =
    (1 / 16 : ℝ) * walsh256 (index.symm i) (index.symm j)
  exact congrArg ((1 / 16 : ℝ) * ·)
    (congrFun (congrFun walsh256_symm (index.symm i)) (index.symm j))

private lemma walsh_abs (i j : Fin 256) : |walsh i j| = 1 / 16 := by
  change |(1 / 16 : ℝ) * walsh256 (index.symm i) (index.symm j)| = 1 / 16
  rw [abs_mul, walsh256_abs, mul_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]

private lemma abs_int_le_square (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  by_cases zero : z = 0
  · simp [zero]
  have h : (1 : ℤ) ≤ |z| := by
    rcases lt_or_gt_of_ne zero with hn | hp
    · rw [abs_of_nonpos hn.le]
      omega
    · rw [abs_of_nonneg hp.le]
      omega
  have h' : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h
  calc
    |(z : ℝ)| ≤ |(z : ℝ)| ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg (z : ℝ)) (sub_nonneg.mpr h')]
    _ = (z : ℝ) ^ 2 := sq_abs _

private def squareSum {ι : Type} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i, x i ^ 2

private lemma squareSum_dot {ι : Type} [Fintype ι] (x : ι → ℝ) :
    squareSum x = x ⬝ᵥ x := by
  simp [squareSum, dotProduct, pow_two]

private lemma squareSum_nonneg {ι : Type} [Fintype ι] (x : ι → ℝ) :
    0 ≤ squareSum x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma walsh_isometry (x : Fin 256 → ℝ) : squareSum (walsh *ᵥ x) = squareSum x := by
  rw [squareSum_dot, squareSum_dot]
  rw [← Matrix.dotProduct_transpose_mulVec walsh x (walsh *ᵥ x), walsh_symm,
    Matrix.mulVec_mulVec, walsh_sq, Matrix.one_mulVec]

private lemma scaled_add_square {ι : Type} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    squareSum (c • x + y) =
      c ^ 2 * squareSum x + 2 * c * (x ⬝ᵥ y) + squareSum y := by
  simp only [squareSum_dot, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_comm y x]
  ring

private lemma small_cross (x y : Fin 256 → ℤ) :
    let u : Fin 256 → ℝ := fun i => x i
    let v : Fin 256 → ℝ := fun i => y i
    |u ⬝ᵥ (walsh *ᵥ v)| ≤ (1 / 16 : ℝ) * squareSum u * squareSum v := by
  intro u v
  have coord (i : Fin 256) : |(walsh *ᵥ v) i| ≤ (1 / 16 : ℝ) * squareSum v := by
    change |∑ j, walsh i j * v j| ≤ _
    calc
      _ ≤ ∑ j, |walsh i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (1 / 16 : ℝ) * (v j) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, walsh_abs]
        exact mul_le_mul_of_nonneg_left (abs_int_le_square (y j)) (by norm_num)
      _ = _ := by rw [squareSum, Finset.mul_sum]
  calc
    _ ≤ ∑ i, |u i * (walsh *ᵥ v) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (u i)^2 * ((1 / 16 : ℝ) * squareSum v) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (abs_int_le_square (x i)) (coord i) (abs_nonneg _)
        (sq_nonneg _)
    _ = _ := by unfold squareSum; rw [← Finset.sum_mul]; ring

private noncomputable def boost (s : ℝ) : Matrix (Fin 256 ⊕ Fin 256) (Fin 256 ⊕ Fin 256) ℝ :=
  fromBlocks (s • 1) walsh walsh (s • 1)

private lemma boost_det (s : ℝ) (hs : s ^ 2 = 2) : (boost s).det = 1 := by
  have hne : s ≠ 0 := by intro he; simp [he] at hs
  have hsub : s - s⁻¹ = s⁻¹ := by
    apply (mul_right_cancel₀ hne)
    rw [sub_mul, inv_mul_cancel₀ hne, ← pow_two, hs]
    norm_num
  let P : Matrix (Fin 256 ⊕ Fin 256) (Fin 256 ⊕ Fin 256) ℝ :=
    fromBlocks 1 0 ((-s⁻¹) • walsh) 1
  have hp : P.det = 1 := by simp [P]
  have hneg : s * -s⁻¹ = -1 := by rw [mul_neg, mul_inv_cancel₀ hne]
  have hdiag : -s⁻¹ + s = s⁻¹ := by linarith
  have hmul : P * boost s = fromBlocks (s • 1) walsh 0 (s⁻¹ • 1) := by
    simp only [P, boost, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
      smul_mul_assoc, mul_smul_comm, Matrix.mul_one, walsh_sq, smul_smul, smul_zero,
      ← add_smul, hneg, hdiag, neg_one_smul, neg_add_cancel]
  have hdet := congrArg Matrix.det hmul
  rw [det_mul, hp, one_mul, det_fromBlocks_zero₂₁, det_smul, det_smul, det_one,
    mul_one, mul_one, ← mul_pow, mul_inv_cancel₀ hne, one_pow] at hdet
  exact hdet

private lemma boost_vector (s : ℝ) (z : Fin 256 ⊕ Fin 256 → ℝ) :
    boost s *ᵥ z =
      Sum.elim (s • (z ∘ Sum.inl) + walsh *ᵥ (z ∘ Sum.inr))
        (s • (z ∘ Sum.inr) + walsh *ᵥ (z ∘ Sum.inl)) := by
  rw [boost, fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, one_mulVec,
    add_comm (walsh *ᵥ (z ∘ Sum.inl))]

private lemma cross_comm (u v : Fin 256 → ℝ) :
    v ⬝ᵥ (walsh *ᵥ u) = u ⬝ᵥ (walsh *ᵥ v) := by
  simpa only [walsh_symm] using Matrix.dotProduct_transpose_mulVec walsh v u

private lemma boost_split (s : ℝ) (hs : s ^ 2 = 2) (z : Fin 256 ⊕ Fin 256 → ℝ) :
    splitForm (boost s *ᵥ z) = splitForm z := by
  rw [boost_vector]
  change squareSum (s • (z ∘ Sum.inl) + walsh *ᵥ (z ∘ Sum.inr)) -
    squareSum (s • (z ∘ Sum.inr) + walsh *ᵥ (z ∘ Sum.inl)) =
      squareSum (z ∘ Sum.inl) - squareSum (z ∘ Sum.inr)
  rw [scaled_add_square, scaled_add_square, walsh_isometry, walsh_isometry, cross_comm
    (z ∘ Sum.inl) (z ∘ Sum.inr), hs]
  ring

private lemma large_integer_null (s : ℝ) (hs : s ^ 2 = 2) (hspos : 0 < s)
    (hslt : s < 17 / 12) (z : Fin 256 ⊕ Fin 256 → ℤ) (hz : z ≠ 0)
    (hnull : splitForm (fun i => (z i : ℝ)) = 0) :
    4 < ∑ i, (Matrix.mulVec (boost s) (fun j => (z j : ℝ)) i) ^ 2 := by
  let x : Fin 256 → ℤ := z ∘ Sum.inl
  let y : Fin 256 → ℤ := z ∘ Sum.inr
  let u : Fin 256 → ℝ := fun i => x i
  let v : Fin 256 → ℝ := fun i => y i
  let m : ℤ := ∑ i, x i ^ 2
  have hmu : squareSum u = (m : ℝ) := by push_cast [u, squareSum, m]; rfl
  have hmv : squareSum v = (m : ℝ) := by
    change squareSum u - squareSum v = 0 at hnull
    linarith
  have hmpos : 0 < m := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := hmu ▸ squareSum_nonneg u
    by_contra! h
    have hm : (m : ℝ) = 0 := le_antisymm (by exact_mod_cast h) hm0
    have hu : u = 0 := by
      rw [squareSum_dot, hm, dotProduct_self_eq_zero] at hmu
      exact hmu
    have hv : v = 0 := by
      rw [squareSum_dot, hm, dotProduct_self_eq_zero] at hmv
      exact hmv
    apply hz
    funext i
    cases i with
    | inl i =>
      have hi := congrFun hu i
      change (z (Sum.inl i) : ℝ) = 0 at hi
      exact_mod_cast hi
    | inr i =>
      have hi := congrFun hv i
      change (z (Sum.inr i) : ℝ) = 0 at hi
      exact_mod_cast hi
  let cross : ℝ := u ⬝ᵥ (walsh *ᵥ v)
  have htotal :
      (∑ i, (Matrix.mulVec (boost s) (fun j => (z j : ℝ)) i) ^ 2) =
        6 * (m : ℝ) + 4 * s * cross := by
    rw [boost_vector, Fintype.sum_sum_type]
    change squareSum (s • u + walsh *ᵥ v) + squareSum (s • v + walsh *ᵥ u) = _
    rw [scaled_add_square, scaled_add_square, walsh_isometry, walsh_isometry, cross_comm u v,
      hmu, hmv, hs]
    simp only [cross]
    ring
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  rw [htotal]
  by_cases big : 12 ≤ m
  · have hcoarse : -(m : ℝ) ≤ cross := by
      have h := squareSum_nonneg ((1 : ℝ) • u + walsh *ᵥ v)
      rw [scaled_add_square, walsh_isometry, hmu, hmv] at h
      change 0 ≤ (1 : ℝ)^2 * (m : ℝ) + 2 * 1 * cross + (m : ℝ) at h
      linarith
    have hm12 : (12 : ℝ) ≤ m := by exact_mod_cast big
    have hslope : (1 / 3 : ℝ) < 6 - 4 * s := by linarith
    calc
      (4 : ℝ) ≤ (1 / 3 : ℝ) * (m : ℝ) := by linarith
      _ < (6 - 4 * s) * (m : ℝ) := mul_lt_mul_of_pos_right hslope hmreal
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hcoarse (show 0 ≤ s by positivity)]
  · have hm11 : (m : ℝ) ≤ 11 := by exact_mod_cast show m ≤ 11 by omega
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast show 1 ≤ m by omega
    have hfine : -(1 / 16 : ℝ) * (m : ℝ) * (m : ℝ) ≤ cross := by
      have h := small_cross x y
      dsimp only at h
      change |cross| ≤ (1 / 16 : ℝ) * squareSum u * squareSum v at h
      rw [hmu, hmv] at h
      linarith [(abs_le.mp h).1]
    have hscaled := mul_le_mul_of_nonneg_left hfine (show 0 ≤ 4 * s by positivity)
    by_cases one : m = 1
    · norm_num [one] at hscaled ⊢
      linarith
    · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast show 2 ≤ m by omega
      have hs_upper : s * (m : ℝ) ≤ (17 / 12 : ℝ) * 11 :=
        mul_le_mul hslt.le hm11 hmreal.le (by norm_num)
      have hfactor : (2 : ℝ) < 6 - s * (m : ℝ) / 4 := by linarith
      calc
        (4 : ℝ) ≤ 2 * (m : ℝ) := by linarith
        _ < (6 - s * (m : ℝ) / 4) * (m : ℝ) := mul_lt_mul_of_pos_right hfactor hmreal
        _ ≤ _ := by linarith only [hscaled]

end OMA.WalshBoost

open OMA.WalshBoost in
theorem OMA.solution : type_of% @OMA.S_mo_219106.main := by
  let s := Real.sqrt 2
  have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hslt : s < 17 / 12 := by nlinarith
  exact ⟨256, boost s, by decide, boost_det s hs, boost_split s hs,
    large_integer_null s hs hspos hslt⟩
