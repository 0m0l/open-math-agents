import OMAStatements.S_mo_484290

namespace HermiteMomentsProof

open OMA.S_mo_484290
open Matrix MeasureTheory
open scoped BigOperators ENNReal Topology

noncomputable section

private def quadratic {m : Type*} [Fintype m] (A : Matrix m m ℝ) (x : m → ℝ) : ℝ :=
  dotProduct x (A *ᵥ x)

private def monomial {m : Type*} [Fintype m] (x : m → ℝ) : ℝ :=
  ∏ i, x i

private def weighted {m : Type*} [Fintype m] (A : Matrix m m ℝ) (x : m → ℝ) : ℝ :=
  monomial x * Real.exp (-(1 / 2 : ℝ) * quadratic A x)

private theorem weighted_continuous {m : Type*} [Fintype m] (A : Matrix m m ℝ) :
    Continuous (weighted A) := by
  unfold weighted monomial quadratic dotProduct Matrix.mulVec
  fun_prop

private theorem real_star_ordered : StarOrderedRing ℝ :=
  StarOrderedRing.of_nonneg_iff' add_le_add_right fun r => by
    refine ⟨fun hr => ⟨Real.sqrt r, (Real.mul_self_sqrt hr).symm⟩, ?_⟩
    rintro ⟨s, rfl⟩
    exact mul_self_nonneg s

private theorem add_identity_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {C : Matrix m m ℝ} (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t • C).PosDef := by
  letI := real_star_ordered
  exact Matrix.PosDef.one.add_posSemidef (hC.posSemidef.smul ht)

private theorem transformed_inverse {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (transformedCov C t)⁻¹ = C⁻¹ + t • 1 ∧
      (transformedCov C t).PosDef := by
  letI := real_star_ordered
  have hA := add_identity_posDef hC ht
  have hprod : (C⁻¹ + t • 1) * transformedCov C t = 1 := by
    unfold transformedCov
    rw [← Matrix.mul_assoc, add_mul, Matrix.nonsing_inv_mul _ hC.det_pos.ne'.isUnit,
      smul_mul_assoc, one_mul, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit]
  have hp : (C⁻¹ + t • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)).PosDef :=
    hC.inv.add_posSemidef (Matrix.PosDef.one.posSemidef.smul ht)
  exact ⟨Matrix.inv_eq_left_inv hprod, (Matrix.inv_eq_right_inv hprod) ▸ hp.inv⟩

private theorem quadratic_add_identity {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (t : ℝ) (x : m → ℝ) :
    quadratic (A + t • 1) x = quadratic A x + t * ∑ i, (x i) ^ 2 := by
  have hxx : dotProduct x x = ∑ i, (x i) ^ 2 := by simp only [dotProduct, pow_two]
  unfold quadratic
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, hxx, smul_eq_mul]

private theorem reduction {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hC : C.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t • C).PosDef ∧ (transformedCov C t).PosDef ∧
      hermiteMoment C t = (Real.sqrt (1 + t • C).det)⁻¹ *
        isserlisMoment (transformedCov C t) := by
  have hA := add_identity_posDef hC ht
  obtain ⟨hi, hT⟩ := transformed_inverse hC ht
  refine ⟨hA, hT, ?_⟩
  have hdet : C.det = (1 + t • C).det * (transformedCov C t).det := by
    have hprod : transformedCov C t * (1 + t • C) = C := by
      unfold transformedCov
      exact Matrix.nonsing_inv_mul_cancel_right _ _ hA.det_pos.ne'.isUnit
    calc
      C.det = (transformedCov C t * (1 + t • C)).det := congrArg Matrix.det hprod.symm
      _ = (transformedCov C t).det * (1 + t • C).det := Matrix.det_mul _ _
      _ = _ := mul_comm _ _
  have hfun : (fun x : Fin (2 * n) → ℝ =>
        (∏ i, x i * Real.exp (-(t / 2) * (x i) ^ 2)) *
          Real.exp (-(1 / 2 : ℝ) * quadratic C⁻¹ x)) =
      weighted (transformedCov C t)⁻¹ := by
    funext x
    rw [weighted, monomial, Finset.prod_mul_distrib, ← Real.exp_sum, mul_assoc,
      ← Real.exp_add, hi, quadratic_add_identity, ← Finset.mul_sum]
    congr 2 <;> ring
  unfold hermiteMoment isserlisMoment gaussExpect
  change ((2 * Real.pi) ^ n * Real.sqrt C.det)⁻¹ *
      (∫ x, (∏ i, x i * Real.exp (-(t / 2) * (x i) ^ 2)) *
        Real.exp (-(1 / 2 : ℝ) * quadratic C⁻¹ x)) =
    (Real.sqrt (1 + t • C).det)⁻¹ *
      (((2 * Real.pi) ^ n * Real.sqrt (transformedCov C t).det)⁻¹ *
        ∫ x, weighted (transformedCov C t)⁻¹ x)
  rw [hfun, hdet, Real.sqrt_mul hA.det_pos.le]
  have hp : 0 < (2 * Real.pi) ^ n := pow_pos (mul_pos (by norm_num) Real.pi_pos) _
  field_simp [hp.ne', (Real.sqrt_pos.2 hA.det_pos).ne', (Real.sqrt_pos.2 hT.det_pos).ne'] <;> ring

private theorem integral_matrix_comp {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (hA : A.det ≠ 0) (f : (m → ℝ) → ℝ) (hf : Continuous f) :
    (∫ x, f (A *ᵥ x)) = |A.det⁻¹| * ∫ x, f x := by
  have hm : Measurable A.toLin' := A.toLin'.continuous_on_pi.measurable
  calc
    (∫ x, f (A *ᵥ x)) = ∫ y, f y ∂Measure.map A.toLin' volume := by
      simp only [← Matrix.toLin'_apply]
      exact (integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable).symm
    _ = _ := by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hA, integral_smul_measure,
        ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

private def signs {n : ℕ} (S : Finset (Fin (2 * n))) (i : Fin (2 * n)) : ℝ :=
  if i ∈ S then -1 else 1

private theorem signs_sq {n : ℕ} (S : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    signs S i * signs S i = 1 := by
  by_cases h : i ∈ S <;> norm_num [signs, h]

private theorem diagonal_signs_sq {n : ℕ} (S : Finset (Fin (2 * n))) :
    diagonal (signs S) * diagonal (signs S) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext (signs_sq S))

private theorem block_iff_reflection {n : ℕ}
    (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (S : Finset (Fin (2 * n))) :
    IsBlockUncorrelated C S ↔ diagonal (signs S) * C * diagonal (signs S) = C := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [signs, hi, hj]
    · simp [signs, hi, hj, (h i hi j hj).1]
    · simp [signs, hi, hj, (h j hj i hi).2]
    · simp [signs, hi, hj]
  · intro h i hi j hj
    have hij := congrArg (fun M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ => M i j) h
    have hji := congrArg (fun M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ => M j i) h
    simp only [mul_diagonal, diagonal_mul, signs, if_pos hi, if_neg hj] at hij hji
    constructor <;> linarith

private theorem reflected_inverse {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {S : Finset (Fin (2 * n))}
    (h : diagonal (signs S) * C * diagonal (signs S) = C) :
    diagonal (signs S) * C⁻¹ * diagonal (signs S) = C⁻¹ := by
  have hD := Matrix.inv_eq_right_inv (diagonal_signs_sq S)
  simpa only [Matrix.mul_inv_rev, hD, Matrix.mul_assoc] using
    congrArg (fun M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ => M⁻¹) h

private theorem transformed_block {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {S : Finset (Fin (2 * n))} {t : ℝ} (hC : C.PosDef) (ht : 0 ≤ t)
    (hS : IsBlockUncorrelated C S) : IsBlockUncorrelated (transformedCov C t) S := by
  have hB := reflected_inverse ((block_iff_reflection C S).1 hS)
  have hP : diagonal (signs S) * (C⁻¹ + t • 1) * diagonal (signs S) =
      C⁻¹ + t • 1 := by
    rw [mul_add, add_mul, hB, mul_smul_comm, mul_one, smul_mul_assoc, diagonal_signs_sq]
  have hi := (transformed_inverse hC ht).1
  have hT : (C⁻¹ + t • 1)⁻¹ = transformedCov C t := by
    rw [← hi, Matrix.nonsing_inv_nonsing_inv _
      (transformed_inverse hC ht).2.det_pos.ne'.isUnit]
  exact (block_iff_reflection _ _).2 (hT ▸ reflected_inverse hP)

private theorem reflected_monomial {n : ℕ} {S : Finset (Fin (2 * n))}
    (hS : Odd S.card) (x : Fin (2 * n) → ℝ) :
    monomial (diagonal (signs S) *ᵥ x) = -monomial x := by
  unfold monomial
  simp only [Matrix.mulVec_diagonal, Finset.prod_mul_distrib]
  have hs : (∏ i, signs S i) = (-1 : ℝ) := by
    simp only [signs, Finset.prod_ite_mem_eq, Finset.prod_const, hS.neg_one_pow]
  rw [hs, neg_one_mul]

private theorem odd_moment_zero {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {S : Finset (Fin (2 * n))} (hC : IsBlockUncorrelated C S)
    (hS : Odd S.card) : isserlisMoment C = 0 := by
  let D := diagonal (signs S)
  have hD : D * D = 1 := diagonal_signs_sq S
  have hd : D.det ^ 2 = 1 := by rw [pow_two, ← Matrix.det_mul, hD, Matrix.det_one]
  have habs : |D.det| = 1 := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_one] using congrArg Real.sqrt hd
  have hne : D.det ≠ 0 := by
    intro h
    simp [h] at hd
  have hq (x : Fin (2 * n) → ℝ) :
      quadratic C⁻¹ (D *ᵥ x) = quadratic C⁻¹ x := by
    have hsym : Dᵀ = D := Matrix.diagonal_transpose _
    have hB : D * C⁻¹ * D = C⁻¹ := reflected_inverse ((block_iff_reflection C S).1 hC)
    unfold quadratic
    calc
      dotProduct (D *ᵥ x) (C⁻¹ *ᵥ (D *ᵥ x)) =
          dotProduct (C⁻¹ *ᵥ (D *ᵥ x)) (Dᵀ *ᵥ x) := by rw [hsym, dotProduct_comm]
      _ = dotProduct x (D *ᵥ (C⁻¹ *ᵥ (D *ᵥ x))) :=
        Matrix.dotProduct_transpose_mulVec _ _ _
      _ = dotProduct x (C⁻¹ *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hB]
  have hcomp : (fun x => weighted C⁻¹ (D *ᵥ x)) = fun x => -weighted C⁻¹ x := by
    funext x
    simp only [weighted, hq, show monomial (D *ᵥ x) = -monomial x from
      reflected_monomial hS x, neg_mul]
  have hchange := integral_matrix_comp D hne (weighted C⁻¹) (weighted_continuous C⁻¹)
  rw [hcomp, integral_neg, abs_inv, habs, inv_one, one_mul] at hchange
  have hz : (∫ x, weighted C⁻¹ x) = 0 := by linarith
  unfold isserlisMoment gaussExpect
  change _ * (∫ x, weighted C⁻¹ x) = 0
  rw [hz, mul_zero]

private theorem matching_crosses {n : ℕ} {S : Finset (Fin (2 * n))}
    (hS : Odd S.card) (σ : Equiv.Perm (Fin (2 * n))) (hσ : IsPerfectMatching σ) :
    ∃ i ∈ S, σ i ∉ S := by
  classical
  by_contra h
  have hs : ∀ i ∈ S, σ i ∈ S := by
    intro i hi
    by_contra hj
    exact h ⟨i, hi, hj⟩
  let f : S → S := fun i => ⟨σ i, hs i i.property⟩
  have hf : Function.Involutive f := fun i => Subtype.ext (hσ.1 i)
  let e : Equiv.Perm S := ⟨f, f, hf, hf⟩
  have he : e ^ (2 ^ 1 : ℕ) = 1 := by
    rw [pow_one, pow_two]
    apply Equiv.ext
    intro i
    exact hf i
  have hn : ¬2 ∣ Fintype.card S := by
    rw [Fintype.card_coe]
    exact fun hdiv => Nat.not_even_iff_odd.mpr hS (even_iff_two_dvd.mpr hdiv)
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨i, hi⟩ := Equiv.Perm.exists_fixed_point_of_prime (n := 1) hn he
  exact hσ.2 i (congrArg Subtype.val hi)

private theorem block_result {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    {t : ℝ} {S : Finset (Fin (2 * n))} (hC : C.PosDef) (ht : 0 ≤ t)
    (hB : IsBlockUncorrelated C S) (hS : Odd S.card) :
    IsBlockUncorrelated (transformedCov C t) S ∧
      hermiteMoment C t = 0 ∧ isserlisMoment C = 0 ∧
      ∀ σ, IsPerfectMatching σ → ∃ i, transformedCov C t i (σ i) = 0 := by
  have hT := transformed_block hC ht hB
  refine ⟨hT, ?_, odd_moment_zero hB hS, ?_⟩
  · rw [(reduction hC ht).2.2, odd_moment_zero hT hS, mul_zero]
  · intro σ hσ
    obtain ⟨i, hi, hj⟩ := matching_crosses hS σ hσ
    exact ⟨i, (hT i hi (σ i) hj).1⟩

private theorem isserlis_scale {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hC : C.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    isserlisMoment (lam • C) = lam ^ n * isserlisMoment C := by
  let s := Real.sqrt lam
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := s • 1
  have hs : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have hsd : s * s = lam := by simpa only [pow_two] using hs
  have hpow : s ^ (2 * n) = lam ^ n := by rw [pow_mul, hs]
  have hdet : A.det = lam ^ n := by
    simp only [A, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hpow]
  have hci : (lam • C)⁻¹ = lam⁻¹ • C⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hlam.ne',
      one_smul, Matrix.mul_nonsing_inv _ hC.det_pos.ne'.isUnit]
  have hfun : (fun x => weighted (lam • C)⁻¹ (A *ᵥ x)) =
      (fun x => lam ^ n * weighted C⁻¹ x) := by
    funext x
    have hAx : A *ᵥ x = s • x := by simp only [A, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hq : quadratic (lam • C)⁻¹ (A *ᵥ x) = quadratic C⁻¹ x := by
      simp only [hAx, hci, quadratic, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      calc
        s * (lam⁻¹ * (s * dotProduct x (C⁻¹ *ᵥ x))) =
            (lam⁻¹ * (s * s)) * dotProduct x (C⁻¹ *ᵥ x) := by ring
        _ = _ := by rw [hsd, inv_mul_cancel₀ hlam.ne', one_mul]
    have hm : monomial (A *ᵥ x) = lam ^ n * monomial x := by
      simp only [monomial, hAx, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow]
    simp only [weighted, hq, hm, mul_assoc]
  have hdpos : 0 < lam ^ n := pow_pos hlam _
  have hcomp := integral_matrix_comp A (show A.det ≠ 0 by rw [hdet]; exact hdpos.ne') (weighted (lam • C)⁻¹)
    (weighted_continuous _)
  rw [hfun, integral_const_mul, hdet, abs_of_pos (inv_pos.2 hdpos)] at hcomp
  have hint : (∫ x, weighted (lam • C)⁻¹ x) =
      (lam ^ n) ^ 2 * (∫ x, weighted C⁻¹ x) := by
    calc
      (∫ x, weighted (lam • C)⁻¹ x) =
          lam ^ n * ((lam ^ n)⁻¹ * (∫ x, weighted (lam • C)⁻¹ x)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hdpos.ne', one_mul]
      _ = _ := by rw [← hcomp, pow_two, mul_assoc]
  have hroot : Real.sqrt (lam • C).det = lam ^ n * Real.sqrt C.det := by
    have hscale : lam ^ (2 * n) = (lam ^ n) ^ 2 :=
      (congrArg (fun k : ℕ => lam ^ k) (Nat.mul_comm 2 n)).trans (pow_mul lam n 2)
    simp only [Matrix.det_smul, Fintype.card_fin, hscale,
      Real.sqrt_mul (sq_nonneg (lam ^ n)) _, Real.sqrt_sq hdpos.le]
  unfold isserlisMoment gaussExpect
  change ((2 * Real.pi) ^ n * Real.sqrt (lam • C).det)⁻¹ *
      (∫ x, weighted (lam • C)⁻¹ x) =
    lam ^ n * (((2 * Real.pi) ^ n * Real.sqrt C.det)⁻¹ * (∫ x, weighted C⁻¹ x))
  rw [hint, hroot]
  have hp : 0 < (2 * Real.pi) ^ n := pow_pos (mul_pos (by norm_num) Real.pi_pos) _
  field_simp [hp.ne', hdpos.ne', (Real.sqrt_pos.2 hC.det_pos).ne'] <;> ring

private theorem scaling_result {n : ℕ} {C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hC : C.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    hermiteMoment (lam • C) 1 =
      lam ^ n * (Real.sqrt (1 + lam • C).det)⁻¹ *
        isserlisMoment (C * (1 + lam • C)⁻¹) := by
  letI := real_star_ordered
  have hT : (C * (1 + lam • C)⁻¹).PosDef := (transformed_inverse hC hlam.le).2
  calc
    hermiteMoment (lam • C) 1 = (Real.sqrt (1 + lam • C).det)⁻¹ *
        isserlisMoment (lam • (C * (1 + lam • C)⁻¹)) := by
      simpa only [transformedCov, one_smul, smul_mul_assoc] using
        (reduction (t := 1) (hC.smul hlam) zero_le_one).2.2
    _ = _ := by
      rw [isserlis_scale hT hlam]
      ring

private def starCov : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  if i = 0 ∧ j = 0 then 4 else if i = 0 ∨ j = 0 ∨ i = j then 1 else 0

private theorem starCov_pos : starCov.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have hstar : star x = x := by funext i; exact star_trivial (x i)
    have hq : quadratic starCov x =
        (x 0) ^ 2 + (x 0 + x 1) ^ 2 + (x 0 + x 2) ^ 2 + (x 0 + x 3) ^ 2 := by
      simp only [quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
      change x 0 * (4 * x 0 + 1 * x 1 + 1 * x 2 + 1 * x 3) +
        x 1 * (1 * x 0 + 1 * x 1 + 0 * x 2 + 0 * x 3) +
        x 2 * (1 * x 0 + 0 * x 1 + 1 * x 2 + 0 * x 3) +
        x 3 * (1 * x 0 + 0 * x 1 + 0 * x 2 + 1 * x 3) = _
      ring
    rw [hstar]
    change 0 < quadratic starCov x
    rw [hq]
    by_contra h
    have hn := not_lt.mp h
    have hz0 : x 0 = 0 := by
      by_contra h0
      nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1),
        sq_nonneg (x 0 + x 2), sq_nonneg (x 0 + x 3)]
    simp only [hz0, zero_add, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hn
    have hz1 : x 1 = 0 := by
      by_contra h1
      nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 2), sq_nonneg (x 3)]
    have hz2 : x 2 = 0 := by
      by_contra h2
      nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 1), sq_nonneg (x 3)]
    have hz3 : x 3 = 0 := by
      by_contra h3
      nlinarith [sq_pos_of_ne_zero h3, sq_nonneg (x 1), sq_nonneg (x 2)]
    apply hx
    funext i
    fin_cases i
    · exact hz0
    · exact hz1
    · exact hz2
    · exact hz3

private theorem starCov_nonneg (i j : Fin 4) : 0 ≤ starCov i j := by
  unfold starCov
  split
  · norm_num
  · split <;> norm_num

private def discriminant (t : ℝ) : ℝ := 1 + 5 * t + t ^ 2

private theorem discriminant_pos {t : ℝ} (ht : 0 ≤ t) : 0 < discriminant t := by
  unfold discriminant
  positivity

private theorem star_add_det (t : ℝ) :
    (1 + t • starCov).det = (1 + t) ^ 2 * discriminant t := by
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  have h00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := rfl
  have h01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have h02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have h10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have h11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := rfl
  have h12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have h20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have h21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have h22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := rfl
  have h30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := rfl
  have h31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := rfl
  have h32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hs0, hs1, hs2,
    h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  norm_num [Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    starCov, discriminant, Fin.ext_iff, Fin.isValue] <;> ring

private def starNumerator (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  if i = 0 ∧ j = 0 then (1 + t) * (4 + t)
  else if i = 0 ∨ j = 0 then 1 + t
  else if i = j then discriminant t - t else -t

private theorem star_numerator_mul (t : ℝ) :
    starNumerator t * (1 + t • starCov) = ((1 + t) * discriminant t) • starCov := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) only [starNumerator, starCov, discriminant, Matrix.mul_apply,
      Matrix.one_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      Fin.ext_iff, if_pos, if_neg, if_true, if_false] <;>
    norm_num <;> ring

private theorem star_transformed {t : ℝ} (ht : 0 ≤ t) :
    transformedCov (n := 2) starCov t = ((1 + t) * discriminant t)⁻¹ • starNumerator t := by
  have hA := add_identity_posDef starCov_pos ht
  have hd : (1 + t) * discriminant t ≠ 0 :=
    (mul_pos (by linarith) (discriminant_pos ht)).ne'
  have hn : starNumerator t = ((1 + t) * discriminant t) • transformedCov (n := 2) starCov t := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M * (1 + t • starCov)⁻¹)
      (star_numerator_mul t)
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit,
      mul_one, ← smul_mul_assoc, transformedCov] using h
  conv_rhs => rw [hn, smul_smul, inv_mul_cancel₀ hd, one_smul]

private def gaussian1 (x : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * x ^ 2)

private def density4 (x : Fin 4 → ℝ) : ℝ := ∏ i, gaussian1 (x i)

private theorem gaussian_density4 (x : Fin 4 → ℝ) :
    Real.exp (-(1 / 2 : ℝ) * dotProduct x x) = density4 x := by
  simp only [density4, gaussian1, ← Real.exp_sum, ← Finset.mul_sum, dotProduct, pow_two]

private def countFour (a b c d i : Fin 4) : ℕ :=
  (if a = i then 1 else 0) + (if b = i then 1 else 0) +
    (if c = i then 1 else 0) + (if d = i then 1 else 0)

private def mixedFourth (a b c d : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  x a * x b * x c * x d * density4 x

private theorem mixedFourth_eq_prod (a b c d : Fin 4) (x : Fin 4 → ℝ) :
    mixedFourth a b c d x =
      ∏ i, (x i) ^ countFour a b c d i * gaussian1 (x i) := by
  rw [Finset.prod_mul_distrib, mixedFourth, density4]
  congr 1
  have hx (j : Fin 4) : (∏ i : Fin 4, (x i) ^ (if j = i then 1 else 0 : ℕ)) = x j := by
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
    · simp only [if_pos rfl, if_true, pow_one]
    · intro i _ hi
      simp only [if_neg (Ne.symm hi), pow_zero]
  simp only [countFour, pow_add, Finset.prod_mul_distrib, hx]

private def standardCoefficient (k : ℕ) : ℝ :=
  if k = 0 ∨ k = 2 then 1 else if k = 4 then 3 else 0

private def standardCoefficientNat (k : ℕ) : ℕ :=
  if k = 0 ∨ k = 2 then 1 else if k = 4 then 3 else 0

set_option maxHeartbeats 1000000 in
private theorem standard_coefficient_nat_prod :
    ∀ a b c d : Fin 4,
      (∏ i, standardCoefficientNat (countFour a b c d i)) =
        (if a = b ∧ c = d then 1 else 0) +
        (if a = c ∧ b = d then 1 else 0) +
        (if a = d ∧ b = c then 1 else 0) := by
  intro a
  fin_cases a <;> decide

private theorem standard_coefficient_prod (a b c d : Fin 4) :
    (∏ i, standardCoefficient (countFour a b c d i)) =
      (if a = b ∧ c = d then 1 else 0) +
      (if a = c ∧ b = d then 1 else 0) +
      (if a = d ∧ b = c then 1 else 0) := by
  have hcast (k : ℕ) : (standardCoefficientNat k : ℝ) = standardCoefficient k := by
    by_cases hk : k = 0 ∨ k = 2
    · simp only [standardCoefficientNat, standardCoefficient, if_pos hk, if_true, Nat.cast_one]
    · by_cases hk4 : k = 4
      · simp only [standardCoefficientNat, standardCoefficient, if_neg hk, if_pos hk4, if_true,
          Nat.cast_ofNat (n := 3)]
      · simp only [standardCoefficientNat, standardCoefficient, if_neg hk, if_neg hk4, if_false,
          Nat.cast_zero]
  have hite (p : Prop) [Decidable p] :
      ((if p then (1 : ℕ) else 0 : ℕ) : ℝ) = (if p then 1 else 0) := by
    by_cases hp : p
    · simp only [if_pos hp, Nat.cast_one]
    · simp only [if_neg hp, Nat.cast_zero]
  simpa only [Nat.cast_prod, Nat.cast_add, hite, hcast]
    using congrArg (fun n : ℕ => (n : ℝ)) (standard_coefficient_nat_prod a b c d)

private theorem covariance_factor (C : Matrix (Fin 4) (Fin 4) ℝ) (hC : C.PosDef) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, C = A * Aᵀ := by
  let s : Fin 4 → ℝ := fun i => Real.sqrt (hC.isHermitian.eigenvalues i)
  let U : Matrix (Fin 4) (Fin 4) ℝ := hC.isHermitian.eigenvectorUnitary
  refine ⟨U * diagonal s, ?_⟩
  have hs : (fun i => s i * s i) = hC.isHermitian.eigenvalues := by
    funext i
    exact Real.mul_self_sqrt (hC.eigenvalues_pos i).le
  have hd : diagonal s * diagonal s = diagonal hC.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal, hs]
  have hspec : C = U * diagonal hC.isHermitian.eigenvalues * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_def, id_eq, Unitary.coe_star, U] using hC.isHermitian.spectral_theorem
  calc
    C = U * diagonal hC.isHermitian.eigenvalues * Uᵀ := hspec
    _ = (U * diagonal s) * (U * diagonal s)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, ← hd, Matrix.mul_assoc]

private def fourthPairings (C : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2

private def rowCoefficient (A : Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) : ℝ :=
  A 0 a * A 1 b * A 2 c * A 3 d

private theorem fourth_pairing_sum (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, rowCoefficient A a b c d *
      ((if a = b ∧ c = d then (1 : ℝ) else 0) +
       (if a = c ∧ b = d then 1 else 0) +
       (if a = d ∧ b = c then 1 else 0))) = fourthPairings (A * Aᵀ) := by
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib, rowCoefficient,
    fourthPairings, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Fin.isValue]
  norm_num [Fin.ext_iff] <;> ring

private theorem fourth_expansion (A : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    monomial (A *ᵥ x) * density4 x =
      ∑ a, ∑ b, ∑ c, ∑ d, rowCoefficient A a b c d * mixedFourth a b c d x := by
  simp only [monomial, Fin.prod_univ_four, Matrix.mulVec, dotProduct, mul_assoc]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  unfold rowCoefficient mixedFourth
  ring

private theorem fourth_integral_expansion
    (hint : ∀ a b c d, Integrable (mixedFourth a b c d))
    (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (∫ x, monomial (A *ᵥ x) * density4 x) =
      ∑ a, ∑ b, ∑ c, ∑ d, rowCoefficient A a b c d * ∫ x, mixedFourth a b c d x := by
  simp only [fourth_expansion]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro c _
        rw [integral_finsetSum]
        · simp only [integral_const_mul]
        · exact fun d _ => (hint a b c d).const_mul _
      · exact fun c _ => integrable_finsetSum _ fun d _ => (hint a b c d).const_mul _
    · exact fun b _ => integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun d _ => (hint a b c d).const_mul _
  · exact fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (hint a b c d).const_mul _

private theorem isserlis_four_from_standard
    (hint : ∀ a b c d, Integrable (mixedFourth a b c d))
    (heval : ∀ a b c d, (∫ x, mixedFourth a b c d x) =
      (2 * Real.pi) ^ 2 *
        ((if a = b ∧ c = d then (1 : ℝ) else 0) +
         (if a = c ∧ b = d then 1 else 0) +
         (if a = d ∧ b = c then 1 else 0)))
    (C : Matrix (Fin 4) (Fin 4) ℝ) (hC : C.PosDef) :
    isserlisMoment (n := 2) C = fourthPairings C := by
  obtain ⟨A, hA⟩ := covariance_factor C hC
  have hdet : C.det = A.det ^ 2 := by rw [hA, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have hne : A.det ≠ 0 := by
    intro h
    have hp := hC.det_pos
    rw [hdet, h] at hp
    norm_num at hp
  have hAt : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hne.isUnit
  have hquad (x : Fin 4 → ℝ) : quadratic C⁻¹ (A *ᵥ x) = dotProduct x x := by
    have hmat : Aᵀ * C⁻¹ * A = 1 := by
      rw [hA, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAt,
        one_mul, Matrix.nonsing_inv_mul _ hne.isUnit]
    unfold quadratic
    calc
      dotProduct (A *ᵥ x) (C⁻¹ *ᵥ (A *ᵥ x)) =
          dotProduct (C⁻¹ *ᵥ (A *ᵥ x)) (Aᵀᵀ *ᵥ x) := by
        rw [Matrix.transpose_transpose, dotProduct_comm]
      _ = dotProduct x (Aᵀ *ᵥ (C⁻¹ *ᵥ (A *ᵥ x))) :=
        Matrix.dotProduct_transpose_mulVec _ _ _
      _ = dotProduct x x := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat, Matrix.one_mulVec]
  have hchange := integral_matrix_comp A hne (weighted C⁻¹) (weighted_continuous _)
  simp only [weighted, hquad, gaussian_density4] at hchange
  have hexpand := fourth_integral_expansion hint A
  simp only [heval] at hexpand
  have heq :
      (∫ x, monomial (A *ᵥ x) * density4 x) = (2 * Real.pi) ^ 2 * fourthPairings C := by
    rw [hexpand, hA, ← fourth_pairing_sum]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [heq] at hchange
  unfold isserlisMoment gaussExpect
  change ((2 * Real.pi) ^ 2 * Real.sqrt C.det)⁻¹ * (∫ x, weighted C⁻¹ x) = fourthPairings C
  rw [hdet, Real.sqrt_sq_eq_abs]
  have hp : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
  rw [abs_inv] at hchange
  change (2 * Real.pi) ^ 2 * fourthPairings C =
    |A.det|⁻¹ * (∫ x, weighted C⁻¹ x) at hchange
  have habs : |A.det| ≠ 0 := abs_ne_zero.mpr hne
  calc
    _ = ((2 * Real.pi) ^ 2)⁻¹ * (|A.det|⁻¹ * (∫ x, weighted C⁻¹ x)) := by
      field_simp [hp, habs] <;> ring
    _ = _ := by rw [← hchange, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

open Set Filter
open scoped Topology

private theorem interval_integral_bound {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ x ∈ Ioc a b, ‖g x‖ ≤ M) :
    ‖∫ x in Ioc a b, g x‖ ≤ M * (b - a) := by
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure ℝ).restrict (Ioc a b))
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hM))
  simpa only [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using h

private theorem interval_integrable_local {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    Integrable g ((volume : Measure ℝ).restrict (Ioc a b)) := by
  letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hg.norm.continuousOn
  refine ⟨hg.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M) ?_⟩
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun x hx => hM ⟨x, Ioc_subset_Icc_self hx, rfl⟩)

private theorem ioc_primitive {F g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hg : Continuous g)
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (g x) x) :
    (∫ x in Ioc a b, g x) = F b - F a := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  let P (x : ℝ) : ℝ := ∫ z in Ioc a x, g z
  have hP0 : P a = 0 := by simp [P]
  have hPdiff {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) :
      P v - P u = ∫ z in Ioc u v, g z := by
    have hμ : (volume : Measure ℝ).restrict (Ioc a v) =
        volume.restrict (Ioc a u) + volume.restrict (Ioc u v) := by
      rw [← Ioc_union_Ioc_eq_Ioc hau huv,
        Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    unfold P
    rw [hμ,
      integral_add_measure (interval_integrable_local hg a u) (interval_integrable_local hg u v)]
    ring
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).bddAbove_image hg.norm.continuousOn
  have hc : ContinuousOn P (Icc a b) := by
    apply Metric.continuousOn_iff.mpr
    intro x hx ε hε
    refine ⟨ε / (max B 0 + 1), by positivity, ?_⟩
    intro y hy hxy
    have hbound {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :
        ‖P v - P u‖ ≤ max B 0 * (v-u) := by
      rw [hPdiff hu huv]
      exact interval_integral_bound huv fun z hz =>
        (hB ⟨z, ⟨hu.trans hz.1.le, hz.2.trans hv⟩, rfl⟩).trans (le_max_left _ _)
    rw [Real.dist_eq] at hxy ⊢
    have hle : |P y - P x| ≤ max B 0 * |y - x| := by
      rcases le_total x y with h | h
      · simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)] using hbound hx.1 hy.2 h
      · rw [abs_sub_comm (P y), abs_sub_comm y, abs_of_nonneg (sub_nonneg.mpr h)]
        simpa only [Real.norm_eq_abs] using hbound hy.1 hx.2 h
    have hlt := (lt_div_iff₀ (show 0 < max B 0 + 1 by positivity)).mp hxy
    nlinarith [abs_nonneg (y - x), le_max_right B 0]
  have hpd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt P (g x) x := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.mp
      (show ContinuousAt g x from hg.continuousAt) (ε / 2) (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds x (show 0 < min δ (min (x-a) (b-x)) by
          exact lt_min hδ (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)))),
      self_mem_nhdsWithin] with y hy hne
    have hclose : |y - x| < min δ (min (x-a) (b-x)) := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hyδ := hclose.trans_le (min_le_left _ _)
    have hya : a ≤ y := by
      have := hclose.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hh := neg_abs_le (y-x)
      linarith
    have hnb : y ≠ x := by simpa only [mem_compl_iff, mem_singleton_iff] using hne
    have hden : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hnb)
    have herr {u v : ℝ} (huv : u ≤ v)
        (hδ' : ∀ z ∈ Ioc u v, |z-x| < δ) :
        ‖(∫ z in Ioc u v, g z) - (v-u) * g x‖ ≤ (ε / 2) * (v-u) := by
      letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc u v)) :=
        isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      have hconstant : (∫ _ in Ioc u v, g x) = (v-u) * g x := by
        rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr huv), smul_eq_mul]
      rw [← hconstant, ← integral_sub (interval_integrable_local hg u v) (integrable_const _)]
      apply interval_integral_bound huv
      intro z hz
      have hdist : dist z x < δ := by simpa only [Real.dist_eq] using hδ' z hz
      simpa only [Real.norm_eq_abs, Real.dist_eq] using (hgδ hdist).le
    have hquot : |(P y - P x) - (y-x) * g x| ≤ (ε/2) * |y-x| := by
      rcases lt_or_gt_of_ne hnb with h | h
      · rw [abs_of_neg (sub_neg.mpr h)]
        have hh := herr h.le (u := y) (v := x) fun z hz => by
          rw [abs_of_nonpos (sub_nonpos.mpr hz.2)]
          rw [abs_of_neg (sub_neg.mpr h)] at hyδ
          linarith [hz.1]
        have hdif := hPdiff hya h.le
        have herr' : (P y - P x) - (y-x) * g x =
            -((∫ z in Ioc y x, g z) - (x-y) * g x) := by
          rw [← hdif]
          ring
        rw [herr', abs_neg, neg_sub]
        simpa only [Real.norm_eq_abs] using hh
      · rw [abs_of_pos (sub_pos.mpr h), hPdiff hx.1.le h.le]
        have hh := herr h.le (u := x) (v := y) fun z hz => by
          rw [abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
          rw [abs_of_pos (sub_pos.mpr h)] at hyδ
          linarith [hz.2]
        simpa only [Real.norm_eq_abs] using hh
    rw [Real.dist_eq, slope_def_field]
    have heq : (P y - P x) / (y - x) - g x =
        ((P y - P x) - (y-x) * g x) / (y-x) := by
      field_simp [sub_ne_zero.mpr hnb] <;> ring
    rw [heq, abs_div]
    exact ((div_le_iff₀ (lt_of_le_of_ne (abs_nonneg _) hden.symm)).2 hquot).trans_lt (by linarith)
  -- Equality on the interior extends to the endpoints by continuity.
  have hl : Set.EqOn (fun z => P z - F z) (fun _ => P ((a+b)/2) - F ((a+b)/2)) (Ioo a b) := by
    intro x hx
    have hder : ∀ z ∈ Ioo a b, HasDerivAt (fun z => P z - F z) 0 z := by
      intro z hz
      simpa only [sub_self] using (hpd z hz).fun_sub (hd z hz)
    exact isOpen_Ioo.is_const_of_fderiv_eq_zero isPreconnected_Ioo
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        apply ContinuousLinearMap.ext
        intro u
        change (fderiv ℝ (fun w => P w - F w) z) u = 0
        rw [fderiv_eq_deriv_mul, (hder z hz).deriv, zero_mul])
      hx ⟨by linarith, by linarith⟩
  have hall := hl.of_subset_closure (hc.sub hF) continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hab'.ne] <;> exact Subset.rfl)
  have ha := hall (left_mem_Icc.mpr hab)
  have hb := hall (right_mem_Icc.mpr hab)
  change P a - F a = _ at ha
  change P b - F b = _ at hb
  change P b = F b - F a
  linarith

private theorem sine_strict_derivative (x : ℂ) :
    HasStrictDerivAt Complex.sin (Complex.cos x) x := by
  simp only [Complex.cos, div_eq_mul_inv]
  convert!
    ((((hasStrictDerivAt_id x).fun_neg.mul_const Complex.I).cexp.sub
              ((hasStrictDerivAt_id x).mul_const Complex.I).cexp).mul_const
          Complex.I).mul_const (2 : ℂ)⁻¹ using 1
  simp only [id]
  rw [sub_mul, mul_assoc, mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg,
    mul_one, one_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, sub_neg_eq_add, add_comm]

private theorem arcsine_derivative {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := by
  have hp : 0 < Real.sqrt (1 - x ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [mul_pos (by linarith [hx.1] : 0 < 1 + x) (by linarith [hx.2] : 0 < 1 - x)])
  simp only [← Real.cos_arcsin, one_div] at hp ⊢
  exact (Real.sinPartialHomeomorph.hasStrictDerivAt_symm hx hp.ne'
    ((sine_strict_derivative (↑(Real.arcsin x) : ℂ)).real_of_complex)).hasDerivAt

private theorem diameter_integral {r : ℝ} (hr : 0 < r) :
    (∫ x in Ioc (-r) r, 2 * Real.sqrt (r ^ 2 - x ^ 2)) = Real.pi * r ^ 2 := by
  let F (x : ℝ) := x * Real.sqrt (r ^ 2 - x ^ 2) + r ^ 2 * Real.arcsin (x/r)
  have hc : Continuous F := by
    dsimp [F]
    exact (continuous_id.mul (Real.continuous_sqrt.comp (by fun_prop))).add
      (continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const r)))
  have hd (x : ℝ) (hx : x ∈ Ioo (-r) r) :
      HasDerivAt F (2 * Real.sqrt (r ^ 2 - x ^ 2)) x := by
    have hp : 0 < r ^ 2 - x ^ 2 := by
      nlinarith [mul_pos (show 0 < r + x by linarith [hx.1]) (sub_pos.mpr hx.2)]
    have harg : x / r ∈ Ioo (-1 : ℝ) 1 :=
      ⟨(lt_div_iff₀ hr).2 (by simpa using hx.1), (div_lt_iff₀ hr).2 (by simpa using hx.2)⟩
    have hroot : Real.sqrt (1 - (x / r) ^ 2) = Real.sqrt (r ^ 2 - x ^ 2) / r := by
      rw [show 1 - (x / r) ^ 2 = (r ^ 2 - x ^ 2) / r ^ 2 by field_simp [hr.ne'] <;> ring,
        Real.sqrt_div hp.le, Real.sqrt_sq hr.le]
    have hs := ((hasDerivAt_const x (r ^ 2)).sub ((hasDerivAt_id x).pow 2)).sqrt hp.ne'
    have ha := (arcsine_derivative harg).comp x ((hasDerivAt_id x).div_const r)
    have hh := (((hasDerivAt_id x).mul hs).add (ha.const_mul (r ^ 2)))
    simp only [id_eq, Function.comp_def, hroot] at hh
    have hcoef :
        1 * Real.sqrt (r ^ 2 - x ^ 2) +
            x * ((0 - ↑(2 : ℕ) * x ^ (2 - 1) * 1) / (2 * Real.sqrt (r ^ 2 - x ^ 2))) +
          r ^ 2 * ((1 / (Real.sqrt (r ^ 2 - x ^ 2) / r)) * (1 / r)) =
        2 * Real.sqrt (r ^ 2 - x ^ 2) := by
      have hsquared := Real.sq_sqrt hp.le
      have hn := (Real.sqrt_pos.2 hp).ne'
      norm_num
      field_simp [hr.ne', hn]
      nlinarith [hsquared]
    rw [← hcoef]
    exact hh
  rw [ioc_primitive (show -r ≤ r by linarith) hc.continuousOn (by fun_prop) hd]
  norm_num [F, neg_sq, hr.ne', Real.arcsin_one, Real.arcsin_neg_one] <;> ring

private def radiusSq (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2) / 2

private theorem radius_continuous : Continuous radiusSq := by unfold radiusSq; fun_prop

private theorem disk_volume {r : ℝ} (hr : 0 < r) :
    (volume : Measure ℝ).prod volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2} =
      ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hrm : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.prod_apply hrm]
  have hs (x : ℝ) : (volume : Measure ℝ) {y | x ^ 2 + y ^ 2 ≤ r ^ 2} =
      (Ioc (-r) r).indicator (fun z => ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - z ^ 2))) x := by
    by_cases hx : x ∈ Ioc (-r) r
    · rw [indicator_of_mem hx]
      have hp : 0 ≤ r ^ 2 - x ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ r + x by linarith [hx.1]) (sub_nonneg.mpr hx.2)]
      have hset : {y | x ^ 2 + y ^ 2 ≤ r ^ 2} =
          Icc (-Real.sqrt (r ^ 2 - x ^ 2)) (Real.sqrt (r ^ 2 - x ^ 2)) := by
        ext y
        have hd := Real.sq_sqrt hp
        have hm := Real.sqrt_nonneg (r ^ 2 - x ^ 2)
        simp only [mem_setOf_eq, mem_Icc, ← abs_le]
        constructor
        · intro h
          by_contra hh
          have hlt := lt_of_not_ge hh
          nlinarith [sq_abs y, mul_pos (sub_pos.mpr hlt) (show 0 < |y| + Real.sqrt (r ^ 2 - x ^ 2) by linarith)]
        · intro h
          nlinarith [sq_abs y, mul_nonneg (sub_nonneg.mpr h) (add_nonneg hm (abs_nonneg y))]
      rw [hset, Real.volume_Icc, sub_neg_eq_add, two_mul]
    · rw [indicator_of_notMem hx]
      apply measure_mono_null _ (measure_singleton (0 : ℝ))
      intro y hy
      have hsq : r ^ 2 ≤ x ^ 2 := by
        rcases not_and_or.mp hx with hl | hh
        · nlinarith [mul_nonneg (show 0 ≤ -x-r by linarith [le_of_not_gt hl])
            (show 0 ≤ -x+r by linarith [le_of_not_gt hl])]
        · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) (show 0 ≤ x+r by linarith [le_of_not_ge hh])]
      change x ^ 2 + y ^ 2 ≤ r ^ 2 at hy
      exact mem_singleton_iff.mpr (by nlinarith)
  change (∫⁻ x : ℝ, (volume : Measure ℝ) {y : ℝ | x ^ 2 + y ^ 2 ≤ r ^ 2}) = _
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Ioc]
  have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - x ^ 2)) := by fun_prop
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc (-r) r)]
      (fun x : ℝ => 2 * Real.sqrt (r ^ 2 - x ^ 2)) :=
    Eventually.of_forall fun x => mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (interval_integrable_local hcont (-r) r) hnonneg,
    diameter_integral hr]

private theorem radial_measure :
    Measure.map radiusSq ((volume : Measure ℝ).prod volume) =
      ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ).restrict (Ioi 0) := by
  let μ : Measure ℝ := Measure.map radiusSq ((volume : Measure ℝ).prod volume)
  let ν : Measure ℝ := ENNReal.ofReal (2 * Real.pi) • (volume : Measure ℝ).restrict (Ioi 0)
  have hμ (x : ℝ) : μ (Iic x) = ENNReal.ofReal (2 * Real.pi * x) := by
    rw [show μ = Measure.map radiusSq ((volume : Measure ℝ).prod volume) from rfl,
      Measure.map_apply radius_continuous.measurable measurableSet_Iic]
    rcases lt_trichotomy x 0 with h | rfl | h
    · have he : radiusSq ⁻¹' Iic x = ∅ := by
        ext p
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, radiusSq]
        nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      rw [he, measure_empty, ENNReal.ofReal_of_nonpos (by nlinarith [Real.pi_pos])]
    · have hsub : radiusSq ⁻¹' Iic 0 ⊆ ({(0 : ℝ)} : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ) := by
        intro p hp
        change (p.1 ^ 2 + p.2 ^ 2) / 2 ≤ 0 at hp
        exact ⟨mem_singleton_iff.mpr (by nlinarith [sq_nonneg p.2]),
          mem_singleton_iff.mpr (by nlinarith [sq_nonneg p.1])⟩
      rw [mul_zero, ENNReal.ofReal_zero]
      apply measure_mono_null hsub
      rw [Measure.prod_prod, measure_singleton, zero_mul]
    · have hr : 0 < Real.sqrt (2*x) := Real.sqrt_pos.2 (by positivity)
      have he : radiusSq ⁻¹' Iic x =
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (Real.sqrt (2*x)) ^ 2} := by
        ext p
        simp only [mem_preimage, mem_Iic, radiusSq, mem_setOf_eq, Real.sq_sqrt (by positivity : 0 ≤ 2*x)]
        constructor <;> intro hp <;> linarith
      rw [he, disk_volume hr, Real.sq_sqrt (by positivity)]
      congr 1 <;> ring
  have hν (x : ℝ) : ν (Iic x) = ENNReal.ofReal (2 * Real.pi * x) := by
    have hx : Iic x ∩ Ioi (0 : ℝ) = Ioc 0 x := by ext y; simp [and_comm]
    simp only [ν, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Iic, hx, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  apply Measure.ext_of_Ioc' μ ν
  · intro a b hab
    apply ne_of_lt ((measure_mono (Ioc_subset_Iic_self : Ioc a b ⊆ Iic b)).trans_lt ?_)
    rw [hμ]
    exact ENNReal.ofReal_lt_top
  · intro a b hab
    have hμa : μ (Iic a) ≠ ∞ := by rw [hμ]; exact ENNReal.ofReal_ne_top
    have hνa : ν (Iic a) ≠ ∞ := by rw [hν]; exact ENNReal.ofReal_ne_top
    rw [← Iic_sdiff_Iic,
      measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic hμa,
      measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic hνa]
    simp only [hμ, hν]

private theorem ioi_lintegral_of_primitive {F g : ℝ → ℝ} {L : ℝ}
    (hF : Continuous F) (hg : Continuous g)
    (hd : ∀ x, HasDerivAt F (g x) x) (hg0 : ∀ x ≥ 0, 0 ≤ g x)
    (hlim : Tendsto F atTop (𝓝 L)) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (g x)) = ENNReal.ofReal (L - F 0) := by
  have hmon : Monotone (fun n : ℕ => Ioc (0 : ℝ) (n : ℝ)) :=
    fun m n h => Ioc_subset_Ioc_right (Nat.cast_le.mpr h)
  have hU : (⋃ n : ℕ, Ioc (0 : ℝ) (n : ℝ)) = Ioi 0 :=
    iUnion_Ioc_eq_Ioi_self_iff.mpr (by
      intro b hb
      obtain ⟨n, hn⟩ := exists_nat_gt b
      exact ⟨n, hn.le⟩)
  rw [← hU, setLIntegral_iUnion_of_directed _ hmon.directed_le]
  let J (n : ℕ) : ℝ≥0∞ := ∫⁻ x in Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (g x)
  have hJ (n : ℕ) : J n = ENNReal.ofReal (F n - F 0) := by
    unfold J
    rw [← ofReal_integral_eq_lintegral_ofReal,
      ioc_primitive (Nat.cast_nonneg n) hF.continuousOn hg (fun x _ => hd x)]
    · exact interval_integrable_local hg 0 n
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => hg0 x hx.1.le)
  have hJm : Monotone J := fun m n h => lintegral_mono_set (hmon h)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hJm)
    ((ENNReal.tendsto_ofReal ((hlim.comp tendsto_natCast_atTop_atTop).sub_const (F 0))).congr
      fun n => (hJ n).symm)

private theorem exp_lintegral :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x))) = 1 := by
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-x)) x := by
    have h := (((hasDerivAt_id x).neg).exp).neg
    change HasDerivAt (fun y : ℝ => -Real.exp (-y)) (-(Real.exp (-x) * (-1))) x at h
    simpa only [mul_neg_one, neg_neg] using h
  rw [ioi_lintegral_of_primitive (F := fun x => -Real.exp (-x))
    (by fun_prop) (by fun_prop) hd (fun x _ => (Real.exp_pos _).le) hlim]
  simp

private theorem gaussian1_continuous : Continuous gaussian1 := by unfold gaussian1; fun_prop

private theorem gaussian_mass :
    (∫ x, gaussian1 x) = Real.sqrt (2 * Real.pi) := by
  let G : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (gaussian1 x)
  have hsq : G * G = ENNReal.ofReal (2 * Real.pi) := by
    calc
      G * G = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gaussian1 p.1) * ENNReal.ofReal (gaussian1 p.2)
          ∂((volume : Measure ℝ).prod volume) :=
        (lintegral_prod_mul gaussian1_continuous.measurable.ennreal_ofReal.aemeasurable
          gaussian1_continuous.measurable.ennreal_ofReal.aemeasurable).symm
      _ = ∫⁻ y, ENNReal.ofReal (Real.exp (-y))
          ∂(Measure.map radiusSq ((volume : Measure ℝ).prod volume)) := by
        rw [lintegral_map (by fun_prop) radius_continuous.measurable]
        apply lintegral_congr
        intro p
        unfold gaussian1 radiusSq
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2 <;> ring
      _ = _ := by
        rw [radial_measure, lintegral_smul_measure, exp_lintegral, smul_eq_mul, mul_one]
  have hd := congrArg ENNReal.toReal hsq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hd
  have hn : 0 ≤ᵐ[(volume : Measure ℝ)] gaussian1 :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [integral_eq_lintegral_of_nonneg_ae hn gaussian1_continuous.aestronglyMeasurable]
  change G.toReal = Real.sqrt (2 * Real.pi)
  exact (sq_eq_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).mp
    ((pow_two _).trans (hd.trans (Real.sq_sqrt (by positivity)).symm))

private theorem map_neg_volume :
    Measure.map (fun x : ℝ => -x) volume = volume := by
  simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]
    using Real.map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)

private theorem integrable_exp_abs :
    Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨by fun_prop, map_neg_volume⟩
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 := by
    ext x
    simp
  have hnn : (∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-|x|))) = 1 := by
    rw [← exp_lintegral]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change ENNReal.ofReal (Real.exp (-|x|)) = ENNReal.ofReal (Real.exp (-x))
    rw [abs_of_pos (show 0 < x from hx)]
  have hnm : (∫⁻ x : ℝ in Iio 0, ENNReal.ofReal (Real.exp (-|x|))) = 1 := by
    rw [← hpre, ← hnn]
    simpa only [abs_neg] using
      MeasurePreserving.setLIntegral_comp_preimage hneg measurableSet_Ioi
        (f := fun x => ENNReal.ofReal (Real.exp (-|x|))) (by fun_prop)
  have hsplit : Iio (0 : ℝ) ∪ Ioi 0 ∪ {0} = univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, mem_univ, iff_true]
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hd1 : Disjoint (Iio (0 : ℝ)) (Ioi 0) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hlt : x < 0 := hx
    exact (not_lt_of_ge hlt.le) (show 0 < x from hy)
  have hd2 : Disjoint (Iio (0 : ℝ) ∪ Ioi 0) {0} := by
    rw [Set.disjoint_singleton_right]
    simp
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x : ℝ => (Real.exp_pos (-|x|)).le),
    ← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hsplit,
    lintegral_union (measurableSet_singleton (0 : ℝ)) hd2,
    lintegral_union measurableSet_Ioi hd1,
    hnn, hnm, Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure,
    add_zero, ENNReal.add_lt_top]
  exact ⟨ENNReal.one_lt_top, ENNReal.one_lt_top⟩

private theorem gaussian_poly_bound (k : ℕ) (x : ℝ) :
    ‖x ^ k * gaussian1 x‖ ≤ (k.factorial : ℝ) * Real.exp 2 * Real.exp (-|x|) := by
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k)
  have h2 : |x| + (-(1/2 : ℝ) * x^2) ≤ 2 + -|x| := by
    nlinarith [sq_nonneg (|x| - 2), sq_abs x]
  rw [Real.norm_eq_abs, abs_mul, abs_pow, gaussian1, abs_of_pos (Real.exp_pos _)]
  calc
    |x| ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤
        (k.factorial : ℝ) * Real.exp |x| * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [mul_comm] using h1
    _ ≤ (k.factorial : ℝ) * Real.exp (2 + -|x|) := by
      rw [mul_assoc, ← Real.exp_add |x| (-(1 / 2 : ℝ) * x ^ 2)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hfac.le
    _ = _ := by rw [Real.exp_add, ← mul_assoc]

private theorem gaussian_poly_integrable (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * gaussian1 x) := by
  apply (integrable_exp_abs.const_mul ((k.factorial : ℝ) * Real.exp 2)).mono'
  · exact ((continuous_id.pow k).mul gaussian1_continuous).aestronglyMeasurable
  · exact Eventually.of_forall (gaussian_poly_bound k)

private theorem interval_tendsto_full {g : ℝ → ℝ} (hg : Integrable g)
    (h0 : ∀ x, 0 ≤ g x) :
    Tendsto (fun n : ℕ => ∫ x in Ioc (-(n : ℝ)) n, g x) atTop (𝓝 (∫ x, g x)) := by
  let s (n : ℕ) : Set ℝ := Ioc (-(n : ℝ)) n
  have hs : Monotone s := by
    intro n m h
    exact Ioc_subset_Ioc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
  have hU : ⋃ n, s n = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, ⟨by linarith [neg_abs_le x], (le_abs_self x).trans hn.le⟩⟩
  let f (x : ℝ) := ENNReal.ofReal (g x)
  have hlt : (∫⁻ x, f x) ≠ ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).mp hg.2 |>.ne
  have hJ : (⨆ n, ∫⁻ x in s n, f x) = ∫⁻ x, f x := by
    rw [← setLIntegral_iUnion_of_directed f hs.directed_le, hU, Measure.restrict_univ]
  have ht := tendsto_atTop_iSup (f := fun n => ∫⁻ x in s n, f x)
    (fun n m h => lintegral_mono_set (hs h))
  rw [hJ] at ht
  have hh := (ENNReal.continuousAt_toReal hlt).tendsto.comp ht
  have hpart (n : ℕ) : (∫ x in s n, g x) = (∫⁻ x in s n, f x).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hg.1.restrict
  change Tendsto (fun n : ℕ => ∫ x in s n, g x) atTop (𝓝 (∫ x, g x))
  simpa only [hpart, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h0) hg.1,
    Function.comp_def, f] using hh

private theorem gaussian_limit (k : ℕ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun n : ℕ => (sgn * (n : ℝ)) ^ k * gaussian1 (sgn * n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).const_mul
      ((k.factorial : ℝ) * Real.exp 2)
  simp only [Function.comp_def, mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => norm_nonneg _) ?_
  intro n
  simpa only [abs_mul, hsgn, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), one_mul] using
    gaussian_poly_bound k (sgn * (n : ℝ))

private theorem gaussian_rec (k : ℕ) (hk : Even k) :
    (∫ x : ℝ, x ^ (k + 2) * gaussian1 x) = (k + 1 : ℝ) * ∫ x, x ^ k * gaussian1 x := by
  let F (x : ℝ) := x ^ (k + 1) * gaussian1 x
  let g (x : ℝ) := (k + 1 : ℝ) * (x ^ k * gaussian1 x) - x ^ (k + 2) * gaussian1 x
  have hD (x : ℝ) : HasDerivAt gaussian1 (-x * gaussian1 x) x := by
    have h := (((hasDerivAt_id x).fun_pow 2).const_mul (-(1 / 2 : ℝ))).exp
    change HasDerivAt gaussian1
      (gaussian1 x * (-(1 / 2 : ℝ) * ((↑(2 : ℕ) : ℝ) * x ^ (2 - 1) * 1))) x at h
    have hcoef :
        gaussian1 x * (-(1 / 2 : ℝ) * ((↑(2 : ℕ) : ℝ) * x ^ (2 - 1) * 1)) =
          -x * gaussian1 x := by
      norm_num <;> ring
    exact hcoef ▸ h
  have hF (x : ℝ) : HasDerivAt F (g x) x := by
    have h := ((hasDerivAt_id x).fun_pow (k+1)).mul (hD x)
    change HasDerivAt F
      ((↑(k + 1) * x ^ (k + 1 - 1) * 1) * gaussian1 x +
        x ^ (k + 1) * (-x * gaussian1 x)) x at h
    have hcoef : (↑(k + 1) * x ^ (k + 1 - 1) * 1) * gaussian1 x +
        x ^ (k + 1) * (-x * gaussian1 x) = g x := by
      simp only [g, Nat.cast_add, Nat.cast_one, show k + 1 - 1 = k by omega,
        mul_one, show x ^ (k + 2) = x ^ (k + 1) * x from pow_succ x (k + 1)]
      ring
    exact hcoef ▸ h
  have hG : Continuous g := by
    dsimp [g]
    exact (continuous_const.mul ((continuous_id.pow _).mul gaussian1_continuous)).sub
      ((continuous_id.pow _).mul gaussian1_continuous)
  have hc : Continuous F := (continuous_id.pow _).mul gaussian1_continuous
  have hI (n : ℕ) :
      (k + 1 : ℝ) * (∫ x : ℝ in Ioc (-(n : ℝ)) n, x ^ k * gaussian1 x) -
        (∫ x : ℝ in Ioc (-(n : ℝ)) n, x ^ (k + 2) * gaussian1 x) = F n - F (-n) := by
    have he := ioc_primitive (show -(n : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
      hc.continuousOn hG (fun x _ => hF x)
    simpa only [g, integral_sub ((gaussian_poly_integrable k).restrict.const_mul _)
      (gaussian_poly_integrable (k+2)).restrict, integral_const_mul] using he
  have h0 (x : ℝ) : 0 ≤ x ^ k * gaussian1 x := mul_nonneg (hk.pow_nonneg _) (Real.exp_pos _).le
  have h2 (x : ℝ) : 0 ≤ x ^ (k + 2) * gaussian1 x := by
    rw [pow_add]
    exact mul_nonneg (mul_nonneg (hk.pow_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le
  have hL := ((interval_tendsto_full (gaussian_poly_integrable k) h0).const_mul (k + 1 : ℝ)).sub
    (interval_tendsto_full (gaussian_poly_integrable (k+2)) h2)
  have hp : Tendsto (fun n : ℕ => F n) atTop (𝓝 0) := by
    simpa only [F, one_mul] using gaussian_limit (k+1) 1 (by norm_num)
  have hn : Tendsto (fun n : ℕ => F (-(n : ℝ))) atTop (𝓝 0) := by
    simpa only [F, neg_one_mul] using gaussian_limit (k+1) (-1) (by norm_num)
  have he := tendsto_nhds_unique hL ((hp.sub hn).congr (fun n => (hI n).symm))
  linarith

private theorem gaussian_integral_powers (k : ℕ) (hk : k ≤ 4) :
    (∫ x : ℝ, x ^ k * gaussian1 x) = standardCoefficient k * Real.sqrt (2 * Real.pi) := by
  have oddzero {j : ℕ} (hj : Odd j) : (∫ x : ℝ, x ^ j * gaussian1 x) = 0 := by
    have hf : StronglyMeasurable (fun x : ℝ => x ^ j * gaussian1 x) :=
      ((continuous_id.pow _).mul gaussian1_continuous).stronglyMeasurable
    have he := integral_map_of_stronglyMeasurable (μ := (volume : Measure ℝ))
      (show Measurable (fun x : ℝ => -x) by fun_prop) hf
    have hneg (x : ℝ) : (-x) ^ j * gaussian1 (-x) = -(x ^ j * gaussian1 x) := by
      have heven : gaussian1 (-x) = gaussian1 x := by
        simp only [gaussian1, neg_sq]
      rw [heven, hj.neg_pow, neg_mul]
    simp only [map_neg_volume, hneg, integral_neg] at he
    linarith
  interval_cases k
  · simp only [pow_zero, one_mul, standardCoefficient, true_or, if_true, gaussian_mass]
  · rw [oddzero (by decide : Odd 1)]
    norm_num [standardCoefficient]
  · simpa [standardCoefficient, gaussian_mass] using gaussian_rec 0 (by decide)
  · rw [oddzero (by decide : Odd 3)]
    norm_num [standardCoefficient]
  · simpa [standardCoefficient, gaussian_rec 0 (by decide), gaussian_mass,
      show (2 : ℝ) + 1 = 3 by norm_num]
      using gaussian_rec 2 (by decide)

private theorem lintegral_fin_products {m : ℕ} (f : Fin m → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Fin m → ℝ, ∏ i, f i (x i)) = ∏ i, ∫⁻ y, f i y := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one,
      MeasureTheory.volume_pi, Measure.pi_empty_univ]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
    have hmp := MeasurePreserving.symm e
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0)
    calc
      _ = ∫⁻ z : ℝ × (Fin m → ℝ), f 0 z.1 * ∏ i : Fin m, f i.succ (z.2 i) := by
        rw [MeasurePreserving.lintegral_map_equiv _ e.symm hmp]
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      _ = (∫⁻ y, f 0 y) * (∫⁻ z : Fin m → ℝ, ∏ i, f i.succ (z i)) := by
        have hg : Measurable (fun z : Fin m → ℝ => ∏ i, f i.succ (z i)) :=
          Finset.univ.measurable_fun_prod fun i _ => (hf i.succ).comp (measurable_pi_apply i)
        exact lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable
      _ = _ := by rw [ih _ (fun i => hf i.succ), Fin.prod_univ_succ]

private def productPowers (ks : Fin 4 → ℕ) (x : Fin 4 → ℝ) : ℝ :=
  ∏ i, (x i) ^ ks i * gaussian1 (x i)

private theorem product_powers_integrable (ks : Fin 4 → ℕ) :
    Integrable (productPowers ks) := by
  have hcont (i : Fin 4) : Continuous (fun x : ℝ => x ^ ks i * gaussian1 x) :=
    (continuous_id.pow _).mul gaussian1_continuous
  refine ⟨(show Continuous (productPowers ks) by unfold productPowers gaussian1; fun_prop).aestronglyMeasurable, ?_⟩
  rw [← hasFiniteIntegral_norm_iff, hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _)]
  have h : (fun x : Fin 4 → ℝ => ENNReal.ofReal ‖productPowers ks x‖) =
      fun x => ∏ i, ENNReal.ofReal ‖(x i) ^ ks i * gaussian1 (x i)‖ := by
    funext x
    simp only [productPowers, Real.norm_eq_abs, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
  simp only [h]
  rw [lintegral_fin_products _ (fun i => (hcont i).norm.measurable.ennreal_ofReal)]
  apply lt_top_iff_ne_top.mpr
  apply ENNReal.prod_ne_top
  intro i _
  exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _)).mp
    (gaussian_poly_integrable (ks i)).norm.2).ne

private theorem product_powers_integral (ks : Fin 4 → ℕ) (hks : ∀ i, ks i ≤ 4) :
    (∫ x, productPowers ks x) =
      (2 * Real.pi) ^ 2 * ∏ i, standardCoefficient (ks i) := by
  by_cases hodd : ∃ j, Odd (ks j)
  · obtain ⟨j, hj⟩ := hodd
    let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal (signs (n := 2) {j})
    have hD : D * D = 1 := diagonal_signs_sq (n := 2) {j}
    have hd : D.det ^ 2 = 1 := by rw [pow_two, ← Matrix.det_mul, hD, Matrix.det_one]
    have habs : |D.det| = 1 := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_one] using congrArg Real.sqrt hd
    have hne : D.det ≠ 0 := by intro h; simp [h] at hd
    have hcomp : (fun x => productPowers ks (D *ᵥ x)) = fun x => -productPowers ks x := by
      funext x
      have hh (i : Fin 4) : ((D *ᵥ x) i) ^ ks i * gaussian1 ((D *ᵥ x) i) =
          (if i ∈ ({j} : Finset (Fin 4)) then -1 else 1) *
            ((x i) ^ ks i * gaussian1 (x i)) := by
        by_cases hi : i = j
        · subst i
          simp only [D, Matrix.mulVec_diagonal, signs, Finset.mem_singleton, if_pos rfl, if_true,
            neg_one_mul, hj.neg_pow, gaussian1, neg_sq, neg_mul, one_mul]
        · simp only [D, Matrix.mulVec_diagonal, signs, Finset.mem_singleton, if_neg hi, one_mul]
      simp only [productPowers, hh, Finset.prod_mul_distrib, Finset.prod_ite_mem_eq,
        Finset.prod_singleton, neg_one_mul]
    have hc : Continuous (productPowers ks) := by unfold productPowers gaussian1; fun_prop
    have hchange := integral_matrix_comp D hne (productPowers ks) hc
    rw [hcomp, integral_neg, abs_inv, habs, inv_one, one_mul] at hchange
    have hz : (∫ x, productPowers ks x) = 0 := by linarith
    have hjz : standardCoefficient (ks j) = 0 := by
      have hp := Nat.odd_iff.mp hj
      have hj1 : ks j = 1 ∨ ks j = 3 := by have := hks j; omega
      rcases hj1 with h | h <;> norm_num [h, standardCoefficient]
    rw [hz, Finset.prod_eq_zero (Finset.mem_univ j) hjz, mul_zero]
  · have he (i : Fin 4) : Even (ks i) :=
      Nat.not_odd_iff_even.mp (fun hi => hodd ⟨i, hi⟩)
    have hn (i : Fin 4) (x : ℝ) : 0 ≤ x ^ ks i * gaussian1 x :=
      mul_nonneg ((he i).pow_nonneg _) (Real.exp_pos _).le
    have hprod (x : Fin 4 → ℝ) : ENNReal.ofReal (productPowers ks x) =
        ∏ i, ENNReal.ofReal ((x i) ^ ks i * gaussian1 (x i)) :=
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hn i (x i))
    have hnprod : 0 ≤ᵐ[(volume : Measure (Fin 4 → ℝ))] productPowers ks :=
      Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => hn i (x i)
    rw [integral_eq_lintegral_of_nonneg_ae hnprod (product_powers_integrable ks).1]
    simp only [hprod]
    have hmeas (i : Fin 4) : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ ks i * gaussian1 x)) :=
      ((continuous_id.pow (ks i)).mul gaussian1_continuous).measurable.ennreal_ofReal
    rw [lintegral_fin_products _ hmeas, ENNReal.toReal_prod]
    have hterm (i : Fin 4) :
        (∫⁻ y, ENNReal.ofReal (y ^ ks i * gaussian1 y)).toReal =
          standardCoefficient (ks i) * Real.sqrt (2 * Real.pi) := by
      rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hn i))
        (gaussian_poly_integrable (ks i)).1, gaussian_integral_powers _ (hks i)]
    simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hroot : Real.sqrt (2 * Real.pi) ^ 4 = (2 * Real.pi) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [hroot, mul_comm]

private theorem isserlis_four (C : Matrix (Fin 4) (Fin 4) ℝ) (hC : C.PosDef) :
    isserlisMoment (n := 2) C = fourthPairings C := by
  apply isserlis_four_from_standard _ _ C hC
  · intro a b c d
    have h := funext (mixedFourth_eq_prod a b c d)
    change mixedFourth a b c d = productPowers (countFour a b c d) at h
    rw [h]
    exact product_powers_integrable (countFour a b c d)
  · intro a b c d
    have h := funext (mixedFourth_eq_prod a b c d)
    change mixedFourth a b c d = productPowers (countFour a b c d) at h
    have hcount (i : Fin 4) : countFour a b c d i ≤ 4 := by
      unfold countFour
      split <;> split <;> split <;> split <;> omega
    change (∫ x, mixedFourth a b c d x) = _
    rw [h, product_powers_integral _ hcount, standard_coefficient_prod]

private theorem star_hermite {t : ℝ} (ht : 0 ≤ t) :
    hermiteMoment (n := 2) starCov t =
      -(3 * t) / ((1 + t) ^ 2 * discriminant t ^ 2 * Real.sqrt (discriminant t)) := by
  have hD := discriminant_pos ht
  have h1 : 0 < 1 + t := by linarith
  rw [(reduction (n := 2) starCov_pos ht).2.2,
    isserlis_four _ (transformed_inverse (n := 2) starCov_pos ht).2,
    star_add_det, Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq h1.le, star_transformed ht]
  norm_num [fourthPairings, starNumerator, Matrix.smul_apply, smul_eq_mul, Fin.ext_iff]
  field_simp [h1.ne', hD.ne', (Real.sqrt_pos.2 hD).ne'] <;> ring

private theorem star_moment_zero : isserlisMoment (n := 2) starCov = 0 := by
  rw [isserlis_four _ starCov_pos]
  norm_num [fourthPairings, starCov, Fin.ext_iff]

theorem main_proof :
    (∀ (n : ℕ) (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (t : ℝ),
      C.PosDef → 0 ≤ t →
      (1 + t • C).PosDef ∧
      (transformedCov C t).PosDef ∧
      hermiteMoment C t =
        (Real.sqrt (1 + t • C).det)⁻¹ * isserlisMoment (transformedCov C t)) ∧
    (∀ (n : ℕ) (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (t : ℝ)
      (S : Finset (Fin (2 * n))),
      C.PosDef → 0 ≤ t → IsBlockUncorrelated C S → Odd S.card →
      IsBlockUncorrelated (transformedCov C t) S ∧
      hermiteMoment C t = 0 ∧
      isserlisMoment C = 0 ∧
      ∀ (σ : Equiv.Perm (Fin (2 * n))), IsPerfectMatching σ →
        ∃ i, transformedCov C t i (σ i) = 0) ∧
    (∀ (n : ℕ) (C : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (lam : ℝ),
      C.PosDef → 0 < lam →
      hermiteMoment (lam • C) 1 =
        lam ^ n * (Real.sqrt (1 + lam • C).det)⁻¹ *
          isserlisMoment (C * (1 + lam • C)⁻¹)) ∧
    (∃ C : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ,
      C.PosDef ∧
      (∀ i j, 0 ≤ C i j) ∧
      isserlisMoment C = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        hermiteMoment C t =
          -(3 * t) / ((1 + t) ^ 2 * (1 + 5 * t + t ^ 2) ^ 2 * Real.sqrt (1 + 5 * t + t ^ 2))) ∧
      |hermiteMoment C 1| > |isserlisMoment C| ∧
      (∀ t : ℝ, 0 < t → (hermiteMoment C t) ^ 2 > (hermiteMoment C 0) ^ 2)) := by
  refine ⟨fun n C t hC ht => reduction hC ht,
    fun n C t S hC ht hB hS => block_result hC ht hB hS,
    fun n C lam hC hlam => scaling_result hC hlam, ?_⟩
  have hne {t : ℝ} (ht : 0 < t) : hermiteMoment (n := 2) starCov t ≠ 0 := by
    rw [star_hermite ht.le]
    exact div_ne_zero ((neg_lt_zero.mpr (mul_pos (by norm_num) ht)).ne)
      (show (1 + t) ^ 2 * discriminant t ^ 2 * Real.sqrt (discriminant t) ≠ 0 by
        have := discriminant_pos ht.le
        positivity)
  refine ⟨starCov, starCov_pos, starCov_nonneg, star_moment_zero,
    fun t ht => star_hermite ht, ?_, ?_⟩
  · rw [star_moment_zero, abs_zero]
    exact abs_pos.mpr (hne one_pos)
  · intro t ht
    have hz : hermiteMoment (n := 2) starCov 0 = 0 := by
      rw [star_hermite le_rfl]
      simp
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_pos_of_ne_zero (hne ht)

end

end HermiteMomentsProof

theorem OMA.solution : type_of% @OMA.S_mo_484290.main := HermiteMomentsProof.main_proof
