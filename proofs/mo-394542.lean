import OMAStatements.S_mo_394542
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic

-- Credit: @pankajarm

open OMA.S_mo_394542
open scoped BigOperators

namespace OMA.P_mo_394542

variable {n : ℕ} {K : Type} [Field K]

@[simp] lemma pos_neg (a : ℤ) : intPos (-a) = intNeg a := by
  simp [intPos, intNeg, neg_pos]

@[simp] lemma neg_negpart (a : ℤ) : intNeg (-a) = intPos a := by
  simp [intPos, intNeg, neg_lt_zero]

lemma parts (a : ℤ) : a = intPos a - intNeg a := by
  rcases lt_trichotomy a 0 with h | h | h
  · simp [intPos, intNeg, h, not_lt_of_ge h.le]
  · simp [h, intPos, intNeg]
  · simp [intPos, intNeg, h, not_lt_of_ge h.le]

lemma diag {B : Fin n → Fin n → ℤ} (h : IsSkewSymm B) (k : Fin n) : B k k = 0 := by
  have := h k k
  omega

lemma matrix (B : Fin n → Fin n → ℤ) (k : Fin n) (h : IsSkewSymm B) :
    IsSkewSymm (mutMat B k) ∧ mutMat (mutMat B k) k = B := by
  constructor
  · intro i j
    by_cases hi : i = k <;> by_cases hj : j = k
    all_goals simp [mutMat, hi, hj, h i j, h k j, h i k, diag h k] <;> ring
  · ext i j
    by_cases hi : i = k <;> by_cases hj : j = k
    all_goals simp [mutMat, hi, hj] <;> ring

lemma off {B : Fin n → Fin n → ℤ} {k i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) :
    mutMat B k i j = B i j + intPos (B i k) * B k j + B i k * intNeg (B k j) := by
  simp only [mutMat, hi, hj, or_self, if_false]
  have hx := parts (B i k)
  have hy := parts (B k j)
  linear_combination -(intNeg (B k j)) * hx - intPos (B i k) * hy

lemma prod_powers {ι : Type*} (s : Finset ι) (a : K) (ha : a ≠ 0) (e : ι → ℤ) :
    (∏ i ∈ s, a ^ e i) = a ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, zpow_add₀ ha]

lemma x_off {B : Fin n → Fin n → ℤ} {k i : Fin n} (x : Fin n → K)
    (hi : i ≠ k) (hx : x k ≠ 0) :
    mutX B k x i = x i * (1 + x k) ^ (-B i k) * x k ^ intPos (B i k) := by
  have hdiv : 1 + (x k)⁻¹ = (1 + x k) / x k := by rw [add_div, div_self hx, one_div, add_comm]
  by_cases hp : 0 < B i k
  · simp only [mutX, hi, if_false, hp, if_true, intPos, hdiv, div_zpow, zpow_neg]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp [mutX, hi, hp, intPos]

lemma equivariance (B : Fin n → Fin n → ℤ) (k : Fin n) (a : Fin n → K)
    (h : IsSkewSymm B) (ha : ∀ j, a j ≠ 0) :
    ensembleMap (mutMat B k) (mutA B k a) = mutX B k (ensembleMap B a) := by
  let x := ensembleMap B a
  let N := ∏ j, a j ^ intNeg (B k j)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (ha j)
  have hx : x k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (ha j)
  have hP : x k * N = ∏ j, a j ^ intPos (B k j) := by
    simp only [x, N, ensembleMap, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← zpow_add₀ (ha j)]
    congr 1
    linarith [parts (B k j)]
  funext i
  change ensembleMap (mutMat B k) (mutA B k a) i = mutX B k x i
  by_cases hi : i = k
  · subst i
    rw [mutX, if_pos (Eq.refl k)]
    change (∏ j, (mutA B k a j) ^ mutMat B k k j) = (∏ j, a j ^ B k j)⁻¹
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = k
    · subst j
      simp [mutMat, diag h k]
    · simp [mutMat, mutA, hj, zpow_neg]
  · rw [x_off x hi hx]
    have hA : mutA B k a k = ((1 + x k) * N) / a k := by
      rw [mutA, if_pos (Eq.refl k), add_mul, one_mul, hP, add_comm]
    have hf : ∀ j, (mutA B k a j) ^ mutMat B k i j =
        a j ^ B i j * (a j ^ B k j) ^ intPos (B i k) *
        (a j ^ intNeg (B k j)) ^ B i k *
        (if j = k then ((1 + x k) * N) ^ (-B i k) else 1) := by
      intro j
      by_cases hj : j = k
      · subst j
        have hm : mutMat B k i k = -B i k := by simp [mutMat]
        rw [hm, hA, div_zpow]
        simp only [diag h k, intNeg, lt_irrefl, if_false, zpow_zero, one_zpow, mul_one,
          if_pos (Eq.refl k), zpow_neg (a k), div_eq_mul_inv, inv_inv]
        exact mul_comm _ _
      · simp only [mutA, hj, if_false, off hi hj, zpow_add₀ (ha j), zpow_mul', mul_one]
    simp only [ensembleMap, hf, Finset.prod_mul_distrib, Finset.prod_zpow,
      Fintype.prod_ite_eq']
    change x i * x k ^ intPos (B i k) * N ^ B i k * ((1 + x k) * N) ^ (-B i k) = _
    rw [mul_zpow, ← mul_assoc, mul_right_comm (x i * x k ^ intPos (B i k)),
      mul_assoc, ← zpow_add₀ hN, add_neg_cancel, zpow_zero, mul_one]
    ring

lemma obstruction (B : Fin n → Fin n → ℤ) (v : Fin n → ℤ) (a : Fin n → K)
    (h : ∀ j, (∑ i, v i * B i j) = 0) (ha : ∀ j, a j ≠ 0) :
    (∏ i, (ensembleMap B a i) ^ (v i)) = 1 := by
  simp only [ensembleMap, ← Finset.prod_zpow, ← zpow_mul']
  rw [Finset.prod_comm]
  calc
    (∏ j, ∏ i, a j ^ (v i * B i j)) = ∏ _j : Fin n, (1 : K) := by
      apply Finset.prod_congr rfl
      intro j _
      rw [prod_powers _ _ (ha j), h, zpow_zero]
    _ = 1 := by simp

lemma casimir (B : Fin n → Fin n → ℤ) (k : Fin n) (v : Fin n → ℤ) (x : Fin n → K)
    (h : IsSkewSymm B) (hv : ∀ j, (∑ i, v i * B i j) = 0)
    (hx : ∀ i, x i ≠ 0) (hq : 1 + x k ≠ 0) :
    (∀ j, (∑ i, mutCasimir B k v i * mutMat B k i j) = 0) ∧
    (∏ i, (mutX B k x i) ^ mutCasimir B k v i) = ∏ i, x i ^ v i := by
  let S := ∑ i, v i * intPos (B i k)
  have hd := diag h k
  constructor
  · intro j
    by_cases hj : j = k
    · subst j
      rw [← neg_zero, ← hv k, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = k <;> simp [hi, mutMat, mutCasimir, hd]
    · have hf : ∀ i, mutCasimir B k v i * mutMat B k i j =
          v i * B i j + (v i * intPos (B i k)) * B k j +
          (v i * B i k) * intNeg (B k j) - (if i = k then S * B k j else 0) := by
        intro i
        by_cases hi : i = k
        · subst i
          simp [mutMat, mutCasimir, hd, intPos, ← show (∑ i, v i * intPos (B i k)) = S from rfl]
          ring
        · simp only [mutCasimir, hi, if_false, off hi hj]
          ring
      simp only [hf, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        Fintype.sum_ite_eq', hv, zero_mul, add_zero, zero_add, S, sub_self]
  · have hf : ∀ i, (mutX B k x i) ^ mutCasimir B k v i =
        x i ^ v i * (1 + x k) ^ (-(v i * B i k)) * x k ^ (v i * intPos (B i k)) *
        (if i = k then x k ^ (-S) else 1) := by
      intro i
      by_cases hi : i = k
      · subst i
        simpa [mutX, mutCasimir, inv_zpow', neg_add, hd, intPos, S, add_comm] using
          (zpow_add₀ (hx k) (v k) (-S))
      · rw [x_off x hi (hx k)]
        simp only [mutCasimir, hi, if_false, mul_zpow, ← zpow_mul]
        rw [show -B i k * v i = -(v i * B i k) by ring,
          mul_comm (intPos (B i k)) (v i), mul_one]
    simp only [hf, Finset.prod_mul_distrib, Fintype.prod_ite_eq',
      prod_powers _ _ hq, prod_powers _ _ (hx k), Finset.sum_neg_distrib, hv, neg_zero,
      zpow_zero, mul_one]
    rw [mul_assoc, ← zpow_add₀ (hx k), show (∑ i, v i * intPos (B i k)) = S from rfl,
      add_neg_cancel, zpow_zero, mul_one]

lemma gauge (B : Fin n → Fin n → ℤ) (u : Fin n → ℤ) (t : K) (a : Fin n → K)
    (h : ∀ i, (∑ j, B i j * u j) = 0) (ht : t ≠ 0) :
    ensembleMap B (fun j => t ^ (u j) * a j) = ensembleMap B a := by
  funext i
  simp only [ensembleMap, mul_zpow, ← zpow_mul', Finset.prod_mul_distrib,
    prod_powers _ _ ht, h, zpow_zero, one_mul]

end OMA.P_mo_394542

open OMA.P_mo_394542

theorem OMA.solution : type_of% @OMA.S_mo_394542.main := by
  exact ⟨matrix, equivariance, obstruction, casimir, gauge⟩
