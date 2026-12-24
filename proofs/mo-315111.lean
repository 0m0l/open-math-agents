import OMAStatements.S_mo_315111
import Mathlib.Tactic.NormNum

open OMA.S_mo_315111

namespace OMA.P_mo_315111

lemma product_cohom (m n : ℕ) : kunnethProduct m n = (m * n, 0, 0) := by
  simp [kunnethProduct, ellipticCohom]

lemma product_one (m n : ℕ) : m * n = 1 ↔ m = 1 ∧ n = 1 := by
  constructor
  · intro h
    have hm : m ≤ 1 := Nat.le_of_dvd (by decide) ⟨n, h.symm⟩
    have hn : n ≤ 1 := Nat.le_of_dvd (by decide) ⟨m, by rw [Nat.mul_comm, h]⟩
    have hm0 : m ≠ 0 := by
      intro hz
      simp [hz] at h
    have hn0 : n ≠ 0 := by
      intro hz
      simp [hz] at h
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

lemma eval_pullback (g : Mat2) (H : Herm2) (x y : ZSqrtNeg5) :
    hermEval (hermPullback g H) x y = hermEval H (matAct g x y).1 (matAct g x y).2 := by
  simp only [hermEval, hermPullback, matAct, zNorm, zMul, zConj, zAdd]
  ring

set_option maxHeartbeats 2000000 in
lemma det_pullback (g : Mat2) (H : Herm2) :
    hermDet (hermPullback g H) = zNorm (matDet g) * hermDet H := by
  simp only [hermDet, hermEval, hermPullback, matDet, zNorm, zMul, zConj, zAdd, zNeg]
  ring

lemma prod_eval (a b c d : ℤ) :
    hermEval prodPol ⟨a, b⟩ ⟨c, d⟩ = a ^ 2 + 5 * b ^ 2 + c ^ 2 + 5 * d ^ 2 := by
  simp [hermEval, prodPol, zNorm, zMul, zConj]
  ring

lemma irred_eval (a b c d : ℤ) :
    2 * hermEval irredPol ⟨a, b⟩ ⟨c, d⟩ =
      (2 * a - 5 * d) ^ 2 + 5 * (2 * b + c) ^ 2 + c ^ 2 + 5 * d ^ 2 := by
  simp only [hermEval, irredPol, zNorm, zMul, zConj]
  ring

lemma prod_positive (x y : ZSqrtNeg5) :
    0 ≤ hermEval prodPol x y ∧
      (hermEval prodPol x y = 0 ↔ x = ⟨0, 0⟩ ∧ y = ⟨0, 0⟩) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rw [prod_eval]
  have ha := sq_nonneg a
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  constructor
  · omega
  constructor
  · intro h
    have ha0 : a = 0 := sq_eq_zero_iff.mp (by omega)
    have hb0 : b = 0 := sq_eq_zero_iff.mp (by omega)
    have hc0 : c = 0 := sq_eq_zero_iff.mp (by omega)
    have hd0 : d = 0 := sq_eq_zero_iff.mp (by omega)
    simp [ha0, hb0, hc0, hd0]
  · intro h
    simp only [ZSqrtNeg5.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    decide

lemma irred_positive (x y : ZSqrtNeg5) :
    0 ≤ hermEval irredPol x y ∧
      (hermEval irredPol x y = 0 ↔ x = ⟨0, 0⟩ ∧ y = ⟨0, 0⟩) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  have he := irred_eval a b c d
  have ha := sq_nonneg (2 * a - 5 * d)
  have hb := sq_nonneg (2 * b + c)
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  constructor
  · omega
  constructor
  · intro h
    have ha0 : 2 * a - 5 * d = 0 := sq_eq_zero_iff.mp (by omega)
    have hb0 : 2 * b + c = 0 := sq_eq_zero_iff.mp (by omega)
    have hc0 : c = 0 := sq_eq_zero_iff.mp (by omega)
    have hd0 : d = 0 := sq_eq_zero_iff.mp (by omega)
    have ha' : a = 0 := by omega
    have hb' : b = 0 := by omega
    simp [ha', hb', hc0, hd0]
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    decide

lemma irred_ne_one (x y : ZSqrtNeg5) : hermEval irredPol x y ≠ 1 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  intro h
  have he := irred_eval a b c d
  have ha := sq_nonneg (2 * a - 5 * d)
  have hb := sq_nonneg (2 * b + c)
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  have hd0 : d = 0 := sq_eq_zero_iff.mp (by omega)
  have hb0 : 2 * b + c = 0 := sq_eq_zero_iff.mp (by omega)
  have hc' : c = -(2 * b) := by omega
  have hs : (2 * a - 5 * d) ^ 2 + 5 * (2 * b + c) ^ 2 + c ^ 2 + 5 * d ^ 2 =
      4 * a ^ 2 + 4 * b ^ 2 := by
    rw [hb0, hd0, hc']
    ring
  omega

end OMA.P_mo_315111

open OMA.P_mo_315111

theorem OMA.solution : type_of% @OMA.S_mo_315111.main := by
  refine ⟨⟨?_, ⟨by decide, by decide⟩⟩, ⟨eval_pullback, det_pullback⟩,
    by decide, prod_positive, by decide, by decide, irred_positive, irred_ne_one, ?_⟩
  · intro m n _ _
    rw [product_cohom]
    have he : 2 * eulerChar (m * n, 0, 0) = productSelfInter m n := by
      simp [eulerChar, productSelfInter, Int.natCast_mul]
      ring
    refine ⟨rfl, he, product_one m n, ?_⟩
    rw [← product_one m n]
    change 2 * (m : ℤ) * (n : ℤ) = 2 ↔ m * n = 1
    rw [mul_assoc, ← Int.natCast_mul]
    omega
  · rintro ⟨g, hg⟩
    have he := eval_pullback g irredPol ⟨1, 0⟩ ⟨0, 0⟩
    rw [hg] at he
    exact irred_ne_one _ _ (he.symm.trans (by decide))
