import OMAStatements.S_mo_395613
import Mathlib

namespace OMA_H_S
open OMA.S_mo_395613 Matrix

lemma mul_aff {R : Type} [CommRing R] (A₁ A₂ : Matrix (Fin 2) (Fin 2) R) (v₁ v₂ : Fin 2 → R) :
    affMat A₁ v₁ * affMat A₂ v₂ = affMat (A₁ * A₂) (A₁.mulVec v₂ + v₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma one_aff {R : Type} [CommRing R] : affMat (1 : Matrix (Fin 2) (Fin 2) R) 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affMat]

lemma aff_inj {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) (v w : Fin 2 → R) :
    affMat A v = affMat B w ↔ A = B ∧ v = w := by
  constructor
  · intro h
    constructor
    · ext i j
      have := congrFun (congrFun h i.castSucc) j.castSucc
      fin_cases i <;> fin_cases j <;> simpa [affMat] using this
    · ext i
      have := congrFun (congrFun h i.castSucc) 2
      fin_cases i <;> simpa [affMat] using this
  · rintro ⟨rfl, rfl⟩; rfl

end OMA_H_S

open OMA_H_S OMA.S_mo_395613 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_395613.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ A₁ A₂ v₁ v₂
    refine ⟨mul_aff _ _ _ _, ?_, ?_⟩
    · simp [affMat, Matrix.det_fin_three, Matrix.det_fin_two]
    · intro h1 h2
      constructor
      · rw [mul_aff, h1, Matrix.mulVec_neg, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, neg_add_cancel, one_aff]
      · rw [mul_aff, h2, add_neg_cancel, one_aff]
  · intro R _ A c t
    rw [mul_aff, mul_aff, Matrix.one_mul, Matrix.mul_one, Matrix.one_mulVec]
    congr 1
    rw [Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  · intro R _ G _ A c
    refine forall_congr' fun g => forall_congr' fun h => ?_
    rw [mul_aff, aff_inj]
    exact and_congr eq_comm eq_comm
  · intro p hp hodd
    haveI := Fact.mk hp
    have h2 : (-2 : ZMod p) ≠ 0 := by
      rw [neg_ne_zero]
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h'
      subst this
      exact absurd hodd (by decide)
    refine ⟨isUnit_iff_ne_zero.2 h2, fun v => ?_⟩
    intro t
    have e : (1 - (-1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec t = (2 : ZMod p) • t := by
      rw [sub_neg_eq_add, Matrix.add_mulVec, Matrix.one_mulVec, two_smul]
    rw [e]
    simp only [t, smul_smul]
    have : (2 : ZMod p) * (-2)⁻¹ = -1 := by
      have := mul_inv_cancel₀ h2
      linear_combination -this
    rw [this, neg_one_smul, add_neg_cancel]
  · intro p hp
    haveI := Fact.mk hp
    have key : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = p * (p - 1) ^ 2 * (p + 1) := by
      rw [Matrix.card_GL_field]
      simp [Fin.prod_univ_two]
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      have a : (k+1)^2 - 1 = k * (k+2) := by
        apply Nat.sub_eq_of_eq_add; ring
      have b : (k+1)^2 - (k+1) = k * (k+1) := by
        apply Nat.sub_eq_of_eq_add; ring
      rw [a, b, Nat.add_sub_cancel]; ring
    refine ⟨key, ?_⟩
    rw [Nat.card_prod, key, Nat.card_fun]
    simp
    ring
