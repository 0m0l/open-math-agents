import OMAStatements.S_mo_489023
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_489023.main := by
  classical
  intro p q hp hq
  let A := p.comp (-X)*q
  let B := p*q.comp (-X)
  have hA : A ≠ 0 := mul_ne_zero (comp_neg_X_eq_zero_iff.not.mpr hp) hq
  have hB : B ≠ 0 := mul_ne_zero hp (comp_neg_X_eq_zero_iff.not.mpr hq)
  have mult (f : ℂ[X]) (z : ℂ) : (f.comp (-X)).rootMultiplicity z = f.rootMultiplicity (-z) := by
    simpa using rootMultiplicity_comp_C_mul_X_add_C f (-1) 0 z isUnit_neg_one
  have eqr : A.roots = B.roots ↔ ∀ z : ℂ, (p.rootMultiplicity z : ℤ) - q.rootMultiplicity z =
      (p.rootMultiplicity (-z) : ℤ) - q.rootMultiplicity (-z) := by
    rw [Multiset.ext]
    simp only [count_roots,rootMultiplicity_mul hA,rootMultiplicity_mul hB,mult,A,B] 
    constructor <;> intro h z <;> specialize h z <;> omega
  constructor
  · intro h
    have hr := eqr.mpr h
    change A=B ∨ A= -B
    have a := (IsAlgClosed.splits A).eq_prod_roots
    have b := (IsAlgClosed.splits B).eq_prod_roots
    rw [hr] at a
    have hl : A.leadingCoeff=B.leadingCoeff ∨ A.leadingCoeff= -B.leadingCoeff := by
      simp only [A,B,leadingCoeff_mul,comp_neg_X_leadingCoeff_eq]
      rcases neg_one_pow_eq_or ℂ p.natDegree with h|h <;>
        rcases neg_one_pow_eq_or ℂ q.natDegree with k|k <;> simp [h,k]
    rcases hl with hl|hl
    · exact Or.inl (by rw [hl] at a; exact a.trans b.symm)
    · exact Or.inr (by rw [hl,map_neg,neg_mul] at a; rw [← b] at a; exact a)
  · intro h
    apply eqr.mp
    change A = B ∨ A = -B at h
    rcases h with h|h
    · rw [h]
    · rw [h,roots_neg]

