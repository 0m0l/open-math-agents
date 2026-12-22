import OMAStatements.S_mo_219557
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith

open Matrix
open scoped ComplexOrder MatrixOrder

namespace OMA.S_mo_219557

private noncomputable def reTrace {n : ℕ} (A : Square n) : ℝ :=
  (Matrix.trace A).re

private noncomputable def secondMoment {n : ℕ} (A : Square n) : ℝ :=
  reTrace (Aᴴ * A)

private lemma reTrace_add {n : ℕ} (A B : Square n) :
    reTrace (A+B) = reTrace A + reTrace B := by
  simp [reTrace]

private lemma reTrace_sub {n : ℕ} (A B : Square n) :
    reTrace (A-B) = reTrace A - reTrace B := by
  simp [reTrace]

private lemma reTrace_psd {n : ℕ} {A : Square n} (hA : A.PosSemidef) :
    0 ≤ reTrace A :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

private lemma reTrace_psd_eq_zero {n : ℕ} {A : Square n} (hA : A.PosSemidef)
    (htr : reTrace A = 0) : Matrix.trace A = 0 := by
  apply Complex.ext
  · exact htr
  · exact (Complex.nonneg_iff.mp hA.trace_nonneg).2.symm

private lemma reTrace_mul_nonneg {n : ℕ} {A B : Square n}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ reTrace (A*B) := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  change B = Rᴴ * R at hR
  rw [hR]
  unfold reTrace
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * Rᴴ), ← Matrix.mul_assoc]
  exact reTrace_psd (hA.mul_mul_conjTranspose_same R)

private lemma gram_moment_nonneg {n : ℕ} (A : Square n) :
    0 ≤ secondMoment A :=
  reTrace_psd (posSemidef_conjTranspose_mul_self A)

private lemma gram_moment_eq_zero {n : ℕ} {A : Square n} (hA : secondMoment A = 0) :
    A = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff.mp <|
    reTrace_psd_eq_zero (posSemidef_conjTranspose_mul_self A) hA

private lemma squares_gap {n : ℕ} {C D : Square n}
    (hC : C.PosSemidef) (hE : (D-C).PosSemidef) :
    secondMoment (D-C) + reTrace (C*C) ≤ reTrace (D*D) := by
  let E := D-C
  have hDE : D = C+E := by simp [E, add_comm C]
  have hE' : E.PosSemidef := hE
  have hEherm : Eᴴ = E := hE'.isHermitian.eq
  have hcalc : reTrace (D*D) =
      reTrace (C*C) + reTrace (C*E) + (reTrace (E*C) + secondMoment E) := by
    rw [hDE]
    simp only [add_mul, mul_add, reTrace_add, secondMoment, hEherm]
    linarith
  linarith [reTrace_mul_nonneg hC hE', reTrace_mul_nonneg hE' hC]

private lemma two_contract {n : ℕ} {T : Square n →ₗ[ℂ] Square n}
    (hT : IsTraceSchwarz T) (A : Square n) :
    secondMoment (T A) ≤ secondMoment A := by
  have h := reTrace_psd (hT.2.2 A)
  rw [reTrace_sub, show reTrace (T (Aᴴ*A)) = secondMoment A by simp [secondMoment, reTrace, hT.1]] at h
  exact sub_nonneg.mp h

private lemma four_gap {n : ℕ} {T : Square n →ₗ[ℂ] Square n}
    (hT : IsTraceSchwarz T) (A : Square n) :
    secondMoment (T (Aᴴ*A) - (T A)ᴴ*T A) + fourthMoment (T A) ≤ fourthMoment A := by
  let B := Aᴴ*A
  let C := (T A)ᴴ*T A
  have hA := squares_gap (posSemidef_conjTranspose_mul_self (T A)) (hT.2.2 A)
  have hB : Bᴴ = B := (isHermitian_conjTranspose_mul_self A).eq
  have hT_B : (T B)ᴴ = T B := by rw [← hT.2.1, hB]
  have hmiddle := reTrace_psd (hT.2.2 B)
  rw [hB, hT_B] at hmiddle
  rw [reTrace_sub, show reTrace (T (B*B)) = reTrace (B*B) by simp [reTrace, hT.1],
    sub_nonneg] at hmiddle
  exact hA.trans hmiddle

private lemma four_contract {n : ℕ} {T : Square n →ₗ[ℂ] Square n}
    (hT : IsTraceSchwarz T) (A : Square n) :
    fourthMoment (T A) ≤ fourthMoment A := by
  linarith [four_gap hT A, gram_moment_nonneg (T (Aᴴ*A) - (T A)ᴴ*T A)]

private lemma second_of_four_eq {n : ℕ} {T : Square n →ₗ[ℂ] Square n}
    (hT : IsTraceSchwarz T) {A : Square n}
    (hfour : fourthMoment (T A) = fourthMoment A) :
    secondMoment (T A) = secondMoment A := by
  have hgap := four_gap hT A
  rw [hfour] at hgap
  have hE : T (Aᴴ*A) - (T A)ᴴ*T A = 0 := by
    apply gram_moment_eq_zero
    linarith [gram_moment_nonneg (T (Aᴴ*A) - (T A)ᴴ*T A)]
  have hEq := congrArg reTrace (sub_eq_zero.mp hE)
  simpa only [secondMoment, reTrace, hT.1] using hEq.symm

private lemma fixed_of_second_eq {n : ℕ} {T S : Square n →ₗ[ℂ] Square n}
    (hS : IsTraceSchwarz S)
    (hadj : ∀ A B, Matrix.trace ((T A)ᴴ * B) = Matrix.trace (Aᴴ * S B))
    (A : Square n) (hsecond : secondMoment (T A) = secondMoment A) :
    S (T A) = A := by
  let B := S (T A)
  have h1 : reTrace (Aᴴ*B) = secondMoment (T A) := by
    change (Matrix.trace (Aᴴ * S (T A))).re = (Matrix.trace ((T A)ᴴ * T A)).re
    rw [← hadj]
  have h2 : reTrace (Bᴴ*A) = secondMoment (T A) := by
    have hconj : reTrace ((Aᴴ*B)ᴴ) = reTrace (Aᴴ*B) := by
      unfold reTrace
      rw [Matrix.trace_conjTranspose]
      exact Complex.conj_re _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hconj
    exact hconj.trans h1
  have hnorm : secondMoment (A-B) = secondMoment A + secondMoment B - 2*secondMoment (T A) := by
    unfold secondMoment
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, reTrace_sub]
    change reTrace (Aᴴ*A) - reTrace (Bᴴ*A) - (reTrace (Aᴴ*B) - reTrace (Bᴴ*B)) = _
    rw [h1, h2]
    unfold secondMoment
    linarith
  have hnonneg := gram_moment_nonneg (A-B)
  have hcontract : secondMoment B ≤ secondMoment (T A) := two_contract hS (T A)
  have hzero : secondMoment (A-B) = 0 := by linarith
  exact (sub_eq_zero.mp (gram_moment_eq_zero hzero)).symm

end OMA.S_mo_219557

open OMA.S_mo_219557 in
theorem OMA.solution : type_of% @OMA.S_mo_219557.main := by
  intro n T S hT hS hadj A
  constructor
  · intro hfour
    exact fixed_of_second_eq hS hadj A (second_of_four_eq hT hfour)
  · intro hfixed
    apply le_antisymm (four_contract hT A)
    have h := four_contract hS (T A)
    rwa [hfixed] at h
