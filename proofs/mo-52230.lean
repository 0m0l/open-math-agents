import OMAStatements.S_mo_52230
import Mathlib

namespace OMA_H_S
open OMA.S_mo_52230 Matrix

lemma herm (μ : Fin 4) : (sigma4 μ)ᴴ = sigma4 μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigma4, conjTranspose_apply]

end OMA_H_S

open OMA.S_mo_52230 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_52230.main := by
  refine ⟨?_, OMA_H_S.herm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_two, eps2, sigma4, eta4] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sigma4, sigmaBar4, eta4] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sigma4, sigmaBar4, eta4] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · intro a a' b b'
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_four, eps2, sigma4, eta4] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · intro v
    constructor
    · simp [minkowskiMat, conjTranspose_sum, conjTranspose_smul, OMA_H_S.herm]
    · simp [minkowskiMat, Fin.sum_univ_four, det_fin_two, sigma4]
      ring_nf
      simp [Complex.I_sq]
      ring
  · intro g hg
    constructor
    · intro X hX
      constructor
      · simp [conjTranspose_mul, hX, Matrix.mul_assoc]
      · rw [det_mul, det_mul, det_conjTranspose, hg]; simp
    · constructor
      · intro h
        have h1 : g * gᴴ = 1 := by
          have := h 1 (by simp)
          simpa using this
        have h2 : gᴴ * g = 1 := mul_eq_one_comm.1 h1
        have hc : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, Xᴴ = X → g * X = X * g := by
          intro X hX
          have := congrArg (· * g) (h X hX)
          simpa [Matrix.mul_assoc, h2] using this
        have a := hc _ (OMA_H_S.herm 1)
        have b := hc _ (OMA_H_S.herm 3)
        have b01 := congrFun (congrFun b 0) 1
        have b10 := congrFun (congrFun b 1) 0
        have a01 := congrFun (congrFun a 0) 1
        simp [sigma4, Matrix.mul_apply, Fin.sum_univ_two] at a01 b01 b10
        have e01 : g 0 1 = 0 := by linear_combination (-(1:ℂ)/2) * b01
        have e10 : g 1 0 = 0 := by linear_combination ((1:ℂ)/2) * b10
        have e11 : g 1 1 = g 0 0 := a01.symm
        have d : g 0 0 * g 0 0 = 1 := by
          rw [det_fin_two, e01, e11] at hg; simpa using hg
        rcases mul_self_eq_one_iff.1 d with d | d
        · left; ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, e11, d]
        · right; ext i j; fin_cases i <;> fin_cases j <;> simp [e01, e10, e11, d]
      · rintro (rfl | rfl) X _ <;> simp
  · intro A hA
    constructor
    · refine ⟨(((1:ℂ)/2) • (A - Aᴴ), (-Complex.I/2) • (A + Aᴴ)), ?_, ?_⟩
      · have ht : Aᴴ.trace = 0 := by rw [trace_conjTranspose, hA, star_zero]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · ext i j; simp [conjTranspose_apply]; ring
        · simp [trace_sub, hA, ht]
        · ext i j; simp [conjTranspose_apply, Complex.conj_I]; ring
        · simp [trace_add, hA, ht]
        · ext i j; simp [conjTranspose_apply]; ring_nf; simp [Complex.I_sq]; ring
      · rintro ⟨p, q⟩ ⟨hp, _, hq, _, he⟩
        dsimp only at hp hq he
        have hs : Aᴴ = -p + Complex.I • q := by
          rw [he, conjTranspose_add, conjTranspose_smul, hp, hq]
          simp [Complex.conj_I]
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [hs, he]; ext i j; simp; ring
        · dsimp only
          rw [hs, he]; ext i j; simp; ring_nf; simp [Complex.I_sq]
    · intro X hX
      constructor
      · simp [conjTranspose_add, conjTranspose_mul, hX, add_comm]
      · have h11 : A 1 1 = -A 0 0 := by
          rw [trace_fin_two] at hA; linear_combination hA
        simp [adjugate_fin_two, trace_fin_two, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, h11]
        ring
  · intro A _ _ _ _ ψ χ h
    simp [spinorPair, Fin.sum_univ_two, eps2, h 0 1, h 1 0]
    abel
  · intro A _ _ _ _ _ _ μ ψ χ
    have hs : ∀ a b, star (sigma4 μ a b) = sigma4 μ b a := by
      intro a b
      have := congrFun (congrFun (OMA_H_S.herm μ) b) a
      simpa [conjTranspose_apply] using this
    simp only [spinorVec, star_sum, star_mul, star_smul, star_star, hs]
    rw [Finset.sum_comm]
    simp only [smul_mul_assoc, mul_smul_comm]
