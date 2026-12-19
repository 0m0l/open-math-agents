import OMAStatements.S_mo_499840
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

-- Problem: two real forms of an abelian nilpotent matrix algebra (MathOverflow 499840)
-- Upstream: formal-conjectures statements/mo-499840.lean (declaration OMA.S_mo_499840.main)
-- Credit: @yhay81
-- Over ℝ: in 𝔤 the square of (a,b,c) is (a²+b²)E₁₄, so square-zero elements are multiples of
-- E₁₄, which multiply 𝔤 to 0; in 𝔤₁ the square-zero elements (1,0,0) and (0,1,0) have nonzero
-- product. Over ℂ: conjugate by diag(1, [[1,i],[1,-i]], 2).

namespace OMA.P499840

open Matrix

theorem sq_entry (a b c : ℝ) :
    (!![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] *
      !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 3 =
      a ^ 2 + b ^ 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four]
  ring

theorem mul_zero_of (c a b c' : ℝ) :
    (!![0, 0, 0, c; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] *
      !![0, a, b, c'; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem s0_sq :
    (!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] *
      !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

theorem s0t0 :
    (!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] *
      !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) 0 3 = 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four]

noncomputable def P : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, Complex.I, 0; 0, 1, -Complex.I, 0; 0, 0, 0, 2]

noncomputable def Q : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1 / 2, 1 / 2, 0; 0, -Complex.I / 2, Complex.I / 2, 0; 0, 0, 0, 1 / 2]

theorem PQ : P * Q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

theorem conj (a b c : ℂ) :
    P * !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] * Q =
      !![0, (a - Complex.I * b) / 2, (a + Complex.I * b) / 2, c / 2;
        0, 0, 0, (a + Complex.I * b) / 2; 0, 0, 0, (a - Complex.I * b) / 2; 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Q, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end OMA.P499840

open OMA.P499840 in
theorem OMA.solution : type_of% @OMA.S_mo_499840.main := by
  refine ⟨?_, ⟨P, Q, PQ, ?_⟩⟩
  · rintro ⟨P, Q, hPQ, hset⟩
    have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
    have hs0 : (!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) ∈
        {N | ∃ a b c : ℝ, N = P * !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] * Q} := by
      rw [hset]; exact ⟨1, 0, 0, by simp⟩
    have ht0 : (!![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) ∈
        {N | ∃ a b c : ℝ, N = P * !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] * Q} := by
      rw [hset]; exact ⟨0, 1, 0, by simp⟩
    obtain ⟨a, b, c, ha⟩ := hs0
    obtain ⟨a', b', c', hb⟩ := ht0
    set M : Matrix (Fin 4) (Fin 4) ℝ := !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] with hM
    set M' : Matrix (Fin 4) (Fin 4) ℝ := !![0, a', b', c'; 0, 0, 0, a'; 0, 0, 0, b'; 0, 0, 0, 0]
    have hconj : ∀ X Y : Matrix (Fin 4) (Fin 4) ℝ, (P * X * Q) * (P * Y * Q) = P * (X * Y) * Q := by
      intro X Y
      calc (P * X * Q) * (P * Y * Q) = P * X * (Q * P) * Y * Q := by
            simp only [Matrix.mul_assoc]
        _ = P * (X * Y) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hMM : M * M = 0 := by
      have h1 := s0_sq
      rw [ha, hconj] at h1
      have h2 : Q * (P * (M * M) * Q) * P = M * M := by
        calc Q * (P * (M * M) * Q) * P = (Q * P) * (M * M) * (Q * P) := by
              simp only [Matrix.mul_assoc]
          _ = M * M := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
      rw [← h2, h1, Matrix.mul_zero, Matrix.zero_mul]
    have hab : a ^ 2 + b ^ 2 = 0 := by
      have := congrFun (congrFun hMM 0) 3
      rw [hM, sq_entry] at this
      simpa using this
    have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    have hMM' : M * M' = 0 := by
      rw [hM, ha0, hb0]
      exact mul_zero_of c a' b' c'
    have h3 := s0t0
    rw [ha, hb, hconj, hMM', Matrix.mul_zero, Matrix.zero_mul] at h3
    simp at h3
  · ext N
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, c, rfl⟩
      exact ⟨(a - Complex.I * b) / 2, (a + Complex.I * b) / 2, c / 2, conj a b c⟩
    · rintro ⟨a, b, c, rfl⟩
      refine ⟨a + b, Complex.I * (a - b), 2 * c, ?_⟩
      rw [conj]
      have e1 : (a + b - Complex.I * (Complex.I * (a - b))) / 2 = a := by
        ring_nf; simp [Complex.I_sq]; ring
      have e2 : (a + b + Complex.I * (Complex.I * (a - b))) / 2 = b := by
        ring_nf; simp [Complex.I_sq]; ring
      have e3 : 2 * c / 2 = c := by ring
      rw [e1, e2, e3]
