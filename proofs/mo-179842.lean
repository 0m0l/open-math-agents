import OMAStatements.S_mo_179842
import Mathlib

-- Problem: mo-179842
-- Upstream: https://mathoverflow.net/questions/179842
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_179842
open OMA.S_mo_179842

variable {K : Type*} [Field K]

lemma assoc (A B C : Fin 2 → Fin 2 → K) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  ring

lemma leftId (A : Fin 2 → Fin 2 → K) : matMul matId A = A := by
  funext i j
  fin_cases i <;> norm_num [matMul, matId]

lemma column (a x y d : K) (h : (a + a) * x + y = x * d)
    (g : -(a * a) * x = y * d) : y = -a * x := by
  have e : (y + a * x) ^ 2 = 0 := by
    linear_combination y * h - x * g
  linear_combination (sq_eq_zero_iff.mp e)

lemma repeated (a : K) : ¬ IsDiagOver (upMatrix (a + a) (a * a)) := by
  rintro ⟨P, Q, d, e, h, _, g⟩
  have f := congrArg (matMul P) g
  rw [← assoc, h, leftId] at f
  have c : ∀ j, P 1 j = -a * P 0 j := by
    intro j
    have u := congrFun (congrFun f 0) j
    have v := congrFun (congrFun f 1) j
    fin_cases j
    · apply column a _ _ d <;> norm_num [matMul, matDiag, upMatrix] at u v ⊢ <;> assumption
    · apply column a _ _ e <;> norm_num [matMul, matDiag, upMatrix] at u v ⊢ <;> assumption
  have u := congrFun (congrFun h 0) 1
  have v := congrFun (congrFun h 1) 1
  norm_num [matMul, matId, c] at u v
  apply zero_ne_one (α := K)
  linear_combination v + a * u

lemma distinct (a b : K) (h : a ≠ b) :
    IsDiagOver (upMatrix (a + b) (a * b)) := by
  let P : Fin 2 → Fin 2 → K := ![![1, 1], ![-b, -a]]
  let Q : Fin 2 → Fin 2 → K :=
    ![![a / (a - b), 1 / (a - b)], ![-b / (a - b), -1 / (a - b)]]
  have hn := sub_ne_zero.mpr h
  have inv : matMul Q P = matId := by
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [matMul, matId, P, Q] <;> field_simp <;> ring
  refine ⟨P, Q, a, b, ?_, inv, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [matMul, matId, P, Q] <;> field_simp <;> ring
  · have f : matMul (upMatrix (a + b) (a * b)) P = matMul P (matDiag a b) := by
      funext i j
      fin_cases i <;> fin_cases j <;> norm_num [matMul, matDiag, upMatrix, P]
      ring
    rw [f, ← assoc, inv, leftId]

end OMA.Aux_mo_179842

open OMA.S_mo_179842 OMA.Aux_mo_179842 in
theorem OMA.solution : type_of% @OMA.S_mo_179842.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro K _ _ _ a b rfl rfl
    exact ⟨fun g e => repeated a (e ▸ g), distinct a b⟩
  · intro K _ a
    constructor
    · intro h
      have e := congrFun (congrFun h 0) 1
      norm_num [upMatrix, matDiag] at e
    · funext i j
      fin_cases i <;> fin_cases j <;> norm_num [matMul, matDiag, upMatrix]
      ring
  · intro p m a hp hm h
    have pr := Nat.prime_def.mpr hp
    have e : a.natAbs ^ 2 = 2 ^ 2 * p ^ (2 * m - 1) := by
      simpa [sq, Int.natAbs_mul] using congrArg Int.natAbs h
    have f := congrArg (fun n : ℕ => n.factorization p) e
    simp only [Nat.factorization_mul (by decide : (2 : ℕ)^2 ≠ 0)
      (pow_ne_zero _ pr.ne_zero), Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, pr.factorization_self] at f
    omega
  · intro K _ p m
    rw [two_mul, pow_add]
    exact repeated _
