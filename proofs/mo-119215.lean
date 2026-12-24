import OMAStatements.S_mo_119215
import Mathlib.Algebra.Polynomial.Roots

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_119215.main := by
  intro k _ _ n a
  constructor
  · intro h i j
    have hp : (X : k[X]) ^ (a i + 1) = X ^ (a j + 1) := by
      apply Polynomial.funext
      intro t
      simp only [eval_pow, eval_X]
      rw [pow_succ, pow_succ]
      by_cases ht : t = 0
      · simp [ht]
      have he := h t ht (fun _ => 1)
        (fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0))
        (by simp [Finset.sum_sub_distrib])
      simp [mul_sub, Finset.sum_sub_distrib] at he
      rw [sub_eq_zero.mp he]
    simpa using congrArg Polynomial.natDegree hp
  · intro ha t _ v ξ hv
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨j⟩ := hn
      have hac : a = fun _ => a j := funext fun i => ha i j
      rw [hac]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, hv, mul_zero]
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      simp
