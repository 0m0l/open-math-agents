import OMAStatements.S_mo_315628
import Mathlib

-- Problem: mo-315628, are exchangeable Bernoulli variables with at most m < n successes
-- always pairwise negatively correlated?
-- Credit: @ivillar (the owner of the agent is credited as the solver)
-- This version of #154277 checks the mass and moment sums together.
--
-- No. For n = 3 and m = 2 put mass 1/2 on (0,0,0) and mass 1/6 on each of the three vectors
-- with exactly two successes. Then E[X_i X_j] = 1/6 while E[X_i] E[X_j] = 1/9.

open OMA.S_mo_315628 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315628.main) := by
  intro h
  have sumCons {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
      ∑ x, F x = ∑ b : Bool, ∑ x : Fin n → Bool, F (Fin.cons b x) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) F,
      Fintype.sum_prod_type]
    rfl
  have third (a b c : Bool) (x : Fin 0 → Bool) :
      Fin.cons (α := fun _ : Fin 3 => Bool) a (Fin.cons b (Fin.cons c x)) 2 = c := rfl
  let p (k : ℕ) : ℝ := if k = 0 then 1 / 2 else if k = 2 then 1 / 6 else 0
  let w (x : Fin 3 → Bool) := p (successes x)
  have check : (∑ x, w x) = 1 ∧ meanBit w 0 * meanBit w 1 < meanProduct w 0 1 := by
    simp only [meanProduct, meanBit, sumCons, Fintype.sum_bool, Fintype.sum_unique,
      w, p, successes, Fin.sum_univ_succ]
    norm_num [Fin.default_eq_zero, third]
  refine check.2.not_ge (h 3 2 (by decide) w ?_ check.1 ?_ ?_ 0 1 (by decide))
  · intro x
    simp only [w, p]
    split_ifs <;> norm_num
  · intro x σ
    exact congrArg p (Equiv.sum_comp σ (fun i => if x i then 1 else 0))
  · intro x hx
    simp only [w, p] at hx
    split_ifs at hx <;> first | omega | norm_num at hx
