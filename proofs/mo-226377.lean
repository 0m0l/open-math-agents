import OMAStatements.S_mo_226377
import Mathlib.Tactic

open OMA.S_mo_226377
open scoped BigOperators

private theorem weighted {n : ℕ} (A : Tree n) (r : Order n) (p : ℝ) (f : Order n → ℝ) :
    (∑ o, A.mass r p o * f o) = A.traverse r p f := by
  induction A with
  | leaf t => simp [Tree.mass, OMA.S_mo_226377.Tree.traverse, ite_mul]
  | ask i j hij y z hy hz =>
    by_cases h : r i < r j <;>
      simp [Tree.mass, OMA.S_mo_226377.Tree.traverse, h, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum, hy, hz]

private theorem normalized {n : ℕ} (A : Tree n) (r : Order n) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∀ o, 0 ≤ A.mass r p o) ∧ (∑ o, A.mass r p o) = 1 := by
  induction A with
  | leaf t =>
    exact ⟨fun o => by simp [Tree.mass]; split <;> norm_num, by simp [Tree.mass]⟩
  | ask i j hij y z hy hz =>
    obtain ⟨yn, ys⟩ := hy
    obtain ⟨zn, zs⟩ := hz
    constructor
    · intro o
      have := yn o
      have := zn o
      have : 0 ≤ 1-p := sub_nonneg.mpr hp'
      unfold Tree.mass
      split <;> positivity
    · by_cases h : r i < r j <;>
        simp [Tree.mass, h, Finset.sum_add_distrib, ← Finset.mul_sum, ys, zs]

private def keep : Order 2 := Equiv.refl _
private def swapOrder : Order 2 := Equiv.swap 0 1
private def ask2 (y z : Tree 2) := Tree.ask 0 1 (by decide) y z
private def one := ask2 (.leaf keep) (.leaf swapOrder)
private def majority := ask2 (ask2 (.leaf keep) one) (ask2 one (.leaf swapOrder))

private theorem correct_one : Correct one := by
  intro r i
  have hr : ∀ r : Order 2, r = keep ∨ r = swapOrder := by decide
  rcases hr r with rfl | rfl <;> fin_cases i <;> decide

private theorem correct_majority : Correct majority := by
  intro r i
  have hr : ∀ r : Order 2, r = keep ∨ r = swapOrder := by decide
  rcases hr r with rfl | rfl <;> fin_cases i <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_226377.main := by
  constructor
  · intro n m _ A _ p hp hp'
    exact ⟨fun r => normalized A r p hp hp', by simp [expected, weighted]⟩
  · refine ⟨one, majority, correct_one, correct_majority, ?_⟩
    intro p hp hp'
    have rk : keep 0 < keep 1 := by decide
    have rf : ¬swapOrder 0 < swapOrder 1 := by decide
    have kk : overlap 1 keep keep = 1 := by decide
    have ff : overlap 1 swapOrder swapOrder = 1 := by decide
    have kf : overlap 1 keep swapOrder = 0 := by decide
    have fk : overlap 1 swapOrder keep = 0 := by decide
    have e (A : Tree 2) (v : ℝ) (hv : ∀ r, A.traverse r p (fun o => (overlap 1 r o : ℝ)) = v) :
        expected A 1 p = v := by
      simp [expected, weighted, hv, mul_div_cancel_left₀]
    have e1 : expected one 1 p = 1-p := by
      apply e
      intro r
      have hr : ∀ r : Order 2, r = keep ∨ r = swapOrder := by decide
      rcases hr r with rfl | rfl <;> simp [one, ask2, OMA.S_mo_226377.Tree.traverse, rk, rf, kk, ff, kf, fk]
    have e3 : expected majority 1 p = 1-3*p^2+2*p^3 := by
      apply e
      intro r
      have hr : ∀ r : Order 2, r = keep ∨ r = swapOrder := by decide
      rcases hr r with rfl | rfl <;> simp [majority, one, ask2, OMA.S_mo_226377.Tree.traverse, rk, rf, kk, ff, kf, fk] <;> ring
    refine ⟨e1, e3, ?_⟩
    rw [e1, e3]
    nlinarith [mul_pos (mul_pos hp (show 0 < 1-p by linarith)) (show 0 < 1-2*p by linarith)]
