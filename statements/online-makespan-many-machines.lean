import Mathlib.Data.Nat.Notation

/-!
# Online makespan on many machines: between 17/9 and 1.9201

Source: https://arxiv.org/abs/2611.32565
Problem: https://lefttosolve.com/cs/p/online-makespan-many-machines
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_online_makespan_many_machines

def loads (m : ℕ) (alg : List ℕ → ℕ → Fin m) (J : List ℕ) (i : Fin m) : ℕ :=
  ((List.range J.length).filter fun k => alg (J.take k) (J.getD k 0) = i).foldl (fun s k => s + J.getD k 0) 0
/-- The jobs fit on m machines with makespan T. -/
def Opt (m : ℕ) (J : List ℕ) (T : ℕ) : Prop := ∃ f : ℕ → Fin m, ∀ i,
  ((List.range J.length).filter fun k => f k = i).foldl (fun s k => s + J.getD k 0) 0 ≤ T
def Competitive (m p q : ℕ) : Prop := ∃ alg : List ℕ → ℕ → Fin m, ∀ J T, Opt m J T → ∀ i, q * loads m alg J i ≤ p * T
/-- Lower bound above 17/9 for some number of machines. -/
theorem main : ∃ m p q : ℕ, 0 < m ∧ 0 < q ∧ 17 * q < 9 * p ∧ ¬ Competitive m p q := by
  sorry

end OMA.S_online_makespan_many_machines
