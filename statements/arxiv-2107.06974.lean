import Mathlib

/-! Dudek, Grytczuk and Ruciński, “Multiple twins in permutations”, Conjecture 4.1.
https://arxiv.org/html/2107.06974v5#S4
Credit: @JohnnyHBomb -/

namespace OMA.S_arxiv_2107_06974

/-- Each row lists increasing positions, the rows are disjoint, and they induce the same order. -/
def HasTuplet {n : ℕ} (π : Equiv.Perm (Fin n)) (r k : ℕ) : Prop :=
  ∃ pos : Fin r → Fin k → Fin n,
    (∀ a, StrictMono (pos a)) ∧
    Function.Injective (fun u : Fin r × Fin k => pos u.1 u.2) ∧
    ∀ (a b : Fin r) (i j : Fin k),
      π (pos a i) < π (pos a j) ↔ π (pos b i) < π (pos b j)

/-- The largest common length guaranteed in every permutation of n symbols. -/
noncomputable def guaranteedLength (r n : ℕ) : ℕ :=
  sSup {k : ℕ | k ≤ n ∧ ∀ π : Equiv.Perm (Fin n), HasTuplet π r k}

theorem main : ∀ r : ℕ, 2 ≤ r →
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ => (guaranteedLength r n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) := by
  sorry

end OMA.S_arxiv_2107_06974
