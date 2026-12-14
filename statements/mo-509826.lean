import Mathlib

namespace OMA.S_mo_509826

/-- A play consists of one pair of moves per round, with Player I moving first. -/
def Legal (M : Set ℝ) (a b : ℕ → ℝ) : Prop :=
  (∀ n, 0 < b n ∧ b n < a n ∧ a n ∈ M ∧ b n ∈ M) ∧
  (∀ n, a (n + 1) < b n)

/-- Regrouping consecutive moves in pairs preserves convergence and the sum, since the moves
are positive. -/
def IWinsPlay (A : Set ℝ) (a b : ℕ → ℝ) : Prop :=
  ∃ s ∈ A, HasSum (fun n => a n + b n) s

/-- A Player I strategy that remembers the first reply and the latest reply. -/
def IWins (M A : Set ℝ) : Prop :=
  ∃ first : ℝ, ∃ move : ℕ → ℝ → ℝ → ℝ,
    0 < first ∧ first ∈ M ∧
    (∀ n u v, 0 < u → 0 < v → u ∈ M → v ∈ M →
      0 < move n u v ∧ move n u v < v ∧ move n u v ∈ M) ∧
    ∀ a b, Legal M a b → a 0 = first →
      (∀ n, a (n + 1) = move n (b 0) (b n)) → IWinsPlay A a b

/-- A Player II strategy that remembers the first move and the current move. -/
def IIWins (M A : Set ℝ) : Prop :=
  ∃ move : ℕ → ℝ → ℝ → ℝ,
    (∀ n u v, 0 < u → 0 < v → u ∈ M → v ∈ M → (n = 0 → v = u) →
      0 < move n u v ∧ move n u v < v ∧ move n u v ∈ M) ∧
    ∀ a b, Legal M a b → (∀ n, b n = move n (a 0) (a n)) → ¬ IWinsPlay A a b

/-- The allowed real values of rational moves. -/
def rationalMoves : Set ℝ :=
  Set.range (fun q : ℚ => (q : ℝ))

/-- A family of open interval targets separates the games by reversing the winner. -/
theorem main :
    ∀ α : ℝ, 0 < α → α ∉ rationalMoves →
    IWins Set.univ (Set.Ioo α (2 * α)) ∧
    IIWins rationalMoves (Set.Ioo α (2 * α)) := by
  sorry

end OMA.S_mo_509826
