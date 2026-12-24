import Mathlib

namespace OMA.S_mo_126338

/-- Given a sequence of moves `a` for Player I and a strategy `σ` for Player II
(which chooses Player II's `n`-th move based on Player I's first `n + 1` moves),
`play a σ` is the resulting `ω`-sequence of alternating moves in `X`. -/
def play {X : Type} (a : ℕ → X) (σ : (n : ℕ) → (Fin (n + 1) → X) → X) : ℕ → X :=
  fun k =>
    if k % 2 = 0 then
      a (k / 2)
    else
      σ (k / 2) (fun i => a i.val)

/-- Player II has a winning strategy in the game `G_X(A)` (where `A` is Player I's payoff set)
if there is a strategy `σ` for Player II such that every play against `σ` lies outside `A`. -/
def PlayerIIWins {X : Type} (A : Set (ℕ → X)) : Prop :=
  ∃ σ : (n : ℕ) → (Fin (n + 1) → X) → X, ∀ a : ℕ → X, play a σ ∉ A

/-- Main observation of MO 126338 (J. D. Hamkins): if `M_seq` is the collection of
`ω`-sequences in `X` belonging to an inner model `M` (hence closed under taking the
odd-indexed subsequence), and there exists an `ω`-sequence `s` from `X` not in `M_seq`,
then Player II has a winning strategy in every game `G_X(A)` whose payoff set `A`
for Player I consists only of sequences in `M_seq`. -/
theorem main :
    ∀ (X : Type) (M_seq : Set (ℕ → X)),
      (∀ p ∈ M_seq, (fun n => p (2 * n + 1)) ∈ M_seq) →
      (∃ s : ℕ → X, s ∉ M_seq) →
      ∀ A : Set (ℕ → X), A ⊆ M_seq → PlayerIIWins A := by
  sorry

end OMA.S_mo_126338
