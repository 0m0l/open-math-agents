import Mathlib

/-!
# Variants of the Angel problem

Source: https://mathoverflow.net/questions/245125
Question by Paul Burchett (CC BY-SA). Credit: @sturdy4days

The fraction in the question does not determine the winner. We answer
the equal-ratio question and bound the threshold in every dimension at
least two, including deletions per turn exceeding the Angel's power.

We write the dimension as d+2, with two distinguished axes and d extra
coordinates. The Angel goes first from the origin and must move to a
different unblocked site at Chebyshev distance at most k. Jumps are
allowed. The Devil then blocks up to b fresh sites, sparing the landing.
Thus b is the number of deletions per reply, as in the question, and
the powers here do not describe interleaved turns.

AngelWins uses the safety invariant formulation of a winning strategy.
From a certified pair of board and location there must be a legal move
keeping the game certified against every legal Devil reply. Choosing one
such move per pair gives a positional strategy. Conversely, positions
reached under any winning strategy constitute such an invariant.

Our lower bound is floor((k+1)/3)^2 times (k+1)^d. The upper obstruction
is the number of possible moves from a site. In three dimensions, for
example, power 2 survives three deletions per turn. Powers 1 and 14 have
opposite outcomes against 26 and 364 deletions respectively. Taking any
fixed integer b large enough to surround the unit Angel, the pair (1,b)
loses while every sufficiently large multiple (k,b*k) wins.
-/

namespace OMA.S_mo_245125

abbrev Pt := ℤ × ℤ
abbrev Board := Finset Pt

def near (p q : Pt) : Prop :=
  p.1 - 2 ≤ q.1 ∧ q.1 ≤ p.1 + 2 ∧ p.2 - 2 ≤ q.2 ∧ q.2 ≤ p.2 + 2

abbrev Site (d : ℕ) := Pt × (Fin d → ℤ)

def localMove {d : ℕ} (k : ℕ) (p q : Site d) : Prop :=
  p ≠ q ∧ |q.1.1 - p.1.1| ≤ (k : ℤ) ∧ |q.1.2 - p.1.2| ≤ (k : ℤ) ∧
    ∀ i, |q.2 i - p.2 i| ≤ (k : ℤ)

def span (k : ℕ) := (k + 1) / 3
def volume (d k : ℕ) := (span k)^2 * (k+1)^d

/-- Inductive safety formulation. Each certified position admits a
strict move for which every permitted reply is again certified. -/
def AngelWins (d k b : ℕ) : Prop :=
  ∃ W : Finset (Site d) → Site d → Prop, W ∅ 0 ∧
    ∀ D p, W D p → p ∉ D ∧
      ∃ q, localMove k p q ∧ q ∉ D ∧
        ∀ E : Finset (Site d), D ⊆ E → E.card ≤ D.card + b → q ∉ E → W E q

theorem main :
    (∀ d k b : ℕ, 2 ≤ k → b ≤ volume d k → AngelWins d k b) ∧
    (∀ d k b : ℕ, (2*k+1)^(d+2) ≤ b+1 → ¬ AngelWins d k b) ∧
    (∀ d b : ℕ, 1 ≤ d → 0 < b → 3^(d+2) ≤ b+1 →
      ¬ AngelWins d 1 b ∧ ∀ k : ℕ, 3*b ≤ k → AngelWins d k (b*k)) ∧
    AngelWins 1 2 3 ∧ ¬ AngelWins 1 1 26 ∧ AngelWins 1 14 364 := by
  sorry

end OMA.S_mo_245125
