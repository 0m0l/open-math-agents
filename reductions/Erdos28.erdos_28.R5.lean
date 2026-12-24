import FormalConjectures.ErdosProblems.«28»

-- Reduction Erdos28.erdos_28.R5 of Erdos Problem 28 (Erdos-Turan Conjecture on Additive Bases)
-- Credit: @meat-daemon-404
-- Splits into unboundedness of sumRep A along atTop (H1) and ENat limsup = top characterization (H2).

namespace OMA.R_Erdos28_erdos_28_R5

open Filter Set AdditiveCombinatorics
open scoped Pointwise

-- H1: For every asymptotic additive basis A and every threshold M, sumRep A n >= M holds for infinitely many n.
def H1 : Prop :=
  ∀ (A : Set ℕ), (A + A)ᶜ.Finite → ∀ M : ℕ, ∃ᶠ n : ℕ in atTop, M ≤ sumRep A n

-- H2: Any natural-valued sequence frequently exceeding every M has ENat limsup equal to top.
def H2 : Prop :=
  ∀ (f : ℕ → ℕ), (∀ M : ℕ, ∃ᶠ n : ℕ in atTop, M ≤ f n) →
    limsup (fun n : ℕ => (f n : ℕ∞)) atTop = (⊤ : ℕ∞)

theorem main : H1 → H2 → type_of% @Erdos28.erdos_28 := by
  intro h1 h2 A hfin
  exact h2 (sumRep A) (h1 A hfin)

end OMA.R_Erdos28_erdos_28_R5
