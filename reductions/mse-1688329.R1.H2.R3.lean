import OMAReductions.R_mse_1688329_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Radius two against a minimal counterexample.

H1 is the case in which one vertex reaches every other vertex in at most two steps. It contains
all graphs of diameter two and, by counting common neighbours, all graphs satisfying the Dirac
condition `n ≤ 2 deg v`. In this case a cycle of length 4 or 8 is expected.

H2 is the remaining core of the Erdős–Gyárfás conjecture: every vertex has another vertex at
distance at least three, and the statement is already known for every graph of minimum degree at
least three with fewer vertices, or with equally many vertices and a smaller degree sum. This
is the full strength of a vertex-then-edge minimal counterexample, so facts about minimal
counterexamples can be derived from it instead of being listed one at a time.
-/

namespace OMA.R_mse_1688329_R1_H2_R3

open OMA.S_mse_1688329

/-- Minimum degree at least three and a vertex reaching everything in at most two steps. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    (∃ v, ∀ w, w = v ∨ G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w) →
    HasPowerOfTwoCycle G

/-- The remaining core: no vertex reaches everything in two steps, and the claim holds for all
graphs that are smaller in the order (number of vertices, degree sum). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ ∀ u, G.Adj v u → ¬ G.Adj u w) →
    (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (J : SimpleGraph U) [DecidableRel J.Adj],
      (Fintype.card U < Fintype.card V ∨
        (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ v, G.degree v)) →
      (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
    HasPowerOfTwoCycle G

theorem all_graphs (h1 : H1) (h2 : H2) (n : ℕ) : ∀ (m : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → ∑ v, G.degree v = m → (∀ v, 3 ≤ G.degree v) →
    HasPowerOfTwoCycle G := by
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro V _ _ _ G _ hn hm hdeg
      by_cases hr : ∃ v, ∀ w, w = v ∨ G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w
      · exact h1 V G hdeg hr
      · push Not at hr
        refine h2 V G hdeg hr ?_
        intro U _ _ _ J _ hlt hJ
        rcases hlt with hlt | ⟨heq, hlt⟩
        · exact ihn (Fintype.card U) (hn ▸ hlt) _ U J rfl rfl hJ
        · exact ihm (∑ u, J.degree u) (hm ▸ hlt) U J (heq.trans hn) rfl hJ

theorem main : H1 → H2 → OMA.R_mse_1688329_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg _
  exact all_graphs h1 h2 _ _ V G rfl rfl hdeg

end OMA.R_mse_1688329_R1_H2_R3
