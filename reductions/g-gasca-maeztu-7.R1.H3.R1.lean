import OMAReductions.R_g_gasca_maeztu_7_R1
import Mathlib

/-!
# Gasca-Maeztu for n = 7: seven collinear nodes give eight, split into three steps

Let X be a GC_7 set (36 nodes) with at most seven nodes on a line.

* H1: five lines contain exactly 30 of the nodes, the most that five lines can contain.
* H2: X has no three lines with seven nodes each and no common node.
* H3: without three such lines, no five lines contain 30 nodes.

H1 finds a configuration, H2 and H3 exclude its two kinds. The statement is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1
open OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- If no line has eight nodes, then some five lines contain 30 nodes. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    ∃ L : Fin 5 → ℝ × ℝ × ℝ, (∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) ∧
      (X.filter fun p => ∃ i, (L i).1*p.1 + (L i).2.1*p.2 + (L i).2.2 = 0).card = 30

/-- If no line has eight nodes, then no three lines have seven nodes each and no common node. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    ¬ ∃ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) ∧
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0

/-- If no line has eight nodes and no three seven-node lines are pairwise disjoint, then no five
lines contain 30 nodes. -/
def H3 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    (¬ ∃ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) ∧
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) ∧
      ∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
    ∀ L : Fin 5 → ℝ × ℝ × ℝ, (∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) →
      (X.filter fun p => ∃ i, (L i).1*p.1 + (L i).2.1*p.2 + (L i).2.2 = 0).card ≠ 30

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1.H3 := by
  intro five triple rest X gc _
  by_contra no
  have cap : ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7 := fun a b c h =>
    Nat.le_of_lt_succ (not_le.mp fun big => no ⟨a,b,c,h,big⟩)
  obtain ⟨L,proper,all⟩ := five X gc cap
  exact rest X gc cap (triple X gc cap) L proper all

end OMA.R_g_gasca_maeztu_7_R1_H3_R1
