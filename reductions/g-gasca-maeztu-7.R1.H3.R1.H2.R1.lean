import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1
import Mathlib

/-!
# Three disjoint seven-node lines in a GC_7 set: three or four maximal lines

Let X be a GC_7 set with at most seven nodes on a line, and let K have three lines with seven nodes
each and no common node. The 15 other nodes form a GC_4 set. Call a line maximal if it contains
five of them, the most that is possible.

* H1: there are three or four maximal lines.
* H2: there are not exactly four.
* H3: there are not exactly three.

In each step F is the set of all maximal lines, each given by its nodes in X. The statement of the
problem is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1
open OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- There are at least three and at most four maximal lines. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    ∀ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) →
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) →
      (∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
      ∃ F : Finset (Finset (ℝ × ℝ)),
        (∀ G, G ∈ F ↔ (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          G = X.filter fun p => a*p.1 + b*p.2 + c = 0) ∧
          (G.filter fun p => ∀ i, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 ≠ 0).card = 5) ∧
        3 ≤ F.card ∧ F.card ≤ 4

/-- There are not exactly four maximal lines. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    ∀ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) →
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) →
      (∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
      ∀ F : Finset (Finset (ℝ × ℝ)),
        (∀ G, G ∈ F ↔ (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          G = X.filter fun p => a*p.1 + b*p.2 + c = 0) ∧
          (G.filter fun p => ∀ i, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 ≠ 0).card = 5) →
        F.card ≠ 4

/-- There are not exactly three maximal lines. -/
def H3 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    (∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) → (X.filter fun p => a*p.1 + b*p.2 + c = 0).card ≤ 7) →
    ∀ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) →
      (∀ i, (X.filter fun p => (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 7) →
      (∀ i j, i ≠ j → ∀ p ∈ X, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0 →
        (K j).1*p.1 + (K j).2.1*p.2 + (K j).2.2 ≠ 0) →
      ∀ F : Finset (Finset (ℝ × ℝ)),
        (∀ G, G ∈ F ↔ (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
          G = X.filter fun p => a*p.1 + b*p.2 + c = 0) ∧
          (G.filter fun p => ∀ i, (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 ≠ 0).card = 5) →
        F.card ≠ 3

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1.H2 := by
  rintro some four three X gc cap ⟨K,proper,seven,apart⟩
  obtain ⟨F,hF,lo,hi⟩ := some X gc cap K proper seven apart
  have n4 := four X gc cap K proper seven apart F hF
  have n3 := three X gc cap K proper seven apart F hF
  omega

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1
