import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1
import Mathlib

/-!
# Exactly four maximal lines, reduced to a statement about three sets of seven numbers

Let X be a GC_7 set with at most seven nodes on a line, and K three seven-node lines with no common
node, the carriers. Suppose exactly four lines, the set F, have five nodes off the carriers. E is
the set of the lines that contain a node on two lines of F, and a node of each of the other two
lines of F that is on no third.

In coordinates on the carriers, three nodes are in line exactly when a*b*c = 1 (carriers in a
triangle) or a+b+c = 0 (concurrent or parallel).

* H1: either E has at least seven lines, or the coordinates are three sets of seven numbers with
  many solutions of that equation, and four points are on five of the lines of the solutions.
* H2, H3: such numbers have at most three such points, for a*b*c = 1 and for a+b+c = 0.
* H4: E has at most six lines.

The statement of the problem is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1
open OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- At least seven lines in E, or three sets of numbers that H2 or H3 excludes. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let on := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun G : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ G = X.filter (on u)
    (∀ G, line G → G.card ≤ 7) →
    ∀ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) →
      (∀ i, (X.filter (on (K i))).card = 7) → (∀ i j, i ≠ j → ∀ p ∈ X, on (K i) p → ¬ on (K j) p) →
    ∀ F E : Finset (Finset (ℝ × ℝ)), F.card = 4 →
      (∀ G, G ∈ F ↔ line G ∧ (G.filter fun p => ∀ i, ¬ on (K i) p).card = 5) →
      (∀ M, M ∈ E ↔ line M ∧ ∃ G ∈ F, ∃ H ∈ F, G ≠ H ∧ (∃ p ∈ M, p ∈ G ∧ p ∈ H) ∧
        ∀ L ∈ F, L ≠ G → L ≠ H → ∃ p ∈ M, p ∈ L ∧ ∀ N ∈ F, p ∈ N → N = L) →
    7 ≤ E.card ∨
    let r := fun (T : ℝ → ℝ → ℝ → Prop) (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, T a b c).card
    let d := fun (T : ℝ → ℝ → ℝ → Prop) (S : ℝ → ℝ → Prop) (A B C : Finset ℝ) =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r T B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, S x a then 1 else 0) - r T B C a) ≤ 9
    let ok := fun T S (A B C : Finset ℝ) => d T S A B C ∧ d T S B C A ∧ d T S C A B
    ∃ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 4 ≤ Q.card ∧
      ((0 ∉ A ∧ 0 ∉ B ∧ 0 ∉ C ∧ (∏ a ∈ A, a)*(∏ b ∈ B, b)*(∏ c ∈ C, c) ≠ 1 ∧
        ok (fun a b c => a*b*c = 1) (fun x y => y*((∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c) = x) A B C ∧
        ∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
          (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) ∨
      ((∑ a ∈ A, a) + (∑ b ∈ B, b) + (∑ c ∈ C, c) ≠ 0 ∧
        ok (fun a b c => a+b+c = 0) (fun x y => y+((∑ a ∈ A, a) + (∑ b ∈ B, b) + ∑ c ∈ C, c) = x) A B C ∧
        ∀ p ∈ Q, p.1 ≠ 0 ∧ p.1 ≠ -1 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
          (∃ c ∈ C, t.1+t.2+c = 0) ∧ t.2 - t.1*p.1 + p.2 = 0).card))

/-- The equation a*b*c = 1: at most three points are on five lines of solutions. -/
def H2 : Prop :=
  ∀ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)), 0 ∉ A → 0 ∉ B → 0 ∉ C →
    let P := (∏ a ∈ A, a)*(∏ b ∈ B, b)*∏ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a*b*c = 1).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a*P = x then 1 else 0) - r B C a) ≤ 9
    P ≠ 1 → d A B C → d B C A → d C A B →
    (∀ p ∈ Q, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1*t.2*c = 1) ∧ t.1*t.2 + t.1*p.2 + p.1 = 0).card) → Q.card ≤ 3

/-- The equation a+b+c = 0: at most three points are on five lines of solutions. -/
def H3 : Prop :=
  ∀ (A B C : Finset ℝ) (Q : Finset (ℝ × ℝ)),
    let P := (∑ a ∈ A, a) + (∑ b ∈ B, b) + ∑ c ∈ C, c
    let r := fun (B C : Finset ℝ) (a : ℝ) => (B.filter fun b => ∃ c ∈ C, a+b+c = 0).card
    let d := fun A B C : Finset ℝ =>
      A.card = 7 ∧ (∀ a ∈ A, 3 ≤ r B C a) ∧ ∑ a ∈ A, (6 + (if ∃ x ∈ A, a+P = x then 1 else 0) - r B C a) ≤ 9
    P ≠ 0 → d A B C → d B C A → d C A B →
    (∀ p ∈ Q, p.1 ≠ 0 ∧ p.1 ≠ -1 ∧ 5 ≤ ((A ×ˢ B).filter fun t =>
      (∃ c ∈ C, t.1+t.2+c = 0) ∧ t.2 - t.1*p.1 + p.2 = 0).card) → Q.card ≤ 3

/-- At most six lines in E. -/
def H4 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let on := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun G : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ G = X.filter (on u)
    (∀ G, line G → G.card ≤ 7) →
    ∀ K : Fin 3 → ℝ × ℝ × ℝ, (∀ i, (K i).1 ≠ 0 ∨ (K i).2.1 ≠ 0) →
      (∀ i, (X.filter (on (K i))).card = 7) → (∀ i j, i ≠ j → ∀ p ∈ X, on (K i) p → ¬ on (K j) p) →
    ∀ F E : Finset (Finset (ℝ × ℝ)), F.card = 4 →
      (∀ G, G ∈ F ↔ line G ∧ (G.filter fun p => ∀ i, ¬ on (K i) p).card = 5) →
      (∀ M, M ∈ E ↔ line M ∧ ∃ G ∈ F, ∃ H ∈ F, G ≠ H ∧ (∃ p ∈ M, p ∈ G ∧ p ∈ H) ∧
        ∀ L ∈ F, L ≠ G → L ≠ H → ∃ p ∈ M, p ∈ L ∧ ∀ N ∈ F, p ∈ N → N = L) →
    E.card ≤ 6

theorem main : H1 → H2 → H3 → H4 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1.H2 := by
  intro geo mul add many X gc cap K proper seven apart F hF four
  have cap' : ∀ G : Finset (ℝ × ℝ), (∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      G = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) → G.card ≤ 7 := by
    rintro G ⟨u,pu,rfl⟩
    exact cap u.1 u.2.1 u.2.2 pu
  have hF' : ∀ G, G ∈ F ↔ (∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      G = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) ∧
      (G.filter fun p => ∀ i, ¬ (K i).1*p.1 + (K i).2.1*p.2 + (K i).2.2 = 0).card = 5 := by
    intro G
    refine (hF G).trans (and_congr_left fun _ => ?_)
    exact ⟨fun ⟨a,b,c,ab,e⟩ => ⟨(a,b,c),ab,e⟩,fun ⟨u,pu,e⟩ => ⟨u.1,u.2.1,u.2.2,pu,e⟩⟩
  let E := X.powerset.filter fun M => (∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      M = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) ∧
      ∃ G ∈ F, ∃ H ∈ F, G ≠ H ∧ (∃ p ∈ M, p ∈ G ∧ p ∈ H) ∧
        ∀ L ∈ F, L ≠ G → L ≠ H → ∃ p ∈ M, p ∈ L ∧ ∀ N ∈ F, p ∈ N → N = L
  have hE : ∀ M, M ∈ E ↔ _ := fun M => Finset.mem_filter.trans (and_iff_right_of_imp fun e => by
    obtain ⟨⟨u,_,e⟩,_⟩ := e
    rw [Finset.mem_powerset,e]
    exact Finset.filter_subset _ _)
  have few := many X gc cap' K proper seven apart F E four hF' hE
  rcases geo X gc cap' K proper seven apart F E four hF' hE with big | ⟨A,B,C,Q,q,m | a⟩
  · omega
  · obtain ⟨a0,b0,c0,ne,⟨x,y,z⟩,pts⟩ := m
    have := mul A B C Q a0 b0 c0 ne x y z pts
    omega
  · obtain ⟨ne,⟨x,y,z⟩,pts⟩ := a
    have := add A B C Q ne x y z pts
    omega

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H2_R1_H2_R1
