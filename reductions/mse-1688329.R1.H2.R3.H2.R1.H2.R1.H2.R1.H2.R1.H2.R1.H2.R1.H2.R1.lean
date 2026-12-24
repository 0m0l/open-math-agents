import OMAReductions.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Contracting all triangles of a minimal counterexample at once.

H1 is the construction. Let `G` have minimum degree at least three, no 4-cycle, and a degree three end on
each edge. Let every vertex of degree three lie in a triangle and no vertex lie in two triangles. Contract
every triangle to a point. The new graph is smaller and has minimum degree at least three. A cycle of
length `l` in it lifts to a cycle of length exactly `2 * l` in `G`: a contracted triangle is passed in one
or two steps, a pass of length zero needs a vertex of degree at least four, and the next triangle on the
cycle can then make up for it. So a cycle of length `2 ^ k` gives one of length `2 ^ (k + 1)`. This covers
all cubic graphs in which every vertex lies in a triangle, in particular all cubic claw-free graphs.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The fact
it adds holds in every minimal counterexample: some vertex of degree three lies in no triangle, or some
vertex lies in two triangles. The other hypotheses are those of the parent in the same order, without
connectedness, which follows from the cut vertex fact and the degree three end of each edge. The cut
vertex fact is shortened: `S ∩ T = {v}` and `S ∪ T = univ` give `#S + #T = n + 1`. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mse_1688329 Finset

/-- Contract all triangles. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) →
  (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
  (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ v, G.degree v = 3 → ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) →
  (∀ v a b c d, G.Adj v a → G.Adj v b → G.Adj a b → G.Adj v c → G.Adj v d → G.Adj c d →
    c = a ∨ c = b) →
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (J : SimpleGraph U)
    (_ : DecidableRel J.Adj), Fintype.card U < Fintype.card V ∧ (∀ u, 3 ≤ J.degree u) ∧
      (HasPowerOfTwoCycle J → HasPowerOfTwoCycle G)

/-- The remaining core, with the structure that minimality gives. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj], (∀ v, 3 ≤ G.degree v) →
  (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ ∀ u, G.Adj v u → ¬ G.Adj u w) →
  (∀ (U : Type) [Fintype U] [Nonempty U] (J : SimpleGraph U) [DecidableRel J.Adj],
    (Fintype.card U < Fintype.card V ∨
      (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ v, G.degree v)) →
    (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
  (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
  (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ (S T : Finset V) (v : V), S ∩ T = {v} → S ∪ T = univ → S ≠ {v} → T ≠ {v} →
    (∀ x ∈ S, ∀ y ∈ T, x ≠ v → y ≠ v → ¬ G.Adj x y) →
    G.degree v = 4 ∧ #S = #T) →
  (∀ S : Finset V, 2 ≤ #S →
    (∀ u, u ∉ S → 3 ≤ #(G.neighborFinset u \ S) + min 1 #(G.neighborFinset u ∩ S)) →
    3 ≤ #{u | u ∉ S ∧ (G.neighborFinset u ∩ S).Nonempty} →
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ (p : G.Walk x y) (k : ℕ), p.IsPath ∧ p.length = 2 ^ k ∧ 2 ≤ k ∧
      ∀ z ∈ p.support, z ∈ S → z = x ∨ z = y) →
  (∀ (S : Finset V) (a c : V), S ≠ univ → a ∈ S → c ∈ S → a ≠ c →
    (∀ u ∈ S, u ≠ a → u ≠ c → 3 ≤ #(G.neighborFinset u ∩ S)) →
    2 ≤ #(G.neighborFinset a ∩ S) → 2 ≤ #(G.neighborFinset c ∩ S) →
    ∃ (p : G.Walk a c) (k : ℕ), p.IsPath ∧ p.length + 1 = 2 ^ k ∧ 1 ≤ k ∧
      ∀ z ∈ p.support, z ∈ S) →
  (∀ S : Finset V, S ≠ univ → 2 ≤ #S → ∑ u ∈ S, #(G.neighborFinset u ∩ S) + 6 ≤ 4 * #S) →
  (∀ (K : SimpleGraph V) [DecidableRel K.Adj], K < G → (∃ v, 3 ≤ K.degree v) →
    (∀ v, K.degree v ≠ 1) → (∀ x y z, K.degree x = 2 → K.Adj x y →
      3 ≤ K.degree y ∧ (K.Adj x z → ¬ K.Adj y z)) →
    ∃ (x : V) (p : K.Walk x x) (k : ℕ), p.IsCycle ∧ 2 ≤ k ∧
      p.length = 2 ^ k + #{v ∈ p.support.toFinset | K.degree v = 2}) →
  (∃ v, (G.degree v = 3 ∧ ∀ a b, G.Adj v a → G.Adj v b → ¬ G.Adj a b) ∨ ∃ a b c d, G.Adj v a ∧
    G.Adj v b ∧ G.Adj a b ∧ G.Adj v c ∧ G.Adj v d ∧ G.Adj c d ∧ c ≠ a ∧ c ≠ b) →
  HasPowerOfTwoCycle G

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin hcod hedge _ hcut hcol hadd hsparse hsup
  by_contra hno
  refine hno (h2 V G hdeg hfar (fun U _ _ J _ => by classical exact hmin U J) hcod hedge
    (fun S T v h1 h2 h3 h4 h5 => ?_) hcol hadd hsparse hsup ?_)
  · have := hcut S T v h1 h2 h3 h4 h5
    exact ⟨this.1, by omega⟩
  by_contra hf
  push Not at hf
  obtain ⟨U, _, _, _, J, _, hU, hJ, hJG⟩ := h1 V G hdeg hcod hedge
    (fun v hv => (hf v).1 hv) (fun v a b c d h1 h2 h3 h4 h5 h6 => by
      by_contra h
      push Not at h
      exact h.2 ((hf v).2 a b c d h1 h2 h3 h4 h5 h6 h.1))
  exact hno (hJG (hmin U J (Or.inl hU) hJ))

end OMA.R_mse_1688329_R1_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
