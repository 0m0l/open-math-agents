import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1

/-!
In the four-color isolated case, two edges force common neighbors across
any pairing of nonadjacent endpoints. A failed half-set search also forces
every color-weighted cut to exceed the edge budget, even after putting all
isolates and an optional neighborhood into the cut.
-/

open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let A := G.Adj
    let d v := (N v).ncard
    (∀ u v, A u v → n ≤ 2 * (d u + d v)) →
    (∀ u v, ¬ A u v → 2 * (N u ∪ N v).ncard < n) →
    (∀ a b x y, A a b → A x y → ¬ A a x → ¬ A b y →
      1 + n % 2 ≤ (N a ∩ N x).ncard + (N b ∩ N y).ncard)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let A := G.Adj
    let d v := (N v).ncard
    (∀ S : Set V, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * (G.induce S).edgeSet.ncard) →
    (∀ (col : G.Coloring (Fin 4)) (r : Option V) (w : Fin 4 → ℚ),
      let f v := if d v = 0 ∨ (∃ u, r = some u ∧ A u v) then 1 else w (col v)
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ v, f v →
      (n : ℚ)^2 < 25 * (∑ u, ∑ v, if A u v then f u * f v else 0))

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let A := G.Adj
    let d v := (N v).ncard
    let E S := (G.induce S).edgeSet.ncard
    G.CliqueFree 3 → 15 ≤ n →
    29 * n ^ 2 < 250 * e → 25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * (∑ v, d v ^ 2) →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    ¬ G.Colorable 3 → G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, A u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ A u w → 2 * (N u ∪ N w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * E (Set.univ \ N v) <
      (n - 1 - d v) * (n - 2 * d v)) →
    (∃ z : V, d z = 0) →
    14 * ({x : V | d x = 0} : Set V).ncard < n →
    (∀ x : V, 0 < d x → 23 * n < 200 * d x) →
    (∃ x : V, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v : V, A u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v : V, A u v ∧
      (∀ x y : V, A x y → d x + d y ≤ d u + d v) ∧
      1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2) →
    (∃ a b c : V, ¬ A a b ∧ ¬ A a c ∧ ¬ A b c ∧
      n ≤ 2 * (N a ∪ N b ∪ N c).ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ A a b ∧ A b c ∧ A c d ∧ A d a) →
    (∀ a b x y, A a b → A x y → ¬ A a x → ¬ A b y →
      1 + n % 2 ≤ (N a ∩ N x).ncard + (N b ∩ N y).ncard) →
    (∀ (col : G.Coloring (Fin 4)) (r : Option V) (w : Fin 4 → ℚ),
      let f v := if d v = 0 ∨ (∃ u, r = some u ∧ A u v) then 1 else w (col v)
      (∀ i, 0 ≤ w i ∧ w i ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ v, f v →
      (n : ℚ)^2 < 25 * (∑ u, ∑ v, if A u v then f u * f v else 0)) →
      ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * E V' ≤ n ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1.H2 := by
  classical
  intro contacts cuts finish V _ G
  dsimp only
  intro hTF hn heLow heHigh hMoment hMomentSharp hIndep hNot3 hCol4 hNotCycle
    hUnion hWalk hCubic hDelete hIso hIsoCap hMin hSmall hEdge hMax hTriple hCycle
  by_contra! hFail
  have hContacts := contacts V G (fun u v huv => (hEdge u v huv).1) hUnion
  have hCuts := cuts V G hFail
  obtain ⟨S, hSize, hCost⟩ := finish V G hTF hn heLow heHigh hMoment hMomentSharp hIndep
    hNot3 hCol4 hNotCycle hUnion hWalk hCubic hDelete hIso hIsoCap hMin hSmall hEdge
    hMax hTriple hCycle hContacts hCuts
  exact (not_lt_of_ge hCost) (hFail S hSize)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H2_R1
