import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1

/-!
Put every isolated vertex into each trial half-set before taking vertices
from two color classes. The six ordered pairs of colors give a stronger
edge-density floor for the remaining case.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let Z : Set V := {v | G.neighborSet v = ∅}
    0 < n → 4 * Z.ncard < n → G.Colorable 3 →
    (∀ S : Set V, n ≤ 2 * S.ncard + 1 → n ^ 2 < 50 * (G.induce S).edgeSet.ncard) →
    3 * n ^ 2 * (n - Z.ncard) < 25 * G.edgeSet.ncard * (n - 4 * Z.ncard)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let d := fun v : V => (G.neighborSet v).ncard
    let Z : Set V := {v | G.neighborSet v = ∅}
    0 < Z.ncard →
    G.CliqueFree 3 → 15 ≤ n →
    29 * n ^ 2 < 250 * e → 25 * e < 4 * n ^ 2 →
    n * e ≤ 2 * (∑ v, d v ^ 2) →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    3 * n ^ 2 < 25 * e →
    (∃ col : G.Coloring (Fin 3),
      let C : Fin 3 → Set V := fun i => {w : V | col w = i}
      (C 2).ncard ≤ (C 1).ncard ∧ (C 1).ncard ≤ (C 0).ncard ∧
      n < 5 * (C 2).ncard ∧ 3 * n < 10 * (C 1).ncard) →
    (¬ ∃ φ : V → Fin 5, ∀ u v : V, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ u w : V, ¬ G.Adj u w → 2 * (G.neighborSet u ∪ G.neighborSet w).ncard < n) →
    10 * n * e < 6 * (∑ v, d v ^ 2) + n ^ 3 →
    3 * n * (∑ v, d v ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v : V, 4 * (G.induce (Set.univ \ G.neighborSet v)).edgeSet.ncard <
      (n - 1 - d v) * (n - 2 * d v)) →
    14 * Z.ncard < n →
    (∀ x : V, 0 < d x → 23 * n < 200 * d x) →
    (∃ x : V, 0 < d x ∧ 200 * d x < 63 * n) →
    (∀ u v : V, G.Adj u v → n ≤ 2 * (d u + d v) ∧ 500 * (d u + d v) < 363 * n) →
    (∃ u v : V, G.Adj u v ∧
      (∀ x y : V, G.Adj x y → d x + d y ≤ d u + d v) ∧
      1000 * (G.induce (Set.univ \ (G.neighborSet u ∪ G.neighborSet v))).edgeSet.ncard < 43 * n ^ 2) →
    (∃ a b c : V, ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      n ≤ 2 * (G.neighborSet a ∪ G.neighborSet b ∪ G.neighborSet c).ncard) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    3 * n ^ 2 * (n - Z.ncard) < 25 * G.edgeSet.ncard * (n - 4 * Z.ncard) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ n ∧ 50 * (G.induce V').edgeSet.ncard ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1.H1 := by
  intro density finish V _ G
  dsimp only
  intro hTF hn hlo hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub hcomp
    hIso hIsoCap hmin hlow hheavy hmax htri hcycle
  by_contra h
  have hfail : ∀ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 →
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard := by
    intro S hS
    exact Nat.lt_of_not_ge fun he => h ⟨S, hS, he⟩
  have hZ : ({v : V | G.neighborSet v = ∅} : Set V) =
      {v : V | (G.neighborSet v).ncard = 0} := by
    ext v
    change G.neighborSet v = ∅ ↔ (G.neighborSet v).ncard = 0
    exact (Set.ncard_eq_zero (s := G.neighborSet v)).symm
  have hcap : 4 * ({v : V | G.neighborSet v = ∅} : Set V).ncard < Fintype.card V := by
    rw [hZ]
    omega
  have hc3 : G.Colorable 3 := by
    obtain ⟨col, _⟩ := hcol
    exact ⟨col⟩
  have hzpos : 0 < ({v : V | G.neighborSet v = ∅} : Set V).ncard := by
    rw [hZ]
    obtain ⟨v, hv⟩ := hIso
    exact (Set.ncard_pos (s := _)).mpr ⟨v, hv⟩
  have hzcap : 14 * ({v : V | G.neighborSet v = ∅} : Set V).ncard < Fintype.card V := by
    rw [hZ]
    exact hIsoCap
  exact h (finish V G hzpos hTF hn hlo hhi hD hmom hα h3density hcol hnot5 hpair hquad hcub
    hcomp hzcap hmin hlow hheavy hmax htri hcycle
    (density V G (by omega) hcap hc3 hfail))

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1
