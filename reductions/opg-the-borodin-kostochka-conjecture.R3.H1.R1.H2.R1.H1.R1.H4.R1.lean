import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H4_R1

/-- The weak cross-edge bound in KY 2014, Corollary 12(ii). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ G.Colorable 4 → (∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
    ∀ A B : Set V, Disjoint A B → G.IsIndepSet A →
      (∀ a ∈ A, (G.neighborSet a).ncard = 4) → (∀ b ∈ B, (G.neighborSet b).ncard = 5) →
      {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard ≤ A.ncard + 3 * B.ncard

/-- Integer discharging in units of one sixth, from KY 2014, Claims 29–30. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let deg (v : V) := (G.neighborSet v).ncard
  let inK4 (v : V) := ∃ S : Finset V, G.IsClique S ∧ S.card = 4 ∧ v ∈ S
  let L : Set V := {v | deg v = 4 ∧ ¬ inK4 v}
  let H : Set V := {v | deg v = 5 ∧ ¬ inK4 v}
  ((∀ v, 4 ≤ deg v) ∧
    (∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ({v ∈ Q | deg v = 4} : Set V).ncard ≤ 1) ∧
    (∀ a b, G.Adj a b → deg a = 4 → deg b = 4 →
      ∀ v ∈ ({a, b} : Set V), inK4 v)) →
    {p : V × V | p.1 ∈ L ∧ p.2 ∈ H ∧ G.Adj p.1 p.2}.ncard ≤ L.ncard + 3 * H.ncard →
    18 * Fintype.card V ≤ 8 * G.edgeSet.ncard

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1.H4 := by
  intro hCross hDischarge V _ G hCrit
  dsimp only
  intro hLocal
  let d (v : V) := (G.neighborSet v).ncard
  let inK4 (v : V) := ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ v ∈ Q
  let L : Set V := {v | d v = 4 ∧ ¬ inK4 v}
  let H : Set V := {v | d v = 5 ∧ ¬ inK4 v}
  have hDisjoint : Disjoint L H := by
    refine Set.disjoint_left.mpr fun v hvL hvH => ?_
    exact (by decide : (4 : ℕ) ≠ 5) (hvL.1.symm.trans hvH.1)
  have hIndep : G.IsIndepSet L := by
    intro a ha b hb _ hab
    exact ha.2 (hLocal.2.2 a b hab ha.1 hb.1 a (by simp))
  exact hDischarge V G hLocal (hCross V G hCrit.1 hCrit.2 L H hDisjoint hIndep
    (fun _ hv => hv.1) (fun _ hv => hv.1))

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H4_R1
