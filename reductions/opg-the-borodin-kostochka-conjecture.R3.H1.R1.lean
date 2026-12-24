import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3
import Mathlib

/-! # Kostochka–Yancey for 5-critical graphs -/

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1

/-- KY 2018, Fact 15.9 and Claim 16. -/
def H1 : Prop :=
  let ore (V : Type) (G : SimpleGraph V) :=
    ∀ P : (W : Type) → SimpleGraph W → Prop,
      (∀ W (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
      (∀ M N W (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
        x y z (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
        P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
        (∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)) →
        (∀ a b, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b) →
        (∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
          B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S)) → P W K) → P V G
  let potential (V : Type) (G : SimpleGraph V) (S : Set V) :=
    18 * (S.ncard : ℤ) - 8 * ((G.induce S).edgeSet.ncard : ℤ)
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ore V G →
    18 * Fintype.card V = 8 * G.edgeSet.ncard + 10 ∧
    ∀ S : Set V, S.Nonempty → S ≠ Set.univ → 18 ≤ potential V G S

/-- KY 2014, Theorem 4 and the cross-edge estimate from Corollary 12(ii), at k=5. -/
def H2 : Prop :=
  let critical (V : Type) (G : SimpleGraph V) :=
    ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V), critical V G →
    18 * Fintype.card V ≤ 8 * G.edgeSet.ncard + 10) ∧
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V), critical V G →
    ∀ A B : Set V, Disjoint A B → G.IsIndepSet A →
      (∀ a ∈ A, (G.neighborSet a).ncard = 4) → (∀ b ∈ B, (G.neighborSet b).ncard = 5) →
      {p : V × V | p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2}.ncard ≤ A.ncard + 3 * B.ncard)

/-- KY 2018, Claims 21–43 and 46–47. Extract a counterexample with the required degree structure. -/
def H3 : Prop :=
  let ore (V : Type) (G : SimpleGraph V) :=
    ∀ P : (W : Type) → SimpleGraph W → Prop,
      (∀ W (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
      (∀ M N W (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
        x y z (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
        P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
        (∀ a b, K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b ∧ s(a,b) ≠ s(x,y)) →
        (∀ a b, K.Adj (e (.inr a)) (e (.inr b)) ↔ B.Adj a b) →
        (∀ a b, K.Adj (e (.inl a)) (e (.inr b)) ↔
          B.Adj z b ∧ (a = x ∧ ↑b ∈ S ∨ a = y ∧ ↑b ∉ S)) → P W K) → P V G
  let critical (V : Type) (G : SimpleGraph V) :=
    ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4
  let bad (V : Type) [Fintype V] (G : SimpleGraph V) :=
    critical V G ∧ ¬ ore V G ∧ 8 * G.edgeSet.ncard + 4 < 18 * Fintype.card V
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V), (critical V G ∨ ore V G) →
    18 * Fintype.card V ≤ 8 * G.edgeSet.ncard + 10) →
  (∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Set V), ore V G →
    18 * Fintype.card V = 8 * G.edgeSet.ncard + 10 ∧
    (S.Nonempty → S ≠ Set.univ → 18 * S.ncard ≥ 8 * (G.induce S).edgeSet.ncard + 18)) →
  (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), bad V G) →
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), bad V G ∧
    (∀ v, 4 ≤ (G.neighborSet v).ncard) ∧
    (∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ({v ∈ Q | (G.neighborSet v).ncard = 4} : Set V).ncard ≤ 1) ∧
    ∀ a b, G.Adj a b → (G.neighborSet a).ncard = 4 → (G.neighborSet b).ncard = 4 →
      ∀ v ∈ ({a, b} : Set V), ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ v ∈ Q

/-- KY 2018, Claims 50–51, given the cut bound of Claim 49. -/
def H4 : Prop :=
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_the_borodin_kostochka_conjecture_R3.H1 := by
  intro hOre hKY hStructure hDischarge V _ G hnC hProper hnOre
  by_contra! hSparse
  obtain ⟨W, _, J, hCounter, hLocal⟩ :=
    hStructure
      (fun U _ K h => h.elim (hKY.1 U K) (fun hK => (hOre U K hK).1.le))
      (fun U _ K S hK => ⟨(hOre U K hK).1, fun hS hSu => by
        have hp := (hOre U K hK).2 S hS hSu
        change (18 : ℤ) ≤ 18 * (S.ncard : ℤ) - 8 * ((K.induce S).edgeSet.ncard : ℤ) at hp
        have hz := le_sub_iff_add_le.mp hp
        rw [add_comm] at hz
        exact_mod_cast hz⟩)
      ⟨V, ‹Fintype V›, G, ⟨hnC, hProper⟩, hnOre, hSparse⟩
  let L : Set W := {v | (J.neighborSet v).ncard = 4 ∧
    ¬ ∃ Q : Finset W, J.IsClique Q ∧ Q.card = 4 ∧ v ∈ Q}
  let H : Set W := {v | (J.neighborSet v).ncard = 5 ∧
    ¬ ∃ Q : Finset W, J.IsClique Q ∧ Q.card = 4 ∧ v ∈ Q}
  have hDisjoint : Disjoint L H := by
    refine Set.disjoint_left.mpr fun v hvL hvH => ?_
    exact (by decide : (4 : ℕ) ≠ 5) (hvL.1.symm.trans hvH.1)
  have hIndep : J.IsIndepSet L := by
    intro a ha b hb _ hab
    exact ha.2 (hLocal.2.2 a b hab ha.1 hb.1 a (by simp))
  have hCut := hKY.2 W J hCounter.1 L H hDisjoint hIndep
    (fun _ hv => hv.1) (fun _ hv => hv.1)
  have hDense := hDischarge W J hLocal hCut
  have hSparse' := hCounter.2.2
  exact (Nat.not_lt_of_ge (hDense.trans (Nat.le_add_right _ _))) hSparse'

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1
