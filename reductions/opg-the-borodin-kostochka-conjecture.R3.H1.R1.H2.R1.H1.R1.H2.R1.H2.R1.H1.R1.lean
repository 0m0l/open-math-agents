import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-- Vertex and edge accounting for the pullback of a set through clique replacement. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (R : Set V)
    (φ : (G.induce R).Coloring (Fin 4)) (Y : SimpleGraph ({a : V // a ∉ R} ⊕ Fin 4)),
    (∀ a b, Y.Adj (.inl a) (.inl b) ↔ G.Adj a b) →
    (∀ a i, Y.Adj (.inl a) (.inr i) ↔ ∃ v : R, G.Adj a v ∧ φ v = i) →
    (∀ i j, Y.Adj (.inr i) (.inr j) ↔ i ≠ j) →
    ∀ T : Set ({a : V // a ∉ R} ⊕ Fin 4),
      let U := R ∪ {a : V | ∃ ha : a ∉ R, Sum.inl ⟨a, ha⟩ ∈ T}
      let C := {i : Fin 4 | Sum.inr i ∈ T}
      U.ncard + C.ncard = R.ncard + T.ncard ∧
      (G.induce R).edgeSet.ncard + (Y.induce T).edgeSet.ncard ≤
        (G.induce U).edgeSet.ncard + C.ncard.choose 2

/-- A non-4-colorable graph with fewer edges has an induced set of potential at most 10. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ (W : Type) [Fintype W] (J : SimpleGraph W), J.edgeSet.ncard < G.edgeSet.ncard →
      ¬ J.Colorable 4 → (∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
      18 * Fintype.card W ≤ 8 * J.edgeSet.ncard + 10) →
    ∀ (W : Type) [Fintype W] (Y : SimpleGraph W), Y.edgeSet.ncard < G.edgeSet.ncard →
      ¬ Y.Colorable 4 → ∃ T : Set W, ¬ (Y.induce T).Colorable 4 ∧
        18 * T.ncard ≤ 8 * (Y.induce T).edgeSet.ncard + 10

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro hAccount hWitness hReplace V _ G hG
  dsimp only
  intro R hR hR5 _ hRP
  let p (S : Set V) : ℤ := 18 * (S.ncard : ℤ) - 8 * ((G.induce S).edgeSet.ncard : ℤ)
  have hCrit : ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 := hG.1.1
  have hProper (S : Set V) (hS : S ≠ Set.univ) : (G.induce S).Colorable 4 := by
    rw [G.induce_eq_coe_induce_top]
    apply hCrit.2
    intro h
    exact hS (by simpa using (congrArg SimpleGraph.Subgraph.verts h))
  obtain ⟨φ⟩ := hProper R hR
  let A := {a : V // a ∉ R}
  let hits (a : A) (i : Fin 4) := ∃ v : R, G.Adj a v ∧ φ v = i
  let Y : SimpleGraph (A ⊕ Fin 4) :=
    { Adj := fun u v => match u, v with
        | .inl a, .inl b => G.Adj a b
        | .inl a, .inr i => hits a i
        | .inr i, .inl a => hits a i
        | .inr i, .inr j => i ≠ j
      symm.symm := by
        rintro (a | i) (b | j) h
        · exact h.symm
        · exact h
        · exact h
        · exact h.symm
      loopless.irrefl := by
        rintro (a | i)
        · exact G.irrefl
        · exact fun h => h rfl }
  have hyOutside (a b : A) : Y.Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl
  have hyCross (a : A) (i : Fin 4) :
      Y.Adj (.inl a) (.inr i) ↔ ∃ v : R, G.Adj a v ∧ φ v = i := Iff.rfl
  have hyClique (i j : Fin 4) : Y.Adj (.inr i) (.inr j) ↔ i ≠ j := Iff.rfl
  have hYno := mt (hReplace V G R φ Y hyOutside hyCross hyClique) hCrit.1
  have hUnivEdges {X : Type} [Fintype X] (J : SimpleGraph X) :
      (J.induce (Set.univ : Set X)).edgeSet.ncard = J.edgeSet.ncard := by
    simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using
      (J.induceUnivIso).card_edgeFinset_eq
  have hYSmall : Y.edgeSet.ncard < G.edgeSet.ncard := by
    have hu : R ∪ {a : V | ∃ ha : a ∉ R, Sum.inl ⟨a, ha⟩ ∈ (Set.univ : Set (A ⊕ Fin 4))}
        = Set.univ := by ext a; simp; exact em _
    have hc : {i : Fin 4 | Sum.inr i ∈ (Set.univ : Set (A ⊕ Fin 4))} = Set.univ := rfl
    have hE := (hAccount V G R φ Y hyOutside hyCross hyClique Set.univ).2
    change (G.induce R).edgeSet.ncard + (Y.induce Set.univ).edgeSet.ncard ≤
      (G.induce (R ∪ {a : V | ∃ ha : a ∉ R, Sum.inl ⟨a, ha⟩ ∈ (Set.univ : Set (A ⊕ Fin 4))})).edgeSet.ncard
        + ({i : Fin 4 | Sum.inr i ∈ (Set.univ : Set (A ⊕ Fin 4))} : Set (Fin 4)).ncard.choose 2 at hE
    rw [hu, hc, hUnivEdges Y, hUnivEdges G,
      show (Set.univ : Set (Fin 4)).ncard.choose 2 = 6 by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; decide] at hE
    change 18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ) ≤ 18 at hRP
    omega
  have hDensity (W : Type) [Fintype W] (J : SimpleGraph W)
      (hE : J.edgeSet.ncard < G.edgeSet.ncard) (hn : ¬ J.Colorable 4)
      (hp : ∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) :
      18 * Fintype.card W ≤ 8 * J.edgeSet.ncard + 10 := by
    have h := hG.2 W J (Or.inl hE)
    by_contra! hBad
    exact h ⟨⟨hn, hp⟩, hBad⟩
  obtain ⟨T, hTno, hT⟩ := hWitness V G hDensity _ Y hYSmall hYno
  let U := R ∪ {a : V | ∃ ha : a ∉ R, Sum.inl ⟨a, ha⟩ ∈ T}
  let C := {i : Fin 4 | Sum.inr i ∈ T}
  have hC : C.Nonempty := by
    by_contra hn
    obtain ⟨ψ⟩ := hProper {a : V | a ∉ R} (by
      obtain ⟨a, ha⟩ := (Set.ncard_pos (s := R)).mp (by omega)
      intro h
      have hc : a ∈ ({a : V | a ∉ R} : Set V) := h.symm ▸ Set.mem_univ a
      exact hc ha)
    let f : T → Fin 4 := fun t => match t.val with
      | .inl a => ψ a
      | .inr i => 0
    apply hTno
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    rintro ⟨a | i, ha⟩ ⟨b | j, hb⟩ hab
    · exact ψ.valid (show (G.induce {a : V | a ∉ R}).Adj a b from hyOutside a b |>.mp hab)
    · exact (hn ⟨j, hb⟩).elim
    · exact (hn ⟨i, ha⟩).elim
    · exact (hn ⟨i, ha⟩).elim
  have hCpos : 0 < C.ncard := hC.ncard_pos
  have hC4 : C.ncard ≤ 4 := by
    simpa [Nat.card_eq_fintype_card] using C.ncard_le_card
  have hK : 18 ≤ 18 * (C.ncard : ℤ) - 8 * (C.ncard.choose 2 : ℤ) := by
    have h : C.ncard = 1 ∨ C.ncard = 2 ∨ C.ncard = 3 ∨ C.ncard = 4 := by omega
    rcases h with h | h | h | h
    · rw [h, show (1 : ℕ).choose 2 = 0 by decide]; decide
    · rw [h, show (2 : ℕ).choose 2 = 1 by decide]; decide
    · rw [h, show (3 : ℕ).choose 2 = 3 by decide]; decide
    · rw [h, show (4 : ℕ).choose 2 = 6 by decide]; decide
  obtain ⟨hCard, hEdge⟩ := hAccount V G R φ Y hyOutside hyCross hyClique T
  change U.ncard + C.ncard = R.ncard + T.ncard at hCard
  change (G.induce R).edgeSet.ncard + (Y.induce T).edgeSet.ncard ≤
    (G.induce U).edgeSet.ncard + C.ncard.choose 2 at hEdge
  refine ⟨U, Set.subset_union_left, ?_⟩
  change p U ≤ p R - 8
  dsimp only [p]
  omega

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
