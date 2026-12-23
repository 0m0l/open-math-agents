import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1

open scoped Classical

private theorem exists_smallest :
  let critical (V : Type) (G : SimpleGraph V) :=
    ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4
  let bad (V : Type) [Fintype V] (G : SimpleGraph V) :=
    critical V G ∧ 8 * G.edgeSet.ncard + 10 < 18 * Fintype.card V
  let twins (V : Type) (G : SimpleGraph V) :=
    {p : V × V | G.Adj p.1 p.2 ∧
      insert p.1 (G.neighborSet p.1) = insert p.2 (G.neighborSet p.2)}.ncard
  let smallest (V : Type) [Fintype V] (G : SimpleGraph V) :=
    bad V G ∧ ∀ (W : Type) [Fintype W] (J : SimpleGraph W),
      (J.edgeSet.ncard < G.edgeSet.ncard ∨
        J.edgeSet.ncard = G.edgeSet.ncard ∧
          (Fintype.card W < Fintype.card V ∨
            Fintype.card W = Fintype.card V ∧ twins V G < twins W J)) → ¬ bad W J
  (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), bad V G) →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), smallest V G := by
  intro critical bad twins smallest h
  classical
  let possibleEdges (e : ℕ) :=
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), bad V G ∧ G.edgeSet.ncard = e
  have he : ∃ e, possibleEdges e := by
    obtain ⟨V, _, G, hG⟩ := h
    exact ⟨_, V, ‹Fintype V›, G, hG, rfl⟩
  let e := Nat.find he
  let possibleOrder (n : ℕ) :=
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      bad V G ∧ G.edgeSet.ncard = e ∧ Fintype.card V = n
  have hn : ∃ n, possibleOrder n := by
    obtain ⟨V, _, G, hG, heG⟩ := Nat.find_spec he
    exact ⟨_, V, ‹Fintype V›, G, hG, heG, rfl⟩
  let n := Nat.find hn
  let possibleDeficit (c : ℕ) :=
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      bad V G ∧ G.edgeSet.ncard = e ∧ Fintype.card V = n ∧ n * n - twins V G = c
  have hc : ∃ c, possibleDeficit c := by
    obtain ⟨V, _, G, hG, heG, hnG⟩ := Nat.find_spec hn
    exact ⟨_, V, ‹Fintype V›, G, hG, heG, hnG, rfl⟩
  obtain ⟨V, _, G, hG, heG, hnG, hcG⟩ := Nat.find_spec hc
  refine ⟨V, ‹Fintype V›, G, hG, ?_⟩
  intro W _ J hsmall hJ
  rcases hsmall with hj | ⟨hj, hjn | ⟨hjn, hjc⟩⟩
  · have hmin := Nat.find_min' he (show possibleEdges J.edgeSet.ncard from
      ⟨W, ‹Fintype W›, J, hJ, rfl⟩)
    change e ≤ J.edgeSet.ncard at hmin
    omega
  · have hmin := Nat.find_min' hn (show possibleOrder (Fintype.card W) from
      ⟨W, ‹Fintype W›, J, hJ, hj.trans heG, rfl⟩)
    change n ≤ Fintype.card W at hmin
    omega
  · have hmin := Nat.find_min' hc (show possibleDeficit (n * n - twins W J) from
      ⟨W, ‹Fintype W›, J, hJ, hj.trans heG, hjn.trans hnG, rfl⟩)
    have hbound : twins W J ≤ n * n := by
      dsimp [twins]
      exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, hjn, hnG])
    omega

/-- KY 2014, Claim 15. A coloring of the replacement extends to the original graph. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (R : Set V) (φ : (G.induce R).Coloring (Fin 4))
    (Y : SimpleGraph ({a : V // a ∉ R} ⊕ Fin 4)),
    (∀ a b, Y.Adj (.inl a) (.inl b) ↔ G.Adj a b) →
    (∀ a i, Y.Adj (.inl a) (.inr i) ↔ ∃ v : R, G.Adj a v ∧ φ v = i) →
    (∀ i j, Y.Adj (.inr i) (.inr j) ↔ i ≠ j) → Y.Colorable 4 → G.Colorable 4

/-- KY 2014, Claims 16 and 18. Equality at potential 24 is possible only for K4. -/
def H2 : Prop :=
  let critical (V : Type) (G : SimpleGraph V) :=
    ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4
  let bad (V : Type) [Fintype V] (G : SimpleGraph V) :=
    critical V G ∧ 8 * G.edgeSet.ncard + 10 < 18 * Fintype.card V
  let twins (V : Type) (G : SimpleGraph V) :=
    {p : V × V | G.Adj p.1 p.2 ∧
      insert p.1 (G.neighborSet p.1) = insert p.2 (G.neighborSet p.2)}.ncard
  let smallest (V : Type) [Fintype V] (G : SimpleGraph V) :=
    bad V G ∧ ∀ (W : Type) [Fintype W] (J : SimpleGraph W),
      (J.edgeSet.ncard < G.edgeSet.ncard ∨
        J.edgeSet.ncard = G.edgeSet.ncard ∧
          (Fintype.card W < Fintype.card V ∨
            Fintype.card W = Fintype.card V ∧ twins V G < twins W J)) → ¬ bad W J
  (∀ (V : Type) (G : SimpleGraph V) (R : Set V) (φ : (G.induce R).Coloring (Fin 4))
    (Y : SimpleGraph ({a : V // a ∉ R} ⊕ Fin 4)),
    (∀ a b, Y.Adj (.inl a) (.inl b) ↔ G.Adj a b) →
    (∀ a i, Y.Adj (.inl a) (.inr i) ↔ ∃ v : R, G.Adj a v ∧ φ v = i) →
    (∀ i j, Y.Adj (.inr i) (.inr j) ↔ i ≠ j) → Y.Colorable 4 → G.Colorable 4) →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), smallest V G →
  let potential (R : Set V) : ℤ :=
    18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ)
  ∀ R : Set V, R ≠ Set.univ → 2 ≤ R.ncard →
    24 ≤ potential R ∧ (potential R = 24 → G.IsClique R ∧ R.ncard = 4)

/-- KY 2014, Claims 19 and 22 and Claims 25–26. -/
def H3 : Prop :=
  let critical (V : Type) (G : SimpleGraph V) :=
    ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4
  let bad (V : Type) [Fintype V] (G : SimpleGraph V) :=
    critical V G ∧ 8 * G.edgeSet.ncard + 10 < 18 * Fintype.card V
  let twins (V : Type) (G : SimpleGraph V) :=
    {p : V × V | G.Adj p.1 p.2 ∧
      insert p.1 (G.neighborSet p.1) = insert p.2 (G.neighborSet p.2)}.ncard
  let smallest (V : Type) [Fintype V] (G : SimpleGraph V) :=
    bad V G ∧ ∀ (W : Type) [Fintype W] (J : SimpleGraph W),
      (J.edgeSet.ncard < G.edgeSet.ncard ∨
        J.edgeSet.ncard = G.edgeSet.ncard ∧
          (Fintype.card W < Fintype.card V ∨
            Fintype.card W = Fintype.card V ∧ twins V G < twins W J)) → ¬ bad W J
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), smallest V G →
  let potential (R : Set V) : ℤ :=
    18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ)
  (∀ R : Set V, R ≠ Set.univ → 2 ≤ R.ncard →
    24 ≤ potential R ∧ (potential R = 24 → G.IsClique R ∧ R.ncard = 4)) →
  let deg (v : V) := (G.neighborSet v).ncard
  let inK4 (v : V) := ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ v ∈ Q
  (∀ v, 4 ≤ deg v) ∧
    (∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ({v ∈ Q | deg v = 4} : Set V).ncard ≤ 1) ∧
    (∀ a b, G.Adj a b → deg a = 4 → deg b = 4 →
      ∀ v ∈ ({a, b} : Set V), inK4 v)

/-- KY 2014, Claims 28–30. The cross-edge estimate supplies the charge on the exceptional set. -/
def H4 : Prop :=
  let critical (V : Type) (G : SimpleGraph V) :=
    ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), critical V G →
  let deg (v : V) := (G.neighborSet v).ncard
  let inK4 (v : V) := ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ v ∈ Q
  ((∀ v, 4 ≤ deg v) ∧
    (∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ({v ∈ Q | deg v = 4} : Set V).ncard ≤ 1) ∧
    (∀ a b, G.Adj a b → deg a = 4 → deg b = 4 →
      ∀ v ∈ ({a, b} : Set V), inK4 v)) →
  18 * Fintype.card V ≤ 8 * G.edgeSet.ncard

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1.H1 := by
  intro hReplace hPotential hStructure hAverage V _ G hNo hProper
  by_contra! hSparse
  obtain ⟨W, _, J, hJ⟩ := exists_smallest ⟨V, ‹Fintype V›, G, ⟨hNo, hProper⟩, hSparse⟩
  have hDense := hAverage W J hJ.1.1 (hStructure W J hJ (hPotential hReplace W J hJ))
  have hSparse' := hJ.1.2
  omega

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1
