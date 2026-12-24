import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1

/-- The potential calculation for sets of order two through four. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  let potential (R : Set V) : ℤ :=
    18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ)
  ∀ R : Set V, 2 ≤ R.ncard → R.ncard ≤ 4 →
    24 ≤ potential R ∧ (potential R = 24 → G.IsClique R ∧ R.ncard = 4)

/-- KY 2014, Claims 16 and 18: exclude a large minimizer of potential at most 24. -/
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

  ∀ R : Set V, R ≠ Set.univ → 5 ≤ R.ncard →
    (∀ U : Set V, U ≠ Set.univ → 2 ≤ U.ncard → potential R ≤ potential U) →
    24 < potential R

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro hSmall hLarge hReplace V _ G hG
  dsimp only
  intro R hR hR2
  by_cases hR4 : R.ncard ≤ 4
  · exact hSmall V G R hR2 hR4
  let p (U : Set V) : ℤ := 18 * (U.ncard : ℤ) - 8 * ((G.induce U).edgeSet.ncard : ℤ)
  change 24 ≤ p R ∧ (p R = 24 → G.IsClique R ∧ R.ncard = 4)
  suffices hR' : 24 < p R from ⟨hR'.le, fun h => by omega⟩
  by_contra! hBad
  let large := Finset.univ.filter (fun U : Set V => U ≠ Set.univ ∧ 5 ≤ U.ncard)
  have hRlarge : R ∈ large := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR, by omega⟩
  obtain ⟨M, hM, hMin⟩ := Finset.exists_min_image large p ⟨R, hRlarge⟩
  have hMprop := (Finset.mem_filter.mp hM).2
  have hMle : p M ≤ 24 := (hMin R hRlarge).trans hBad
  have hAll (U : Set V) (hU : U ≠ Set.univ) (hU2 : 2 ≤ U.ncard) : p M ≤ p U := by
    by_cases hU4 : U.ncard ≤ 4
    · exact hMle.trans (hSmall V G U hU2 hU4).1
    · exact hMin U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, by omega⟩)
  have hGt : 24 < p M := hLarge hReplace V G hG M hMprop.1 hMprop.2 hAll
  omega

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1
