import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1

private theorem min_degree (V : Type) [Fintype V] (G : SimpleGraph V)
    (hNo : ¬ G.Colorable 4) (hProper : ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4)
    (v : V) : 4 ≤ (G.neighborSet v).ncard := by
  classical
  by_contra! hDegree
  let S : Set V := {w | w ≠ v}
  have hProperS : ((⊤ : G.Subgraph).induce S) ≠ ⊤ := by
    intro h
    have hv : v ∈ ((⊤ : G.Subgraph).induce S).verts :=
      by rw [h, SimpleGraph.Subgraph.verts_top]; exact Set.mem_univ v
    exact hv rfl
  have hColor : (G.induce S).Colorable 4 := by
    rw [G.induce_eq_coe_induce_top]
    exact hProper _ hProperS
  obtain ⟨φ⟩ := hColor
  let color (w : V) : Fin 4 := if hw : w ≠ v then φ ⟨w, hw⟩ else 0
  let used := color '' G.neighborSet v
  have hUsed : used.ncard < 4 := (Set.ncard_image_le (f := color) (s := G.neighborSet v)).trans_lt hDegree
  have hCard : (Set.univ : Set (Fin 4)).ncard = 4 := by simp [Nat.card_eq_fintype_card]
  obtain ⟨c, _, hc⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show used.ncard < (Set.univ : Set (Fin 4)).ncard by omega)
  let f (w : V) := if w = v then c else color w
  apply hNo
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro a b hab
  by_cases ha : a = v
  · subst a
    have hb : b ≠ v := hab.ne.symm
    simpa only [f, if_pos rfl, if_neg hb] using fun he : c = color b =>
      hc ⟨b, hab, he.symm⟩
  · by_cases hb : b = v
    · subst b
      simpa only [f, if_neg ha, if_pos rfl] using fun he : color a = c =>
        hc ⟨a, hab.symm, he⟩
    · simpa only [f, if_neg ha, if_neg hb, color, dif_pos ha, dif_pos hb] using
        (φ.valid (show (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab))

/-- KY 2014, Claim 25. Adjacent degree-four vertices have distinct closed neighborhoods. -/
def H1 : Prop :=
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
  let closed (v : V) := insert v (G.neighborSet v)
  ∀ a b, G.Adj a b → deg a = 4 → deg b = 4 → closed a ≠ closed b

/-- KY 2014, Claim 19. Two degree-four vertices in a K4 have the same closed neighborhood. -/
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
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), smallest V G →
  let potential (R : Set V) : ℤ :=
    18 * (R.ncard : ℤ) - 8 * ((G.induce R).edgeSet.ncard : ℤ)
  (∀ R : Set V, R ≠ Set.univ → 2 ≤ R.ncard →
    24 ≤ potential R ∧ (potential R = 24 → G.IsClique R ∧ R.ncard = 4)) →
  let deg (v : V) := (G.neighborSet v).ncard
  let closed (v : V) := insert v (G.neighborSet v)
  ∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
    ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → deg a = 4 → deg b = 4 → closed a = closed b

/-- KY 2014, Claim 22 applied after Claim 25 has ruled out nontrivial clusters. -/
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
  let closed (v : V) := insert v (G.neighborSet v)
  (∀ a b, G.Adj a b → deg a = 4 → deg b = 4 → closed a ≠ closed b) →
  ∀ a b, G.Adj a b → deg a = 4 → deg b = 4 →
    ∃ Q : Finset V, G.IsClique Q ∧ Q.card = 4 ∧ a ∈ Q

theorem main : H1 → H2 → H3 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1.H3 := by
  classical
  intro hTwins hClique hAdjacent V _ G hG
  dsimp only
  intro hBound
  have hNone := hTwins V G hG hBound
  have hCritical : ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 :=
    hG.1.1
  refine ⟨min_degree V G hCritical.1 hCritical.2, ?_, ?_⟩
  · intro Q hQ hCard
    rw [Set.ncard_le_one_iff]
    intro a b ha hb
    by_contra hne
    exact hNone a b (hQ ha.1 hb.1 hne) ha.2 hb.2
      (hClique V G hG hBound Q hQ hCard a ha.1 b hb.1 hne ha.2 hb.2)
  · intro a b hab ha hb v hv
    rcases hv with hv | hv
    · change v = a at hv
      subst v
      exact hAdjacent V G hG hBound hNone a b hab ha hb
    · have : v = b := hv
      subst v
      exact hAdjacent V G hG hBound hNone b a hab.symm hb ha

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H3_R1
