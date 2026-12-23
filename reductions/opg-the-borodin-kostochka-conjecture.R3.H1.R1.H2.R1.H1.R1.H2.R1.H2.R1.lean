import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem proper_induce_colorable {V : Type} (G : SimpleGraph V)
    (hProper : ∀ (T : G.Subgraph), T ≠ ⊤ → T.coe.Colorable 4)
    (S : Set V) (hS : S ≠ Set.univ) : (G.induce S).Colorable 4 := by
  rw [G.induce_eq_coe_induce_top]
  apply hProper
  intro h
  exact hS (by simpa only [SimpleGraph.Subgraph.induce_verts, SimpleGraph.Subgraph.verts_top] using
    (congrArg SimpleGraph.Subgraph.verts h))

private theorem boundary_pair {V : Type} [Finite V] (G : SimpleGraph V)
    (hNo : ¬ G.Colorable 4) (hProper : ∀ (T : G.Subgraph), T ≠ ⊤ → T.coe.Colorable 4)
    (R : Set V) (hR : R ≠ Set.univ) (hR2 : 2 ≤ R.ncard) :
    ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧
      (∃ u ∉ R, G.Adj a u) ∧ (∃ w ∉ R, G.Adj b w) := by
  classical
  by_contra! h
  obtain ⟨a, ha⟩ : R.Nonempty := (Set.ncard_pos).mp (by omega)
  let B : Set V := {x | x ∈ R ∧ ∃ y ∉ R, G.Adj x y}
  have hB : B.Subsingleton := by
    intro a ha b hb
    by_contra hab
    obtain ⟨w, hw, hbw⟩ := hb.2
    exact h a ha.1 b hb.1 hab ha.2 w hw hbw
  let x := if hb : B.Nonempty then hb.choose else a
  have hx : x ∈ R := by
    by_cases hb : B.Nonempty
    · simpa [x, hb] using (show hb.choose ∈ B from hb.choose_spec).1
    · simp [x, hb, ha]
  have hOnly (z : V) (hz : z ∈ B) : z = x := by
    have hb : B.Nonempty := ⟨z, hz⟩
    simpa [x, hb] using hB hz hb.choose_spec
  let S := insert x Rᶜ
  have hS : S ≠ Set.univ := by
    intro hs
    have hSub : R ⊆ ({x} : Set V) := by
      intro z hz
      have hmem : z ∈ S := hs.symm ▸ Set.mem_univ z
      exact hmem.elim id (fun hn => (hn hz).elim)
    have hOne := Set.ncard_le_ncard hSub
    rw [Set.ncard_singleton] at hOne
    omega
  obtain ⟨φ⟩ := proper_induce_colorable G hProper R hR
  obtain ⟨ψ⟩ := proper_induce_colorable G hProper S hS
  have hxS : x ∈ S := Set.mem_insert x _
  let perm := Equiv.swap (ψ ⟨x, hxS⟩) (φ ⟨x, hx⟩)
  have hPerm : perm (ψ ⟨x, hxS⟩) = φ ⟨x, hx⟩ := Equiv.swap_apply_left _ _
  let color (z : V) : Fin 4 :=
    if hz : z ∈ R then φ ⟨z, hz⟩ else perm (ψ ⟨z, Or.inr hz⟩)
  have hSide (u v : V) (hu : u ∈ R) (hv : v ∉ R) (hAdj : G.Adj u v) :
      color u ≠ color v := by
    have heq := hOnly u ⟨hu, v, hv, hAdj⟩
    subst u
    have hAdj' : (G.induce S).Adj ⟨x, hxS⟩ ⟨v, Or.inr hv⟩ := hAdj
    simpa only [color, dif_pos hu, dif_neg hv, ← hPerm] using
      fun hEq => ψ.valid hAdj' (perm.injective hEq)
  apply hNo
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro u v huv
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
  · simpa only [color, dif_pos hu, dif_pos hv] using
      φ.valid (show (G.induce R).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
  · exact hSide u v hu hv huv
  · exact (hSide v u hv hu huv.symm).symm
  · simpa only [color, dif_neg hu, dif_neg hv] using
      fun hEq => ψ.valid
        (show (G.induce S).Adj ⟨u, Or.inr hu⟩ ⟨v, Or.inr hv⟩ from huv) (perm.injective hEq)

/-- The lifting inequality before adding an auxiliary edge (KY 2014, Claim 16). -/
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
    potential R ≤ 18 →
    ∃ U : Set V, R ⊆ U ∧ potential U ≤ potential R - 8

/-- The refined lifting inequality with one auxiliary edge (KY 2014, Claim 18). -/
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
    18 < potential R → potential R ≤ 24 →
    (∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧
      ∀ f : V → Fin 4, f a ≠ f b → ∀ i, ∃ x ∈ R, ∃ y ∉ R, G.Adj x y ∧ f x ≠ i) →
    ∃ U : Set V, potential U ≤ 10 ∧ 2 ≤ U.ncard ∨
      R ⊆ U ∧ U ≠ Set.univ ∧ potential U ≤ potential R - 8

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro hLift hRefined hReplace V _ G hG
  dsimp only
  intro R hR hR5 hMin
  let p (U : Set V) : ℤ := 18 * (U.ncard : ℤ) - 8 * ((G.induce U).edgeSet.ncard : ℤ)
  change 24 < p R
  have hWhole : 10 < p Set.univ := by
    have hSparse : 8 * G.edgeSet.ncard + 10 < 18 * Fintype.card V := hG.1.2
    have hEdges : (G.induce (Set.univ : Set V)).edgeSet.ncard = G.edgeSet.ncard :=
      by simpa only [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset] using
        (G.induceUnivIso).card_edgeFinset_eq
    simp only [p, Set.ncard_univ, Nat.card_eq_fintype_card, hEdges]
    omega
  by_contra! hBad
  by_cases hLow : p R ≤ 18
  · obtain ⟨U, hRU, hUp⟩ := hLift hReplace V G hG R hR hR5 hMin hLow
    by_cases hU : U = Set.univ
    · subst U
      change p Set.univ ≤ p R - 8 at hUp
      omega
    · have hcard := Set.ncard_le_ncard hRU
      have hLe : p R ≤ p U := hMin U hU (by omega)
      change p U ≤ p R - 8 at hUp
      omega
  · have hR2 : 2 ≤ R.ncard := by omega
    have hCrit : ¬ G.Colorable 4 ∧ ∀ T : G.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 := hG.1.1
    obtain ⟨a, ha, b, hb, hab, ⟨u, hu, hau⟩, ⟨w, hw, hbw⟩⟩ :=
      boundary_pair G hCrit.1 hCrit.2 R hR hR2
    have hAux : ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧
        ∀ f : V → Fin 4, f a ≠ f b → ∀ i, ∃ x ∈ R, ∃ y ∉ R, G.Adj x y ∧ f x ≠ i := by
      refine ⟨a, ha, b, hb, hab, fun f hNe i => ?_⟩
      by_cases hi : f a = i
      · exact ⟨b, hb, w, hw, hbw, fun hbi => hNe (hi.trans hbi.symm)⟩
      · exact ⟨a, ha, u, hu, hau, hi⟩
    obtain ⟨U, hU | ⟨hRU, hU, hUp⟩⟩ :=
      hRefined hReplace V G hG R hR hR5 hMin (show 18 < p R by omega) hBad hAux
    · by_cases hFull : U = Set.univ
      · subst U
        have hLe : p Set.univ ≤ 10 := hU.1
        omega
      · have hLe : p R ≤ p U := hMin U hFull hU.2
        have hU' : p U ≤ 10 := hU.1
        omega
    · have hcard := Set.ncard_le_ncard hRU
      have hLe : p R ≤ p U := hMin U hU (by omega)
      change p U ≤ p R - 8 at hUp
      omega

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
