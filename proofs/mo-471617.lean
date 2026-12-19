import OMAStatements.S_mo_471617

open OMA.S_mo_471617

theorem OMA.solution : type_of% @OMA.S_mo_471617.main := by
  intro U T
  classical
  have nodeElm (a : U) (ha : isNode T.edge a) : isElm T.mem a := by
    obtain ⟨b, x, hx⟩ := ha
    have hAtom : isAtom T.mem a := by
      rcases hx with hx | hx
      · exact (T.simplicity x a b hx).2.1
      · exact (T.simplicity x b a hx).2.2
    obtain ⟨z, hz⟩ := T.elements a
    exact ((hAtom z).mp hz).2 ▸ ((hAtom z).mp hz).1
  by_cases hn : ∃ a : U, isNode T.edge a
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨G, hG⟩ := T.comprehension (isNode T.edge) ⟨a, nodeElm a ha, ha⟩
    have noedge (x : U) (hx : T.mem x G) : ¬ isEdge T.edge x :=
      T.dichotomy x ((hG x).mp hx).2
    have hg : isGraph T.mem T.edge G := by
      intro x u v hx he
      exact (noedge x hx ⟨u, v, he⟩).elim
    have hs : isSimple T.mem T.edge G := by
      refine ⟨hg, ?_⟩
      intro u v e f he hf hx hy
      rcases hx with hx | hx
      · exact (noedge e he ⟨u, v, hx⟩).elim
      · exact (noedge e he ⟨v, u, hx⟩).elim
    have hc : isContinuous T.mem T.edge G := by
      refine ⟨hg, ?_⟩
      rintro ⟨X, Y, hne, hsep, hu⟩
      obtain ⟨p, hp⟩ := T.elements X
      obtain ⟨q, hq⟩ := T.elements Y
      have hpn := ((hG p).mp ((hu p).mpr (Or.inl hp))).2
      have hqn := ((hG q).mp ((hu q).mpr (Or.inr hq))).2
      obtain ⟨x, y, hx, hy⟩ := T.edges_total p q hpn hqn
      exact hsep.2.2 ⟨x, p, q, hx, Or.inl ⟨hp, hq⟩⟩
    obtain ⟨b, hb, hbG⟩ := T.nodes_exhaust G ⟨hs, hc⟩
    exact hbG ((hG b).mpr ⟨nodeElm b hb, hb⟩)
  · obtain ⟨u⟩ := T.nonempty
    obtain ⟨a, ha⟩ := T.elements u
    have hae : isElm T.mem a := ⟨u, ha⟩
    obtain ⟨G, hG⟩ := T.comprehension (fun y => y = a) ⟨a, hae, rfl⟩
    have noedge (x p q : U) : ¬ T.edge x p q :=
      fun h => hn ⟨p, q, x, Or.inl h⟩
    have hg : isGraph T.mem T.edge G := by
      intro x p q hx he
      exact (noedge x p q he).elim
    have hs : isSimple T.mem T.edge G := by
      refine ⟨hg, ?_⟩
      intro p q e f he hf hx hy
      rcases hx with hx | hx
      · exact (noedge e p q hx).elim
      · exact (noedge e q p hx).elim
    have hc : isContinuous T.mem T.edge G := by
      refine ⟨hg, ?_⟩
      rintro ⟨X, Y, hne, hsep, hu⟩
      have subX (z : U) (hz : T.mem z X) : z = a :=
        ((hG z).mp ((hu z).mpr (Or.inl hz))).2
      have subY (z : U) (hz : T.mem z Y) : z = a :=
        ((hG z).mp ((hu z).mpr (Or.inr hz))).2
      obtain ⟨p, hp⟩ := T.elements X
      obtain ⟨q, hq⟩ := T.elements Y
      have hpa := subX p hp
      have hqa := subY q hq
      apply hne
      apply T.extensionality
      intro z
      constructor
      · intro hz
        have hza := subX z hz
        exact hza.symm ▸ (hqa ▸ hq)
      · intro hz
        have hza := subY z hz
        exact hza.symm ▸ (hpa ▸ hp)
    obtain ⟨b, hb, _⟩ := T.nodes_exhaust G ⟨hs, hc⟩
    exact hn ⟨b, hb⟩
