import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1

/-! The walk construction follows c4_walk in the imported reduction on main.
   SPDX-License-Identifier: Apache-2.0 -/

open SimpleGraph

namespace PentagonCover

variable {V : Type} {G : SimpleGraph V}

private structure Pent (G : SimpleGraph V) (a b c d e : V) : Prop where
  ab : G.Adj a b
  bc : G.Adj b c
  cd : G.Adj c d
  de : G.Adj d e
  ea : G.Adj e a

private theorem Pent.rotate {a b c d e : V} (p : Pent G a b c d e) :
    Pent G b c d e a := ⟨p.bc, p.cd, p.de, p.ea, p.ab⟩

private theorem Pent.flip {a b c d e : V} (p : Pent G a b c d e) :
    Pent G a e d c b := ⟨p.ea.symm, p.de.symm, p.cd.symm, p.bc.symm, p.ab.symm⟩

private abbrev TriangleFree (G : SimpleGraph V) :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a

private abbrev SquareFree (G : SimpleGraph V) :=
  ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y

private abbrev HasEight (G : SimpleGraph V) :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8

private theorem compatible (ht : TriangleFree G) (hs : SquareFree G) (hn : ¬ HasEight G)
    {a b c d e x y z : V} (p : Pent G a b c d e) (q : Pent G a b x y z) :
    c = x ∨ e = z := by
  by_contra! h
  obtain ⟨ab, bc, cd, de, ea⟩ := p
  obtain ⟨_, bx, xy, yz, za⟩ := q
  apply hn
  refine ⟨a, .cons ea.symm (.cons de.symm (.cons cd.symm (.cons bc.symm
    (.cons bx (.cons xy (.cons yz (.cons za .nil))))))), ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    simp [Walk.cons_isPath_iff]
    repeat' constructor
    all_goals intro eq; subst_vars; grind only [→ SimpleGraph.Adj.symm, → SimpleGraph.Adj.ne]
  · simp

private structure Spoke (G : SimpleGraph V) (a b e u : V) : Prop where
  edge : G.Adj a u
  neLeft : u ≠ b
  neRight : u ≠ e
  allNeighbors : ∀ v, G.Adj a v → v = b ∨ v = e ∨ v = u

private theorem Spoke.flip {a b e u : V} (s : Spoke G a b e u) : Spoke G a e b u :=
  ⟨s.edge, s.neRight, s.neLeft, fun v h ↦ by rcases s.allNeighbors v h with h | h | h <;> tauto⟩

private theorem chooseSpoke [Fintype V] [DecidableRel G.Adj] (deg : ∀ v, G.degree v = 3)
    (ht : TriangleFree G) {a b c d e : V} (p : Pent G a b c d e) :
    ∃ u, Spoke G a b e u := by
  classical
  have hbe : b ≠ e := by
    rintro rfl
    exact ht _ _ _ p.bc p.cd p.de
  have card : (G.neighborFinset a).card = 3 := deg a
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp card
  have mem (v : V) : G.Adj a v ↔ v = x ∨ v = y ∨ v = z := by
    rw [← G.mem_neighborFinset, hset]
    simp
  have hb := (mem b).mp p.ab
  have he := (mem e).mp p.ea.symm
  rcases hb with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl
  all_goals first
    | contradiction
    | exact ⟨_, ⟨(mem _).mpr (Or.inr (Or.inr rfl)), by grind, by grind, by grind⟩⟩
    | exact ⟨_, ⟨(mem _).mpr (Or.inr (Or.inl rfl)), by grind, by grind, by grind⟩⟩
    | exact ⟨_, ⟨(mem _).mpr (Or.inl rfl), by grind, by grind, by grind⟩⟩

private abbrev Compatible (G : SimpleGraph V) :=
  ∀ {a b c d e x y z}, Pent G a b c d e → Pent G a b x y z → c = x ∨ e = z

private theorem followTurn (ht : TriangleFree G) (hs : SquareFree G) (agree : Compatible G)
    {a b c d e u w x y : V} (p : Pent G a b c d e) (su : Spoke G a b e u)
    (sw : Spoke G c d b w) (q : Pent G a b x y u) : G.Adj u w := by
  have hx := (agree p q).resolve_right su.neRight.symm
  subst x
  rcases sw.allNeighbors y q.cd with hy | hy | hy
  · subst y
    rcases hs _ _ _ _ p.ea su.edge q.de.symm p.de with h | h
    · subst e
      exact (su.neRight rfl).elim
    · subst d
      exact (ht _ _ _ p.ab p.bc p.cd).elim
  · subst y
    exact (ht _ _ _ p.ab q.de su.edge.symm).elim
  · exact hy ▸ q.de.symm

private abbrev Covered (G : SimpleGraph V) :=
  ∀ a b, G.Adj a b → ∃ c d e, Pent G a b c d e

private theorem spokeChoice (ht : TriangleFree G) (hs : SquareFree G) (agree : Compatible G)
    (cover : Covered G) {a b c d e u w t : V} (p : Pent G a b c d e)
    (su : Spoke G a b e u) (sw : Spoke G c d b w) (st : Spoke G d e c t) :
    G.Adj u w ∨ G.Adj u t := by
  obtain ⟨x, y, z, q⟩ := cover a u su.edge
  rcases su.allNeighbors z q.ea.symm with hz | hz | hz
  · subst z
    exact Or.inl (followTurn ht hs agree p su sw q.flip)
  · subst z
    exact Or.inr (followTurn ht hs agree p.flip su.flip st.flip q.flip)
  · subst z
    exact (ht _ _ _ q.bc q.cd q.de).elim

private theorem incompatibleChords (agree : Compatible G) {a b c d e u v w t : V}
    (p : Pent G a b c d e) (su : G.Adj a u) (sv : Spoke G b c a v)
    (sw : Spoke G c d b w) (st : G.Adj d t) (uw : G.Adj u w) (vt : G.Adj v t) : False := by
  have left : Pent G b c w u a := ⟨p.bc, sw.edge, uw.symm, su.symm, p.ab⟩
  have right : Pent G b c d t v := ⟨p.bc, p.cd, st, vt.symm, sv.edge.symm⟩
  exact (agree left right).elim sw.neLeft sv.neRight.symm

end PentagonCover

open PentagonCover in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro V G _ _ hV deg ht hs hc
  suffices h : HasEight G by
    obtain ⟨v, c, cyc, len⟩ := h
    exact ⟨3, v, c, by decide, cyc, len⟩
  by_contra hn
  have agree : Compatible G := fun p q ↦ compatible ht hs hn p q
  have cover : Covered G := by
    intro a b ab
    obtain ⟨c, d, e, bc, cd, de, ea⟩ := hc a b ab
    exact ⟨c, d, e, ⟨ab, bc, cd, de, ea⟩⟩
  obtain ⟨a⟩ := hV
  obtain ⟨b, ab⟩ := (G.degree_pos_iff_exists_adj a).mp (by rw [deg]; decide)
  obtain ⟨c, d, e, p⟩ := cover a b ab
  obtain ⟨u, su⟩ := chooseSpoke deg ht p
  obtain ⟨v, sv⟩ := chooseSpoke deg ht p.rotate
  obtain ⟨w, sw⟩ := chooseSpoke deg ht p.rotate.rotate
  obtain ⟨t, st⟩ := chooseSpoke deg ht p.rotate.rotate.rotate
  obtain ⟨r, sr⟩ := chooseSpoke deg ht p.rotate.rotate.rotate.rotate
  have ha := spokeChoice ht hs agree cover p su sw st
  have hb := spokeChoice ht hs agree cover p.rotate sv st sr
  have hc' := spokeChoice ht hs agree cover p.rotate.rotate sw sr su
  have hd := spokeChoice ht hs agree cover p.rotate.rotate.rotate st su sv
  have he := spokeChoice ht hs agree cover p.rotate.rotate.rotate.rotate sr sv sw
  have n₀ := incompatibleChords agree p su.edge sv sw st.edge
  have n₁ := incompatibleChords agree p.rotate sv.edge sw st sr.edge
  have n₂ := incompatibleChords agree p.rotate.rotate sw.edge st sr su.edge
  have n₃ := incompatibleChords agree p.rotate.rotate.rotate st.edge sr su sv.edge
  have n₄ := incompatibleChords agree p.rotate.rotate.rotate.rotate sr.edge su sv sw.edge
  clear agree cover hc hn ht hs
  grind only [→ SimpleGraph.Adj.symm]
