import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3
import Mathlib

/-!
# Order bounds for the bipartite cubic girth-10 step

The graph is cubic and bipartite, with no 4-cycle, 6-cycle, or 8-cycle, so the
ball of radius 4 about any vertex is a tree and the graph has at least 46
vertices. The cycle of length `2 ^ k` stays open, split by whether a 10-cycle
is present.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: 3fe5acf7-3744-4721-a01e-7201f2b7a045
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R1

open SimpleGraph Finset

/-- The same graph, containing a 10-cycle, on at least 46 vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (s : V → Bool),
    (∀ {a b}, G.Adj a b → s a ≠ s b) →
    (∀ x, (G.neighborSet x).ncard = 3) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    cycleGraph 10 ⊑ G →
    46 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- The same graph with no 10-cycle, still on at least 46 vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (s : V → Bool),
    (∀ {a b}, G.Adj a b → s a ≠ s b) →
    (∀ x, (G.neighborSet x).ncard = 3) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    ¬ cycleGraph 10 ⊑ G →
    46 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

theorem cycle_of_ring {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : cycleGraph l.length ⊑ G := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  refine ⟨⟨⟨l.get, ?_⟩, distinct.injective_get⟩⟩
  intro i j adj
  have diff : i - j = 1 ∨ j - i = 1 := by
    simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next j).symm
  · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next i

theorem square_of_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : cycleGraph 4 ⊑ G := by
  exact cycle_of_ring G [a, b, c, d] (by simp)
    (by simp [ab.ne, ac, da.ne.symm, bc.ne, bd, cd.ne])
    (by simp [ab, bc, cd]) (by simpa using da)

lemma ncard_eq {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v :=
  Set.ncard_eq_toFinset_card' (G.neighborSet v)

variable {V : Type} [Fintype V] (G : SimpleGraph V) (s : V → Bool)
variable (hbip : ∀ {a b}, G.Adj a b → s a ≠ s b)

lemma color_eq_two {a b c : V} (hbip : ∀ {a b}, G.Adj a b → s a ≠ s b)
    (hab : G.Adj a b) (hbc : G.Adj b c) : s a = s c := by
  have h1 := hbip hab
  have h2 := hbip hbc
  cases ha : s a <;> cases hb : s b <;> cases hc : s c <;> simp_all

lemma not_adj_same {a b : V} (hbip : ∀ {a b}, G.Adj a b → s a ≠ s b)
    (h : s a = s b) : ¬ G.Adj a b := by
  intro hab
  exact hbip hab h

lemma bool_eq_of_ne {a b c : Bool} (ha : a ≠ c) (hb : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

lemma forbid_square (h4 : ¬ cycleGraph 4 ⊑ G) {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : False :=
  h4 (square_of_four ab bc cd da ac bd)

lemma forbid_list (n : ℕ) (hn : n = 6 ∨ n = 8 ∨ n = 10) (hc : ¬ cycleGraph n ⊑ G)
    (l : List V) (hlen : l.length = n) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) : False := by
  have hlarge : 3 ≤ l.length := by omega
  have hembed := cycle_of_ring G l hlarge distinct path close
  rw [hlen] at hembed
  exact hc hembed

/-- Cubic bipartite graph with no 4-cycle, 6-cycle, or 8-cycle. -/
lemma card_ge_46 [Nonempty V] [DecidableRel G.Adj]
    (s : V → Bool) (hbip : ∀ {a b}, G.Adj a b → s a ≠ s b)
    (hdeg : ∀ x, G.degree x = 3)
    (h4 : ¬ cycleGraph 4 ⊑ G) (h6 : ¬ cycleGraph 6 ⊑ G) (h8 : ¬ cycleGraph 8 ⊑ G) :
    46 ≤ Fintype.card V := by
  classical
  obtain ⟨v0⟩ := (inferInstance : Nonempty V)
  let N1 := G.neighborFinset v0
  have hN1 : N1.card = 3 := by rw [card_neighborFinset_eq_degree, hdeg v0]
  have hv0N : v0 ∉ N1 := notMem_neighborFinset_self G v0
  have hN1color : ∀ a ∈ N1, s a ≠ s v0 := by
    intro a ha
    exact hbip (((G.mem_neighborFinset v0 a).mp ha).symm)
  have hindep : ∀ a ∈ N1, ∀ b ∈ N1, a ≠ b → ¬ G.Adj a b := by
    intro a ha b hb _hneab hab
    exact not_adj_same G s hbip (bool_eq_of_ne (hN1color a ha) (hN1color b hb)) hab
  let B := insert v0 N1
  have hB : B.card = 4 := by rw [card_insert_of_notMem hv0N, hN1]
  let E : V → Finset V := fun u => G.neighborFinset u \ B
  have hE : ∀ u ∈ N1, (E u).card = 2 := by
    intro u hu
    have hv0u : G.Adj v0 u := (G.mem_neighborFinset v0 u).mp hu
    have honly : G.neighborFinset u ∩ B = {v0} := by
      ext w
      constructor
      · intro hw
        have ⟨hwN, hwB⟩ := mem_inter.mp hw
        have huw := (G.mem_neighborFinset u w).mp hwN
        rcases mem_insert.mp hwB with rfl | hwN1
        · exact mem_singleton_self _
        · exact absurd huw (hindep u hu w hwN1 (G.ne_of_adj huw))
      · intro hw
        rw [mem_singleton.mp hw]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset u v0).mpr hv0u.symm, mem_insert_self _ _⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset u) B
    dsimp [E]
    rw [honly, card_singleton, card_neighborFinset_eq_degree, hdeg u] at hadd
    omega
  have hdisj : (N1 : Set V).PairwiseDisjoint E := by
    intro u1 hu1 u2 hu2 hne12
    change Disjoint (E u1) (E u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := mem_sdiff.mp hw1
    have h2 := mem_sdiff.mp hw2
    have hu1w := (G.mem_neighborFinset u1 w).mp h1.1
    have hu2w := (G.mem_neighborFinset u2 w).mp h2.1
    have hv1 := (G.mem_neighborFinset v0 u1).mp hu1
    have hv2 := (G.mem_neighborFinset v0 u2).mp hu2
    exact forbid_square G h4 hv1 hu1w hu2w.symm hv2.symm
      (fun h => h1.2 (by rw [← h]; exact mem_insert_self _ _)) hne12
  let Out := N1.biUnion E
  have hdisjB : Disjoint B Out := by
    rw [Finset.disjoint_left]
    intro w hwB hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwB
  have hOut : Out.card = 6 := by
    rw [card_biUnion hdisj]
    have hsum : ∑ u ∈ N1, (E u).card = ∑ _u ∈ N1, 2 :=
      sum_congr rfl fun u hu => hE u hu
    rw [hsum, sum_const, smul_eq_mul, hN1]
  let R2 := B ∪ Out
  have hR2 : R2.card = 10 := by rw [card_union_of_disjoint hdisjB, hB, hOut]
  have hOutColor : ∀ w ∈ Out, s w = s v0 := by
    intro w hw
    obtain ⟨u, hu, hwE⟩ := mem_biUnion.mp hw
    have huw := (G.mem_neighborFinset u w).mp (mem_sdiff.mp hwE).1
    have hv0u := (G.mem_neighborFinset v0 u).mp hu
    exact (color_eq_two (a := v0) (b := u) (c := w) G s hbip hv0u huw).symm
  have hparent : ∀ w ∈ Out, ∃! p, p ∈ N1 ∧ G.Adj p w := by
    intro w hw
    obtain ⟨p, hp, hwE⟩ := mem_biUnion.mp hw
    refine ⟨p, ⟨hp, (G.mem_neighborFinset p w).mp (mem_sdiff.mp hwE).1⟩, ?_⟩
    intro q ⟨hq, hqw⟩
    by_contra hne
    have hv0p := (G.mem_neighborFinset v0 p).mp hp
    have hv0q := (G.mem_neighborFinset v0 q).mp hq
    exact forbid_square G h4 hv0p ((G.mem_neighborFinset p w).mp (mem_sdiff.mp hwE).1)
      hqw.symm hv0q.symm (fun h => (mem_sdiff.mp hwE).2 (by rw [← h]; exact mem_insert_self _ _))
      (Ne.symm hne)
  let F : V → Finset V := fun w => G.neighborFinset w \ R2
  have hF : ∀ w ∈ Out, (F w).card = 2 := by
    intro w hw
    obtain ⟨p, hpuniq⟩ := hparent w hw
    obtain ⟨⟨hp, hpw⟩, _⟩ := hpuniq
    have honly : G.neighborFinset w ∩ R2 = {p} := by
      ext x
      constructor
      · intro hx
        have ⟨hxN, hxR⟩ := mem_inter.mp hx
        have hwx := (G.mem_neighborFinset w x).mp hxN
        rcases mem_union.mp hxR with hxB | hxO
        · rcases mem_insert.mp hxB with rfl | hxN1
          · exact False.elim (not_adj_same G s hbip (hOutColor w hw) hwx)
          · by_cases hxp : x = p
            · exact mem_singleton.mpr hxp
            · have hv0p := (G.mem_neighborFinset v0 p).mp hp
              have hv0x := (G.mem_neighborFinset v0 x).mp hxN1
              exact False.elim (forbid_square G h4 hv0p hpw hwx hv0x.symm
                (fun h => (Finset.disjoint_left.mp hdisjB) (mem_insert_self v0 N1) (h ▸ hw))
                (Ne.symm hxp))
        · exact False.elim (not_adj_same G s hbip
            (by rw [hOutColor x hxO, hOutColor w hw]) hwx)
      · intro hx
        rw [mem_singleton.mp hx]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset w p).mpr hpw.symm,
          mem_union.mpr (Or.inl (mem_insert_of_mem hp))⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset w) R2
    dsimp [F]
    rw [honly, card_singleton, card_neighborFinset_eq_degree, hdeg w] at hadd
    omega
  have hFdisj : (Out : Set V).PairwiseDisjoint F := by
    intro w1 hw1 w2 hw2 hne
    change Disjoint (F w1) (F w2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := mem_sdiff.mp hz1
    have h2 := mem_sdiff.mp hz2
    have hw1z := (G.mem_neighborFinset w1 z).mp h1.1
    have hw2z := (G.mem_neighborFinset w2 z).mp h2.1
    obtain ⟨p1, hp1⟩ := hparent w1 hw1
    obtain ⟨p2, hp2⟩ := hparent w2 hw2
    obtain ⟨⟨hp1N, hp1w⟩, _⟩ := hp1
    obtain ⟨⟨hp2N, hp2w⟩, _⟩ := hp2
    by_cases hp : p1 = p2
    · exact forbid_square G h4 hp1w hw1z hw2z.symm (by simpa [hp] using hp2w.symm)
        (fun h => h1.2 (by rw [← h]; exact mem_union.mpr (Or.inl (mem_insert_of_mem hp1N))))
        hne
    · have hv1 := (G.mem_neighborFinset v0 p1).mp hp1N
      have hv2 := (G.mem_neighborFinset v0 p2).mp hp2N
      have hv0w1 : v0 ≠ w1 := fun h =>
        (Finset.disjoint_left.mp hdisjB) (mem_insert_self v0 N1) (h ▸ hw1)
      have hv0w2 : v0 ≠ w2 := fun h =>
        (Finset.disjoint_left.mp hdisjB) (mem_insert_self v0 N1) (h ▸ hw2)
      have hv0z : v0 ≠ z := fun h => h1.2
        (by rw [← h]; exact mem_union.mpr (Or.inl (mem_insert_self v0 N1)))
      have hp1z : p1 ≠ z := fun h => h1.2
        (by rw [← h]; exact mem_union.mpr (Or.inl (mem_insert_of_mem hp1N)))
      have hp2z : p2 ≠ z := fun h => h1.2
        (by rw [← h]; exact mem_union.mpr (Or.inl (mem_insert_of_mem hp2N)))
      have hp1w2 : p1 ≠ w2 := fun h => (hN1color p1 hp1N) (h ▸ hOutColor w2 hw2)
      have hw1p2 : w1 ≠ p2 := fun h => (hN1color p2 hp2N) (h ▸ hOutColor w1 hw1)
      exact forbid_list G 6 (Or.inl rfl) h6 [v0, p1, w1, z, w2, p2] (by simp)
        (by simp [hv1.ne, hv0w1, hv0z, hv0w2, hv2.ne, hp1w.ne, hp1z, hp1w2, hp,
          hw1z.ne, hne, hw1p2, hw2z.ne.symm, hp2z.symm, hp2w.ne.symm])
        (by simp [hv1, hp1w, hw1z, hw2z.symm, hp2w.symm])
        (by simpa using hv2.symm)
  let L3 := Out.biUnion F
  have hL3B : Disjoint R2 L3 := by
    rw [Finset.disjoint_left]
    intro z hzR hzL
    obtain ⟨_, _, hzF⟩ := mem_biUnion.mp hzL
    exact (mem_sdiff.mp hzF).2 hzR
  have hL3 : L3.card = 12 := by
    rw [card_biUnion hFdisj]
    have hsum : ∑ w ∈ Out, (F w).card = ∑ _w ∈ Out, 2 :=
      sum_congr rfl fun w hw => hF w hw
    rw [hsum, sum_const, smul_eq_mul, hOut]
  let R3 := R2 ∪ L3
  have hR3 : R3.card = 22 := by rw [card_union_of_disjoint hL3B, hR2, hL3]
  have hL3color : ∀ x ∈ L3, s x ≠ s v0 := by
    intro x hx
    obtain ⟨w, hw, hxF⟩ := mem_biUnion.mp hx
    have hwx := (G.mem_neighborFinset w x).mp (mem_sdiff.mp hxF).1
    have hwcol := hOutColor w hw
    intro hxcol
    exact not_adj_same G s hbip (by rw [hwcol, hxcol]) hwx
  let Hset : V → Finset V := fun x => G.neighborFinset x \ R3
  have hH : ∀ x ∈ L3, (Hset x).card = 2 := by
    intro x hx
    obtain ⟨w, hw, hxF⟩ := mem_biUnion.mp hx
    have hwx := (G.mem_neighborFinset w x).mp (mem_sdiff.mp hxF).1
    have honly : G.neighborFinset x ∩ R3 = {w} := by
      ext y
      constructor
      · intro hy
        have ⟨hyN, hyR⟩ := mem_inter.mp hy
        have hxy := (G.mem_neighborFinset x y).mp hyN
        rcases mem_union.mp hyR with hy2 | hy3
        · rcases mem_union.mp hy2 with hyB | hyO
          · obtain ⟨p, hp⟩ := hparent w hw
            obtain ⟨⟨hpN, hpw⟩, _⟩ := hp
            have hv0p := (G.mem_neighborFinset v0 p).mp hpN
            have hv0w : v0 ≠ w := fun h =>
              (Finset.disjoint_left.mp hdisjB) (mem_insert_self v0 N1) (h ▸ hw)
            have hpx : p ≠ x := fun h =>
              (Finset.disjoint_left.mp hL3B)
                (mem_union.mpr (Or.inl (mem_insert_of_mem hpN))) (h.symm ▸ hx)
            rcases mem_insert.mp hyB with rfl | hyN1
            · exact False.elim (forbid_square G h4 hv0p hpw hwx hxy hv0w hpx)
            · exact False.elim (not_adj_same G s hbip
                (bool_eq_of_ne (hL3color x hx) (hN1color y hyN1)) hxy)
          · by_cases hyw : y = w
            · exact mem_singleton.mpr hyw
            · obtain ⟨q, hq⟩ := hparent y hyO
              obtain ⟨⟨hqN, hqy⟩, _⟩ := hq
              obtain ⟨p, hp⟩ := hparent w hw
              obtain ⟨⟨hpN, hpw⟩, _⟩ := hp
              by_cases hqp : q = p
              · exact False.elim (forbid_square G h4 hpw hwx hxy (by simpa [hqp] using hqy.symm)
                  (fun h => (Finset.disjoint_left.mp hL3B)
                    (mem_union.mpr (Or.inl (mem_insert_of_mem hpN))) (h.symm ▸ hx))
                  (Ne.symm hyw))
              · have hv0p := (G.mem_neighborFinset v0 p).mp hpN
                have hv0q := (G.mem_neighborFinset v0 q).mp hqN
                have hpx : p ≠ x := fun h => (mem_sdiff.mp hxF).2
                  (by rw [← h]; exact mem_union.mpr (Or.inl (mem_insert_of_mem hpN)))
                have hqx : q ≠ x := fun h => (mem_sdiff.mp hxF).2
                  (by rw [← h]; exact mem_union.mpr (Or.inl (mem_insert_of_mem hqN)))
                have hpy : p ≠ y := fun h =>
                  (hN1color p hpN) (h.symm ▸ hOutColor y hyO)
                have hwq : w ≠ q := fun h =>
                  (hN1color q hqN) (h ▸ hOutColor w hw)
                have hvw : v0 ≠ w := fun h =>
                  (Finset.disjoint_left.mp hdisjB) (mem_insert_self v0 N1) (h ▸ hw)
                have hvy : v0 ≠ y := fun h =>
                  (Finset.disjoint_left.mp hdisjB) (mem_insert_self v0 N1) (h ▸ hyO)
                have hvx : v0 ≠ x := fun h =>
                  (Finset.disjoint_left.mp hL3B)
                    (mem_union.mpr (Or.inl (mem_insert_self v0 N1))) (h.symm ▸ hx)
                exact False.elim (forbid_list G 6 (Or.inl rfl) h6 [v0, p, w, x, y, q]
                  (by simp)
                  (by simp [hv0p.ne, hvw, hvx, hvy, hv0q.ne,
                    hpw.ne, hpx, hpy, Ne.symm hqp, hwx.ne, Ne.symm hyw, hwq, hxy.ne,
                    hqx.symm, hqy.ne.symm])
                  (by simp [hv0p, hpw, hwx, hxy, hqy.symm])
                  (by simpa using hv0q.symm))
        · exact False.elim (not_adj_same G s hbip
            (bool_eq_of_ne (hL3color x hx) (hL3color y hy3)) hxy)
      · intro hy
        rw [mem_singleton.mp hy]
        exact mem_inter.mpr ⟨(G.mem_neighborFinset x w).mpr hwx.symm,
          mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hw)))⟩
    have hadd := card_inter_add_card_sdiff (G.neighborFinset x) R3
    dsimp [Hset]
    rw [honly, card_singleton, card_neighborFinset_eq_degree, hdeg x] at hadd
    omega
  have hHdisj : (L3 : Set V).PairwiseDisjoint Hset := by
    intro x1 hx1 x2 hx2 hne
    change Disjoint (Hset x1) (Hset x2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := mem_sdiff.mp hz1
    have h2 := mem_sdiff.mp hz2
    have hx1z := (G.mem_neighborFinset x1 z).mp h1.1
    have hx2z := (G.mem_neighborFinset x2 z).mp h2.1
    obtain ⟨w1, hw1, hx1F⟩ := mem_biUnion.mp hx1
    obtain ⟨w2, hw2, hx2F⟩ := mem_biUnion.mp hx2
    have hw1x := (G.mem_neighborFinset w1 x1).mp (mem_sdiff.mp hx1F).1
    have hw2x := (G.mem_neighborFinset w2 x2).mp (mem_sdiff.mp hx2F).1
    obtain ⟨p1, hp1⟩ := hparent w1 hw1
    obtain ⟨p2, hp2⟩ := hparent w2 hw2
    obtain ⟨⟨hp1N, hp1w⟩, _⟩ := hp1
    obtain ⟨⟨hp2N, hp2w⟩, _⟩ := hp2
    have hv1 := (G.mem_neighborFinset v0 p1).mp hp1N
    have hv2 := (G.mem_neighborFinset v0 p2).mp hp2N
    by_cases hw : w1 = w2
    · exact forbid_square G h4 hw1x hx1z hx2z.symm (by simpa [hw] using hw2x.symm)
        (fun h => h1.2 (by rw [← h]; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hw1)))))
        hne
    · by_cases hpp : p1 = p2
      · have hp1x1 : p1 ≠ x1 := fun h => (mem_sdiff.mp hx1F).2
          (by rw [← h]; exact mem_union.mpr (Or.inl (mem_insert_of_mem hp1N)))
        have hp1x2 : p1 ≠ x2 := fun h => (mem_sdiff.mp hx2F).2
          (by rw [← h]; exact mem_union.mpr (Or.inl (mem_insert_of_mem hp1N)))
        have hp1z : p1 ≠ z := fun h => h1.2
          (by rw [← h]; exact mem_union.mpr (Or.inl
            (mem_union.mpr (Or.inl (mem_insert_of_mem hp1N)))))
        have hw1z : w1 ≠ z := fun h => h1.2
          (by rw [← h]; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hw1))))
        have hw1x2 : w1 ≠ x2 := fun h => (mem_sdiff.mp hx2F).2
          (by rw [← h]; exact mem_union.mpr (Or.inr hw1))
        have hw2z : w2 ≠ z := fun h => h1.2
          (by rw [← h]; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr hw2))))
        have hx1w2 : x1 ≠ w2 := fun h => (mem_sdiff.mp hx1F).2
          (by rw [h]; exact mem_union.mpr (Or.inr hw2))
        have hp1w2 : p1 ≠ w2 := fun h => (hN1color p1 hp1N) (h ▸ hOutColor w2 hw2)
        exact forbid_list G 6 (Or.inl rfl) h6 [p1, w1, x1, z, x2, w2] (by simp)
          (by simp [hp1w.ne, hp1x1, hp1z, hp1x2, hp1w2, hw1x.ne, hw1z, hw1x2, hw,
            hx1z.ne, hne, hx1w2, hx2z.ne.symm, hw2z.symm, hw2x.ne.symm])
          (by simp [hp1w, hw1x, hx1z, hx2z.symm, hw2x.symm])
          (by simpa [hpp] using hp2w.symm)
      · have v0B : v0 ∈ B := mem_insert_self _ _
        have p1B : p1 ∈ B := mem_insert_of_mem hp1N
        have p2B : p2 ∈ B := mem_insert_of_mem hp2N
        have v0R : v0 ∈ R2 := mem_union.mpr (Or.inl v0B)
        have p1R : p1 ∈ R2 := mem_union.mpr (Or.inl p1B)
        have p2R : p2 ∈ R2 := mem_union.mpr (Or.inl p2B)
        have w1R : w1 ∈ R2 := mem_union.mpr (Or.inr hw1)
        have w2R : w2 ∈ R2 := mem_union.mpr (Or.inr hw2)
        have neRL {a b : V} (ha : a ∈ R2) (hb : b ∈ L3) : a ≠ b := fun h =>
          (Finset.disjoint_left.mp hL3B) ha (h ▸ hb)
        have neBO {a b : V} (ha : a ∈ B) (hb : b ∈ Out) : a ≠ b := fun h =>
          (Finset.disjoint_left.mp hdisjB) ha (h ▸ hb)
        have nez {a : V} (ha : a ∈ R3) : a ≠ z := fun h => h1.2 (h ▸ ha)
        have hv0w1 := neBO v0B hw1
        have hv0x1 := neRL v0R hx1
        have hv0z := nez (mem_union.mpr (Or.inl v0R))
        have hv0x2 := neRL v0R hx2
        have hv0w2 := neBO v0B hw2
        have hp1x1 := neRL p1R hx1
        have hp1z := nez (mem_union.mpr (Or.inl p1R))
        have hp1x2 := neRL p1R hx2
        have hp1w2 := neBO p1B hw2
        have hw1z := nez (mem_union.mpr (Or.inl w1R))
        have hw1x2 := neRL w1R hx2
        have hw1p2 := neBO p2B hw1
        have hx1w2 := neRL w2R hx1
        have hx1p2 := neRL p2R hx1
        have hzx2 := nez (mem_union.mpr (Or.inr hx2))
        have hw2z := nez (mem_union.mpr (Or.inl w2R))
        have hp2z := nez (mem_union.mpr (Or.inl p2R))
        have hx2w2 := neRL w2R hx2
        have hx2p2 := neRL p2R hx2
        exact forbid_list G 8 (Or.inr (Or.inl rfl)) h8 [v0, p1, w1, x1, z, x2, w2, p2]
          (by simp)
          (by simp [hv1.ne, hv1.ne.symm, hv0w1, hv0w1.symm, hv0x1, hv0x1.symm, hv0z, hv0z.symm,
            hv0x2, hv0x2.symm, hv0w2, hv0w2.symm, hv2.ne, hv2.ne.symm,
            hp1w.ne, hp1w.ne.symm, hp1x1, hp1x1.symm, hp1z, hp1z.symm, hp1x2, hp1x2.symm,
            hp1w2, hp1w2.symm, hpp, Ne.symm hpp, hw1x.ne, hw1x.ne.symm, hw1z, hw1z.symm,
            hw1x2, hw1x2.symm, hw, Ne.symm hw, hw1p2, hw1p2.symm, hx1z.ne, hx1z.ne.symm,
            hne, hne.symm, hx1w2, hx1w2.symm, hx1p2, hx1p2.symm, hzx2, hzx2.symm,
            hw2z, hw2z.symm, hp2z, hp2z.symm, hx2w2, hx2w2.symm, hx2p2, hx2p2.symm,
            hw2x.ne, hw2x.ne.symm, hp2w.ne, hp2w.ne.symm])
          (by simp [hv1, hp1w, hw1x, hx1z, hx2z.symm, hw2x.symm, hp2w.symm])
          (by simpa using hv2.symm)
  let L4 := L3.biUnion Hset
  have hL4B : Disjoint R3 L4 := by
    rw [Finset.disjoint_left]
    intro z hzR hzL
    obtain ⟨_, _, hzH⟩ := mem_biUnion.mp hzL
    exact (mem_sdiff.mp hzH).2 hzR
  have hL4 : L4.card = 24 := by
    rw [card_biUnion hHdisj]
    have hsum : ∑ x ∈ L3, (Hset x).card = ∑ _x ∈ L3, 2 :=
      sum_congr rfl fun x hx => hH x hx
    rw [hsum, sum_const, smul_eq_mul, hL3]
  have hle := card_le_univ (R3 ∪ L4)
  rw [card_union_of_disjoint hL4B, hR3, hL4] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro hHas hNone V _ _ G s hbip hdeg h4 h6 h8
  classical
  haveI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have hdeg' : ∀ x, G.degree x = 3 := by
    intro x
    rw [← ncard_eq G x]
    exact hdeg x
  have h46 := card_ge_46 G s hbip hdeg' h4 h6 h8
  by_cases h10 : cycleGraph 10 ⊑ G
  · exact hHas V G s hbip hdeg h4 h6 h8 h10 h46
  · exact hNone V G s hbip hdeg h4 h6 h8 h10 h46

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R1
