import OMAReductions.R_mse_1688329_R1_H2_R1_H2_R1
import Mathlib

/-! Passage from critical graphs to a minimal counterexample, split by the presence of a vertex
of degree at least 4.

The file proves that a graph with minimum degree at least 3 for which all smaller graphs (fewer
vertices, or equally many and a smaller degree sum) satisfy the conjecture either has a cycle of
length 4 or 8 or is critical, has no 4-cycle, and has no vertex reaching everything in two steps.

H1: structure of critical graphs. Every vertex has a neighbour of degree 3, vertices of degree at
least 4 are at most half as many as those of degree 3, there are at most 2n - 2 edges, and
every closed proper set of degree 3 vertices is tied to a vertex of larger degree by all but at most
two of the edges at that vertex.
H2: the open cubic core. H3: the open core with a vertex of degree at least 4, where the structure
from H1 is available. H2 and H3 together are the full strength of the open conjecture. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mse_1688329

/-- Structure of critical graphs: connected, minimum degree at least 3, every edge has an end of
degree 3, and no proper nonempty vertex set induces minimum degree at least 3. -/
def H1 : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W)
  [DecidableRel K.Adj], (K.Connected ∧ (∀ w, 3 ≤ K.degree w) ∧
      (∀ a b, K.Adj a b → K.degree a = 3 ∨ K.degree b = 3) ∧
      (∀ U : Finset W, U.Nonempty →
        (∀ u ∈ U, 3 ≤ (K.neighborFinset u ∩ U).card) → U = Finset.univ)) →
  ((∀ v, ∃ w, K.Adj v w ∧ K.degree w = 3) ∧
      2 * (Finset.univ.filter fun v => 3 < K.degree v).card ≤
        (Finset.univ.filter fun v => K.degree v = 3).card ∧
      ∑ v, K.degree v + 4 ≤ 4 * Fintype.card W ∧
      ∀ S : Finset W, S.Nonempty → S ≠ Finset.univ → (∀ s ∈ S, K.degree s = 3) →
        (∀ s ∈ S, ∀ t, K.Adj s t → K.degree t = 3 → t ∈ S) →
        ∃ b, 3 < K.degree b ∧ K.degree b ≤ (K.neighborFinset b ∩ S).card + 2)

/-- The cubic core: connected, no 4-cycle, every vertex has a vertex at distance at least three,
and the conjecture holds for all graphs smaller in the order (vertices, degree sum). -/
def H2 : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W)
  [DecidableRel K.Adj], K.Connected → (∀ w, K.degree w = 3) →
  (∀ a b, a ≠ b → (K.neighborFinset a ∩ K.neighborFinset b).card ≤ 1) →
  (∀ v, ∃ w, w ≠ v ∧ ¬ K.Adj v w ∧ ∀ u, K.Adj v u → ¬ K.Adj u w) →
  (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (J : SimpleGraph U) [DecidableRel J.Adj],
      (Fintype.card U < Fintype.card W ∨
        (Fintype.card U = Fintype.card W ∧ ∑ u, J.degree u < ∑ w, K.degree w)) →
      (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
  HasPowerOfTwoCycle K

/-- The core with a vertex of degree at least 4, under the same minimality and with the
structure from H1. -/
def H3 : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (K : SimpleGraph W)
  [DecidableRel K.Adj], (K.Connected ∧ (∀ w, 3 ≤ K.degree w) ∧
      (∀ a b, K.Adj a b → K.degree a = 3 ∨ K.degree b = 3) ∧
      (∀ U : Finset W, U.Nonempty →
        (∀ u ∈ U, 3 ≤ (K.neighborFinset u ∩ U).card) → U = Finset.univ)) →
  (∃ w, 3 < K.degree w) →
  ((∀ v, ∃ w, K.Adj v w ∧ K.degree w = 3) ∧
      2 * (Finset.univ.filter fun v => 3 < K.degree v).card ≤
        (Finset.univ.filter fun v => K.degree v = 3).card ∧
      ∑ v, K.degree v + 4 ≤ 4 * Fintype.card W ∧
      ∀ S : Finset W, S.Nonempty → S ≠ Finset.univ → (∀ s ∈ S, K.degree s = 3) →
        (∀ s ∈ S, ∀ t, K.Adj s t → K.degree t = 3 → t ∈ S) →
        ∃ b, 3 < K.degree b ∧ K.degree b ≤ (K.neighborFinset b ∩ S).card + 2) →
  (∀ a b, a ≠ b → (K.neighborFinset a ∩ K.neighborFinset b).card ≤ 1) →
  (∀ v, ∃ w, w ≠ v ∧ ¬ K.Adj v w ∧ ∀ u, K.Adj v u → ¬ K.Adj u w) →
  (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (J : SimpleGraph U) [DecidableRel J.Adj],
      (Fintype.card U < Fintype.card W ∨
        (Fintype.card U = Fintype.card W ∧ ∑ u, J.degree u < ∑ w, K.degree w)) →
      (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
  HasPowerOfTwoCycle K

section radius
variable {V : Type} {G : SimpleGraph V}

theorem four {a x b y : V} (hax : G.Adj a x) (hxb : G.Adj x b) (hby : G.Adj b y)
    (hya : G.Adj y a) (hab : a ≠ b) (hxy : x ≠ y) : HasPowerOfTwoCycle G := by
  let c : G.Walk a a := .cons hax (.cons hxb (.cons hby (.cons hya .nil)))
  refine ⟨a, c, 2, ?_, rfl⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by change 3 ≤ 4; decide⟩
  simp [c, SimpleGraph.Walk.isPath_def, hxb.ne, hxy, hax.ne.symm, hby.ne, hab.symm, hya.ne]

theorem eight {a b c d e f g h : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (h4 : G.Adj d e) (h5 : G.Adj e f) (h6 : G.Adj f g) (h7 : G.Adj g h) (h8 : G.Adj h a)
    (hn : [b, c, d, e, f, g, h, a].Nodup) : HasPowerOfTwoCycle G := by
  let w : G.Walk a a := .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6
    (.cons h7 (.cons h8 .nil)))))))
  refine ⟨a, w, 3, ?_, rfl⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by change 3 ≤ 8; decide⟩
  rw [SimpleGraph.Walk.isPath_def]
  simpa [w] using hn

theorem two_nb [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hdeg : ∀ v, 3 ≤ G.degree v)
    (u p : V) : ∃ x y, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ G.Adj u x ∧ G.Adj u y := by
  have h : 1 < ((G.neighborFinset u).erase p).card := by
    have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset u) (a := p)
    have h2 := hdeg u
    rw [← G.card_neighborFinset_eq_degree] at h2
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  rw [Finset.mem_erase, G.mem_neighborFinset] at hx hy
  exact ⟨x, y, hxy, hx.1, hy.1, hx.2, hy.2⟩

theorem radius_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v, 3 ≤ G.degree v) (v : V)
    (hv : ∀ w, w = v ∨ G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w) : HasPowerOfTwoCycle G := by
  by_contra no
  -- two different vertices have at most one common neighbour
  have sq : ∀ {a b x y : V}, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y := by
    intro a b x y hab hax hbx hay hby
    by_contra hxy
    exact no (four hax hbx.symm hby hay.symm hab hxy)
  have par : ∀ {a b c : V}, (G.Adj v a ∧ G.Adj a c ∧ c ≠ v ∧ ¬ G.Adj v c) → (G.Adj v b ∧ G.Adj b c ∧ c ≠ v ∧ ¬ G.Adj v c) → a = b := by
    intro a b c ha hb
    exact sq ha.2.2.1.symm ha.1 ha.2.1.symm hb.1 hb.2.1.symm
  -- children differ from level-one vertices
  have lv : ∀ {a c b : V}, (G.Adj v a ∧ G.Adj a c ∧ c ≠ v ∧ ¬ G.Adj v c) → G.Adj v b → c ≠ b := by
    intro a c b hc hb e
    exact hc.2.2.2 (e ▸ hb)
  have dif : ∀ {a b c d : V}, (G.Adj v a ∧ G.Adj a c ∧ c ≠ v ∧ ¬ G.Adj v c) → (G.Adj v b ∧ G.Adj b d ∧ d ≠ v ∧ ¬ G.Adj v d) → a ≠ b → c ≠ d := by
    intro a b c d hc hd hab e
    subst e
    exact hab (par hc hd)
  -- a child has at most one neighbour in each class
  have cls : ∀ {a b c x y : V}, (G.Adj v a ∧ G.Adj a c ∧ c ≠ v ∧ ¬ G.Adj v c) → (G.Adj v b ∧ G.Adj b x ∧ x ≠ v ∧ ¬ G.Adj v x) → (G.Adj v b ∧ G.Adj b y ∧ y ≠ v ∧ ¬ G.Adj v y) → G.Adj c x → G.Adj c y →
      x = y := by
    intro a b c x y hc hx hy hcx hcy
    exact sq (lv hc hx.1) hcx hx.2.1 hcy hy.2.1
  -- a neighbour of a child, other than its parent, is a child
  have nxt : ∀ {a c x : V}, (G.Adj v a ∧ G.Adj a c ∧ c ≠ v ∧ ¬ G.Adj v c) → G.Adj c x → x ≠ a → ∃ p, (G.Adj v p ∧ G.Adj p x ∧ x ≠ v ∧ ¬ G.Adj v x) := by
    intro a c x hc hcx hxa
    have hxv : x ≠ v := by
      rintro rfl
      exact hc.2.2.2 hcx.symm
    have hnx : ¬ G.Adj v x := fun h =>
      hxa (sq hc.2.2.1 hcx h hc.2.1.symm hc.1)
    rcases hv x with h | h | ⟨u, hu, hux⟩
    · exact absurd h hxv
    · exact absurd h hnx
    · exact ⟨u, hu, hux, hxv, hnx⟩
  have two : ∀ {a c : V}, (G.Adj v a ∧ G.Adj a c ∧ c ≠ v ∧ ¬ G.Adj v c) → ∃ x y p q, x ≠ y ∧ p ≠ q ∧ G.Adj c x ∧ G.Adj c y ∧
      (G.Adj v p ∧ G.Adj p x ∧ x ≠ v ∧ ¬ G.Adj v x) ∧ (G.Adj v q ∧ G.Adj q y ∧ y ≠ v ∧ ¬ G.Adj v y) := by
    intro a c hc
    obtain ⟨x, y, hxy, hxa, hya, hx, hy⟩ := two_nb hdeg c a
    obtain ⟨p, hp⟩ := nxt hc hx hxa
    obtain ⟨q, hq⟩ := nxt hc hy hya
    refine ⟨x, y, p, q, hxy, ?_, hx, hy, hp, hq⟩
    rintro rfl
    exact hxy (cls hc hp hq hx hy)
  -- siblings send all their outside edges to one class
  have sib : ∀ {i j k c d c' d' : V}, (G.Adj v j ∧ G.Adj j c ∧ c ≠ v ∧ ¬ G.Adj v c) → (G.Adj v j ∧ G.Adj j d ∧ d ≠ v ∧ ¬ G.Adj v d) → c ≠ d → (G.Adj v i ∧ G.Adj i c' ∧ c' ≠ v ∧ ¬ G.Adj v c') →
      (G.Adj v k ∧ G.Adj k d' ∧ d' ≠ v ∧ ¬ G.Adj v d') → G.Adj c c' → G.Adj d d' → i ≠ j → k ≠ j → i = k := by
    intro i j k c d c' d' hc hd hcd hc' hd' h1 h2 hij hkj
    by_contra hik
    refine no (eight hc'.1 hc'.2.1 h1.symm hc.2.1.symm hd.2.1 h2 hd'.2.1.symm hd'.1.symm ?_)
    have e1 := lv hc hc'.1
    have e2 := lv hc hc.1
    have e3 := lv hc hd'.1
    have e4 := lv hd hc'.1
    have e5 := lv hd hc.1
    have e6 := lv hd hd'.1
    have e7 := lv hc' hc'.1
    have e8 := lv hc' hc.1
    have e9 := lv hc' hd'.1
    have f1 := lv hd' hc'.1
    have f2 := lv hd' hc.1
    have f3 := lv hd' hd'.1
    have g1 := dif hc' hc hij
    have g2 := dif hc' hd hij
    have g3 := dif hc' hd' hik
    have g4 := dif hc hd' hkj.symm
    have g5 := dif hd hd' hkj.symm
    have k1 := hc'.1.ne
    have k2 := hc.1.ne
    have k3 := hd'.1.ne
    have k4 := hc.2.2.1
    have k5 := hd.2.2.1
    have k6 := hc'.2.2.1
    have k7 := hd'.2.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | assumption | exact Ne.symm (by assumption)
  -- each of two siblings has a neighbour in its class and one outside
  have mate : ∀ {j c d : V}, (G.Adj v j ∧ G.Adj j c ∧ c ≠ v ∧ ¬ G.Adj v c) → (G.Adj v j ∧ G.Adj j d ∧ d ≠ v ∧ ¬ G.Adj v d) → c ≠ d →
      ∃ i x y, i ≠ j ∧ (G.Adj v j ∧ G.Adj j x ∧ x ≠ v ∧ ¬ G.Adj v x) ∧ G.Adj c x ∧ (G.Adj v i ∧ G.Adj i y ∧ y ≠ v ∧ ¬ G.Adj v y) ∧ G.Adj c y := by
    intro j c d hc hd hcd
    obtain ⟨x, y, p, q, hxy, hpq, hx, hy, hp, hq⟩ := two hc
    obtain ⟨z, w, r, s, hzw, hrs, hz, hw, hr, hs⟩ := two hd
    by_cases hpj : p = j
    · subst hpj
      exact ⟨q, x, y, hpq.symm, hp, hx, hq, hy⟩
    by_cases hqj : q = j
    · subst hqj
      exact ⟨p, y, x, hpq, hq, hy, hp, hx⟩
    exfalso
    by_cases hrj : r = j
    · have hsj : s ≠ j := fun h => hrs (hrj.trans h.symm)
      exact hpq ((sib hc hd hcd hp hs hx hw hpj hsj).trans
        (sib hc hd hcd hq hs hy hw hqj hsj).symm)
    · exact hpq ((sib hc hd hcd hp hr hx hz hpj hrj).trans
        (sib hc hd hcd hq hr hy hz hqj hrj).symm)
  -- hence every class has at most one child
  have one : ∀ {j c d : V}, (G.Adj v j ∧ G.Adj j c ∧ c ≠ v ∧ ¬ G.Adj v c) → (G.Adj v j ∧ G.Adj j d ∧ d ≠ v ∧ ¬ G.Adj v d) → c = d := by
    intro j c d hc hd
    by_contra hcd
    obtain ⟨i, x, y, hij, hx, hcx, hy, hcy⟩ := mate hc hd hcd
    obtain ⟨i', _, w, hij', _, _, hw, hxw⟩ := mate hx hc hcx.ne.symm
    obtain rfl : i = i' := sib hc hx hcx.ne hy hw hcy hxw hij hij'
    have hyw : y ≠ w := by
      rintro rfl
      exact hcx.ne (cls hy hc hx hcy.symm hxw.symm)
    obtain ⟨_, y2, _, _, hy2, hyy2, _, _⟩ := mate hy hw hyw
    obtain ⟨j', _, z, hji, _, _, hz, hy2z⟩ := mate hy2 hy hyy2.ne.symm
    obtain rfl : j = j' := sib hy hy2 hyy2.ne hc hz hcy.symm hy2z hij.symm hji
    have hzc : z ≠ c := by
      rintro rfl
      exact hyy2.ne (cls hz hy hy2 hcy hy2z.symm)
    obtain ⟨_, z2, _, _, hz2, hzz2, _, _⟩ := mate hz hc hzc
    have hwy2 : w ≠ y2 := by
      rintro rfl
      exact dif hx hy hij.symm (sq (dif hc hw hij.symm) hcx hxw.symm hcy hyy2.symm)
    have hxz : x ≠ z := by
      rintro rfl
      exact hwy2 (cls hx hw hy2 hxw hy2z.symm)
    have hxz2 : x ≠ z2 := by
      rintro rfl
      exact hzc (cls hx hz hc hzz2.symm hcx.symm)
    refine no (eight hw.2.1 hxw.symm hx.2.1.symm hz2.2.1 hzz2.symm hy2z.symm hyy2.symm
      hy.2.1.symm ?_)
    have a1 := lv hw hw.1
    have a2 := lv hw hx.1
    have a3 := lv hx hw.1
    have a4 := lv hx hx.1
    have a5 := lv hz2 hw.1
    have a6 := lv hz2 hx.1
    have a7 := lv hz hw.1
    have a8 := lv hz hx.1
    have a9 := lv hy2 hw.1
    have b1 := lv hy2 hx.1
    have b2 := lv hy hw.1
    have b3 := lv hy hx.1
    have c1 := dif hw hx hij
    have c2 := dif hw hz2 hij
    have c3 := dif hw hz hij
    have c4 := dif hy hx hij
    have c5 := dif hy hz2 hij
    have c6 := dif hy hz hij
    have c7 := dif hy2 hx hij
    have c8 := dif hy2 hz2 hij
    have c9 := dif hy2 hz hij
    have d1 := hzz2.ne
    have d2 := hyy2.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | assumption | exact Ne.symm (by assumption)
  -- so every neighbour of `v` has a partner among the neighbours of `v`, and a child
  have lev : ∀ {a : V}, G.Adj v a → (∃ m, G.Adj v m ∧ G.Adj a m) ∧ ∃ c, (G.Adj v a ∧ G.Adj a c ∧ c ≠ v ∧ ¬ G.Adj v c) := by
    intro a ha
    obtain ⟨x, y, hxy, hxv, hyv, hx, hy⟩ := two_nb hdeg a v
    by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y
    · exact absurd (sq ha.ne h1 hx h2 hy) hxy
    · exact ⟨⟨x, h1, hx⟩, y, ha, hy, hyv, h2⟩
    · exact ⟨⟨y, h2, hy⟩, x, ha, hx, hxv, h1⟩
    · exact absurd (one ⟨ha, hx, hxv, h1⟩ ⟨ha, hy, hyv, h2⟩) hxy
  -- the parents of two neighbours of a child are partners
  have link : ∀ {a c x y p q : V}, (G.Adj v a ∧ G.Adj a c ∧ c ≠ v ∧ ¬ G.Adj v c) → G.Adj c x → G.Adj c y → x ≠ y → (G.Adj v p ∧ G.Adj p x ∧ x ≠ v ∧ ¬ G.Adj v x) →
      (G.Adj v q ∧ G.Adj q y ∧ y ≠ v ∧ ¬ G.Adj v y) → G.Adj p q := by
    intro a c x y p q hc hx hy hxy hp hq
    by_contra hpq
    have hne : p ≠ q := by
      rintro rfl
      exact hxy (one hp hq)
    obtain ⟨⟨p', hvp', hpp'⟩, -⟩ := lev hp.1
    obtain ⟨⟨q', hvq', hqq'⟩, -⟩ := lev hq.1
    refine no (eight hvp' hpp'.symm hp.2.1 hx.symm hy hq.2.1.symm hqq' hvq'.symm ?_)
    have r1 : p' ≠ q := by
      rintro rfl
      exact hpq hpp'
    have r2 : p ≠ q' := by
      rintro rfl
      exact hpq hqq'.symm
    have r3 : p' ≠ q' := by
      rintro rfl
      exact hne (sq hvp'.ne hp.1 hpp'.symm hq.1 hqq'.symm)
    have s1 := hpp'.ne
    have s2 := hqq'.ne
    have s3 := hx.ne
    have s4 := hy.ne
    have t1 := lv hp hvp'
    have t2 := lv hp hp.1
    have t3 := lv hp hq.1
    have t4 := lv hp hvq'
    have t5 := lv hc hvp'
    have t6 := lv hc hp.1
    have t7 := lv hc hq.1
    have t8 := lv hc hvq'
    have u1 := lv hq hvp'
    have u2 := lv hq hp.1
    have u3 := lv hq hq.1
    have u4 := lv hq hvq'
    have w1 := hp.1.ne
    have w2 := hq.1.ne
    have w3 := hvp'.ne
    have w4 := hvq'.ne
    have w5 := hp.2.2.1
    have w6 := hq.2.2.1
    have w7 := hc.2.2.1
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | assumption | exact Ne.symm (by assumption)
  have oth : ∀ {a c x : V}, (G.Adj v a ∧ G.Adj a x ∧ x ≠ v ∧ ¬ G.Adj v x) → G.Adj x c → ∃ e b, e ≠ c ∧ G.Adj x e ∧ (G.Adj v b ∧ G.Adj b e ∧ e ≠ v ∧ ¬ G.Adj v e) := by
    intro a c x hx _
    obtain ⟨e, f, p, q, hef, _, he, hf, hp, hq⟩ := two hx
    by_cases h : e = c
    · exact ⟨f, q, fun hfc => hef (h.trans hfc.symm), hf, hq⟩
    · exact ⟨e, p, h, he, hp⟩
  obtain ⟨a, _, _, _, _, ha, _⟩ := two_nb hdeg v v
  obtain ⟨-, c, hc⟩ := lev ha
  obtain ⟨x, y, p, q, hxy, _, hx, hy, hp, hq⟩ := two hc
  obtain ⟨e, b, hec, hxe, hb⟩ := oth hp hx.symm
  obtain ⟨f, b', hfc, hyf, hb'⟩ := oth hq hy.symm
  have h1 := link hp hx.symm hxe hec.symm hc hb
  have h2 := link hq hy.symm hyf hfc.symm hc hb'
  obtain rfl : b = b' := sq ha.ne hb.1 h1 hb'.1 h2
  obtain rfl : e = f := one hb hb'
  exact hxy (sq hec.symm hx hxe.symm hy hyf.symm)

end radius

theorem transfer {U V : Type} {J : SimpleGraph U} {G : SimpleGraph V} (f : J →g G)
    (hf : Function.Injective f) (h : HasPowerOfTwoCycle J) : HasPowerOfTwoCycle G := by
  obtain ⟨u, p, k, hp, hk⟩ := h
  exact ⟨f u, p.map f, k, hp.map hf, by rw [SimpleGraph.Walk.length_map, hk]⟩

/-- A proper vertex set inducing minimum degree at least 3 gives a smaller graph. -/
theorem of_subset {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (J : SimpleGraph U) [DecidableRel J.Adj],
      (Fintype.card U < Fintype.card V ∨
        (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ w, G.degree w)) →
      (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J)) (U : Finset V) (hU : U.Nonempty)
    (h3 : ∀ u ∈ U, 3 ≤ (G.neighborFinset u ∩ U).card) (hne : U ≠ Finset.univ) :
    HasPowerOfTwoCycle G := by
  classical
  let J : SimpleGraph {x // x ∈ U} := G.comap Subtype.val
  have : Nonempty {x // x ∈ U} := ⟨⟨hU.choose, hU.choose_spec⟩⟩
  have hJ : HasPowerOfTwoCycle J := by
    refine hb {x // x ∈ U} J (Or.inl ?_) ?_
    · rw [Fintype.card_coe]
      exact Finset.card_lt_univ_of_notMem
        (Classical.choose_spec (not_forall.mp fun h => hne (Finset.eq_univ_iff_forall.mpr h)))
    · rintro ⟨u, hu⟩
      refine (h3 u hu).trans ?_
      rw [← J.card_neighborFinset_eq_degree]
      refine le_trans (Finset.card_le_card ?_)
        (Finset.card_image_le (s := J.neighborFinset ⟨u, hu⟩) (f := Subtype.val))
      intro w hw
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hw
      refine Finset.mem_image.mpr ⟨⟨w, h2⟩, ?_, rfl⟩
      exact (J.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp h1)
  exact transfer (⟨Subtype.val, fun h => h⟩ : J →g G) Subtype.val_injective hJ

/-- An edge between two vertices of degree at least 4 can be deleted. -/
theorem of_edge {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (J : SimpleGraph U) [DecidableRel J.Adj],
      (Fintype.card U < Fintype.card V ∨
        (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ w, G.degree w)) →
      (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J)) (h3 : ∀ v, 3 ≤ G.degree v) (a b : V) (hab : G.Adj a b)
    (ha : 3 < G.degree a) (hbd : 3 < G.degree b) : HasPowerOfTwoCycle G := by
  classical
  have : Nonempty V := ⟨a⟩
  let L : SimpleGraph V := G.deleteEdges {s(a, b)}
  have hL : ∀ v w, L.Adj v w ↔ G.Adj v w ∧ s(v, w) ≠ s(a, b) := by
    intro v w; simp [L, SimpleGraph.deleteEdges_adj]
  have hle : ∀ v, L.neighborFinset v ⊆ G.neighborFinset v := by
    intro v w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact ((hL v w).1 hw).1
  have key : ∀ v, 3 ≤ L.degree v := by
    intro v
    by_cases hv : v = a ∨ v = b
    · obtain ⟨c, hc⟩ : ∃ c, (G.neighborFinset v).erase c ⊆ L.neighborFinset v := by
        rcases hv with rfl | rfl
        · refine ⟨b, fun w hw => ?_⟩
          obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hw
          rw [SimpleGraph.mem_neighborFinset] at h2 ⊢
          refine (hL _ _).2 ⟨h2, fun h => ?_⟩
          rcases Sym2.eq_iff.mp h with h | h
          · exact h1 h.2
          · exact hab.ne h.1
        · refine ⟨a, fun w hw => ?_⟩
          obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hw
          rw [SimpleGraph.mem_neighborFinset] at h2 ⊢
          refine (hL _ _).2 ⟨h2, fun h => ?_⟩
          rcases Sym2.eq_iff.mp h with h | h
          · exact hab.ne h.1.symm
          · exact h1 h.2
      have h1 := Finset.card_le_card hc
      have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := c)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2
      have h4 : 3 < G.degree v := by rcases hv with rfl | rfl <;> assumption
      omega
    · push Not at hv
      refine (h3 v).trans ?_
      rw [← G.card_neighborFinset_eq_degree, ← L.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun w hw => ?_
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      refine (hL _ _).2 ⟨hw, fun h => ?_⟩
      rcases Sym2.eq_iff.mp h with h | h
      · exact hv.1 h.1
      · exact hv.2 h.1
  have hlt : ∑ v, L.degree v < ∑ v, G.degree v := by
    refine Finset.sum_lt_sum (fun v _ => ?_) ⟨a, Finset.mem_univ _, ?_⟩
    · rw [← G.card_neighborFinset_eq_degree, ← L.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (hle v)
    · rw [← G.card_neighborFinset_eq_degree, ← L.card_neighborFinset_eq_degree]
      refine Finset.card_lt_card ⟨hle a, fun h => ?_⟩
      have h1 := h ((G.mem_neighborFinset a b).mpr hab)
      rw [SimpleGraph.mem_neighborFinset] at h1
      exact ((hL a b).1 h1).2 rfl
  exact transfer (⟨id, fun {v w} h => ((hL v w).1 h).1⟩ : L →g G) Function.injective_id
    (hb V L (Or.inr ⟨rfl, hlt⟩) key)

/-- One step of the induction. -/
theorem step (h1 : H1) (h2 : H2) (h3 : H3) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : ∀ v, 3 ≤ G.degree v) (hb : (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U] (J : SimpleGraph U) [DecidableRel J.Adj],
      (Fintype.card U < Fintype.card V ∨
        (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ w, G.degree w)) →
      (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J)) :
    HasPowerOfTwoCycle G := by
  classical
  by_contra no
  have hU : ∀ U : Finset V, U.Nonempty →
      (∀ u ∈ U, 3 ≤ (G.neighborFinset u ∩ U).card) → U = Finset.univ := by
    intro U hU hu
    by_contra hne
    exact no (of_subset G hb U hU hu hne)
  have hE : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3 := by
    intro a b hab
    by_contra h
    push Not at h
    have ha := hd a
    have hb' := hd b
    exact no (of_edge G hb hd a b hab (by omega) (by omega))
  have hC : G.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨Classical.arbitrary V, ?_⟩
    set r := Classical.arbitrary V
    have h := hU (Finset.univ.filter fun w => G.Reachable r w)
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl r⟩⟩ (by
        intro u hu
        have hu := (Finset.mem_filter.mp hu).2
        have e : G.neighborFinset u ∩ (Finset.univ.filter fun w => G.Reachable r w) =
            G.neighborFinset u := by
          refine Finset.inter_eq_left.mpr fun w hw => ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hu.trans ((G.mem_neighborFinset u w).mp hw).reachable⟩
        rw [e, SimpleGraph.card_neighborFinset_eq_degree]
        exact hd u)
    intro w
    have hw : w ∈ (Finset.univ.filter fun w => G.Reachable r w) :=
      Finset.eq_univ_iff_forall.mp h w
    exact (Finset.mem_filter.mp hw).2
  have hS : (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) := by
    intro a b hab
    by_contra h
    push Not at h
    obtain ⟨c, hc, d, hd', hcd⟩ := Finset.one_lt_card.mp h
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hc hd'
    exact no (four hc.1 hc.2.symm hd'.2 hd'.1.symm hab hcd)
  have hF : (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ ∀ u, G.Adj v u → ¬ G.Adj u w) := by
    by_contra h
    push Not at h
    obtain ⟨v, hv⟩ := h
    refine no (radius_two hd v fun w => ?_)
    by_cases e1 : w = v
    · exact Or.inl e1
    by_cases e2 : G.Adj v w
    · exact Or.inr (Or.inl e2)
    · exact Or.inr (Or.inr (hv w e1 e2))
  have hK : (G.Connected ∧ (∀ w, 3 ≤ G.degree w) ∧
      (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) ∧
      (∀ U : Finset V, U.Nonempty →
        (∀ u ∈ U, 3 ≤ (G.neighborFinset u ∩ U).card) → U = Finset.univ)) := ⟨hC, hd, hE, hU⟩
  by_cases h : ∃ w, 3 < G.degree w
  · exact no (h3 V G hK h (h1 V G hK) hS hF hb)
  · push Not at h
    exact no (h2 V G hC (fun w => le_antisymm (h w) (hd w)) hS hF hb)

theorem all_graphs (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) : ∀ (m : ℕ) (V : Type) [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → ∑ v, G.degree v = m → (∀ v, 3 ≤ G.degree v) →
    HasPowerOfTwoCycle G := by
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro V _ _ _ G _ hn hm hdeg
      refine step h1 h2 h3 G hdeg ?_
      intro U _ _ _ J _ hlt hJ
      rcases hlt with hlt | ⟨heq, hlt⟩
      · exact ihn (Fintype.card U) (hn ▸ hlt) _ U J rfl rfl hJ
      · exact ihm (∑ u, J.degree u) (hm ▸ hlt) U J (heq.trans hn) rfl hJ

theorem main : H1 → H2 → H3 → OMA.R_mse_1688329_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 W _ _ K _ hK _
  have : Nonempty W := hK.1.nonempty
  exact all_graphs h1 h2 h3 _ _ W K rfl rfl hK.2.1

end OMA.R_mse_1688329_R1_H2_R1_H2_R1_H2_R1
