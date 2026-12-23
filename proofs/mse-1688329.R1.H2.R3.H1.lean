import OMAReductions.R_mse_1688329_R1_H2_R3
import Mathlib

-- Credit: @bigdegenenergy

/-! A vertex `v` reaching everything in two steps splits the graph into `v`, its neighbours and
their children. Without a 4-cycle every child has one parent and at most one neighbour in each
class of siblings. Two siblings lead to an 8-cycle through one or two classes. If every class
has a single child, the neighbours of `v` are paired and an 8-cycle uses two of the pairs. -/

namespace OMA.P_mse_1688329_R1_H2_R3_H1

open OMA.S_mse_1688329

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

/-- `c` is a child of the neighbour `a` of `v`. -/
def Ch (G : SimpleGraph V) (v a c : V) : Prop :=
  G.Adj v a ∧ G.Adj a c ∧ c ≠ v ∧ ¬ G.Adj v c

theorem radius_two [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hdeg : ∀ v, 3 ≤ G.degree v) (v : V)
    (hv : ∀ w, w = v ∨ G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj u w) : HasPowerOfTwoCycle G := by
  by_contra no
  -- two different vertices have at most one common neighbour
  have sq : ∀ {a b x y : V}, a ≠ b → G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y → x = y := by
    intro a b x y hab hax hbx hay hby
    by_contra hxy
    exact no (four hax hbx.symm hby hay.symm hab hxy)
  have par : ∀ {a b c : V}, Ch G v a c → Ch G v b c → a = b := by
    intro a b c ha hb
    exact sq ha.2.2.1.symm ha.1 ha.2.1.symm hb.1 hb.2.1.symm
  -- children differ from level-one vertices
  have lv : ∀ {a c b : V}, Ch G v a c → G.Adj v b → c ≠ b := by
    intro a c b hc hb e
    exact hc.2.2.2 (e ▸ hb)
  have dif : ∀ {a b c d : V}, Ch G v a c → Ch G v b d → a ≠ b → c ≠ d := by
    intro a b c d hc hd hab e
    subst e
    exact hab (par hc hd)
  -- a child has at most one neighbour in each class
  have cls : ∀ {a b c x y : V}, Ch G v a c → Ch G v b x → Ch G v b y → G.Adj c x → G.Adj c y →
      x = y := by
    intro a b c x y hc hx hy hcx hcy
    exact sq (lv hc hx.1) hcx hx.2.1 hcy hy.2.1
  -- a neighbour of a child, other than its parent, is a child
  have nxt : ∀ {a c x : V}, Ch G v a c → G.Adj c x → x ≠ a → ∃ p, Ch G v p x := by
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
  have two : ∀ {a c : V}, Ch G v a c → ∃ x y p q, x ≠ y ∧ p ≠ q ∧ G.Adj c x ∧ G.Adj c y ∧
      Ch G v p x ∧ Ch G v q y := by
    intro a c hc
    obtain ⟨x, y, hxy, hxa, hya, hx, hy⟩ := two_nb hdeg c a
    obtain ⟨p, hp⟩ := nxt hc hx hxa
    obtain ⟨q, hq⟩ := nxt hc hy hya
    refine ⟨x, y, p, q, hxy, ?_, hx, hy, hp, hq⟩
    rintro rfl
    exact hxy (cls hc hp hq hx hy)
  -- siblings send all their outside edges to one class
  have sib : ∀ {i j k c d c' d' : V}, Ch G v j c → Ch G v j d → c ≠ d → Ch G v i c' →
      Ch G v k d' → G.Adj c c' → G.Adj d d' → i ≠ j → k ≠ j → i = k := by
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
  have mate : ∀ {j c d : V}, Ch G v j c → Ch G v j d → c ≠ d →
      ∃ i x y, i ≠ j ∧ Ch G v j x ∧ G.Adj c x ∧ Ch G v i y ∧ G.Adj c y := by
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
  have one : ∀ {j c d : V}, Ch G v j c → Ch G v j d → c = d := by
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
  have lev : ∀ {a : V}, G.Adj v a → (∃ m, G.Adj v m ∧ G.Adj a m) ∧ ∃ c, Ch G v a c := by
    intro a ha
    obtain ⟨x, y, hxy, hxv, hyv, hx, hy⟩ := two_nb hdeg a v
    by_cases h1 : G.Adj v x <;> by_cases h2 : G.Adj v y
    · exact absurd (sq ha.ne h1 hx h2 hy) hxy
    · exact ⟨⟨x, h1, hx⟩, y, ha, hy, hyv, h2⟩
    · exact ⟨⟨y, h2, hy⟩, x, ha, hx, hxv, h1⟩
    · exact absurd (one ⟨ha, hx, hxv, h1⟩ ⟨ha, hy, hyv, h2⟩) hxy
  -- the parents of two neighbours of a child are partners
  have link : ∀ {a c x y p q : V}, Ch G v a c → G.Adj c x → G.Adj c y → x ≠ y → Ch G v p x →
      Ch G v q y → G.Adj p q := by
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
  have oth : ∀ {a c x : V}, Ch G v a x → G.Adj x c → ∃ e b, e ≠ c ∧ G.Adj x e ∧ Ch G v b e := by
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

end OMA.P_mse_1688329_R1_H2_R3_H1

theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R3.H1 := by
  intro V _ _ G _ hdeg ⟨v, hv⟩
  exact OMA.P_mse_1688329_R1_H2_R3_H1.radius_two hdeg v hv
