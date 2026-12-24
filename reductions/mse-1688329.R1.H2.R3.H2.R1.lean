import OMAReductions.R_mse_1688329_R1_H2_R3
import Mathlib

/-! Gluing two copies of a vertex set at one vertex.

H1 is the gluing construction. Let `v` lie in `S`, let every other vertex of `S` have at least three
neighbours in `S`, and let `v` have at least two. Two copies of `G[S]` that share only `v` form a
graph on `2 |S| - 1` vertices with minimum degree at least three. Each of its cycles stays in one
copy, so it has a cycle of power of two length only if `G` has one.

H2 is the core that remains. It is still the full strength of the open Erdos-Gyarfas conjecture. The
facts it adds are proved below for every minimal counterexample. The new ones are that such a set
`S` has more than half of the vertices, that there is no bridge, and that a cut vertex has degree
four and splits the other vertices into two parts of equal size. In particular a minimal
counterexample without a vertex of degree four has no cut vertex. -/
-- Credit: @bigdegenenergy

namespace OMA.R_mse_1688329_R1_H2_R3_H2_R1
open OMA.S_mse_1688329

/-- Two copies of `G[S]` glued at `v`. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (S : Finset V) (v : V), v ∈ S →
  (∀ u ∈ S, u ≠ v → 3 ≤ (G.neighborFinset u ∩ S).card) →
  2 ≤ (G.neighborFinset v ∩ S).card →
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U) (J : SimpleGraph U)
    (_ : DecidableRel J.Adj), Fintype.card U + 1 = 2 * S.card ∧ (∀ u, 3 ≤ J.degree u) ∧
      (HasPowerOfTwoCycle J → HasPowerOfTwoCycle G)

/-- The remaining core, with the structure that minimality gives. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj],
  (∀ v, 3 ≤ G.degree v) →
  (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w ∧ ∀ u, G.Adj v u → ¬ G.Adj u w) →
  (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
    (J : SimpleGraph U) [DecidableRel J.Adj],
    (Fintype.card U < Fintype.card V ∨
      (Fintype.card U = Fintype.card V ∧ ∑ u, J.degree u < ∑ v, G.degree v)) →
    (∀ u, 3 ≤ J.degree u) → HasPowerOfTwoCycle J) →
  -- two distinct vertices have at most one common neighbour
  (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
  -- every edge has an end of degree three
  (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  -- no proper nonempty set induces minimum degree three
  (∀ S : Finset V, S.Nonempty → (∀ u ∈ S, 3 ≤ (G.neighborFinset u ∩ S).card) →
    S = Finset.univ) →
  -- a set that fails this at one vertex only has more than half of the vertices
  (∀ (S : Finset V) (v : V), v ∈ S →
    (∀ u ∈ S, u ≠ v → 3 ≤ (G.neighborFinset u ∩ S).card) →
    2 ≤ (G.neighborFinset v ∩ S).card → Fintype.card V + 1 ≤ 2 * S.card) →
  -- connected without a bridge
  G.Connected →
  (∀ a b, G.Adj a b → (G.deleteEdges {s(a, b)}).Reachable a b) →
  -- a cut vertex has degree four and is balanced
  (∀ (S T : Finset V) (v : V), S ∩ T = {v} → S ∪ T = Finset.univ → S ≠ {v} → T ≠ {v} →
    (∀ x ∈ S, ∀ y ∈ T, x ≠ v → y ≠ v → ¬ G.Adj x y) →
    G.degree v = 4 ∧ 2 * S.card = Fintype.card V + 1 ∧ 2 * T.card = Fintype.card V + 1) →
  HasPowerOfTwoCycle G

theorem four {V : Type} (G : SimpleGraph V) {v a w b : V}
    (ha : G.Adj v a) (haw : G.Adj a w) (hb : G.Adj v b) (hbw : G.Adj b w)
    (hab : a ≠ b) (hw : w ≠ v) : HasPowerOfTwoCycle G := by
  let c : G.Walk v v := .cons ha (.cons haw (.cons hbw.symm (.cons hb.symm .nil)))
  refine ⟨v, c, 2, ?_, rfl⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by change 3 ≤ 4; decide⟩
  simp [c, SimpleGraph.Walk.isPath_def, ha.ne.symm, haw.ne, hb.ne.symm, hbw.ne.symm, hab, hw]

theorem lift {V W : Type} {K : SimpleGraph W} {G : SimpleGraph V} (f : K →g G)
    (hf : Function.Injective f) (h : HasPowerOfTwoCycle K) : HasPowerOfTwoCycle G := by
  obtain ⟨u, p, k, hp, hk⟩ := h
  exact ⟨f u, p.map f, k, hp.map hf, by rw [SimpleGraph.Walk.length_map, hk]⟩

/-- A cut vertex splits the graph evenly and has degree four. -/
theorem cut {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (hcrit : ∀ S : Finset V, S.Nonempty → (∀ u ∈ S, 3 ≤ (G.neighborFinset u ∩ S).card) →
      S = Finset.univ)
    (hhalf : ∀ (S : Finset V) (v : V), v ∈ S →
      (∀ u ∈ S, u ≠ v → 3 ≤ (G.neighborFinset u ∩ S).card) →
      2 ≤ (G.neighborFinset v ∩ S).card → Fintype.card V + 1 ≤ 2 * S.card)
    (S T : Finset V) (v : V) (hST : S ∩ T = {v}) (hU : S ∪ T = Finset.univ)
    (hS : S ≠ {v}) (hT : T ≠ {v})
    (hno : ∀ x ∈ S, ∀ y ∈ T, x ≠ v → y ≠ v → ¬ G.Adj x y) :
    G.degree v = 4 ∧ 2 * S.card = Fintype.card V + 1 ∧ 2 * T.card = Fintype.card V + 1 := by
  have hv : v ∈ S ∧ v ∈ T := Finset.mem_inter.mp (hST ▸ Finset.mem_singleton_self v)
  have hcard : S.card + T.card = Fintype.card V + 1 := by
    have := Finset.card_union_add_card_inter S T
    rw [hU, hST, Finset.card_univ, Finset.card_singleton] at this
    exact this.symm
  -- facts for one side, used for both
  have side : ∀ A B : Finset V, A ∩ B = {v} → A ∪ B = Finset.univ → A ≠ {v} → B ≠ {v} →
      (∀ x ∈ A, ∀ y ∈ B, x ≠ v → y ≠ v → ¬ G.Adj x y) → v ∈ A →
      (∀ u ∈ A, u ≠ v → 3 ≤ (G.neighborFinset u ∩ A).card) ∧
      (G.neighborFinset v ∩ A).card ≤ 2 ∧
      ((G.neighborFinset v ∩ A).card = 1 → Fintype.card V + 3 ≤ 2 * A.card) := by
    intro A B hAB hAU hA hB hn hvA
    have hin : ∀ u ∈ A, u ≠ v → G.neighborFinset u ⊆ A := by
      intro u hu huv t ht
      by_contra htA
      have htB : t ∈ B := by
        have : t ∈ A ∪ B := hAU ▸ Finset.mem_univ t
        exact (Finset.mem_union.mp this).resolve_left htA
      exact hn u hu t htB huv (fun h => htA (h ▸ hvA)) ((G.mem_neighborFinset u t).mp ht)
    have h3 : ∀ u ∈ A, u ≠ v → 3 ≤ (G.neighborFinset u ∩ A).card := by
      intro u hu huv
      rw [Finset.inter_eq_left.mpr (hin u hu huv), SimpleGraph.card_neighborFinset_eq_degree]
      exact hdeg u
    refine ⟨h3, ?_, ?_⟩
    · by_contra hc
      have hAuniv := hcrit A ⟨v, hvA⟩ (fun u hu => by
        by_cases huv : u = v
        · subst huv; omega
        · exact h3 u hu huv)
      rw [hAuniv, Finset.univ_inter] at hAB
      exact hB hAB
    · intro h1
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hx' : x ∈ G.neighborFinset v ∩ A := hx ▸ Finset.mem_singleton_self x
      obtain ⟨hx1, hxA⟩ := Finset.mem_inter.mp hx'
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx1
      have key := hhalf (A.erase v) x (Finset.mem_erase.mpr ⟨hvx.ne.symm, hxA⟩) (by
        intro u hu hux
        obtain ⟨huv, huA⟩ := Finset.mem_erase.mp hu
        refine (h3 u huA huv).trans (Finset.card_le_card ?_)
        intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_inter.mp ht
        refine Finset.mem_inter.mpr ⟨ht1, Finset.mem_erase.mpr ⟨?_, ht2⟩⟩
        rintro rfl
        have : u ∈ G.neighborFinset t ∩ A := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset t u).mpr ((G.mem_neighborFinset u t).mp ht1).symm, huA⟩
        rw [hx] at this
        exact hux (Finset.mem_singleton.mp this)) (by
        have h := h3 x hxA hvx.ne.symm
        have h2 : (G.neighborFinset x ∩ A).erase v ⊆ G.neighborFinset x ∩ A.erase v := by
          intro t ht
          obtain ⟨h4, h5⟩ := Finset.mem_erase.mp ht
          obtain ⟨h6, h7⟩ := Finset.mem_inter.mp h5
          exact Finset.mem_inter.mpr ⟨h6, Finset.mem_erase.mpr ⟨h4, h7⟩⟩
        have h8 := Finset.card_le_card h2
        have h9 := Finset.pred_card_le_card_erase (s := G.neighborFinset x ∩ A) (a := v)
        omega)
      have := Finset.card_erase_add_one hvA
      omega
  obtain ⟨a1, a2, a3⟩ := side S T hST hU hS hT hno hv.1
  obtain ⟨b1, b2, b3⟩ := side T S (by rw [Finset.inter_comm]; exact hST)
    (by rw [Finset.union_comm]; exact hU) hT hS
    (fun x hx y hy h1 h2 h3 => hno y hy x hx h2 h1 h3.symm) hv.2
  have hsum : (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ T).card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint,
      ← Finset.inter_union_distrib_left, hU, Finset.inter_univ]
    rw [Finset.disjoint_left]
    intro t h1 h2
    have : t ∈ S ∩ T := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp h1).2, (Finset.mem_inter.mp h2).2⟩
    rw [hST, Finset.mem_singleton] at this
    subst this
    exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h1).1)
  have hd := hdeg v
  have a4 := hhalf S v hv.1 a1
  have b4 := hhalf T v hv.2 b1
  by_cases hs : (G.neighborFinset v ∩ S).card = 1
  · have := a3 hs
    have := b4 (by omega)
    omega
  · by_cases ht : (G.neighborFinset v ∩ T).card = 1
    · have := b3 ht
      have := a4 (by omega)
      omega
    · have := a4 (by omega)
      have := b4 (by omega)
      omega

theorem main : H1 → H2 → OMA.R_mse_1688329_R1_H2_R3.H2 := by
  intro h1 h2 V _ _ _ G _ hdeg hfar hmin
  classical
  by_contra hno
  have hcod : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 := by
    intro a b hab
    by_contra hc
    obtain ⟨c, hc1, d, hd1, hcd⟩ := Finset.one_lt_card.mp (not_le.mp hc)
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hc1 hd1
    exact hno (four G hc1.1 hc1.2.symm hd1.1 hd1.2.symm hcd hab.symm)
  have hedge : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3 := by
    intro a b hab
    by_contra hc
    push Not at hc
    have ha := hdeg a
    have hb := hdeg b
    let J : SimpleGraph V := G.deleteEdges {s(a, b)}
    have hJG : J ≤ G := SimpleGraph.deleteEdges_le _
    have hJ : ∀ x y, G.Adj x y → s(x, y) ≠ s(a, b) → J.Adj x y := by
      intro x y h h'
      exact SimpleGraph.deleteEdges_adj.mpr ⟨h, by simpa using h'⟩
    have hge : ∀ x y, (G.neighborFinset x).erase y ⊆ J.neighborFinset x →
        G.degree x ≤ J.degree x + 1 := by
      intro x y h
      have := Finset.card_le_card h
      have h' := Finset.pred_card_le_card_erase (s := G.neighborFinset x) (a := y)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at this h'
      omega
    have hda : G.degree a ≤ J.degree a + 1 := hge a b (by
      intro t ht
      obtain ⟨t1, t2⟩ := Finset.mem_erase.mp ht
      refine (J.mem_neighborFinset a t).mpr (hJ a t ((G.mem_neighborFinset a t).mp t2) ?_)
      intro h
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
      · exact t1 h
      · exact hab.ne h)
    have hdb : G.degree b ≤ J.degree b + 1 := hge b a (by
      intro t ht
      obtain ⟨t1, t2⟩ := Finset.mem_erase.mp ht
      refine (J.mem_neighborFinset b t).mpr (hJ b t ((G.mem_neighborFinset b t).mp t2) ?_)
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩
      · exact hab.ne h.symm
      · exact t1 h)
    have hle : ∀ x, J.degree x ≤ G.degree x := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun t ht => ?_
      exact (G.mem_neighborFinset x t).mpr (hJG ((J.mem_neighborFinset x t).mp ht))
    have hlt : J.degree a < G.degree a := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_lt_card ⟨fun t ht => (G.mem_neighborFinset a t).mpr
        (hJG ((J.mem_neighborFinset a t).mp ht)), fun h => ?_⟩
      have := (J.mem_neighborFinset a b).mp (h ((G.mem_neighborFinset a b).mpr hab))
      exact (SimpleGraph.deleteEdges_adj.mp this).2 rfl
    have hJ3 : ∀ x, 3 ≤ J.degree x := by
      intro x
      by_cases hxa : x = a
      · subst hxa; omega
      by_cases hxb : x = b
      · subst hxb; omega
      refine (hdeg x).trans ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun t ht => ?_
      refine (J.mem_neighborFinset x t).mpr (hJ x t ((G.mem_neighborFinset x t).mp ht) ?_)
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hxa h
      · exact hxb h
    refine hno (lift (SimpleGraph.Hom.ofLE hJG) (fun _ _ h => h) (hmin V J (Or.inr ⟨rfl, ?_⟩) hJ3))
    exact Finset.sum_lt_sum (fun x _ => hle x) ⟨a, Finset.mem_univ a, hlt⟩
  have hcrit : ∀ S : Finset V, S.Nonempty →
      (∀ u ∈ S, 3 ≤ (G.neighborFinset u ∩ S).card) → S = Finset.univ := by
    intro S hS hd
    by_contra hSU
    let J : SimpleGraph S := G.comap Subtype.val
    haveI : Nonempty S := hS.to_subtype
    refine hno (lift (⟨Subtype.val, fun h => h⟩ : J →g G) Subtype.val_injective
      (hmin S J (Or.inl ?_) ?_))
    · rw [Fintype.card_coe, ← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSU)
    · intro u
      refine (hd u.1 u.2).trans ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_map (Function.Embedding.subtype _)]
      refine Finset.card_le_card fun t ht => ?_
      obtain ⟨t1, t2⟩ := Finset.mem_inter.mp ht
      exact Finset.mem_map.mpr ⟨⟨t, t2⟩,
        (J.mem_neighborFinset u ⟨t, t2⟩).mpr ((G.mem_neighborFinset u.1 t).mp t1), rfl⟩
  have hhalf : ∀ (S : Finset V) (v : V), v ∈ S →
      (∀ u ∈ S, u ≠ v → 3 ≤ (G.neighborFinset u ∩ S).card) →
      2 ≤ (G.neighborFinset v ∩ S).card → Fintype.card V + 1 ≤ 2 * S.card := by
    intro S v hv h3 h22
    by_contra hc
    obtain ⟨U, _, _, _, J, _, hU, hJ, hJG⟩ := h1 V G S v hv h3 h22
    exact hno (hJG (hmin U J (Or.inl (by omega)) hJ))
  have hconn : G.Connected := by
    obtain ⟨r⟩ := (inferInstance : Nonempty V)
    have hreach : ∀ w, G.Reachable r w := by
      have := hcrit (Finset.univ.filter fun w => G.Reachable r w)
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl r⟩⟩ (by
          intro u hu
          have hu' := (Finset.mem_filter.mp hu).2
          have h := hdeg u
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
          refine h.trans (Finset.card_le_card fun t ht => ?_)
          exact Finset.mem_inter.mpr ⟨ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hu'.trans ((G.mem_neighborFinset _ _).mp ht).reachable⟩⟩)
      intro w
      exact (Finset.mem_filter.mp ((Finset.ext_iff.mp this w).2 (Finset.mem_univ w))).2
    exact SimpleGraph.Connected.mk fun x y => (hreach x).symm.trans (hreach y)
  have hbridge : ∀ a b, G.Adj a b → (G.deleteEdges {s(a, b)}).Reachable a b := by
    intro a b hab
    by_contra hc
    have side : ∀ x y, G.Adj x y → ¬ (G.deleteEdges {s(x, y)}).Reachable x y →
        Fintype.card V + 1 ≤
          2 * (Finset.univ.filter fun w => (G.deleteEdges {s(x, y)}).Reachable x w).card := by
      intro x y hxy hn
      have hstep : ∀ u t, (G.deleteEdges {s(x, y)}).Reachable x u → G.Adj u t →
          s(u, t) ≠ s(x, y) → (G.deleteEdges {s(x, y)}).Reachable x t := by
        intro u t hu hut hne
        exact hu.trans (SimpleGraph.Adj.reachable
          (SimpleGraph.deleteEdges_adj.mpr ⟨hut, by simpa using hne⟩))
      refine hhalf _ x (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x⟩) ?_ ?_
      · intro u hu hux
        have hu' := (Finset.mem_filter.mp hu).2
        have h := hdeg u
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
        refine h.trans (Finset.card_le_card fun t ht => ?_)
        refine Finset.mem_inter.mpr ⟨ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hstep u t hu' ((G.mem_neighborFinset _ _).mp ht) ?_⟩⟩
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hux h
        · exact hn (h ▸ hu')
      · have h := hdeg x
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
        have h' := Finset.pred_card_le_card_erase (s := G.neighborFinset x) (a := y)
        refine le_trans (by omega) (Finset.card_le_card
          (s := (G.neighborFinset x).erase y) fun t ht => ?_)
        obtain ⟨t1, t2⟩ := Finset.mem_erase.mp ht
        refine Finset.mem_inter.mpr ⟨t2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hstep x t (SimpleGraph.Reachable.refl x) ((G.mem_neighborFinset _ _).mp t2) ?_⟩⟩
        intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
        · exact t1 h
        · exact hxy.ne h
    have ha := side a b hab hc
    have hb := side b a hab.symm (by rw [Sym2.eq_swap]; exact fun h => hc h.symm)
    rw [show s(b, a) = s(a, b) from Sym2.eq_swap] at hb
    have hdis : Disjoint
        (Finset.univ.filter fun w => (G.deleteEdges {s(a, b)}).Reachable a w)
        (Finset.univ.filter fun w => (G.deleteEdges {s(a, b)}).Reachable b w) := by
      rw [Finset.disjoint_left]
      intro t t1 t2
      exact hc ((Finset.mem_filter.mp t1).2.trans (Finset.mem_filter.mp t2).2.symm)
    have := Finset.card_le_univ
      ((Finset.univ.filter fun w => (G.deleteEdges {s(a, b)}).Reachable a w) ∪
        (Finset.univ.filter fun w => (G.deleteEdges {s(a, b)}).Reachable b w))
    rw [Finset.card_union_of_disjoint hdis] at this
    omega
  exact hno (h2 V G hdeg hfar hmin hcod hedge hcrit hhalf hconn hbridge
    (fun S T v a b c d e => cut G hdeg hcrit hhalf S T v a b c d e))

end OMA.R_mse_1688329_R1_H2_R3_H2_R1
