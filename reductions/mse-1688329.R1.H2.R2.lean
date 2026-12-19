import OMAReductions.R_mse_1688329_R1

/-!
# Edge and vertex reductions and cycle doubling for Erdős–Gyárfás

Induct on order and then edge count. A smallest counterexample
has a cubic endpoint on every edge and a cubic neighbor at every
vertex. Double-counting incidences gives at least two-thirds cubic
vertices. A cycle doubles along prescribed two-edge paths when the
middle vertices are distinct and avoid the original vertices.
This excludes any two-subdivision of a smaller minimum-degree-three
graph in a counterexample of least order.

Credit: @pRizz. The structural reductions implement parts of the
minimal-counterexample analysis of Carr and Ducoffe–Dumitru
(arXiv:2609.28594). The incidence count is also discussed by Bisch.
-/

namespace OMA.R_mse_1688329_R1_H2_R2

/-! Edge and vertex reductions for a minimum-degree-three graph. -/

open Finset SimpleGraph OMA.S_mse_1688329
namespace GyarfasCore

theorem cycles_mono {V : Type*} {G H : SimpleGraph V} (h : H ≤ G) :
    HasPowerOfTwoCycle H → HasPowerOfTwoCycle G := by
  rintro ⟨u,p,k,hp,hl⟩
  exact ⟨u,p.mapLe h,k,(Walk.isCycle_mapLe h).2 hp,by simpa using hl⟩

theorem cycles_induce {V : Type*} (G : SimpleGraph V) (s : Set V) :
    HasPowerOfTwoCycle (G.induce s) → HasPowerOfTwoCycle G := by
  rintro ⟨u,p,k,hp,hl⟩
  let f : G.induce s →g G := ⟨Subtype.val,fun h => h⟩
  exact ⟨u.1,p.map f,k,hp.map (show Function.Injective f from Subtype.val_injective),
    by simpa using hl⟩

theorem delete_high_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (hmin : ∀ v, 3 ≤ G.degree v) (hx : 4 ≤ G.degree x) (hy : 4 ≤ G.degree y) :
    ∀ v, 3 ≤ (G.deleteEdges {s(x,y)}).degree v := by
  classical
  let J := G.deleteEdges {s(x,y)}
  have hsub (v w : V) (h : ∀ z, G.Adj v z → z ≠ w → s(v,z) ≠ s(x,y)) :
      (G.neighborFinset v).erase w ⊆ J.neighborFinset v := by
    intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    have hadj := (G.mem_neighborFinset _ _).1 hz
    exact (J.mem_neighborFinset _ _).2
      (SimpleGraph.deleteEdges_adj.mpr ⟨hadj,by simpa using h z hadj hne⟩)
  intro v
  change 3 ≤ J.degree v
  by_cases hvx : v=x
  · subst v
    have hsub := hsub x y (fun z hxz hz hEq => by
      rcases Sym2.eq_iff.mp hEq with h | h
      · exact hz h.2
      · exact hxy.ne h.1)
    have hcard := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hxy),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
    omega
  by_cases hvy : v=y
  · subst v
    have hsub := hsub y x (fun z hyz hz hEq => by
      rcases Sym2.eq_iff.mp hEq with h | h
      · exact hvx h.1
      · exact hz h.2)
    have hcard := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hxy.symm),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
    omega
  · have hsub : G.neighborFinset v ⊆ J.neighborFinset v := by
      intro z hz
      apply (J.mem_neighborFinset _ _).2
      refine SimpleGraph.deleteEdges_adj.mpr ⟨(G.mem_neighborFinset _ _).1 hz,?_⟩
      intro he
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with h | h
      · exact hvx h.1
      · exact hvy h.1
    have hc := card_le_card hsub
    simpa only [card_neighborFinset_eq_degree] using (hmin v).trans hc

theorem card_edges_delete_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    (G.deleteEdges {s(x,y)}).edgeFinset.card < G.edgeFinset.card := by
  classical
  have hm : s(x,y) ∈ G.edgeFinset := by simpa using hxy
  apply card_lt_card
  apply ssubset_iff_subset_not_subset.mpr
  refine ⟨?_,?_⟩
  · intro e he
    have h := mem_edgeFinset.mp he
    rw [edgeSet_deleteEdges] at h
    exact mem_edgeFinset.mpr h.1
  · intro h
    have hh := mem_edgeFinset.mp (h hm)
    rw [edgeSet_deleteEdges] at hh
    exact hh.2 (Set.mem_singleton _)

theorem delete_vertex_preserves_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hmin : ∀ w, 3 ≤ G.degree w) (hall : ∀ w, G.Adj v w → 4 ≤ G.degree w) :
    ∀ w : {u : V // u ≠ v}, 3 ≤ (G.induce {u | u ≠ v}).degree w := by
  classical
  intro w
  let s : Set V := {u | u ≠ v}
  have he : ((G.induce s).neighborFinset w).map (Function.Embedding.subtype (· ∈ s)) =
      (G.neighborFinset w).erase v := by
    rw [map_neighborFinset_induce]
    ext z
    simp [s,and_comm]
  have hc := congrArg Finset.card he
  rw [card_map,card_neighborFinset_eq_degree] at hc
  change 3 ≤ (G.induce s).degree w
  rw [hc]
  by_cases hw : G.Adj v w
  · rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hw.symm),card_neighborFinset_eq_degree]
    have := hall w hw
    omega
  · rw [erase_eq_of_notMem (fun hm => hw ((G.mem_neighborFinset _ _).1 hm).symm),
      card_neighborFinset_eq_degree]
    exact hmin w

theorem card_excluding_vertex {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V // w ≠ v} < Fintype.card V := by
  classical
  apply Fintype.card_lt_of_injective_not_surjective
    (fun w : {w : V // w ≠ v} => w.val) Subtype.val_injective
  intro h
  obtain ⟨w,hw⟩ := h v
  exact w.property hw

end GyarfasCore

/-! Double-counting the edges between cubic and high-degree vertices. -/

open Finset SimpleGraph

namespace GyarfasCore

theorem cubic_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmin : ∀ v, 3 ≤ G.degree v)
    (hedge : ∀ v w, G.Adj v w → G.degree v = 3 ∨ G.degree w = 3)
    (hnear : ∀ v, ∃ w, G.Adj v w ∧ G.degree w = 3) :
    2*Fintype.card V ≤ 3*((univ : Finset V).filter (fun v => G.degree v = 3)).card := by
  classical
  let L := (univ : Finset V).filter (fun v => G.degree v = 3)
  let H := (univ : Finset V).filter (fun v => G.degree v ≠ 3)
  have hc : L.card+H.card = Fintype.card V := by
    simpa only [L,H,card_univ] using
      (card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => G.degree v = 3))
  have hrow (v : V) (hv : v ∈ H) :
      ∑ w ∈ L, (if G.Adj v w then 1 else 0) = G.degree v := by
    have heq : L.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp only [mem_filter, L, mem_univ, true_and, mem_neighborFinset]
      exact ⟨fun h => h.2,fun hw => ⟨(hedge v w hw).resolve_left (mem_filter.mp hv).2,hw⟩⟩
    rw [← card_filter, heq, card_neighborFinset_eq_degree]
  have hcol (w : V) (hw : w ∈ L) :
      ∑ v ∈ H, (if G.Adj v w then 1 else 0) ≤ 2 := by
    obtain ⟨x,hx,h3⟩ := hnear w
    have hsub : H.filter (fun v => G.Adj v w) ⊆ (G.neighborFinset w).erase x := by
      intro v hv
      obtain ⟨hH,hadj⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨(fun hvx => (mem_filter.mp hH).2 (hvx ▸ h3)),
        (G.mem_neighborFinset _ _).2 hadj.symm⟩
    have hh := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset _ _).2 hx),card_neighborFinset_eq_degree,
      (mem_filter.mp hw).2] at hh
    rw [← card_filter]
    exact hh
  have hcount : 4*H.card ≤ 2*L.card := calc
    _ = ∑ _v ∈ H, 4 := by simp [mul_comm]
    _ ≤ ∑ v ∈ H, ∑ w ∈ L, (if G.Adj v w then 1 else 0) := by
      apply sum_le_sum
      intro v hv
      rw [hrow v hv]
      have hneq := (mem_filter.mp hv).2
      have h3 := hmin v
      omega
    _ = ∑ w ∈ L, ∑ v ∈ H, (if G.Adj v w then 1 else 0) := sum_comm
    _ ≤ ∑ _w ∈ L, 2 := sum_le_sum hcol
    _ = _ := by simp [mul_comm]
  change 2*Fintype.card V ≤ 3*L.card
  omega

end GyarfasCore

/-! Cycle lifting through an injective, vertex-disjoint middle assignment. -/

open SimpleGraph OMA.S_mse_1688329
namespace GyarfasDouble

variable {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
variable (f : U ↪ V) (g : Sym2 U → V)
variable (hl : ∀ {u v}, H.Adj u v → G.Adj (f u) (g s(u,v)))
variable (hr : ∀ {u v}, H.Adj u v → G.Adj (g s(u,v)) (f v))

/- Replace each edge by its prescribed two-edge path, retaining both support lists. -/
include hl hr in
private theorem exists_lift {u v : U} (p : H.Walk u v) :
    ∃ q : G.Walk (f u) (f v), q.length = 2*p.length ∧
      q.support.Perm (p.support.map f ++ p.edges.map g) ∧
      q.support.tail.Perm (p.support.tail.map f ++ p.edges.map g) := by
  induction p with
  | nil => exact ⟨.nil,rfl,by simp,by simp⟩
  | @cons u u' v h p ih =>
    obtain ⟨q,hq,hfull,_⟩ := ih
    let q' : G.Walk (f u) (f v) := .cons (hl h) (.cons (hr h) q)
    have hperm := (List.Perm.cons (g s(u,u')) hfull).trans List.perm_middle.symm
    refine ⟨q',?_,?_,?_⟩
    · simp only [q', Walk.length_cons, hq]
      omega
    · simp only [q', Walk.support_cons, Walk.edges_cons, List.map_cons, List.cons_append]
      exact List.Perm.cons (f u) hperm
    · simp only [q', Walk.support_cons, Walk.edges_cons, List.map_cons, List.tail_cons]
      exact hperm

include hl hr in
theorem cycle_lift {u : U} (p : H.Walk u u) (hp : p.IsCycle)
    (hinj : Set.InjOn g H.edgeSet) (hdis : ∀ u e, e ∈ H.edgeSet → f u ≠ g e) :
    ∃ q : G.Walk (f u) (f u), q.IsCycle ∧ q.length = 2*p.length := by
  obtain ⟨q,hlen,_,hperm⟩ := exists_lift f g hl hr p
  have hf : (p.support.tail.map f).Nodup := hp.support_nodup.map f.injective
  have hg : (p.edges.map g).Nodup := hp.edges_nodup.map_on
    (fun a ha b hb he => hinj (p.edges_subset_edgeSet ha) (p.edges_subset_edgeSet hb) he)
  have hd : List.Disjoint (p.support.tail.map f) (p.edges.map g) := by
    intro z hz hu
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    obtain ⟨e,he,heq⟩ := List.mem_map.mp hu
    exact hdis a e (p.edges_subset_edgeSet he) heq.symm
  have hnd := hperm.nodup_iff.mpr (List.nodup_append'.mpr ⟨hf,hg,hd⟩)
  have hlenP := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  have hlenQ : 3 ≤ q.length := by omega
  refine ⟨q, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,hlenQ⟩, hlen⟩
  apply Walk.IsPath.mk'
  have hn : ¬ q.Nil := by
    intro h
    have hz := Walk.length_eq_zero_iff.mpr h
    omega
  rw [Walk.support_tail_of_not_nil _ hn]
  exact hnd

include hl hr in
theorem power_cycle_lift (hinj : Set.InjOn g H.edgeSet)
    (hdis : ∀ u e, e ∈ H.edgeSet → f u ≠ g e) :
    HasPowerOfTwoCycle H → HasPowerOfTwoCycle G := by
  rintro ⟨u,p,k,hp,hk⟩
  obtain ⟨q,hq,hlength⟩ := cycle_lift f g hl hr p hp hinj hdis
  refine ⟨f u,q,k+1,hq,?_⟩
  rw [hlength,hk,pow_succ,mul_comm]

end GyarfasDouble

/-! Reduction to cubic graphs and a sparse noncubic minimal-counterexample core. -/

open Finset SimpleGraph OMA.S_mse_1688329 GyarfasCore GyarfasDouble

/-- The cubic case. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → HasPowerOfTwoCycle G

/-- Noncubic counterexample cores, with no smaller degree-three graph
represented by paths of length two with distinct middle vertices. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    (∃ v, 4 ≤ G.degree v) →
    (∀ v w, G.Adj v w → G.degree v = 3 ∨ G.degree w = 3) →
    (∀ v, ∃ w, G.Adj v w ∧ G.degree w = 3) →
    2*Fintype.card V ≤ 3*((univ : Finset V).filter (fun v => G.degree v = 3)).card →
    (∀ u (p : G.Walk u u), p.IsCycle → p.length ≠ 4) →
    (∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (J : SimpleGraph U) [DecidableRel J.Adj],
      Fintype.card U < Fintype.card V → (∀ u, 3 ≤ J.degree u) →
      ∀ (f : U ↪ V) (g : Sym2 U → V),
      Set.InjOn g J.edgeSet → (∀ u e, e ∈ J.edgeSet → f u ≠ g e) →
      (∀ u v, J.Adj u v → G.Adj (f u) (g s(u,v)) ∧ G.Adj (g s(u,v)) (f v)) → False) →
    HasPowerOfTwoCycle G

theorem allGraphs (hcubic : H1) (hmixed : H2) (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v, 3 ≤ G.degree v) → HasPowerOfTwoCycle G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ G _ hn hmin
    classical
    have hEdges (m : ℕ) :
        ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
          H.edgeFinset.card = m → (∀ v, 3 ≤ H.degree v) → HasPowerOfTwoCycle H := by
      induction m using Nat.strong_induction_on with
      | _ m eh =>
        intro H _ hem hminH
        by_contra hnocyc
        by_cases hadj : ∃ x y, H.Adj x y ∧ 4 ≤ H.degree x ∧ 4 ≤ H.degree y
        · obtain ⟨x,y,hxy,hx,hy⟩ := hadj
          let J := H.deleteEdges {s(x,y)}
          have hj : J.edgeFinset.card < m := by
            rw [←hem]
            exact card_edges_delete_one H hxy
          have hmJ : ∀ v, 3 ≤ J.degree v := delete_high_edge H hxy hminH hx hy
          exact hnocyc (cycles_mono (H.deleteEdges_le _) (eh _ hj J rfl hmJ))
        by_cases hvertex : ∃ v, ∀ w, H.Adj v w → 4 ≤ H.degree w
        · obtain ⟨v,hv⟩ := hvertex
          let s : Set V := {w | w ≠ v}
          let J := H.induce s
          have hd : 0 < (H.neighborFinset v).card := by
            rw [card_neighborFinset_eq_degree]
            exact (by decide : 0 < 3).trans_le (hminH v)
          obtain ⟨w,hw⟩ := card_pos.mp hd
          let _ : Nonempty s := ⟨⟨w,((H.mem_neighborFinset _ _).1 hw).ne.symm⟩⟩
          have hj : Fintype.card s < n := by
            rw [←hn]
            exact card_excluding_vertex v
          have hJ : ∀ w, 3 ≤ J.degree w := delete_vertex_preserves_three H v hminH hv
          exact hnocyc (cycles_induce H s (ih _ hj s J rfl hJ))
        have hedge (v w : V) (ha : H.Adj v w) : H.degree v = 3 ∨ H.degree w = 3 := by
          by_contra! hbad
          exact hadj ⟨v,w,ha,by have := hminH v; omega,by have := hminH w; omega⟩
        have hnear (v : V) : ∃ w, H.Adj v w ∧ H.degree w = 3 := by
          by_contra! hbad
          exact hvertex ⟨v,fun w hw => by
            have := hminH w
            have := hbad w hw
            omega⟩
        by_cases hc : ∀ v, H.degree v = 3
        · exact hnocyc (hcubic V H hc)
        · have hhigh : ∃ v, 4 ≤ H.degree v := by
            push Not at hc
            obtain ⟨v,hv⟩ := hc
            exact ⟨v,by have := hminH v; omega⟩
          apply hnocyc
          apply hmixed V H hminH hhigh hedge hnear (cubic_count H hminH hedge hnear)
          · intro u p hp hl
            exact hnocyc ⟨u,p,2,hp,hl.trans (by decide : 4 = 2^2)⟩
          · intro U _ _ _ J _ hlt hJ f g hi hdis hs
            have hlt' : Fintype.card U < n := hn ▸ hlt
            have hh := ih _ hlt' U J rfl hJ
            exact hnocyc (power_cycle_lift f g (fun h => (hs _ _ h).1)
              (fun h => (hs _ _ h).2) hi hdis hh)
    exact hEdges _ G rfl hmin

theorem main : H1 → H2 → OMA.R_mse_1688329_R1.H2 := by
  intro hcubic hmixed V _ _ _ G _ hmin _
  exact allGraphs hcubic hmixed (Fintype.card V) V G rfl hmin

end OMA.R_mse_1688329_R1_H2_R2
