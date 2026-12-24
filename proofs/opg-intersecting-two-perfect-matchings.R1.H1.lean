import OMAReductions.R_opg_intersecting_two_perfect_matchings_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace OMA.CubicMatching

open Finset SimpleGraph

variable {V : Type}

private noncomputable def arcs (G : SimpleGraph V) (s t : Finset V) : Finset (V × V) := by
  classical
  exact (s ×ˢ t).filter (fun e => G.Adj e.1 e.2)

private theorem mem_arcs {G : SimpleGraph V} {s t : Finset V} {e : V × V} :
    e ∈ arcs G s t ↔ e.1 ∈ s ∧ e.2 ∈ t ∧ G.Adj e.1 e.2 := by
  classical
  simp [arcs, and_assoc]

variable [Fintype V] [DecidableEq V]

private theorem card_arcs_out (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsRegularOfDegree 3) (s : Finset V) :
    (arcs G s univ).card = 3 * s.card := by
  rw [arcs, filter_congr_decidable, card_filter, sum_product]
  simp [← neighborFinset_eq_filter, h.degree_eq, mul_comm]

private theorem arcs_card_swap (G : SimpleGraph V) (s t : Finset V) :
    (arcs G s t).card = (arcs G t s).card := by
  apply Finset.card_bijective Prod.swap (Equiv.prodComm V V).bijective
  rintro ⟨u,v⟩
  simp [mem_arcs, G.adj_comm v u, and_left_comm]

private theorem inside_even (G : SimpleGraph V) (s : Finset V) :
    Even (arcs G s s).card := by
  classical
  refine ⟨#((⊤ : G.Subgraph).induce s).spanningCoe.edgeFinset, ?_⟩
  rw [← two_mul, two_mul_card_edgeFinset]
  congr 1
  ext ⟨x, y⟩
  simp [mem_arcs]

private theorem arcs_split (G : SimpleGraph V) (s : Finset V) :
    (arcs G s s).card + (arcs G s sᶜ).card = (arcs G s univ).card := by
  classical
  have h (t : Finset V) :
      ((arcs G s univ).filter fun e => e.2 ∈ t) = arcs G s t := by
    ext e
    simp [mem_arcs, and_right_comm, and_assoc]
  have hf := (arcs G s univ).card_filter_add_card_filter_not (fun e => e.2 ∈ s)
  simpa only [← h s, ← h sᶜ, Finset.mem_compl] using hf

private theorem cut_ne_one (G : SimpleGraph V)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (s : Finset V) :
    (arcs G s sᶜ).card ≠ 1 := by
  intro h
  obtain ⟨⟨a,b⟩,ha⟩ := card_eq_one.mp h
  obtain ⟨a_in,b_not,hab⟩ := mem_arcs.mp (ha ▸ mem_singleton_self _)
  refine hb _ hab (isBridge_iff.2 fun ⟨w⟩ => ?_)
  obtain ⟨d, -, h1, h2⟩ := w.exists_boundary_dart s a_in (mem_compl.1 b_not)
  have hd := deleteEdges_adj.1 d.adj
  have hm := mem_arcs.mpr ⟨h1, mem_compl.2 h2, hd.1⟩
  rw [ha, mem_singleton] at hm
  simp_all

private theorem cut_large (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (s : Finset V) (hs : Odd s.card) : 3 ≤ (arcs G s sᶜ).card := by
  have hh := arcs_split G s
  rw [card_arcs_out G hr] at hh
  obtain ⟨k,hk⟩ := hs
  obtain ⟨l,hl⟩ := inside_even G s
  have hn := cut_ne_one G hb s
  omega

private theorem odd_components_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 3) (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (U : Set V) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard := by
  classical
  let H := (⊤ : G.Subgraph).deleteVerts U
  letI : Fintype H.verts := Fintype.ofFinite _
  letI : Fintype H.coe.ConnectedComponent := Fintype.ofFinite _
  let O := H.coe.oddComponents.toFinset
  let block (C : H.coe.ConnectedComponent) : Finset V := C.supp.toFinset.image Subtype.val
  let cut (C : H.coe.ConnectedComponent) := arcs G (block C) (block C)ᶜ
  have mem_block {C} {v : V} :
      v ∈ block C ↔ ∃ w : H.verts, w ∈ C.supp ∧ w.val = v := by
    simp [block]
  have adj_in (x y : H.verts) (hxy : G.Adj x.val y.val) : H.coe.Adj x y :=
    ⟨x.property, y.property, hxy⟩
  have card_block (C : H.coe.ConnectedComponent) : (block C).card = C.supp.ncard := by
    dsimp only [block]
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have hmin (C : H.coe.ConnectedComponent) (hC : C ∈ O) : 3 ≤ (cut C).card := by
    apply cut_large G hr hb
    rw [card_block]
    exact (Set.mem_toFinset.mp hC : C ∈ H.coe.oddComponents)
  have hdis : (O : Set H.coe.ConnectedComponent).PairwiseDisjoint cut := by
    intro C _ D _ hCD
    refine Finset.disjoint_left.mpr ?_
    intro e hC hD
    obtain ⟨x,hx,he⟩ := mem_block.mp (mem_arcs.mp hC).1
    obtain ⟨y,hy,he'⟩ := mem_block.mp (mem_arcs.mp hD).1
    have hxy : x = y := Subtype.ext (he.trans he'.symm)
    subst y
    exact hCD (ConnectedComponent.eq_of_common_vertex hx hy)
  have hsub : O.biUnion cut ⊆ arcs G univ U.toFinset := by
    intro e he
    obtain ⟨C,_,hC⟩ := Finset.mem_biUnion.mp he
    obtain ⟨h1,h2,h3⟩ := mem_arcs.mp hC
    refine mem_arcs.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.mpr ?_,h3⟩
    by_contra he2
    obtain ⟨x,hx,hxe⟩ := mem_block.mp h1
    let y : H.verts := ⟨e.2,Set.mem_univ _,he2⟩
    have hxy : H.coe.Adj x y := adj_in x y (by simpa only [hxe, y] using h3)
    have hyC := (C.mem_supp_congr_adj hxy).mp hx
    exact (Finset.mem_compl.mp h2) (mem_block.mpr ⟨y, hyC, rfl⟩)
  have hLo : 3 * O.card ≤ ∑ C ∈ O, (cut C).card := by
    simpa [Nat.mul_comm] using
      (Finset.sum_le_sum (s := O) (f := fun _ => (3 : ℕ)) (g := fun C => (cut C).card) hmin)
  have hHi : (∑ C ∈ O, (cut C).card) ≤ 3 * U.toFinset.card := calc
    _ = (O.biUnion cut).card := (Finset.card_biUnion hdis).symm
    _ ≤ (arcs G univ U.toFinset).card := Finset.card_le_card hsub
    _ = (arcs G U.toFinset univ).card := arcs_card_swap _ _ _
    _ = _ := card_arcs_out G hr _
  have ho : O.card = H.coe.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hu : U.toFinset.card = U.ncard := (Set.ncard_eq_toFinset_card' _).symm
  change H.coe.oddComponents.ncard ≤ U.ncard
  omega

end OMA.CubicMatching

open OMA.CubicMatching in
theorem OMA.solution : OMA.R_opg_intersecting_two_perfect_matchings_R1.H1 := by
  intro V _ G _ hr hb
  classical
  apply SimpleGraph.tutte.mpr
  exact fun U => (odd_components_bound G hr hb U).not_gt