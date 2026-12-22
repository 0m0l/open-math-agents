import OMAReductions.R_arxiv_1810_06660_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Hall

/-! Partial 1-factorizations of even-order sparse strongly regular graphs.
We formalize the diameter-two cut bound of Plesník and use Tutte's theorem to
find a matching even after bounded regular edge deletion. The remaining two
problems are packing k-2 colors beyond that bound and eliminating odd cycles
in the residual 2-factor by decreasing the number of monochromatic edges.
-/
/-! Finite diameter-two graphs have edge connectivity at least their minimum degree.
The cut is counted once, from its chosen side. -/
namespace SrgDiameterCut
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem count_outside (v : V) (s : Finset V) :
    ((G.neighborFinset v) \ s).card = ∑ w ∈ sᶜ, if G.Adj v w then 1 else 0 := by
  rw [Finset.sum_boole]
  congr 1
  ext w
  simp [and_comm]

theorem cut_complement (s : Finset V) :
    (∑ v ∈ s, ((G.neighborFinset v) \ s).card) =
    ∑ w ∈ sᶜ, ((G.neighborFinset w) \ sᶜ).card := by
  simp only [count_outside, compl_compl]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj v w
  · simp [h,h.symm]
  · have hrev : ¬ G.Adj w v := fun hvw => h hvw.symm
    simp only [if_neg h, if_neg hrev]

private theorem small_cut (s : Finset V) (k : ℕ) (hn : s.Nonempty) (hs : s.card ≤ k)
    (hdeg : ∀ v, k ≤ G.degree v) :
    k ≤ ∑ v ∈ s, ((G.neighborFinset v) \ s).card := by
  have hpoint : ∀ v ∈ s, k + 1 - s.card ≤ ((G.neighborFinset v) \ s).card := by
    intro v hv
    have hsub : G.neighborFinset v ∩ s ⊆ s := Finset.inter_subset_right
    have hstrict : (G.neighborFinset v ∩ s).card < s.card := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hsub).mpr ⟨v, hv, by simp⟩)
    have hsum := Finset.card_sdiff_add_card_inter (G.neighborFinset v) s
    rw [G.card_neighborFinset_eq_degree] at hsum
    have := hdeg v
    omega
  calc
    k ≤ s.card * (k+1-s.card) := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hs
      have hone : 1 ≤ s.card := Finset.card_pos.mpr hn
      have hmul := Nat.mul_le_mul_right t hone
      have hdiff : k+1-s.card=t+1 := by omega
      rw [hdiff]
      nlinarith only [hmul,ht]
    _ = ∑ _v ∈ s, (k+1-s.card) := by simp
    _ ≤ _ := Finset.sum_le_sum hpoint

private theorem interior (s : Finset V)
    (h : (∑ v ∈ s, ((G.neighborFinset v) \ s).card) < s.card) :
    ∃ v ∈ s, ∀ w, G.Adj v w → w ∈ s := by
  by_contra! hnone
  have hp (v : V) (hv : v ∈ s) : 1 ≤ ((G.neighborFinset v) \ s).card := by
    obtain ⟨w,hadj,hout⟩ := hnone v hv
    exact Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr hadj,hout⟩⟩
  have hsum := Finset.sum_le_sum hp
  exact h.not_ge (by simpa using hsum)

theorem degree_le_cut (s : Finset V) (hn : s.Nonempty) (hc : sᶜ.Nonempty)
    (k : ℕ) (hdeg : ∀ v, k ≤ G.degree v)
    (hdiam : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) :
    k ≤ ∑ v ∈ s, ((G.neighborFinset v) \ s).card := by
  by_contra! hcut
  have hcCut : (∑ w ∈ sᶜ, ((G.neighborFinset w) \ sᶜ).card) < k := by
    rwa [← cut_complement G s]
  have hlarge : k < s.card :=
    lt_of_not_ge (fun hs => hcut.not_ge (small_cut G s k hn hs hdeg))
  have hcLarge : k < sᶜ.card :=
    lt_of_not_ge (fun hs => hcCut.not_ge (small_cut G sᶜ k hc hs hdeg))
  obtain ⟨u,hu,hin⟩ := interior G s (hcut.trans hlarge)
  obtain ⟨v,hv,hout⟩ := interior G sᶜ (hcCut.trans hcLarge)
  have hv' := Finset.mem_compl.mp hv
  have hne : u ≠ v := fun eq => hv' (eq ▸ hu)
  obtain ⟨w,huw,hvw⟩ := hdiam u v hne (fun hadj => hv' (hin v hadj))
  exact Finset.mem_compl.mp (hout w hvw) (hin w huw)

theorem srg_degree_le_cut {n k l m : ℕ} (hsrg : G.IsSRGWith n k l m) (hm : 0 < m)
    (s : Finset V) (hn : s.Nonempty) (hc : sᶜ.Nonempty) :
    k ≤ ∑ v ∈ s, ((G.neighborFinset v) \ s).card := by
  apply degree_le_cut G s hn hc k (fun v => (hsrg.regular.degree_eq v).ge)
  intro u v hne hnot
  have hpos : 0 < Fintype.card (G.commonNeighbors u v) := by
    rw [hsrg.of_not_adj hne hnot]; exact hm
  obtain ⟨⟨w,hw⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨w,hw⟩


end SrgDiameterCut

open scoped BigOperators

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem srg_crossing_sum (S T : Finset V)
    (h : ∀ v ∈ S, ∀ w, G.Adj v w → w ∉ S → w ∈ T) (hdisj : Disjoint S T) :
    (∑ v ∈ S, ((G.neighborFinset v) \ S).card) =
      ∑ w ∈ T, ((G.neighborFinset w) ∩ S).card := by
  classical
  calc
    _ = ∑ v ∈ S, (T.filter (G.Adj v)).card := by
      apply Finset.sum_congr rfl
      intro v hv
      congr 1
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_filter, mem_neighborFinset]
      exact ⟨fun hw => ⟨h v hv w hw.1 hw.2, hw.1⟩,
        fun hw => ⟨hw.2, fun hwS => Finset.disjoint_left.mp hdisj hwS hw.1⟩⟩
    _ = ∑ w ∈ T, (S.filter (fun v => G.Adj v w)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w hw
      congr 1
      apply Finset.ext
      intro v
      simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset]
      exact and_comm.trans (and_congr_left' (G.adj_comm v w))

theorem srg_perfectMatching_of_cut {k : ℕ} (hk : 0 < k)
    (hreg : ∀ v, G.degree v = k) (heven : Even (Fintype.card V))
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      k ≤ ∑ v ∈ S, ((G.neighborFinset v) \ S).card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  apply tutte.mpr
  intro U
  rw [IsTutteViolator, not_lt]
  let H := ((⊤ : G.Subgraph).deleteVerts U).coe
  let T := U.toFinset
  let O := H.oddComponents.toFinset
  let vertices (C : H.ConnectedComponent) : Finset V :=
    C.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  have outside (v : ((⊤ : G.Subgraph).deleteVerts U).verts) : (v : V) ∉ U := v.2.2
  have outside_of_mem {C : H.ConnectedComponent} {v : V} (hv : v ∈ vertices C) : v ∉ U := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    exact outside x
  have crosses (C : H.ConnectedComponent) (v : V) (hv : v ∈ vertices C)
      (w : V) (hvw : G.Adj v w) (hw : w ∉ vertices C) : w ∈ T := by
    by_contra hwT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    let y : ((⊤ : G.Subgraph).deleteVerts U).verts :=
      ⟨w, Subgraph.deleteVerts_verts ▸ ⟨by simp, by simpa [T] using hwT⟩⟩
    have hxy : H.Adj x y := by
      apply Subgraph.Adj.coe
      exact Subgraph.deleteVerts_adj.mpr ⟨by simp, outside x, by simp, outside y, hvw⟩
    exact hw (Finset.mem_map.mpr ⟨y,
      Set.mem_toFinset.mpr ((C.mem_supp_congr_adj hxy).mp (Set.mem_toFinset.mp hx)), rfl⟩)
  have size (C : H.ConnectedComponent) : (vertices C).card = C.supp.ncard := by
    rw [show vertices C = C.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ from rfl, Finset.card_map]
    exact (Set.ncard_eq_toFinset_card' _).symm
  have proper (C : H.ConnectedComponent) (hC : C ∈ O) : vertices C ≠ Finset.univ := by
    intro hu
    have hmem : C ∈ H.oddComponents := (Set.mem_toFinset (s := H.oddComponents)).mp hC
    have hodd : Odd C.supp.ncard := hmem
    rw [← size C, hu, Finset.card_univ] at hodd
    exact (Nat.not_odd_iff_even.mpr heven) hodd
  have nonempty (C : H.ConnectedComponent) : (vertices C).Nonempty := by
    obtain ⟨v, hv⟩ := C.nonempty_supp
    exact ⟨v.val, Finset.mem_map.mpr ⟨v, Set.mem_toFinset.mpr hv, rfl⟩⟩
  have disjoint_vertices {C D : H.ConnectedComponent} (hCD : C ≠ D) :
      Disjoint (vertices C) (vertices D) := by
    apply Finset.disjoint_left.mpr
    intro v hC hD
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hC
    obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hD
    have hyx : y = x := Subtype.val_injective hxy
    subst y
    exact hCD (ConnectedComponent.eq_of_common_vertex
      (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy))
  have lower :
      O.card * k ≤ ∑ C ∈ O, ∑ w ∈ T, ((G.neighborFinset w) ∩ vertices C).card := by
    rw [← Finset.sum_const_nat (s := O) (f := fun _ => k) (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro C hC
    have cut := hcut (vertices C) (nonempty C) (proper C hC)
    have hdisj : Disjoint (vertices C) T :=
      Finset.disjoint_left.mpr (fun v hv hT => outside_of_mem hv (Set.mem_toFinset.mp hT))
    simpa only [srg_crossing_sum G (vertices C) T (crosses C) hdisj] using cut
  have upper :
      (∑ w ∈ T, ∑ C ∈ O, ((G.neighborFinset w) ∩ vertices C).card) ≤ T.card * k := by
    rw [← Finset.sum_const_nat (s := T) (f := fun _ => k) (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro w hw
    rw [← Finset.card_biUnion (s := O) (t := fun C => G.neighborFinset w ∩ vertices C) ?_]
    · rw [← hreg w]
      apply Finset.card_le_card
      intro v hv
      obtain ⟨C, hC, hv⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_inter.mp hv).1
    · intro C hC D hD hCD
      exact Finset.disjoint_left.mpr fun v hvC hvD =>
        Finset.disjoint_left.mp (disjoint_vertices hCD) (Finset.mem_inter.mp hvC).2
          (Finset.mem_inter.mp hvD).2
  rw [Finset.sum_comm] at lower
  have card_le := Nat.le_of_mul_le_mul_right (lower.trans upper) hk
  change H.oddComponents.ncard ≤ U.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact card_le



end SimpleGraph


/-! A diameter-two criterion after edge deletion in a strongly regular graph. -/
namespace SrgResidual
open SimpleGraph Finset

theorem short_path {V : Type*} [Fintype V] [DecidableEq V]
    (G R : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel R.Adj]
    {n k l m t : ℕ} (hsrg : G.IsSRGWith n k l m)
    (hloss : ∀ x, ((G.neighborFinset x) \ (R.neighborFinset x)).card ≤ t)
    (hadj : 2*t < l+2) (hnot : 2*t < m)
    (u v : V) (hne : u ≠ v) (hr : ¬ R.Adj u v) :
    ∃ w, R.Adj u w ∧ R.Adj v w := by
  classical
  by_contra hfail
  let C := (G.commonNeighbors u v).toFinset
  let U := (G.neighborFinset u) \ (R.neighborFinset u)
  let W := (G.neighborFinset v) \ (R.neighborFinset v)
  have hc : C ⊆ U ∪ W := by
    intro w hw
    have hgw : w ∈ G.commonNeighbors u v := Set.mem_toFinset.mp hw
    by_cases hur : R.Adj u w
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).mpr hgw.2,
        fun hvw => hfail ⟨w,hur,(R.mem_neighborFinset v w).mp hvw⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(G.mem_neighborFinset u w).mpr hgw.1,
        fun huw => hur ((R.mem_neighborFinset u w).mp huw)⟩)
  have hunion : (U ∪ W).card ≤ 2*t :=
    (card_union_le _ _).trans (by have h₁ := hloss u; have h₂ := hloss v; dsimp [U,W]; omega)
  have hcard : C.card = Fintype.card (G.commonNeighbors u v) := Set.toFinset_card _
  by_cases ha : G.Adj u v
  · have hv : v ∈ U := mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr ha,
      fun h => hr ((R.mem_neighborFinset u v).mp h)⟩
    have hu : u ∈ W := mem_sdiff.mpr ⟨(G.mem_neighborFinset v u).mpr ha.symm,
      fun h => hr ((R.mem_neighborFinset v u).mp h).symm⟩
    have hcu : u ∉ C := fun h => G.notMem_commonNeighbors_left u v (Set.mem_toFinset.mp h)
    have hcv : v ∉ C := fun h => G.notMem_commonNeighbors_right u v (Set.mem_toFinset.mp h)
    have hci : u ∉ insert v C := by simp [hne,hcu]
    have sub : insert u (insert v C) ⊆ U ∪ W := by
      exact insert_subset (mem_union_right _ hu) (insert_subset (mem_union_left _ hv) hc)
    have hbound := (card_le_card sub).trans hunion
    rw [card_insert_of_notMem hci, card_insert_of_notMem hcv, hcard, hsrg.of_adj _ _ ha] at hbound
    omega
  · have hbound := (card_le_card hc).trans hunion
    rw [hcard, hsrg.of_not_adj hne ha] at hbound
    omega

theorem lost_count {V : Type*} [Fintype V] [DecidableEq V]
    (G R : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel R.Adj]
    {k t : ℕ} (hle : R ≤ G) (hg : G.IsRegularOfDegree k)
    (hr : R.IsRegularOfDegree (k-t)) (v : V) :
    ((G.neighborFinset v) \ (R.neighborFinset v)).card ≤ t := by
  have sub : R.neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    exact (G.mem_neighborFinset v w).mpr (hle ((R.mem_neighborFinset v w).mp hw))
  rw [card_sdiff_of_subset sub,G.card_neighborFinset_eq_degree,R.card_neighborFinset_eq_degree,
    hg.degree_eq,hr.degree_eq]
  omega



end SrgResidual


namespace SrgFactors
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Any regular set of already used edges can be extended by a new perfect matching
while the common-neighbor budget still guarantees diameter two. -/
theorem extend_regular {n k l m t : ℕ} (hsrg : G.IsSRGWith n k l m)
    (heven : Even n) (D : SimpleGraph V) [DecidableRel D.Adj]
    (hsub : D ≤ G) (hD : D.IsRegularOfDegree t)
    (ht : t < k) (hl : 2*t < l+2) (hm : 2*t < m) :
    ∃ M : (G \ D).Subgraph, M.IsPerfectMatching := by
  classical
  let R := G \ D
  have hr : R.IsRegularOfDegree (k-t) := by
    intro v
    have hset : R.neighborFinset v = (G.neighborFinset v) \ (D.neighborFinset v) := by
      ext w
      simp [R]
    have hsub' : D.neighborFinset v ⊆ G.neighborFinset v := by
      intro w hw; exact (G.mem_neighborFinset v w).mpr (hsub ((D.mem_neighborFinset v w).mp hw))
    rw [← R.card_neighborFinset_eq_degree, hset, Finset.card_sdiff_of_subset hsub',
      G.card_neighborFinset_eq_degree, D.card_neighborFinset_eq_degree,
      hsrg.regular.degree_eq, hD.degree_eq]
  have loss := SrgResidual.lost_count G R sdiff_le hsrg.regular hr
  apply SimpleGraph.srg_perfectMatching_of_cut R (Nat.sub_pos_of_lt ht) hr (hsrg.card.symm ▸ heven)
  intro S hS hnot
  have hcomp : Sᶜ.Nonempty := by
    by_contra! h
    exact hnot ((Finset.compl_eq_empty_iff S).mp h)
  exact SrgDiameterCut.degree_le_cut R S hS hcomp _ (fun v => (hr.degree_eq v).ge)
    (SrgResidual.short_path G R hsrg loss hl hm)

theorem first_factor {n k l m : ℕ} (hsrg : G.IsSRGWith n k l m)
    (hpos : 0 < k) (hm : 0 < m) (heven : Even n) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  apply SimpleGraph.srg_perfectMatching_of_cut G hpos hsrg.regular (hsrg.card.symm ▸ heven)
  intro S hS hnot
  apply SrgDiameterCut.srg_degree_le_cut G hsrg hm S hS
  by_contra! h
  exact hnot ((Finset.compl_eq_empty_iff S).mp h)



end SrgFactors

open SimpleGraph

namespace SrgPack

theorem combine {V : Type*} (G D H : SimpleGraph V) (hcov : G ≤ D ⊔ H)
    {r s : ℕ} (hD : D.lineGraph.Colorable r) (hH : H.lineGraph.Colorable s) :
    G.lineGraph.Colorable (r+s) := by
  classical
  obtain ⟨d⟩ := hD
  obtain ⟨h⟩ := hH
  have split (e : G.edgeSet) : e.val ∈ D.edgeSet ∨ e.val ∈ H.edgeSet := by
    have := SimpleGraph.edgeSet_mono hcov e.property
    simpa using this
  let col (e : G.edgeSet) : Fin r ⊕ Fin s :=
    if he : e.val ∈ D.edgeSet then Sum.inl (d ⟨e.val,he⟩)
    else Sum.inr (h ⟨e.val,(split e).resolve_left he⟩)
  have valid : G.lineGraph.Coloring (Fin r ⊕ Fin s) := SimpleGraph.Coloring.mk col (by
    intro e f hef
    obtain ⟨hne,w,hwe,hwf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
    have hdif : e.val ≠ f.val := fun heq => hne (Subtype.ext heq)
    by_cases he : e.val ∈ D.edgeSet <;> by_cases hf : f.val ∈ D.edgeSet
    · have hdadj : D.lineGraph.Adj ⟨e.val,he⟩ ⟨f.val,hf⟩ :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun eq => hdif (congrArg (fun z : D.edgeSet => z.val) eq),w,hwe,hwf⟩
      simpa [col,he,hf] using d.valid hdadj
    · simp [col,he,hf]
    · simp [col,he,hf]
    · have hh : H.lineGraph.Adj ⟨e.val,(split e).resolve_left he⟩ ⟨f.val,(split f).resolve_left hf⟩ :=
        SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨fun eq => hdif (congrArg (fun z : H.edgeSet => z.val) eq),w,hwe,hwf⟩
      simpa [col,he,hf] using h.valid hh)
  simpa using valid.colorable

theorem one_factor {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsPerfectMatching) :
    (∀ v, (M.spanningCoe.neighborSet v).ncard = 1) ∧ M.spanningCoe.lineGraph.Colorable 1 := by
  classical
  have uniq := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  constructor
  · intro v
    obtain ⟨w,hw,huniq⟩ := uniq v
    have hs : M.spanningCoe.neighborSet v = {w} := by
      ext z; exact ⟨fun hz => huniq z hz, fun hz => (Set.mem_singleton_iff.mp hz) ▸ hw⟩
    simp [hs]
  · refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro e f hef
    obtain ⟨hne,w,hwe,hwf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hef
    have he : M.Adj w (Sym2.Mem.other hwe) := by
      have hx := e.property; rwa [← Sym2.other_spec hwe] at hx
    have hf : M.Adj w (Sym2.Mem.other hwf) := by
      have hx := f.property; rwa [← Sym2.other_spec hwf] at hx
    have same := (uniq w).unique he hf
    exfalso
    apply hne
    apply Subtype.ext
    rw [← Sym2.other_spec hwe, ← Sym2.other_spec hwf,same]

theorem union_degree {V : Type*} [Fintype V] [DecidableEq V] (D H : SimpleGraph V)
    [DecidableRel D.Adj] [DecidableRel H.Adj] (hdis : ∀ u v, D.Adj u v → ¬H.Adj u v)
    (v : V) : (D ⊔ H).degree v = D.degree v + H.degree v := by
  have hset : (D ⊔ H).neighborFinset v = D.neighborFinset v ∪ H.neighborFinset v := by
    ext w; simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_union_of_disjoint]
  · rfl
  · exact Finset.disjoint_left.mpr (fun w hd hh =>
      hdis v w ((D.mem_neighborFinset v w).mp hd) ((H.mem_neighborFinset v w).mp hh))



end SrgPack

open scoped BigOperators

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem srg_perfectMatching_of_regular_bipartite {k : ℕ} (hk : 0 < k)
    (hreg : ∀ v, G.degree v = k) (hbip : G.Colorable 2) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨p, q, hpq⟩ := IsBipartite.exists_isBipartiteWith hbip
  refine exists_isPerfectMatching_of_forall_ncard_le hpq fun S => ?_
  let T : Set V := ⋃ v ∈ S, G.neighborSet v
  let A := S.toFinset
  let B := T.toFinset
  have lhs : ∑ v ∈ A, (B.filter (G.Adj v)).card = A.card * k := by
    apply Finset.sum_const_nat
    intro v hv
    have eq : B.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, mem_neighborFinset]
      refine ⟨And.right, fun hvw => ⟨?_, hvw⟩⟩
      exact Set.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨v, Set.mem_toFinset.mp hv, hvw⟩)
    rw [eq, card_neighborFinset_eq_degree, hreg]
  have rhs : ∑ w ∈ B, (A.filter (fun v => G.Adj v w)).card ≤ B.card * k := by
    rw [← Finset.sum_const_nat (s := B) (f := fun _ => k) (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro w _
    rw [← hreg w, ← card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro v hv
    exact (G.mem_neighborFinset w v).mpr (Finset.mem_filter.mp hv).2.symm
  have swap : ∑ v ∈ A, (B.filter (G.Adj v)).card =
      ∑ w ∈ B, (A.filter (fun v => G.Adj v w)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have card_le := Nat.le_of_mul_le_mul_right (lhs.ge.trans (swap.le.trans rhs)) hk
  change S.ncard ≤ T.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact card_le

theorem srg_lineGraph_colorable_two_of_regular
    (hreg : ∀ v, G.degree v = 2) (hbip : G.Colorable 2) :
    G.lineGraph.Colorable 2 := by
  classical
  obtain ⟨M, hM⟩ := srg_perfectMatching_of_regular_bipartite G (by decide) hreg hbip
  let H := M.spanningCoe
  have sub : H ≤ G := fun _ _ h => M.adj_sub h
  have hdeg (v : V) : H.degree v = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    exact Subgraph.isPerfectMatching_iff.mp hM v
  refine ⟨fun e => if (e : Sym2 V) ∈ H.edgeSet then 0 else 1, ?_⟩
  intro e f hef
  obtain ⟨hne, v, hev, hfv⟩ := lineGraph_adj_iff_exists.mp hef
  have hne' : (e : Sym2 V) ≠ (f : Sym2 V) := fun h => hne (Subtype.ext h)
  have eG := G.mem_incidenceFinset v e |>.mpr ⟨e.property, hev⟩
  have fG := G.mem_incidenceFinset v f |>.mpr ⟨f.property, hfv⟩
  have Gsize : (G.incidenceFinset v).card = 2 := by
    rw [card_incidenceFinset_eq_degree, hreg]
  have Hsize : (H.incidenceFinset v).card = 1 := by
    rw [card_incidenceFinset_eq_degree, hdeg]
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp Hsize
  have Hmem : ∀ x : Sym2 V, x ∈ H.incidenceFinset v ↔ x = g := by simp [hg]
  by_cases he : (e : Sym2 V) ∈ H.edgeSet <;> by_cases hf : (f : Sym2 V) ∈ H.edgeSet
  · have eg := (Hmem e).mp ((H.mem_incidenceFinset v e).mpr ⟨he, hev⟩)
    have fg := (Hmem f).mp ((H.mem_incidenceFinset v f).mpr ⟨hf, hfv⟩)
    exact (hne' (eg.trans fg.symm)).elim
  · simp [he, hf]
  · simp [he, hf]
  · have gH := (H.mem_incidenceFinset v g).mp ((Hmem g).mpr rfl)
    have gG := (G.mem_incidenceFinset v g).mpr ⟨edgeSet_mono sub gH.1, gH.2⟩
    have heg : (e : Sym2 V) ≠ g := fun h => he (h ▸ gH.1)
    have hfg : (f : Sym2 V) ≠ g := fun h => hf (h ▸ gH.1)
    have hpair : ({(e : Sym2 V), (f : Sym2 V), g} : Finset (Sym2 V)) ⊆ G.incidenceFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact eG
      · exact fG
      · exact gG
    have hc := Finset.card_le_card hpair
    rw [Gsize] at hc
    have : ({(e : Sym2 V), (f : Sym2 V), g} : Finset (Sym2 V)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne', heg]),
        Finset.card_insert_of_notMem (by simp [hfg]), Finset.card_singleton]
    omega




end SimpleGraph

namespace OMA.R_arxiv_1810_06660_R1_H2_R2
open SimpleGraph
open scoped Classical

private theorem extend_easy (n k l m r : ℕ) (G D : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hs : G.IsSRGWith n k l m) (he : Even n)
    (hpack : D ≤ G ∧ D.IsRegularOfDegree r ∧ D.lineGraph.Colorable r) (hr : r < k) (hl : 2*r < l+2) (hm : 2*r < m) :
    ∃ E : SimpleGraph (Fin n), E ≤ G ∧ E.IsRegularOfDegree (r+1) ∧ E.lineGraph.Colorable (r+1) := by
  classical
  obtain ⟨hsub,hreg,hcol⟩ := hpack
  obtain ⟨M,hM⟩ := SrgFactors.extend_regular G hs he D hsub hreg hr hl hm
  let H := M.spanningCoe
  have hpart : H ≤ G \ D := M.spanningCoe_le
  have hdis : ∀ u v, D.Adj u v → ¬ H.Adj u v :=
    fun _ _ hd hh => (SimpleGraph.sdiff_adj _ _ _ _ |>.mp (hpart hh)).2 hd
  obtain ⟨h1,hColor⟩ := SrgPack.one_factor M hM
  refine ⟨D ⊔ H, sup_le hsub (hpart.trans sdiff_le), ?_, SrgPack.combine _ D H le_rfl hcol hColor⟩
  intro v
  have hdeg : H.degree v = 1 := by
    rw [← H.card_neighborSet_eq_degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact h1 v
  have hsum := SrgPack.union_degree D H hdis v
  rw [hreg.degree_eq v,hdeg] at hsum
  convert! hsum using 1; congr 1; apply Subsingleton.elim

/-- Extend a partial matching decomposition in the range where the
common-neighbor count alone no longer guarantees a further matching. -/
def H1 : Prop :=
  ∀ (n k l m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k l m → 4 ≤ k → k < n-1 → 1 ≤ m → m < k →
    2*k < n → G.Connected → Even n →
    ∀ r < k-2, (l+2 ≤ 2*r ∨ m ≤ 2*r) →
      (∃ D : SimpleGraph (Fin n), D ≤ G ∧ D.IsRegularOfDegree r ∧ D.lineGraph.Colorable r) →
      ∃ E : SimpleGraph (Fin n), E ≤ G ∧ E.IsRegularOfDegree (r+1) ∧ E.lineGraph.Colorable (r+1)

/-- After k-2 colors have been packed, permit a change of both the packing and
the vertex labeling of the residual graph which reduces monochromatic ordered edges. -/
def H2 : Prop :=
  ∀ (n k l m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsSRGWith n k l m → 4 ≤ k → k < n-1 → 1 ≤ m → m < k →
    2*k < n → G.Connected → Even n →
    let pack := fun D : SimpleGraph (Fin n) =>
      D ≤ G ∧ D.IsRegularOfDegree (k-2) ∧ D.lineGraph.Colorable (k-2)
    let bad := fun (D : SimpleGraph (Fin n)) (f : Fin n → Fin 2) => (Finset.univ.filter fun e : Fin n × Fin n => (G \ D).Adj e.1 e.2 ∧ f e.1 = f e.2).card
    ∀ D f, pack D → 0 < bad D f → ∃ E g, pack E ∧ bad E g < bad D f

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R1.H2 := by
  classical
  intro h₁ h₂ n k l m G inst hs hk hkn hm hmk hsp hconn heven
  let pack (r : ℕ) (D : SimpleGraph (Fin n)) : Prop := D ≤ G ∧ D.IsRegularOfDegree r ∧ D.lineGraph.Colorable r
  have build : ∀ r ≤ k-2, ∃ D, pack r D := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨⊥,bot_le,?_,?_⟩
      · intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        simp [SimpleGraph.neighborFinset]
      have empty (e : (⊥ : SimpleGraph (Fin n)).edgeSet) : False := by
        simpa using e.property
      exact ⟨Coloring.mk (fun e => (empty e).elim) (fun {e} {_} _ => (empty e).elim)⟩
    | succ r ih =>
      intro hr
      obtain ⟨D,hD⟩ := ih (by omega)
      by_cases hsmall : 2*r < l+2 ∧ 2*r < m
      · exact extend_easy n k l m r G D hs heven hD (by omega) hsmall.1 hsmall.2
      · exact h₁ n k l m G hs hk hkn hm hmk hsp hconn heven r (by omega)
          (by omega) ⟨D,hD⟩
  let bad (D : SimpleGraph (Fin n)) (f : Fin n → Fin 2) := (Finset.univ.filter fun e : Fin n × Fin n => (G \ D).Adj e.1 e.2 ∧ f e.1 = f e.2).card
  let attainable (j : ℕ) := ∃ D f, pack (k-2) D ∧ bad D f = j
  obtain ⟨D₀,h₀⟩ := build (k-2) le_rfl
  have existsJ : ∃ j, attainable j := ⟨_,D₀,fun _ => 0,h₀,rfl⟩
  obtain ⟨D,f,hD,hbest⟩ := Nat.find_spec existsJ
  have noBad : bad D f = 0 := by
    by_contra hpos
    obtain ⟨E,g,hE,hbetter⟩ := h₂ n k l m G hs hk hkn hm hmk hsp hconn heven D f hD
      (show 0 < bad D f by omega)
    have hmin := Nat.find_min' existsJ (show attainable (bad E g) from ⟨E,g,hE,rfl⟩)
    change bad E g < bad D f at hbetter
    omega
  let R := G \ D
  have hreg : ∀ v, R.degree v = 2 := by
    intro v
    have hset : R.neighborFinset v = (G.neighborFinset v) \ D.neighborFinset v := by ext; simp [R]
    have sub : D.neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
      (G.mem_neighborFinset v w).mpr (hD.1 ((D.mem_neighborFinset v w).mp hw))
    rw [← R.card_neighborFinset_eq_degree,hset,Finset.card_sdiff_of_subset sub,
      G.card_neighborFinset_eq_degree,D.card_neighborFinset_eq_degree,hs.regular.degree_eq,hD.2.1.degree_eq]
    omega
  have hbip : R.Colorable 2 := by
    refine ⟨Coloring.mk f ?_⟩
    intro u v huv heq
    have hmem : (u,v) ∈ (Finset.univ.filter fun e : Fin n × Fin n =>
        (G \ D).Adj e.1 e.2 ∧ f e.1 = f e.2) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,huv,heq⟩
    have hpos : 0 < bad D f := Finset.card_pos.mpr ⟨_,hmem⟩
    omega
  have hc := SimpleGraph.srg_lineGraph_colorable_two_of_regular R hreg hbip
  have hcov : G ≤ D ⊔ R := by
    intro u v huv
    rw [SimpleGraph.sup_adj]
    by_cases hd : D.Adj u v
    · exact Or.inl hd
    · exact Or.inr ⟨huv,hd⟩
  have h := SrgPack.combine G D R hcov hD.2.2 hc
  rwa [Nat.sub_add_cancel (by omega : 2 ≤ k)] at h

end OMA.R_arxiv_1810_06660_R1_H2_R2
