import OMAReductions.R_opg_behzads_conjecture_R2_H1_R1_H3_R1
import Mathlib

open SimpleGraph Finset
open scoped BigOperators

namespace BehzadGoodMatchings

variable {V : Type} [Fintype V]

private def Hits (M : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ e ∈ M, v ∈ e

private def Matching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
  (∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f)

private lemma extend_matching (G : SimpleGraph V) (M : Finset (Sym2 V))
    (hM : Matching G M) :
    ∃ N : Finset (Sym2 V), M ⊆ N ∧ Matching G N ∧
      ∀ u v, G.Adj u v → Hits N u ∨ Hits N v := by
  classical
  let candidates := (Finset.univ : Finset (Finset (Sym2 V))).filter
    (fun N => M ⊆ N ∧ Matching G N)
  obtain ⟨N, hN, hmax⟩ :=
    Finset.exists_max_image candidates Finset.card ⟨M, by simp [candidates, hM]⟩
  have ⟨hsub, hmatch⟩ : M ⊆ N ∧ Matching G N := by simpa [candidates] using hN
  refine ⟨N, hsub, hmatch, fun u v huv => ?_⟩
  by_contra! h
  let e := s(u, v)
  have he : e ∉ N := fun he => h.1 ⟨e, he, Sym2.mem_mk_left _ _⟩
  have hfree (f : Sym2 V) (hf : f ∈ N) (w : V) (hw : w ∈ e) (hwf : w ∈ f) :
      False := by
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact h.1 ⟨f, hf, hwf⟩
    · exact h.2 ⟨f, hf, hwf⟩
  have hins : Matching G (insert e N) := by
    constructor
    · intro f hf
      rcases Finset.mem_insert.mp hf with rfl | hf
      · exact huv
      · exact hmatch.1 f hf
    · intro f hf g hg w hwf hwg
      rcases Finset.mem_insert.mp hf with rfl | hf <;>
        rcases Finset.mem_insert.mp hg with rfl | hg
      · rfl
      · exact (hfree _ hg _ hwf hwg).elim
      · exact (hfree _ hf _ hwg hwf).elim
      · exact hmatch.2 f hf g hg w hwf hwg
  have hle := hmax (insert e N)
    (by simpa [candidates, hins] using hsub.trans (Finset.subset_insert e N))
  rw [Finset.card_insert_of_notMem he] at hle
  omega

private abbrev Aux (A : Finset (Sym2 V)) :=
  A ⊕ Fin ((Fintype.card V + A.card) % 2)

/-- Replace each matching edge by a vertex joined to its endpoints.
The new vertices form a clique, with one additional vertex if needed for parity. -/
private def auxiliary (G : SimpleGraph V) (A : Finset (Sym2 V)) :
    SimpleGraph (V ⊕ Aux A) where
  Adj
    | .inl u, .inl v => G.Adj u v ∧ s(u, v) ∉ A
    | .inl u, .inr (.inl e) => u ∈ (e : Sym2 V)
    | .inr (.inl e), .inl u => u ∈ (e : Sym2 V)
    | .inl _, .inr (.inr _) => False
    | .inr (.inr _), .inl _ => False
    | .inr a, .inr b => a ≠ b
  symm := by
    refine ⟨?_⟩
    rintro (u | (e | i)) (v | (f | j)) h
    · exact ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
    all_goals first | exact h | exact Ne.symm h
  loopless := by
    refine ⟨?_⟩
    rintro (v | (e | i)) h
    · exact h.1.ne rfl
    · exact h rfl
    · exact h rfl

private lemma even_auxiliary (A : Finset (Sym2 V)) : Even (Nat.card (V ⊕ Aux A)) := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  rw [← Nat.add_assoc, Nat.even_iff]
  omega

/-- Count components containing only original vertices using their incidences with the
deleted vertices. Each deleted original vertex has degree five in the original graph,
and each deleted matching-edge vertex has two original endpoints. -/
private lemma count_components {I : Type} [Fintype I] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 5)
    (A : Finset (Sym2 V)) (hA : Matching G A)
    (hmax : ∀ u v, G.Adj u v → Hits A u ∨ Hits A v)
    (X : Finset V) (Y : Finset A) (C : I → Finset V)
    (hne : ∀ i, (C i).Nonempty)
    (hcomp : ∀ ⦃i j v⦄, v ∈ C i → v ∈ C j → i = j)
    (hclosed : ∀ i v w, v ∈ C i → w ∉ X → G.Adj v w → s(v, w) ∉ A → w ∈ C i)
    (haux : ∀ i v (e : A), v ∈ C i → v ∈ (e : Sym2 V) → e ∈ Y) :
    Fintype.card I ≤ X.card + Y.card := by
  classical
  have hex (i : I) : ∃ v ∈ C i, (Hits A v → ∀ w ∈ C i, Hits A w) := by
    by_cases h : ∀ w ∈ C i, Hits A w
    · obtain ⟨v, hv⟩ := hne i
      exact ⟨v, hv, fun _ => h⟩
    · push Not at h
      obtain ⟨v, hv, hn⟩ := h
      exact ⟨v, hv, fun hh => (hn hh).elim⟩
  choose r hrC hr using hex
  have hrinj : Function.Injective r := fun i j hij =>
    hcomp (hrC i) (hij.symm ▸ hrC j)
  let covered (i : I) := (C i).filter (Hits A)
  let boundary (i : I) := X.bipartiteAbove (fun i w => G.Adj (r i) w) i
  let matchingNeighbors (i : I) := (G.neighborFinset (r i)).filter (fun w => s(r i, w) ∈ A)
  have hcovered_sum : (∑ i, (covered i).card) ≤ Y.card * 2 := by
    have hdis : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint covered := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun w hi hj =>
        hij (hcomp (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1)
    rw [← Finset.card_biUnion hdis]
    calc
      _ ≤ (Y.biUnion (fun e => (e : Sym2 V).toFinset)).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨hvC, e, he, hve⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_biUnion.mpr
          ⟨⟨e, he⟩, haux i v ⟨e, he⟩ hvC hve, Sym2.mem_toFinset.mpr hve⟩
      _ ≤ _ := Finset.card_biUnion_le_card_mul _ _ _ fun e _ => by
        rw [Sym2.card_toFinset]
        split_ifs <;> omega
  have hboundary_sum : (∑ i, (boundary i).card) ≤ X.card * 5 := by
    dsimp only [boundary]
    rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    apply Finset.sum_le_card_nsmul
    intro w _
    rw [← hreg w, ← card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn r _ hrinj.injOn
    intro i hi
    exact (mem_neighborFinset _ _ _).mpr ((Finset.mem_bipartiteBelow _).mp hi).2.symm
  have hlower (i : I) : 10 ≤ 2 * (boundary i).card + 5 * (covered i).card := by
    have hmate : (matchingNeighbors i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro v hv w hw
      exact Sym2.congr_right.mp (hA.2 _ (Finset.mem_filter.mp hv).2 _
        (Finset.mem_filter.mp hw).2 _ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
    have hmate_zero (hz : (covered i).card = 0) : (matchingNeighbors i).card = 0 := by
      rw [Finset.card_eq_zero] at hz ⊢
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hh : Hits A (r i) :=
        ⟨s(r i, w), (Finset.mem_filter.mp hw).2, Sym2.mem_mk_left _ _⟩
      have hm : r i ∈ covered i := Finset.mem_filter.mpr ⟨hrC i, hh⟩
      simp only [hz, Finset.notMem_empty] at hm
    have hsub : G.neighborFinset (r i) ⊆ boundary i ∪ covered i ∪ matchingNeighbors i := by
      intro w hw
      have hadj := (mem_neighborFinset _ _ _).mp hw
      by_cases hwX : w ∈ X
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl ((Finset.mem_bipartiteAbove _).mpr ⟨hwX, hadj⟩))))
      by_cases he : s(r i, w) ∈ A
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hw, he⟩))
      have hwC := hclosed i (r i) w (hrC i) hwX hadj he
      have hh : Hits A w := by
        by_cases hit : Hits A (r i)
        · exact hr i hit w hwC
        · exact (hmax _ _ hadj).resolve_left hit
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hwC, hh⟩))))
    have hcard : 5 ≤ (boundary i).card + (covered i).card + (matchingNeighbors i).card := by
      calc
        5 = (G.neighborFinset (r i)).card := by rw [card_neighborFinset_eq_degree, hreg]
        _ ≤ _ := (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    by_cases hz : (covered i).card = 0
    · have := hmate_zero hz
      omega
    · omega
  have htotal := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => hlower i)
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Finset.sum_add_distrib,
    ← Finset.mul_sum] at htotal
  omega

private theorem auxiliary_perfect_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 5)
    (A : Finset (Sym2 V)) (hA : Matching G A)
    (hmax : ∀ u v, G.Adj u v → Hits A u ∨ Hits A v) :
    ∃ P : (auxiliary G A).Subgraph, P.IsPerfectMatching := by
  classical
  let K := auxiliary G A
  apply SimpleGraph.tutte.mpr
  intro T
  let S := (⊤ : K.Subgraph).deleteVerts T
  let R := S.coe
  have hv (w : V ⊕ Aux A) : w ∈ S.verts ↔ w ∉ T := by
    simp [S]
  have lift_adj {u v : S.verts} (hadj : K.Adj u.val v.val) : R.Adj u v := by
    change S.Adj u.val v.val
    exact Subgraph.deleteVerts_adj.mpr
      ⟨by simp, (hv _).mp u.2, by simp, (hv _).mp v.2, by simpa using hadj⟩
  let X := (Finset.univ : Finset V).filter (fun v => (Sum.inl v : V ⊕ Aux A) ∈ T)
  let Y := (Finset.univ : Finset A).filter (fun e => (Sum.inr (Sum.inl e) : V ⊕ Aux A) ∈ T)
  let I : Set R.ConnectedComponent :=
    {c | ∀ w ∈ c.supp, ∃ v : V, w.val = Sum.inl v}
  let : Fintype I := Fintype.ofFinite I
  let C (i : I) := (Finset.univ : Finset V).filter
    (fun v => ∃ h : Sum.inl v ∈ S.verts, ⟨Sum.inl v, h⟩ ∈ i.val.supp)
  have memC {i : I} {v : V} :
      v ∈ C i ↔ ∃ h : Sum.inl v ∈ S.verts, ⟨Sum.inl v, h⟩ ∈ i.val.supp := by simp [C]
  have hcount : Fintype.card I ≤ X.card + Y.card := by
    apply count_components G hreg A hA hmax X Y C
    · intro i
      obtain ⟨⟨w, hwS⟩, hw⟩ := i.val.nonempty_supp
      obtain ⟨v, h⟩ := i.2 ⟨w, hwS⟩ hw
      change w = Sum.inl v at h
      subst w
      exact ⟨v, memC.mpr ⟨hwS, hw⟩⟩
    · intro i j v hi hj
      obtain ⟨hiS, hic⟩ := memC.mp hi
      obtain ⟨_, hjc⟩ := memC.mp hj
      exact Subtype.ext (ConnectedComponent.eq_of_common_vertex hic hjc)
    · intro i v w hvi hwX hadj he
      obtain ⟨hvt, hvc⟩ := memC.mp hvi
      have hwt : (Sum.inl w : V ⊕ Aux A) ∈ S.verts :=
        (hv _).mpr (by simpa [X] using hwX)
      have hadj' : R.Adj ⟨Sum.inl v, hvt⟩ ⟨Sum.inl w, hwt⟩ :=
        lift_adj (show K.Adj (Sum.inl v) (Sum.inl w) from ⟨hadj, he⟩)
      exact memC.mpr ⟨hwt, (i.val.mem_supp_congr_adj hadj').mp hvc⟩
    · intro i v e hvi hve
      by_contra heY
      obtain ⟨hvt, hvc⟩ := memC.mp hvi
      have het : (Sum.inr (Sum.inl e) : V ⊕ Aux A) ∈ S.verts :=
        (hv _).mpr (by simpa [Y] using heY)
      have hadj : R.Adj ⟨Sum.inl v, hvt⟩ ⟨Sum.inr (Sum.inl e), het⟩ :=
        lift_adj (show K.Adj (Sum.inl v) (Sum.inr (Sum.inl e)) from hve)
      obtain ⟨w, hw⟩ := i.2 _ ((i.val.mem_supp_congr_adj hadj).mp hvc)
      change Sum.inr (Sum.inl e) = Sum.inl w at hw
      cases hw
  have hI : I.ncard ≤ X.card + Y.card := by
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hXY : X.card + Y.card ≤ T.ncard := by
    rw [← Finset.card_disjSum, Set.ncard_eq_toFinset_card']
    apply Finset.card_le_card_of_injOn (Sum.map id Sum.inl)
    · rintro (v | e) h
      · simpa [X] using Finset.inl_mem_disjSum.mp h
      · simpa [Y] using Finset.inr_mem_disjSum.mp h
    · exact (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩).injOn
  have hrest : (Iᶜ : Set R.ConnectedComponent).ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff (s := Iᶜ)).mpr
    have hex (c : R.ConnectedComponent) (hc : c ∈ Iᶜ) :
        ∃ a : Aux A, ∃ ha : Sum.inr a ∈ S.verts, ⟨Sum.inr a, ha⟩ ∈ c.supp := by
      change ¬ (∀ w ∈ c.supp, ∃ v : V, w.val = Sum.inl v) at hc
      push Not at hc
      obtain ⟨⟨w, hwT⟩, hw, hnone⟩ := hc
      cases w with
      | inl v => exact (hnone v rfl).elim
      | inr a => exact ⟨a, hwT, hw⟩
    intro i j hi hj
    obtain ⟨a, ha, hai⟩ := hex i hi
    obtain ⟨b, hb, hbj⟩ := hex j hj
    by_cases hab : a = b
    · subst b
      exact ConnectedComponent.eq_of_common_vertex hai hbj
    · have h : R.Adj ⟨Sum.inr a, ha⟩ ⟨Sum.inr b, hb⟩ :=
        lift_adj (show K.Adj (Sum.inr a) (Sum.inr b) from by
          rcases a with (e | k) <;> rcases b with (f | l) <;> exact hab)
      exact ConnectedComponent.eq_of_common_vertex ((i.mem_supp_congr_adj h).mp hai) hbj
  have hodd_le : R.oddComponents.ncard ≤ T.ncard + 1 := calc
    _ ≤ Nat.card R.ConnectedComponent := Set.ncard_le_card _
    _ = I.ncard + (Iᶜ : Set R.ConnectedComponent).ncard := (Set.ncard_add_ncard_compl I).symm
    _ ≤ _ := by omega
  have hparity : Odd R.oddComponents.ncard ↔ Odd T.ncard := by
    rw [SimpleGraph.odd_ncard_oddComponents, Nat.card_coe_set_eq]
    rw [show S.verts = Tᶜ from Set.ext hv]
    exact Set.odd_ncard_compl_iff (even_auxiliary A) T
  change ¬ T.ncard < R.oddComponents.ncard
  simp only [Nat.odd_iff] at hparity
  omega

private theorem good_matchings (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 5) :
    ∃ A B : Finset (Sym2 V), Matching G A ∧ Matching G B ∧ Disjoint A B ∧
      (∀ v, Hits A v ∨ Hits B v) ∧
      (∀ u v, G.Adj u v → Hits A u ∨ Hits A v) ∧
      (∀ u v, G.Adj u v → Hits B u ∨ Hits B v) := by
  classical
  obtain ⟨A, _, hA, hmaxA⟩ := extend_matching G ∅ (by simp [Matching])
  obtain ⟨P, hP⟩ := auxiliary_perfect_matching G hreg A hA hmaxA
  let J := G.deleteEdges (A : Set (Sym2 V))
  let B := (Finset.univ : Finset (Sym2 V)).filter
    (fun e => Sym2.map Sum.inl e ∈ P.edgeSet)
  have hBadj {u v : V} : s(u, v) ∈ B ↔ P.Adj (Sum.inl u) (Sum.inl v) := by
    simp [B, Subgraph.mem_edgeSet]
  have hB : Matching J B := by
    constructor
    · intro e he
      induction e using Sym2.ind with
      | h u v =>
        change J.Adj u v
        exact deleteEdges_adj.mpr (P.adj_sub (hBadj.mp he))
    · intro e he f hf v hve hvf
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hvf
      exact Sym2.congr_right.mpr
        (Sum.inl_injective (hP.1.eq_of_adj_left (hBadj.mp he) (hBadj.mp hf)))
  have aux_partner {v : V} (h : ¬ Hits B v) :
      ∃ e : A, P.Adj (Sum.inl v) (Sum.inr (Sum.inl e)) := by
    obtain ⟨w, hw, _⟩ := Subgraph.isPerfectMatching_iff.mp hP (Sum.inl v)
    rcases w with w | (e | i)
    · exact (h ⟨s(v, w), hBadj.mpr hw, Sym2.mem_mk_left _ _⟩).elim
    · exact ⟨e, hw⟩
    · exact (show False from P.adj_sub hw).elim
  have hcover (v : V) : Hits A v ∨ Hits B v := by
    by_cases h : Hits B v
    · exact Or.inr h
    · obtain ⟨e, he⟩ := aux_partner h
      exact Or.inl ⟨e, e.2, P.adj_sub he⟩
  have hhit {u v : V} (huv : G.Adj u v) (he : s(u, v) ∈ A) :
      Hits B u ∨ Hits B v := by
    by_contra! h
    obtain ⟨e, hue⟩ := aux_partner h.1
    obtain ⟨f, hvf⟩ := aux_partner h.2
    have heq : (e : Sym2 V) = s(u, v) :=
      hA.2 e e.2 _ he u (P.adj_sub hue) (Sym2.mem_mk_left _ _)
    have hfeq : (f : Sym2 V) = s(u, v) :=
      hA.2 f f.2 _ he v (P.adj_sub hvf) (Sym2.mem_mk_right _ _)
    have hef : e = f := Subtype.ext (heq.trans hfeq.symm)
    subst f
    exact huv.ne (Sum.inl_injective (hP.1.eq_of_adj_right hue hvf))
  obtain ⟨B', hsub, hB', hmaxB⟩ := extend_matching J B hB
  have hmono {v : V} : Hits B v → Hits B' v := by
    rintro ⟨e, he, hv⟩
    exact ⟨e, hsub he, hv⟩
  have hBedge {e : Sym2 V} (he : e ∈ B') : e ∈ G.edgeSet ∧ e ∉ A := by
    simpa [J, edgeSet_deleteEdges] using hB'.1 e he
  refine ⟨A, B', hA, ⟨fun _ he => (hBedge he).1, hB'.2⟩,
    Finset.disjoint_left.mpr (fun _ ha hb => (hBedge hb).2 ha),
    fun v => (hcover v).imp id hmono, hmaxA, ?_⟩
  intro u v huv
  by_cases he : s(u, v) ∈ A
  · exact (hhit huv he).imp hmono hmono
  · exact hmaxB _ _ (deleteEdges_adj.mpr ⟨huv, he⟩)

end BehzadGoodMatchings

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H1_R1_H3_R1.H1 := by
  intro n G _ _ hreg
  obtain ⟨A, B, hA, hB, hab, hcover, hmaxA, hmaxB⟩ :=
    BehzadGoodMatchings.good_matchings G hreg
  exact ⟨A, B, hA.1, hA.2, hB.1, hB.2, hab, hcover, hmaxA, hmaxB⟩
