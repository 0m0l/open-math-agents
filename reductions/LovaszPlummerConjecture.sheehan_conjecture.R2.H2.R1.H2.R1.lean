import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1

/- Starting at the chord complement, maximize the set of connected pairs
among spanning 2-factors retaining two distinct chords in each component.
One can open each participating component once and pair all open ends
across components. Each merged component inherits at least two chords,
one from each of two old components, so we never reach the given rim. -/
namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1_H2_R1

open SimpleGraph Finset LovaszPlummerConjecture
open scoped Classical

-- Adapted from @Goidelg, https://github.com/lefttosolve2/open-math-agents/blob/75a7f5fa0e1886d8f79c9243319b3e744cc4a6c7/reductions/LovaszPlummerConjecture.sheehan_conjecture.R2.lean#L22-L47
private lemma rim_degree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : IsHamiltonianCycle G c)
    [DecidableRel c.toSubgraph.spanningCoe.Adj] (x : V) :
    c.toSubgraph.spanningCoe.degree x = 2 := by
  let R := c.toSubgraph.spanningCoe
  have hcard : (R.neighborSet x).ncard = R.degree x := by
    rw [Set.ncard_eq_toFinset_card']
    exact R.card_neighborFinset_eq_degree x
  exact hcard.symm.trans (hc.1.ncard_neighborSet_toSubgraph_eq_two (hc.2 x))

private lemma comp_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfour : ∀ u, G.degree u = 4)
    {v : V} (c : G.Walk v v) (hc : IsHamiltonianCycle G c)
    [DecidableRel (G \ c.toSubgraph.spanningCoe).Adj] (x : V) :
    (G \ c.toSubgraph.spanningCoe).degree x = 2 := by
  classical
  let R := c.toSubgraph.spanningCoe
  have hsub : R.neighborFinset x ⊆ G.neighborFinset x := fun y hy =>
    (G.mem_neighborFinset ..).mpr (c.toSubgraph.spanningCoe_le ((R.mem_neighborFinset ..).mp hy))
  have hR : R.degree x = 2 := rim_degree hc x
  have hnf : (G \ c.toSubgraph.spanningCoe).neighborFinset x =
      G.neighborFinset x \ R.neighborFinset x := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_sdiff, sdiff_adj, R]
  rw [← card_neighborFinset_eq_degree, hnf, card_sdiff_of_subset hsub,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hfour x, hR]

-- @minimumnz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddb0321148634374c494f66833d2d20180d58347/reductions/alspach-hamilton-decomposition-abelian-cayley.R1.lean#L91-L240 (via LTS Wiki)
lemma connected_two_regular_hamiltonian_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2) :
    ∃ (u : V) (c : G.Walk u u), c.IsHamiltonianCycle ∧ ∀ e ∈ G.edgeSet, e ∈ c.edges := by
  have hedg_card : G.edgeFinset.card = Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsum_reg : (∑ v : V, G.degree v) = 2 * Fintype.card V := by
      simp [hreg, mul_comm]
    omega
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    have hT : G.IsTree := ⟨hconn, hacyc⟩
    have htree_card := hT.card_edgeFinset
    omega
  have hex_cycle : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    unfold SimpleGraph.IsAcyclic at hnot_acyc
    push Not at hnot_acyc
    rcases hnot_acyc with ⟨u, c, hc⟩
    exact ⟨u, c, hc⟩
  obtain ⟨u, c, hc⟩ := hex_cycle
  have hclosed : ∀ x ∈ c.support, ∀ w : V, G.Adj x w → w ∈ c.support := by
    intro x hx w hxw
    let c' : G.Walk x x := c.rotate x hx
    have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hx).mpr hc
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    have hmem_rot : ∀ z : V, z ∈ c'.support ↔ z ∈ c.support :=
      fun z => SimpleGraph.Walk.mem_support_rotate_iff c x hx
    cases hc'_eq : c' with
    | nil =>
        rw [hc'_eq] at hlen3
        simp at hlen3
    | @cons _ y₁ _ hadj₁ tail =>
        rw [hc'_eq] at hc' hlen3
        have htail_len : 2 ≤ tail.length := by
          simp only [SimpleGraph.Walk.length_cons] at hlen3
          omega
        rw [SimpleGraph.Walk.cons_isCycle_iff] at hc'
        rcases hc' with ⟨_, hs_not_edges⟩
        have hr_pos : 0 < tail.reverse.length := by
          rw [SimpleGraph.Walk.length_reverse]
          omega
        cases hr_eq : tail.reverse with
        | nil =>
            rw [hr_eq] at hr_pos
            simp at hr_pos
        | @cons _ y₂ _ hadj₂ rtail =>
            have hy₁_in : y₁ ∈ c.support := by
              rw [← hmem_rot y₁, hc'_eq]
              simp
            have hy₂_in : y₂ ∈ c.support := by
              rw [← hmem_rot y₂, hc'_eq]
              have hy₂_rev : y₂ ∈ tail.reverse.support := by
                rw [hr_eq]
                simp
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy₂_rev
              exact List.mem_cons_of_mem x hy₂_rev
            have hy₁₂_ne : y₁ ≠ y₂ := by
              intro heq
              subst heq
              have he_rev : s(x, y₁) ∈ tail.reverse.edges := by
                rw [hr_eq]
                simp
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he_rev
              exact hs_not_edges he_rev
            let pair : Finset V := {y₁, y₂}
            have hpair_sub : pair ⊆ G.neighborFinset x := by
              intro z hz
              simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hz
              rw [SimpleGraph.mem_neighborFinset]
              rcases hz with rfl | rfl
              · exact hadj₁
              · exact hadj₂
            have hpair_card : pair.card = (G.neighborFinset x).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
              simp [pair, hy₁₂_ne]
            have hpair_eq : pair = G.neighborFinset x :=
              Finset.eq_of_subset_of_card_le hpair_sub (le_of_eq hpair_card.symm)
            have hw_pair : w ∈ pair := by
              rw [hpair_eq, SimpleGraph.mem_neighborFinset]
              exact hxw
            simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hw_pair
            rcases hw_pair with rfl | rfl
            · exact hy₁_in
            · exact hy₂_in
  have hall_supp : ∀ z : V, z ∈ c.support := by
    intro z
    obtain ⟨p⟩ := hconn u z
    have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ c.support → b ∈ c.support := by
      intro a b q
      induction q with
      | nil => exact fun ha => ha
      | @cons a₁ b₁ _ hadj qtail ih =>
          intro ha₁
          exact ih (hclosed a₁ ha₁ b₁ hadj)
    exact hwalk p c.start_mem_support
  have hall_tail : ∀ z : V, z ∈ c.support.tail := by
    intro z
    by_cases hzu : z = u
    · subst hzu
      exact c.end_mem_tail_support hc.not_nil
    · have hz_supp := hall_supp z
      cases hc_supp : c.support with
      | nil =>
          exact False.elim (c.support_ne_nil hc_supp)
      | cons head tail_list =>
          have hhead : head = u := by
            have h0 := c.head_support
            simp [hc_supp] at h0
            exact h0
          rw [hc_supp] at hz_supp
          simp only [List.tail_cons]
          simp only [List.mem_cons] at hz_supp
          rcases hz_supp with rfl | htail_mem
          · exact False.elim (hzu hhead)
          · exact htail_mem
  have htail_nodup : c.support.tail.Nodup := hc.support_nodup
  have htail_finset : c.support.tail.toFinset = Finset.univ := by
    ext z
    simp [hall_tail z]
  have hc_len : c.length = Fintype.card V := by
    have hlen_tail : c.support.tail.length = c.length := by
      have hls := c.length_support
      cases hcs : c.support with
      | nil => exact False.elim (c.support_ne_nil hcs)
      | cons _ tl =>
          rw [hcs] at hls
          simp only [List.tail_cons, List.length_cons] at hls ⊢
          omega
    calc
      c.length = c.support.tail.length := hlen_tail.symm
      _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup htail_nodup).symm
      _ = (Finset.univ : Finset V).card := congrArg Finset.card htail_finset
      _ = Fintype.card V := Finset.card_univ
  have hc_ham : c.IsHamiltonianCycle :=
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hc_len⟩
  have hedges_sub : c.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact c.edges_subset_edgeSet he
  have hedges_card : c.edges.toFinset.card = G.edgeFinset.card := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges, hc_len,
      hedg_card]
  have hedges_eq : c.edges.toFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hedges_sub (le_of_eq hedges_card.symm)
  refine ⟨u, c, hc_ham, ?_⟩
  intro e he
  have he_fin : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
  rw [← hedges_eq, List.mem_toFinset] at he_fin
  exact he_fin

lemma count_neighbors {V : Type} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (x : V) : (F.neighborSet x).ncard = F.degree x := by
  rw [Set.ncard_eq_toFinset_card']
  exact F.card_neighborFinset_eq_degree x

lemma swap_degree {V : Type} [Fintype V] [DecidableEq V] (F D A : SimpleGraph V)
    (sub : D ≤ F) (separate : ∀ x y, A.Adj x y → ¬ F.Reachable x y)
    (balance : ∀ x, (D.neighborSet x).ncard = (A.neighborSet x).ncard) (x : V) :
    (((F \ D) ⊔ A).neighborSet x).ncard = (F.neighborSet x).ncard := by
  classical
  have b := balance x
  rw [count_neighbors, count_neighbors] at b ⊢
  have eq : ((F \ D) ⊔ A).neighborFinset x =
      (F.neighborFinset x \ D.neighborFinset x) ∪ A.neighborFinset x := by
    ext
    simp only [mem_neighborFinset, mem_union, mem_sdiff, sup_adj, sdiff_adj]
  have sub' : D.neighborFinset x ⊆ F.neighborFinset x := by
    intro y hy
    exact (F.mem_neighborFinset ..).mpr (sub ((D.mem_neighborFinset ..).mp hy))
  have dis : Disjoint (F.neighborFinset x \ D.neighborFinset x) (A.neighborFinset x) := by
    rw [Finset.disjoint_left]
    intro y hy hA
    exact separate x y ((A.mem_neighborFinset ..).mp hA)
      ((F.mem_neighborFinset ..).mp (Finset.mem_sdiff.mp hy).1).reachable
  have le := Finset.card_le_card sub'
  rw [← card_neighborFinset_eq_degree, eq, card_union_of_disjoint dis,
    card_sdiff_of_subset sub', card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree]
  simp only [card_neighborFinset_eq_degree] at le
  omega

lemma keep_two {V : Type} (R F D A : SimpleGraph V)
    (rich : ∀ x (t : Sym2 V), ∃ u w, F.Reachable x u ∧ F.Adj u w ∧ ¬ R.Adj u w ∧ s(u,w) ≠ t)
    (unique : ∀ x y u w, D.Adj x y → D.Adj u w → F.Reachable x u → s(x,y) = s(u,w))
    (cross : ∀ x y, A.Adj x y → ¬ F.Reachable x y)
    (supply : ∀ x y, D.Adj x y → ∃ z, A.Adj x z)
    (pres : ∀ x y, F.Reachable x y → (F \ D).Reachable x y) :
    ∀ x (t : Sym2 V), ∃ u w, ((F \ D) ⊔ A).Reachable x u ∧ ((F \ D) ⊔ A).Adj u w ∧
      ¬ R.Adj u w ∧ s(u,w) ≠ t := by
  let J := (F \ D) ⊔ A
  have grow : ∀ x y, F.Reachable x y → J.Reachable x y :=
    fun x y h => (pres x y h).mono le_sup_left
  have survives (x : V) : ∃ u w, F.Reachable x u ∧ (F \ D).Adj u w ∧ ¬ R.Adj u w := by
    by_cases h : ∃ a b, F.Reachable x a ∧ D.Adj a b
    · obtain ⟨a,b,ha,hab⟩ := h
      obtain ⟨u,w,hu,hw,hn,ne⟩ := rich x s(a,b)
      exact ⟨u,w,hu,⟨hw,fun hd => ne (unique _ _ _ _ hd hab (hu.symm.trans ha))⟩,hn⟩
    · obtain ⟨u,w,hu,hw,hn,_⟩ := rich x s(x,x)
      exact ⟨u,w,hu,⟨hw,fun hd => h ⟨u,w,hu,hd⟩⟩,hn⟩
  intro x t
  obtain ⟨a,b,ha,hab,hr,ht⟩ := rich x t
  by_cases hd : D.Adj a b
  · obtain ⟨z,hz⟩ := supply a b hd
    obtain ⟨u,w,hu,hw,hn⟩ := survives a
    obtain ⟨p,q,hp,hq,hq'⟩ := survives z
    have jaz : J.Adj a z := Or.inr hz
    by_cases he : s(u,w) = t
    · refine ⟨p,q,((grow _ _ ha).trans jaz.reachable).trans (grow _ _ hp),Or.inl hq,hq',?_⟩
      intro hpq
      have hw' : F.Reachable a w := hu.trans hw.1.reachable
      apply cross a z hz
      rcases Sym2.eq_iff.mp (he.trans hpq.symm) with ⟨rfl,_⟩ | ⟨_,rfl⟩
      · exact hu.trans hp.symm
      · exact hw'.trans hp.symm
    · exact ⟨u,w,(grow _ _ ha).trans (grow _ _ hu),Or.inl hw,hn,he⟩
  · exact ⟨a,b,grow _ _ ha,Or.inl ⟨hab,hd⟩,hr,ht⟩

/-- Deleting at most one edge on each cycle preserves reachability. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F D : SimpleGraph V) [DecidableRel F.Adj],
    (∀ x, F.degree x = 2) → D ≤ F →
    (∀ x y u w, D.Adj x y → D.Adj u w → F.Reachable x u → s(x,y) = s(u,w)) →
    ∀ x y, F.Reachable x y → (F \ D).Reachable x y

/-- The residual case has a disconnected factor coarsening the chord partition,
with two chords per component and no balanced cross-component exchange. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u, G.degree u = 4) →
    Odd (Fintype.card V) →
    ∀ (v : V) (c : G.Walk v v), LovaszPlummerConjecture.IsHamiltonianCycle G c →
    ¬ (G \ c.toSubgraph.spanningCoe).Connected →
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ c.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, G.Adj (e i) (e j) → G.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ c.edges ∨ s(e (i + 1), e (j + 1)) ∈ c.edges) →
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => G.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (G \ c.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) →
    (¬ ∃ (H' : SimpleGraph V) (a : V), H' ≤ G ∧
      (∀ x y, s(x, y) ∈ c.edges → H'.Adj x y) ∧ (∀ u : V, u ≠ a → Odd (H'.degree u))) →
    ∀ (F : SimpleGraph V) [DecidableRel F.Adj], F ≤ G → (∀ x, F.degree x = 2) →
    (∀ x y, (G \ c.toSubgraph.spanningCoe).Reachable x y → F.Reachable x y) →
    (∀ x (t : Sym2 V), ∃ u w, F.Reachable x u ∧ F.Adj u w ∧
        ¬ c.toSubgraph.spanningCoe.Adj u w ∧ s(u,w) ≠ t) →
    ¬ F.Connected →
    (¬ ∃ (D A : SimpleGraph V), D ≤ F ∧ A ≤ G ∧ (∃ x y, D.Adj x y) ∧
      (∀ x y u w, D.Adj x y → D.Adj u w → F.Reachable x u → s(x,y) = s(u,w)) ∧
      (∀ x y, A.Adj x y → ¬ F.Reachable x y) ∧
      (∀ x, (D.neighborSet x).ncard = (A.neighborSet x).ncard)) →
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1.H2 := by
  classical
  intro preserve finish V _ _ G _ reg odd v c hc hd ns cut np
  let R := c.toSubgraph.spanningCoe
  let B := G \ R
  let good (F : SimpleGraph V) := F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧
    (∀ x y, B.Reachable x y → F.Reachable x y) ∧
    (∀ x (t : Sym2 V), ∃ u w, F.Reachable x u ∧ F.Adj u w ∧ ¬ R.Adj u w ∧ s(u,w) ≠ t)
  have init : good B := by
    have d : ∀ x, B.degree x = 2 := comp_degree G reg c hc
    refine ⟨fun _ _ h => h.1,fun x => (count_neighbors B x).trans (d x),fun _ _ h => h,?_⟩
    intro x t
    have two : (B.neighborFinset x).card = 2 := by rw [card_neighborFinset_eq_degree,d]
    obtain ⟨a,b,ne,he⟩ := Finset.card_eq_two.mp two
    have ha : B.Adj x a := (B.mem_neighborFinset ..).mp (by simp [he])
    have hb : B.Adj x b := (B.mem_neighborFinset ..).mp (by simp [he])
    by_cases h : s(x,a) = t
    · refine ⟨x,b,Reachable.refl _,hb,hb.2,?_⟩
      intro hk
      rcases Sym2.eq_iff.mp (h.trans hk.symm) with h' | h'
      · exact ne h'.2
      · exact ha.ne h'.2.symm
    · exact ⟨x,a,Reachable.refl _,ha,ha.2,h⟩
  let pairs (F : SimpleGraph V) := (univ : Finset (V × V)).filter
    (fun p => F.Reachable p.1 p.2)
  have mem (F : SimpleGraph V) (x y : V) : (x,y) ∈ pairs F ↔ F.Reachable x y := by
    simp [pairs]
  obtain ⟨F,hF,best⟩ := Finset.exists_max_image (univ.filter good)
    (fun T => (pairs T).card) ⟨B,by simp [init]⟩
  obtain ⟨sub,deg,coarse,rich⟩ := (mem_filter.mp hF).2
  have two : ∀ x, F.degree x = 2 := by
    intro x
    rw [← count_neighbors,deg]
  by_cases conn : F.Connected
  · obtain ⟨w,d,ham,all⟩ := connected_two_regular_hamiltonian_cycle F conn two
    refine ⟨w,d.mapLe sub,⟨ham.isCycle.mapLe sub,?_⟩,?_⟩
    · intro x
      simpa only [Walk.support_mapLe_eq_support] using ham.mem_support x
    · intro same
      obtain ⟨a,b,_,hab,hr,_⟩ := rich v s(v,v)
      apply hr
      change c.toSubgraph.Adj a b
      rw [Walk.adj_toSubgraph_iff_mem_edges, ← List.mem_toFinset, ← same,
        Walk.edges_mapLe_eq_edges, List.mem_toFinset]
      exact all s(a,b) hab
  refine finish G reg odd v c hc hd ns cut np F sub two coarse rich conn ?_
  rintro ⟨D,A,df,ag,⟨x,y,hxy⟩,uniq,cross,bal⟩
  have supply : ∀ a b, D.Adj a b → ∃ z, A.Adj a z := by
    intro a b hab
    have h := bal a
    rw [count_neighbors,count_neighbors] at h
    have pos : 0 < D.degree a := (D.degree_pos_iff_exists_adj a).mpr ⟨b,hab⟩
    rw [h] at pos
    exact (A.degree_pos_iff_exists_adj a).mp pos
  let J := (F \ D) ⊔ A
  have pres := preserve F D two df uniq
  have grow : ∀ a b, F.Reachable a b → J.Reachable a b :=
    fun a b h => (pres a b h).mono le_sup_left
  have ok : good J := by
    refine ⟨sup_le (fun _ _ h => sub h.1) ag,?_,fun a b h => grow a b (coarse a b h),
      keep_two R F D A rich uniq cross supply pres⟩
    exact fun a => (swap_degree F D A df cross bal a).trans (deg a)
  have strict : pairs F ⊂ pairs J := by
    obtain ⟨z,hz⟩ := supply x y hxy
    have adj : J.Adj x z := Or.inr hz
    refine ⟨?_,fun back => cross _ _ hz ((mem F x z).mp (back ((mem J x z).mpr adj.reachable)))⟩
    rintro ⟨a,b⟩ hp
    exact (mem J a b).mpr (grow a b ((mem F a b).mp hp))
  exact False.elim ((Finset.card_lt_card strict).not_ge (best J (by simp [ok])))

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R1_H2_R1
