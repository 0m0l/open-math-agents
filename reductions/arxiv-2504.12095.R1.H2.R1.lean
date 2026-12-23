import OMAReductions.R_arxiv_2504_12095_R1

-- Reduction arxiv-2504.12095.R1.H2.R1 of step arxiv-2504.12095.R1.H2
-- Credit: @ArneDeutsch

/-!
# Three-edge cuts in 2-factor Hamiltonian bipartite graphs

This reduces the remaining step of the Funk, Jackson, Labbate and Sheehan
conjecture (Conjecture 1.1 in https://arxiv.org/abs/2504.12095).
For the structural reduction to cubic braces see Gorsky, Johanni and
Wiederrecht, https://arxiv.org/abs/2408.08128.

The sum over a shore S counts each crossing edge once, at its end in S.
A connected 2-factor crosses every proper nonempty shore a positive even
number of times. In a regular bipartite graph of degree at least three
we can take three disjoint perfect matchings. Each pair forms a 2-factor.
Under the 2-factor Hamiltonian hypothesis all three pairs are connected.
Adding their cut bounds counts each matching edge twice, so the cut has
at least three edges. Every 2-factor then uses exactly two edges of any
three-edge cut.

The proof of main uses this bound and strong induction on the order.
H1 excludes higher degrees. H2 asks for a decomposition into two smaller
graphs at a nontrivial three-edge cut. H3 is the remaining classification
in the absence of such cuts. All three are hypotheses of this reduction.
-/

open SimpleGraph OMA.S_arxiv_2504_12095
namespace TourCuts
variable {n : ℕ}

lemma monotone_cut {F G : SimpleGraph (Fin n)} (h : F ≤ G) (S : Finset (Fin n)) :
    (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) ≤ (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) :=
  Finset.sum_le_sum fun _ _ => Set.ncard_le_ncard fun _ hy => ⟨h hy.1, hy.2⟩

lemma add_cut {F G : SimpleGraph (Fin n)} (h : ∀ u v, ¬ (F.Adj u v ∧ G.Adj u v))
    (S : Finset (Fin n)) : (∑ x ∈ S, ((F ⊔ G).neighborSet x \ (S : Set (Fin n))).ncard) =
      (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) + (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ((F.neighborSet x ∪ G.neighborSet x) \ (S : Set (Fin n))).ncard = _
  rw [Set.union_sdiff_distrib, Set.ncard_union_eq]
  exact Set.disjoint_left.mpr fun y h₁ h₂ => h x y ⟨h₁.1, h₂.1⟩

/-- Count the internal edges twice and the cut edges once in the degree sum. -/
lemma two_crossings {F : SimpleGraph (Fin n)} [DecidableRel F.Adj]
    (reg : F.IsRegularOfDegree 2) (conn : F.Connected)
    (S : Finset (Fin n)) (a b : Fin n) (ha : a ∈ S) (hb : b ∉ S) :
    2 ≤ (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) ∧
      ((∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) ≤ 3 →
        (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) = 2) := by
  classical
  have pos : 0 < (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) := by
    by_contra! h
    have closed : ∀ x y, x ∈ S → F.Adj x y → y ∈ S := by
      intro x y hx hxy
      by_contra hn
      have hy : 0 < (F.neighborSet x \ (S : Set (Fin n))).ncard :=
        by rw [Set.ncard_pos]; exact ⟨y,hxy,hn⟩
      exact (not_lt_of_ge h) (lt_of_lt_of_le hy (Finset.single_le_sum
        (f := fun z => (F.neighborSet z \ (S : Set (Fin n))).ncard) (fun _ _ => Nat.zero_le _) hx))
    have go : ∀ {i j}, F.Walk i j → i ∈ S → j ∈ S := by
      intro i j w hi
      induction w with
      | nil => exact hi
      | cons e _ ih => exact ih (closed _ _ hi e)
    exact hb (go (conn a b).some ha)
  let D : SimpleGraph (Fin n) :=
    { Adj := fun x y => F.Adj x y ∧ x ∈ S ∧ y ∈ S
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have eq : (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) + 2 * D.edgeFinset.card = S.card * 2 := by
    rw [← D.sum_degrees_eq_twice_card_edges]
    have hs : ∑ x ∈ S, D.degree x = ∑ x, D.degree x := by
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
      have he : D.neighborSet x = ∅ := Set.eq_empty_of_forall_notMem fun y h => hx h.2.1
      rw [he, Set.ncard_empty]
    rw [← hs, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, 2 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
        have he : D.neighborSet x = F.neighborSet x ∩ (S : Set (Fin n)) := by
          ext y
          exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hx,h.2⟩⟩
        rw [he, ← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter,
          OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree, reg x]
      _ = _ := by simp
  omega

end TourCuts

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/086c001d3bfb18882a79950b36cfc68da1bd449d/proofs/arxiv-2504.12095.R1.H1.lean
-- The matching lemmas and the construction of three matchings in small_cut
-- are adapted from the proof of arxiv-2504.12095.R1.H1 by @bigdegenenergy.

open Classical in
lemma SimpleGraph.IsBipartiteWith.univ_eq_union_of_pos_degree {n d : ℕ}
    {H : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : H.IsBipartiteWith s t) (hd : 1 ≤ d)
    (hreg : ∀ v, (H.neighborSet v).ncard = d) :
    s ∪ t = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  have hne : (H.neighborSet v).Nonempty := by
    rw [← Set.ncard_pos, hreg v]
    omega
  obtain ⟨w, hw⟩ := hne
  rcases hbip.mem_of_adj hw with ⟨hvs, _⟩ | ⟨hvt, _⟩
  · exact Or.inl hvs
  · exact Or.inr hvt

open Classical in
lemma SimpleGraph.IsBipartiteWith.card_eq_of_regular {n d : ℕ}
    {H : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : H.IsBipartiteWith s t) (hd : 1 ≤ d)
    (hreg : ∀ v, (H.neighborSet v).ncard = d) :
    s.toFinset.card = t.toFinset.card ∧ n = 2 * s.toFinset.card := by
  have huniv := hbip.univ_eq_union_of_pos_degree hd hreg
  have hdisj : Disjoint s.toFinset t.toFinset := by
    rw [Set.disjoint_toFinset]
    exact hbip.disjoint
  have hST_univ : s.toFinset ∪ t.toFinset = Finset.univ := by
    ext v
    simp [← Set.mem_union, huniv]
  have hsum_card : s.toFinset.card + t.toFinset.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hST_univ, Finset.card_univ, Fintype.card_fin]
  have hdeg : ∀ v, (H.neighborFinset v).card = d := by
    intro v
    rw [← Set.ncard_coe_finset, H.coe_neighborFinset, hreg v]
  have hleft : ∑ v ∈ s.toFinset, (H.neighborFinset v).card =
      ∑ v ∈ s.toFinset, ∑ w ∈ t.toFinset, if H.Adj v w then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_s : v ∈ s := Set.mem_toFinset.mp hv
    have hfilt : t.toFinset.filter (fun w => H.Adj v w) = H.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborFinset]
      refine ⟨fun h => h.2, fun hw => ⟨?_, hw⟩⟩
      rcases hbip.mem_of_adj hw with ⟨_, hwt⟩ | ⟨hvt, _⟩
      · exact hwt
      · exact absurd hvt (Set.disjoint_left.mp hbip.disjoint hv_s)
    rw [← hfilt, Finset.card_filter]
  have hright : ∑ w ∈ t.toFinset, (H.neighborFinset w).card =
      ∑ w ∈ t.toFinset, ∑ v ∈ s.toFinset, if H.Adj w v then 1 else 0 := by
    refine Finset.sum_congr rfl fun w hw => ?_
    have hw_t : w ∈ t := Set.mem_toFinset.mp hw
    have hfilt : s.toFinset.filter (fun v => H.Adj w v) = H.neighborFinset w := by
      ext v
      simp only [Finset.mem_filter, Set.mem_toFinset, SimpleGraph.mem_neighborFinset]
      refine ⟨fun h => h.2, fun hv => ⟨?_, hv⟩⟩
      rcases hbip.mem_of_adj hv with ⟨hws, _⟩ | ⟨_, hvs⟩
      · exact absurd hws (Set.disjoint_right.mp hbip.disjoint hw_t)
      · exact hvs
    rw [← hfilt, Finset.card_filter]
  have hswap : (∑ v ∈ s.toFinset, ∑ w ∈ t.toFinset, if H.Adj v w then 1 else 0) =
      ∑ w ∈ t.toFinset, ∑ v ∈ s.toFinset, if H.Adj w v then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    simp [H.adj_comm]
  have hmul : s.toFinset.card * d = t.toFinset.card * d := by
    calc
      s.toFinset.card * d = ∑ _ ∈ s.toFinset, d := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ v ∈ s.toFinset, (H.neighborFinset v).card := by simp [hdeg]
      _ = ∑ w ∈ t.toFinset, (H.neighborFinset w).card := by rw [hleft, hswap, ← hright]
      _ = ∑ _ ∈ t.toFinset, d := by simp [hdeg]
      _ = t.toFinset.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_eq : s.toFinset.card = t.toFinset.card :=
    Nat.eq_of_mul_eq_mul_right (by omega) hmul
  exact ⟨hcard_eq, by omega⟩

open Classical in
lemma hall_subset_side {n d : ℕ} {H : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : H.IsBipartiteWith s t) (hd : 1 ≤ d)
    (hreg : ∀ v, (H.neighborSet v).ncard = d)
    (U : Finset (Fin n)) (hU : U ⊆ s.toFinset) :
    U.card ≤ (U.biUnion fun x => H.neighborFinset x).card ∧
      (U.biUnion fun x => H.neighborFinset x) ⊆ t.toFinset := by
  set N := U.biUnion fun x => H.neighborFinset x
  have hN_sub : N ⊆ t.toFinset := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨v, hvU, hvw⟩ := hw
    rw [SimpleGraph.mem_neighborFinset] at hvw
    rw [Set.mem_toFinset]
    have hvs : v ∈ s := Set.mem_toFinset.mp (hU hvU)
    rcases hbip.mem_of_adj hvw with ⟨_, hwt⟩ | ⟨hvt, _⟩
    · exact hwt
    · exact absurd hvt (Set.disjoint_left.mp hbip.disjoint hvs)
  have hdeg : ∀ v, (H.neighborFinset v).card = d := fun v => by
    rw [← Set.ncard_coe_finset, H.coe_neighborFinset, hreg v]
  have hU_sum : U.card * d = ∑ x ∈ U, ∑ y ∈ N, if H.Adj x y then 1 else 0 := by
    calc
      U.card * d = ∑ _ ∈ U, d := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ x ∈ U, (H.neighborFinset x).card := by simp [hdeg]
      _ = ∑ x ∈ U, ∑ y ∈ N, if H.Adj x y then 1 else 0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hsub : H.neighborFinset x ⊆ N :=
          Finset.subset_biUnion_of_mem (fun x => H.neighborFinset x) hx
        have hfilt : N.filter (fun y => H.Adj x y) = H.neighborFinset x := by
          ext y
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => h.2, fun hy => ⟨hsub (by simpa using hy), hy⟩⟩
        rw [← hfilt, Finset.card_filter]
  have hN_le : ∑ x ∈ U, ∑ y ∈ N, (if H.Adj x y then 1 else 0) ≤ N.card * d := by
    rw [Finset.sum_comm]
    calc
      ∑ y ∈ N, ∑ x ∈ U, (if H.Adj x y then 1 else 0)
          ≤ ∑ y ∈ N, (H.neighborFinset y).card := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← Finset.card_filter]
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_filter] at hx
        rw [SimpleGraph.mem_neighborFinset]
        exact hx.2.symm
      _ = ∑ _ ∈ N, d := by simp [hdeg]
      _ = N.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hle : U.card ≤ N.card := Nat.le_of_mul_le_mul_right (hU_sum ▸ hN_le) (by omega)
  exact ⟨hle, hN_sub⟩

open Classical in
lemma exists_perfectMatching_of_regular_bipartite {n d : ℕ}
    {H : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : H.IsBipartiteWith s t) (hd : 1 ≤ d)
    (hreg : ∀ v, (H.neighborSet v).ncard = d) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  refine SimpleGraph.exists_isPerfectMatching_of_forall_ncard_le hbip ?_
  intro u
  have huniv := hbip.univ_eq_union_of_pos_degree hd hreg
  have hdisj : Disjoint s.toFinset t.toFinset := by
    rw [Set.disjoint_toFinset]
    exact hbip.disjoint
  set U := u.toFinset
  set U₁ := U ∩ s.toFinset
  set U₂ := U ∩ t.toFinset
  have hU_eq : U = U₁ ∪ U₂ := by
    ext x
    simp only [U₁, U₂, Finset.mem_union, Finset.mem_inter, Set.mem_toFinset]
    constructor
    · intro hx
      have hx_st : x ∈ s ∪ t := huniv ▸ Set.mem_univ x
      rcases hx_st with hxs | hxt
      · exact Or.inl ⟨hx, hxs⟩
      · exact Or.inr ⟨hx, hxt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hU_disj : Disjoint U₁ U₂ :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have h1 := hall_subset_side hbip hd hreg U₁ Finset.inter_subset_right
  have h2 := hall_subset_side hbip.symm hd hreg U₂ Finset.inter_subset_right
  have hN_disj : Disjoint (U₁.biUnion fun x => H.neighborFinset x)
      (U₂.biUnion fun x => H.neighborFinset x) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_right.mp hdisj (h1.2 hx1) (h2.2 hx2)
  have hN_eq : (⋃ x ∈ u, H.neighborSet x).toFinset =
      (U₁.biUnion fun x => H.neighborFinset x) ∪ (U₂.biUnion fun x => H.neighborFinset x) := by
    ext y
    simp only [Set.mem_toFinset, Set.mem_iUnion, SimpleGraph.mem_neighborSet,
      Finset.mem_union, Finset.mem_biUnion, SimpleGraph.mem_neighborFinset, U₁, U₂, U,
      Finset.mem_inter]
    constructor
    · rintro ⟨x, hxu, hxy⟩
      have hx_st : x ∈ s ∪ t := huniv ▸ Set.mem_univ x
      rcases hx_st with hxs | hxt
      · exact Or.inl ⟨x, ⟨hxu, hxs⟩, hxy⟩
      · exact Or.inr ⟨x, ⟨hxu, hxt⟩, hxy⟩
    · rintro (⟨x, ⟨hxu, _⟩, hxy⟩ | ⟨x, ⟨hxu, _⟩, hxy⟩)
      · exact ⟨x, hxu, hxy⟩
      · exact ⟨x, hxu, hxy⟩
  calc
    u.ncard = U.card := by rw [← Set.ncard_coe_finset]; simp [U]
    _ = U₁.card + U₂.card := by rw [hU_eq, Finset.card_union_of_disjoint hU_disj]
    _ ≤ (U₁.biUnion fun x => H.neighborFinset x).card +
          (U₂.biUnion fun x => H.neighborFinset x).card :=
      Nat.add_le_add h1.1 h2.1
    _ = ((U₁.biUnion fun x => H.neighborFinset x) ∪
          (U₂.biUnion fun x => H.neighborFinset x)).card :=
      (Finset.card_union_of_disjoint hN_disj).symm
    _ = (⋃ x ∈ u, H.neighborSet x).toFinset.card := by rw [hN_eq]
    _ = (⋃ x ∈ u, H.neighborSet x).ncard := by rw [← Set.ncard_coe_finset]; simp

open Classical in
lemma delete_matching_regular {n d : ℕ}
    {H : SimpleGraph (Fin n)} (M : H.Subgraph) (hM : M.IsPerfectMatching)
    (hreg : ∀ v, (H.neighborSet v).ncard = d) :
    let H' : SimpleGraph (Fin n) :=
      { Adj := fun u v => H.Adj u v ∧ ¬ M.Adj u v
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
        loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩ }
    H' ≤ H ∧ (∀ v, (H'.neighborSet v).ncard = d - 1) ∧ (∀ u v, ¬ (M.Adj u v ∧ H'.Adj u v)) := by
  intro H'
  refine ⟨fun _ _ h => h.1, ?_, fun _ _ ⟨hm, hh⟩ => hh.2 hm⟩
  intro v
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  obtain ⟨w, hvw, hw_uniq⟩ := hM v
  have hw_mem : w ∈ H.neighborSet v := M.adj_sub hvw
  have hset : H'.neighborSet v = H.neighborSet v \ {w} := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff, H']
    constructor
    · rintro ⟨hz1, hz2⟩
      exact ⟨hz1, fun hzw => hz2 (hzw ▸ hvw)⟩
    · rintro ⟨hz1, hzw⟩
      exact ⟨hz1, fun hm => hzw (hw_uniq z hm)⟩
  rw [hset, Set.ncard_sdiff_singleton_of_mem hw_mem, hreg v]

lemma sup_matchings_isRegularOfDegree_two {n : ℕ}
    {P₁ P₂ : SimpleGraph (Fin n)}
    [∀ v, Fintype ((P₁ ⊔ P₂).neighborSet v)]
    (hP₁ : ∀ v, ∃! w, P₁.Adj v w) (hP₂ : ∀ v, ∃! w, P₂.Adj v w)
    (hdisj : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v)) :
    (P₁ ⊔ P₂).IsRegularOfDegree 2 := by
  intro v
  obtain ⟨w₁, hw₁, hw₁u⟩ := hP₁ v
  obtain ⟨w₂, hw₂, hw₂u⟩ := hP₂ v
  have hne : w₁ ≠ w₂ := fun h => hdisj v w₁ ⟨hw₁, h ▸ hw₂⟩
  have hset : (P₁ ⊔ P₂).neighborFinset v = {w₁, w₂} := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hz | hz)
      · exact Or.inl (hw₁u z hz)
      · exact Or.inr (hw₂u z hz)
    · rintro (rfl | rfl)
      · exact Or.inl hw₁
      · exact Or.inr hw₂
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_pair hne]

namespace TourCuts
open SimpleGraph OMA.S_arxiv_2504_12095

/-- A cut of size at most three between nonempty shores has size three,
and every spanning 2-factor crosses it twice. -/
theorem small_cut {n k : ℕ} (G : SimpleGraph (Fin n)) (hk3 : 3 ≤ k)
    (hbip_ex : G.IsBipartite) (hreg : ∀ v, (G.neighborSet v).ncard = k)
    (hTFH : TwoFactorHamiltonian G) (S : Finset (Fin n))
    (a b : Fin n) (ha : a ∈ S) (hb : b ∉ S) (small : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) ≤ 3) :
    (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 3 ∧ ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      F ≤ G → F.IsRegularOfDegree 2 → (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) = 2 := by
  classical
  constructor
  · have pair : ∀ (A B : SimpleGraph (Fin n)), A ≤ G → B ≤ G →
        (∀ v, ∃! w, A.Adj v w) → (∀ v, ∃! w, B.Adj v w) →
        (∀ u v, ¬ (A.Adj u v ∧ B.Adj u v)) →
        2 ≤ (∑ x ∈ S, (A.neighborSet x \ (S : Set (Fin n))).ncard) +
          (∑ x ∈ S, (B.neighborSet x \ (S : Set (Fin n))).ncard) := by
      intro A B hA hB rA rB hd
      rw [← add_cut hd]
      have hR : (A ⊔ B).IsRegularOfDegree 2 :=
        sup_matchings_isRegularOfDegree_two rA rB hd
      exact (two_crossings hR (hTFH.2 _ (sup_le hA hB) (by convert hR)) S a b ha hb).1
    obtain ⟨s, t, hbip⟩ := hbip_ex.exists_isBipartiteWith
    have hk1 : 1 ≤ k := by omega
    obtain ⟨M₁, hM₁⟩ := exists_perfectMatching_of_regular_bipartite hbip hk1 hreg
    have hdel₁ := delete_matching_regular M₁ hM₁ hreg
    set G₁ : SimpleGraph (Fin n) :=
      { Adj := fun u v => G.Adj u v ∧ ¬ M₁.Adj u v
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
        loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
    have hG₁G : G₁ ≤ G := hdel₁.1
    have hG₁reg : ∀ v, (G₁.neighborSet v).ncard = k - 1 := hdel₁.2.1
    have hdisj₁ : ∀ u v, ¬ (M₁.Adj u v ∧ G₁.Adj u v) := hdel₁.2.2
    have hG₁bip : G₁.IsBipartiteWith s t :=
      ⟨hbip.disjoint, fun _ _ hadj => hbip.mem_of_adj (hG₁G hadj)⟩
    obtain ⟨M₂, hM₂⟩ := exists_perfectMatching_of_regular_bipartite hG₁bip (by omega) hG₁reg
    have hdel₂ := delete_matching_regular M₂ hM₂ hG₁reg
    set G₂ : SimpleGraph (Fin n) :=
      { Adj := fun u v => G₁.Adj u v ∧ ¬ M₂.Adj u v
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
        loopless := ⟨fun _ h => G₁.loopless.irrefl _ h.1⟩ }
    have hG₂G₁ : G₂ ≤ G₁ := hdel₂.1
    have hG₂reg : ∀ v, (G₂.neighborSet v).ncard = k - 2 := hdel₂.2.1
    have hdisj₂ : ∀ u v, ¬ (M₂.Adj u v ∧ G₂.Adj u v) := hdel₂.2.2
    have hG₂bip : G₂.IsBipartiteWith s t :=
      ⟨hbip.disjoint, fun _ _ hadj => hG₁bip.mem_of_adj (hG₂G₁ hadj)⟩
    obtain ⟨M₃, hM₃⟩ := exists_perfectMatching_of_regular_bipartite hG₂bip (by omega) hG₂reg
    let P₁ := M₁.spanningCoe
    let P₂ := M₂.spanningCoe
    let P₃ := M₃.spanningCoe
    have hP₁G : P₁ ≤ G := fun _ _ h => M₁.adj_sub h
    have hP₂G : P₂ ≤ G := fun _ _ h => hG₁G (M₂.adj_sub h)
    have hP₃G : P₃ ≤ G := fun _ _ h => hG₁G (hG₂G₁ (M₃.adj_sub h))
    have hP₁ : ∀ v, ∃! w, P₁.Adj v w :=
      (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₁
    have hP₂ : ∀ v, ∃! w, P₂.Adj v w :=
      (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₂
    have hP₃ : ∀ v, ∃! w, P₃.Adj v w :=
      (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₃
    have hd₁₂ : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v) :=
      fun u v ⟨h1, h2⟩ => hdisj₁ u v ⟨h1, M₂.adj_sub h2⟩
    have hd₂₃ : ∀ u v, ¬ (P₂.Adj u v ∧ P₃.Adj u v) :=
      fun u v ⟨h2, h3⟩ => hdisj₂ u v ⟨h2, M₃.adj_sub h3⟩
    have hd₁₃ : ∀ u v, ¬ (P₁.Adj u v ∧ P₃.Adj u v) :=
      fun u v ⟨h1, h3⟩ => hdisj₁ u v ⟨h1, hG₂G₁ (M₃.adj_sub h3)⟩
    have h12 := pair P₁ P₂ hP₁G hP₂G hP₁ hP₂ hd₁₂
    have h13 := pair P₁ P₃ hP₁G hP₃G hP₁ hP₃ hd₁₃
    have h23 := pair P₂ P₃ hP₂G hP₃G hP₂ hP₃ hd₂₃
    have hd : ∀ u v, ¬ ((P₁ ⊔ P₂).Adj u v ∧ P₃.Adj u v) := by
      rintro u v ⟨h,h3⟩
      rcases h with h | h
      · exact hd₁₃ u v ⟨h,h3⟩
      · exact hd₂₃ u v ⟨h,h3⟩
    have hle := monotone_cut (sup_le (sup_le hP₁G hP₂G) hP₃G) S
    rw [add_cut hd, add_cut hd₁₂] at hle
    omega
  · intro F _ hF hR
    exact (two_crossings hR (hTFH.2 F hF (by convert hR)) S a b ha hb).2
      ((monotone_cut hF S).trans small)
end TourCuts

namespace OMA.R_arxiv_2504_12095_R1_H2_R1
open SimpleGraph OMA.S_arxiv_2504_12095

/-- Exclude degree four and above. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)), n % 4 = 2 → 4 ≤ k →
    G.IsBipartite → (∀ v, (G.neighborSet v).ncard = k) → ¬ TwoFactorHamiltonian G

/-- Cut into two smaller cubic 2-factor Hamiltonian graphs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 4 = 2 → G.IsBipartite →
    (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n →
    (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 3 →
    (∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], F ≤ G →
      F.IsRegularOfDegree 2 → (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) = 2) →
    ∃ (l r : ℕ) (A : SimpleGraph (Fin l)) (B : SimpleGraph (Fin r)),
      l < n ∧ r < n ∧ l % 4 = 2 ∧ r % 4 = 2 ∧
      A.IsBipartite ∧ B.IsBipartite ∧
      (∀ v, (A.neighborSet v).ncard = 3) ∧ (∀ v, (B.neighborSet v).ncard = 3) ∧
      TwoFactorHamiltonian A ∧ TwoFactorHamiltonian B ∧
      ∃ (x : Fin l) (y : Fin r) (e : A.neighborSet x ≃ B.neighborSet y),
        Nonempty (starProduct A B x y e ≃g G)

/-- Identify the cubic graphs with no nontrivial small cut. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 4 = 2 → G.IsBipartite →
    (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    (∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n → 4 ≤ (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard)) →
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨ Nonempty (G ≃g heawood)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2504_12095_R1.H2 := by
  classical
  intro hi splitCut core n k G hn hk bip reg tf
  have he : k = 3 := by
    by_contra h
    exact hi n k G hn (by omega) bip reg tf
  subst k
  refine ⟨rfl, ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases big : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n → 4 ≤ (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard)
    · rcases core n G hn bip reg tf big with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact Built.iso Built.complete f.symm
      · exact Built.iso Built.heawoodGraph f.symm
    push Not at big
    obtain ⟨S,hs,ht,hsmall⟩ := big
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hex : ∃ b : Fin n, b ∉ S := by
      by_contra! h
      have hh := Finset.eq_univ_of_forall h
      rw [hh, Finset.card_univ, Fintype.card_fin] at ht
      omega
    obtain ⟨b,hb⟩ := hex
    have hc := TourCuts.small_cut G (by decide : 3 ≤ 3) bip reg tf S a b ha hb (by omega)
    obtain ⟨l,r,A,B,hl,hr,ml,mr,ba,bb,ra,rb,ta,tb,x,y,e,⟨f⟩⟩ :=
      splitCut n G hn bip reg tf S hs ht hc.1 hc.2
    exact Built.iso (Built.product x y e (ih l hl A ml ba ta ra) (ih r hr B mr bb tb rb)) f
end OMA.R_arxiv_2504_12095_R1_H2_R1
