import OMAReductions.R_smith_longest_cycles_conjecture_R1_H2_R1

/-!
# Smith's Conjecture in the Dense Regime `n <= 9*k - 30` (`k >= 9`)

This file proves `OMA.R_smith_longest_cycles_conjecture_R1_H2_R1.H1`: in any `k`-connected
simple graph `G` on `n` vertices with `9 <= k` and `n <= 9*k - 30`, any two longest cycles
`c` and `d` of `G` share at least `k` vertices.

We formalize the elementary proof of J. Gutierrez (arXiv:2611.07145, Theorem 1):
1. Menger's vertex theorem (via Goring's inductive proof) and the `k`-fan lemma.
2. Cycle indexing, the longest-cycle exchange rule, exterior component attachments,
   and the path-routing lemma.
3. The four-fan lemma: if `G - C` or `G - D` contains a 4-vertex path, then `5*(k - 3) <= |C|`,
   contradicting `2 * |C| < n + k` when `n <= 9*k - 30`.
4. The no-`P_4` intersection lower bound: if neither `G - C` nor `G - D` contains a 4-vertex
   path, then `k <= |V(C) cap V(D)|` (analyzing `P_3`-free, star, and triangle exterior components).
-/

namespace OMA.P_smith_longest_cycles_conjecture_R1_H2_R1_H1

open Classical
open OMA.S_smith_longest_cycles_conjecture
open OMA.R_smith_longest_cycles_conjecture_R1

noncomputable section

private lemma walk_uncons_of_pos {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : 1 ≤ p.length) :
    ∃ (z : V) (h : G.Adj a z) (q : G.Walk z b), p = SimpleGraph.Walk.cons h q := by
  cases p with
  | nil => simp at hp
  | @cons _ z _ h q => exact ⟨z, h, q, rfl⟩

-- Section 1: Göring's proof of Menger's vertex theorem and the Fan Lemma

section Menger

private def IsSeparator {n : ℕ} (G : SimpleGraph (Fin n)) (A B W : Finset (Fin n)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : G.Walk a b, ∃ w ∈ p.support, w ∈ W

private structure DisjPaths {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (k : ℕ) where
  src : Fin k → Fin n
  dst : Fin k → Fin n
  path : ∀ i : Fin k, G.Walk (src i) (dst i)
  src_mem : ∀ i, src i ∈ A
  dst_mem : ∀ i, dst i ∈ B
  isPath : ∀ i, (path i).IsPath
  disj : ∀ i j, i ≠ j → ∀ w, w ∈ (path i).support → w ∉ (path j).support

private lemma walk_lift_le {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    {a b : Fin n} (p : G₁.Walk a b) :
    ∃ q : G₂.Walk a b, q.support = p.support ∧ q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | @cons u v w huv r ih =>
    obtain ⟨q, hsup, hlen⟩ := ih
    exact ⟨.cons (hle huv) q, by simp [hsup], by simp [hlen]⟩

private lemma walk_in_deleteEdges {n : ℕ} {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    {a b : Fin n} (p : G.Walk a b) (havoid : e ∉ p.edges) :
    ∃ q : (G.deleteEdges {e}).Walk a b, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons u v w huv r ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at havoid
    obtain ⟨q, hsup⟩ := ih havoid.2
    have hadj : (G.deleteEdges {e}).Adj u v := by
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨huv, by simp [Ne.symm havoid.1]⟩
    exact ⟨.cons hadj q, by simp [hsup]⟩

private lemma walk_prefix_to_mem {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (W : Finset (Fin n)) (h : ∃ w ∈ p.support, w ∈ W) :
    ∃ z ∈ W, ∃ q : G.Walk a z,
      q.IsPath ∧
      (∀ w ∈ q.support, w ∈ p.support) ∧
      (∀ e ∈ q.edges, e ∈ p.edges) ∧
      (∀ w ∈ q.support, w ∈ W → w = z) := by
  induction p with
  | nil =>
    obtain ⟨w, hw, hwW⟩ := h
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨w, hwW, .nil, SimpleGraph.Walk.IsPath.nil, fun _ hx => hx, fun _ hx => hx,
      fun _ hx _ => by simpa using hx⟩
  | @cons u v w huv r ih =>
    by_cases hu : u ∈ W
    · refine ⟨u, hu, .nil, SimpleGraph.Walk.IsPath.nil, ?_, fun _ hx => by simp at hx, ?_⟩
      · intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx
        exact SimpleGraph.Walk.start_mem_support _
      · intro x hx _; simpa using hx
    · have hr : ∃ x ∈ r.support, x ∈ W := by
        obtain ⟨x, hx, hxW⟩ := h
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hxr
        · exact (hu hxW).elim
        · exact ⟨x, hxr, hxW⟩
      obtain ⟨z, hzW, q, hqPath, hqSup, hqEdg, hqW⟩ := ih hr
      by_cases huq : u ∈ q.support
      · let q' : G.Walk u z := q.dropUntil u huq
        refine ⟨z, hzW, q', hqPath.dropUntil huq, ?_, ?_, ?_⟩
        · intro x hx
          exact List.mem_cons_of_mem u (hqSup x (SimpleGraph.Walk.support_dropUntil_subset_support q huq hx))
        · intro e he
          exact List.mem_cons_of_mem _ (hqEdg e (SimpleGraph.Walk.edges_dropUntil_subset_edges q huq he))
        · intro x hx hxW
          exact hqW x (SimpleGraph.Walk.support_dropUntil_subset_support q huq hx) hxW
      · refine ⟨z, hzW, .cons huv q, SimpleGraph.Walk.IsPath.cons hqPath huq, ?_, ?_, ?_⟩
        · intro x hx
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hxq
          · exact SimpleGraph.Walk.start_mem_support _
          · exact List.mem_cons_of_mem u (hqSup x hxq)
        · intro e he
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | heq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hqEdg e heq)
        · intro x hx hxW
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hxq
          · exact (hu hxW).elim
          · exact hqW x hxq hxW

private lemma walk_suffix_from_mem {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    (p : G.Walk a b) (W : Finset (Fin n)) (h : ∃ w ∈ p.support, w ∈ W) :
    ∃ z ∈ W, ∃ q : G.Walk z b,
      q.IsPath ∧
      (∀ w ∈ q.support, w ∈ p.support) ∧
      (∀ e ∈ q.edges, e ∈ p.edges) ∧
      (∀ w ∈ q.support, w ∈ W → w = z) := by
  have hrev : ∃ w ∈ p.reverse.support, w ∈ W := by
    obtain ⟨w, hw, hwW⟩ := h
    exact ⟨w, by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse], hwW⟩
  obtain ⟨z, hzW, q, hqPath, hqSup, hqEdg, hqW⟩ := walk_prefix_to_mem p.reverse W hrev
  refine ⟨z, hzW, q.reverse, hqPath.reverse, ?_, ?_, ?_⟩
  · intro w hw
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
    have h1 := hqSup w hw
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
  · intro e he
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    have h1 := hqEdg e he
    rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h1
  · intro w hw hwW
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
    exact hqW w hw hwW

private lemma disjPaths_trim_dst {n k : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (dp : DisjPaths G A B k) :
    ∃ dp' : DisjPaths G A B k,
      ∀ i w, w ∈ (dp'.path i).support → w ∈ B → w = dp'.dst i := by
  have hex : ∀ i : Fin k, ∃ z ∈ B, ∃ q : G.Walk (dp.src i) z,
      q.IsPath ∧ (∀ w ∈ q.support, w ∈ (dp.path i).support) ∧
      (∀ w ∈ q.support, w ∈ B → w = z) := fun i => by
    obtain ⟨z, hzB, q, hqp, hqs, _, hqB⟩ :=
      walk_prefix_to_mem (dp.path i) B ⟨dp.dst i, (dp.path i).end_mem_support, dp.dst_mem i⟩
    exact ⟨z, hzB, q, hqp, hqs, hqB⟩
  choose dst' hdst'B path' hpath'P hpath'Sub hpath'B using hex
  refine ⟨⟨dp.src, dst', path', dp.src_mem, hdst'B, hpath'P, ?_⟩, hpath'B⟩
  intro i j hij w hwi hwj
  exact dp.disj i j hij w (hpath'Sub i w hwi) (hpath'Sub j w hwj)

private lemma disjPaths_trim_src {n k : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (dp : DisjPaths G A B k) :
    ∃ dp' : DisjPaths G A B k,
      ∀ i w, w ∈ (dp'.path i).support → w ∈ A → w = dp'.src i := by
  have hex : ∀ i : Fin k, ∃ z ∈ A, ∃ q : G.Walk z (dp.dst i),
      q.IsPath ∧ (∀ w ∈ q.support, w ∈ (dp.path i).support) ∧
      (∀ w ∈ q.support, w ∈ A → w = z) := fun i => by
    obtain ⟨z, hzA, q, hqp, hqs, _, hqA⟩ :=
      walk_suffix_from_mem (dp.path i) A ⟨dp.src i, (dp.path i).start_mem_support, dp.src_mem i⟩
    exact ⟨z, hzA, q, hqp, hqs, hqA⟩
  choose src' hsrc'A path' hpath'P hpath'Sub hpath'A using hex
  refine ⟨⟨src', dp.dst, path', hsrc'A, dp.dst_mem, hpath'P, ?_⟩, hpath'A⟩
  intro i j hij w hwi hwj
  exact dp.disj i j hij w (hpath'Sub i w hwi) (hpath'Sub j w hwj)

private lemma walk_avoid_sym2_of_endpoint_not_mem {n : ℕ} {G : SimpleGraph (Fin n)}
    {u v a b : Fin n} (p : G.Walk a b) (hu : u ∉ p.support) : s(u, v) ∉ p.edges := by
  intro hmem
  exact hu (p.fst_mem_support_of_mem_edges hmem)

private lemma menger_vertex {n : ℕ} :
    ∀ (m : ℕ) (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (k : ℕ),
      G.edgeSet.ncard = m →
      (∀ W : Finset (Fin n), IsSeparator G A B W → k ≤ W.card) →
      Nonempty (DisjPaths G A B k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro G A B k hm hsep
  by_cases hm0 : m = 0
  · -- No edges: every walk is nil, so A ∩ B is a separator
    have hno : ∀ x y : Fin n, ¬ G.Adj x y := fun x y hxy => by
      have hmem : s(x, y) ∈ G.edgeSet := hxy
      have hpos : 0 < G.edgeSet.ncard := Set.ncard_pos (Set.toFinite _) |>.mpr ⟨s(x, y), hmem⟩
      omega
    have hAB_sep : IsSeparator G A B (A ∩ B) := by
      intro a ha b hb p
      cases p with
      | nil => exact ⟨a, SimpleGraph.Walk.start_mem_support _, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
      | @cons _ v _ huv _ => exact (hno a v huv).elim
    have hk_le : k ≤ (A ∩ B).card := hsep (A ∩ B) hAB_sep
    let emb : Fin (A ∩ B).card ↪ Fin n := (A ∩ B).orderEmbOfFin rfl |>.toEmbedding
    let f : Fin k → Fin n := fun i => emb ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩
    have hf_mem : ∀ i : Fin k, f i ∈ A ∩ B := fun i => Finset.orderEmbOfFin_mem (A ∩ B) rfl _
    have hf_inj : Function.Injective f := fun i j h => by
      have h1 := emb.injective h
      exact Fin.ext (congrArg (fun z : Fin (A ∩ B).card => z.val) h1)
    exact ⟨⟨f, f, fun _ => .nil, fun i => (Finset.mem_inter.mp (hf_mem i)).1,
      fun i => (Finset.mem_inter.mp (hf_mem i)).2, fun _ => SimpleGraph.Walk.IsPath.nil,
      fun i j hij w hwi hwj => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hwi hwj
        exact hij (hf_inj (hwi.symm.trans hwj))⟩⟩
  · -- Pick an edge e = s(u, v) in G
    have hne : G.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u0 v0 =>
    have huv0 : G.Adj u0 v0 := he
    let G' : SimpleGraph (Fin n) := G.deleteEdges {s(u0, v0)}
    have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
    have hcard_lt : G'.edgeSet.ncard < m := by
      have hsub : G'.edgeSet ⊂ G.edgeSet := by
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨SimpleGraph.edgeSet_mono hle, ?_⟩
        intro heq
        have h1 : s(u0, v0) ∈ G'.edgeSet := heq ▸ he
        have h2 : G'.Adj u0 v0 := h1
        rw [SimpleGraph.deleteEdges_adj] at h2
        exact h2.2 (Set.mem_singleton _)
      have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
      omega
    by_cases hG'_sep : ∀ W : Finset (Fin n), IsSeparator G' A B W → k ≤ W.card
    · obtain ⟨dp⟩ := ih G'.edgeSet.ncard hcard_lt G' A B k rfl hG'_sep
      have hlift : ∀ i : Fin k, ∃ q : G.Walk (dp.src i) (dp.dst i), q.support = (dp.path i).support :=
        fun i => let ⟨q, hs, _⟩ := walk_lift_le hle (dp.path i); ⟨q, hs⟩
      choose q hq using hlift
      exact ⟨⟨dp.src, dp.dst, q, dp.src_mem, dp.dst_mem,
        fun i => (SimpleGraph.Walk.isPath_def _).mpr (by rw [hq i]; exact (dp.isPath i).support_nodup),
        fun i j hij w hwi hwj => dp.disj i j hij w (by rwa [← hq i]) (by rwa [← hq j])⟩⟩
    · push Not at hG'_sep
      obtain ⟨W, hW_sep, hW_lt⟩ := hG'_sep
      -- Define CA: vertices reachable from A \ W in G' - W
      let CA : Finset (Fin n) := Finset.univ.filter fun x =>
        x ∉ W ∧ ∃ a ∈ A, a ∉ W ∧ ∃ p : G'.Walk a x, ∀ z ∈ p.support, z ∉ W
      -- W cannot separate A and B in G
      have hnot_G : ¬ IsSeparator G A B W := fun h => by
        have := hsep W h; omega
      have hW_plus : ∀ z : Fin n, z = u0 ∨ z = v0 → IsSeparator G A B (insert z W) := by
        intro z hz a ha b hb p
        by_contra hno
        push Not at hno
        have havoid_e : s(u0, v0) ∉ p.edges := by
          intro hmem
          rcases hz with rfl | rfl
          · exact hno z (p.fst_mem_support_of_mem_edges hmem) (Finset.mem_insert_self _ _)
          · exact hno z (p.snd_mem_support_of_mem_edges hmem) (Finset.mem_insert_self _ _)
        obtain ⟨q, hqsup⟩ := walk_in_deleteEdges p havoid_e
        obtain ⟨w, hwq, hwW⟩ := hW_sep a ha b hb q
        exact hno w (hqsup ▸ hwq) (Finset.mem_insert_of_mem hwW)
      have hu0_notW : u0 ∉ W := fun h => hnot_G (by
        have := hW_plus u0 (Or.inl rfl)
        rwa [Finset.insert_eq_of_mem h] at this)
      have hv0_notW : v0 ∉ W := fun h => hnot_G (by
        have := hW_plus v0 (Or.inr rfl)
        rwa [Finset.insert_eq_of_mem h] at this)
      have hW_card : W.card + 1 = k := by
        have h1 : k ≤ (insert u0 W).card := hsep _ (hW_plus u0 (Or.inl rfl))
        rw [Finset.card_insert_of_notMem hu0_notW] at h1
        omega
      -- Exactly one of u0, v0 is in CA!
      have hex_p : ∃ a ∈ A, ∃ b ∈ B, ∃ p : G.Walk a b, ∀ w ∈ p.support, w ∉ W := by
        unfold IsSeparator at hnot_G
        push Not at hnot_G
        exact hnot_G
      obtain ⟨a0, ha0A, b0, hb0B, p0, hp0_avoid⟩ := hex_p
      have hp0_hits : ∃ w ∈ p0.support, w ∈ ({u0, v0} : Finset (Fin n)) := by
        by_contra hno
        push Not at hno
        have havoid_e : s(u0, v0) ∉ p0.edges :=
          walk_avoid_sym2_of_endpoint_not_mem p0 (fun h => hno u0 h (by simp))
        obtain ⟨q, hqsup⟩ := walk_in_deleteEdges p0 havoid_e
        obtain ⟨w, hwq, hwW⟩ := hW_sep a0 ha0A b0 hb0B q
        exact hp0_avoid w (hqsup ▸ hwq) hwW
      have hone_in : u0 ∈ CA ∨ v0 ∈ CA := by
        obtain ⟨z, hzUV, q, _, hqSup, _, hqOnly⟩ := walk_prefix_to_mem p0 {u0, v0} hp0_hits
        have hq_no_e : s(u0, v0) ∉ q.edges := by
          intro hmem
          have h1 := hqOnly u0 (q.fst_mem_support_of_mem_edges hmem) (by simp)
          have h2 := hqOnly v0 (q.snd_mem_support_of_mem_edges hmem) (by simp)
          exact G.ne_of_adj huv0 (h1.trans h2.symm)
        obtain ⟨q', hq'sup⟩ := walk_in_deleteEdges q hq_no_e
        have hzCA : z ∈ CA := by
          simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hp0_avoid z (hqSup z q.end_mem_support), a0, ha0A,
            hp0_avoid a0 p0.start_mem_support, q', fun x hx => hp0_avoid x (hqSup x (hq'sup ▸ hx))⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzUV
        rcases hzUV with rfl | rfl
        · exact Or.inl hzCA
        · exact Or.inr hzCA
      have hnot_both : ¬ (u0 ∈ CA ∧ v0 ∈ CA) := by
        rintro ⟨huCA, hvCA⟩
        obtain ⟨z, hzUV, q, _, hqSup, _, hqOnly⟩ := walk_suffix_from_mem p0 {u0, v0} hp0_hits
        have hq_no_e : s(u0, v0) ∉ q.edges := by
          intro hmem
          have h1 := hqOnly u0 (q.fst_mem_support_of_mem_edges hmem) (by simp)
          have h2 := hqOnly v0 (q.snd_mem_support_of_mem_edges hmem) (by simp)
          exact G.ne_of_adj huv0 (h1.trans h2.symm)
        obtain ⟨q', hq'sup⟩ := walk_in_deleteEdges q hq_no_e
        have hzCA : z ∈ CA := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzUV
          rcases hzUV with rfl | rfl <;> assumption
        simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and] at hzCA
        obtain ⟨_, a1, ha1A, _, p1, hp1_av⟩ := hzCA
        obtain ⟨w, hw_app, hwW⟩ := hW_sep a1 ha1A b0 hb0B (p1.append q')
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw_app
        rcases hw_app with hw1 | hw2
        · exact hp1_av w hw1 hwW
        · have hw2' : w ∈ q'.support := List.mem_of_mem_tail hw2
          exact hp0_avoid w (hqSup w (hq'sup ▸ hw2')) hwW
      -- Choose (u, v) with {u, v} = {u0, v0}, u ∈ CA, v ∉ CA
      have hpair : ∃ u v : Fin n, G.Adj u v ∧ s(u, v) = s(u0, v0) ∧
          u ∉ W ∧ v ∉ W ∧ u ∈ CA ∧ v ∉ CA := by
        rcases hone_in with hu | hv
        · exact ⟨u0, v0, huv0, rfl, hu0_notW, hv0_notW, hu, fun hv => hnot_both ⟨hu, hv⟩⟩
        · exact ⟨v0, u0, huv0.symm, Sym2.eq_swap, hv0_notW, hu0_notW, hv, fun hu => hnot_both ⟨hu, hv⟩⟩
      obtain ⟨u, v, huv, heuv, huW, hvW, huCA, hvCA⟩ := hpair
      have hWu_sep_G : IsSeparator G A B (insert u W) := by
        have h1 : u = u0 ∨ u = v0 := by
          have : u ∈ s(u0, v0) := heuv ▸ Sym2.mem_mk_left u v
          simpa using this
        exact hW_plus u h1
      have hWv_sep_G : IsSeparator G A B (insert v W) := by
        have h1 : v = u0 ∨ v = v0 := by
          have : v ∈ s(u0, v0) := heuv ▸ Sym2.mem_mk_right u v
          simpa using this
        exact hW_plus v h1
      -- Claim 1: every (A, insert u W)-separator in G' has card >= k
      have hsep_L : ∀ X : Finset (Fin n), IsSeparator G' A (insert u W) X → k ≤ X.card := by
        intro X hX
        apply hsep X
        intro a ha b hb p
        obtain ⟨z, hzWu, q, _, hqSup, _, hqOnly⟩ :=
          walk_prefix_to_mem p (insert u W) (hWu_sep_G a ha b hb p)
        have hq_no_e : s(u0, v0) ∉ q.edges := by
          rw [← heuv]
          intro hmem
          have hu_in : u ∈ q.support := q.fst_mem_support_of_mem_edges hmem
          have hv_in : v ∈ q.support := q.snd_mem_support_of_mem_edges hmem
          have hzu : u = z := hqOnly u hu_in (Finset.mem_insert_self _ _)
          subst hzu
          -- Split q at v: takeUntil v avoids u (since q is a path and u is the endpoint ≠ v)
          let q1 : G.Walk a v := q.takeUntil v hv_in
          have hu_not_q1 : u ∉ q1.support := by
            intro hu1
            have h1 := hqOnly u (SimpleGraph.Walk.support_takeUntil_subset_support q hv_in hu1)
              (Finset.mem_insert_self _ _)
            -- Wait: q is a path ending at u, and v ≠ u, so u cannot be in takeUntil v!
            have hsp := congrArg SimpleGraph.Walk.support (q.take_spec hv_in)
            rw [SimpleGraph.Walk.support_append] at hsp
            have hnd : (q1.support ++ (q.dropUntil v hv_in).support.tail).Nodup := by
              dsimp only [q1]; rw [hsp]; exact (‹q.IsPath›).support_nodup
            have hu_tail : u ∈ (q.dropUntil v hv_in).support.tail :=
              end_mem_tail_support_of_pos _ (walk_pos_of_ne _ (G.ne_of_adj huv).symm)
            exact (List.nodup_append.mp hnd).2.2 u hu1 u hu_tail rfl
          have hq1_no_e : s(u0, v0) ∉ q1.edges := by
            rw [← heuv]
            exact walk_avoid_sym2_of_endpoint_not_mem q1 hu_not_q1
          obtain ⟨q1', hq1'sup⟩ := walk_in_deleteEdges q1 hq1_no_e
          have hq1'_noW : ∀ x ∈ q1'.support, x ∉ W := by
            intro x hx hxW
            have hxq : x ∈ q.support :=
              SimpleGraph.Walk.support_takeUntil_subset_support q hv_in (hq1'sup ▸ hx)
            have hxu : x = u := hqOnly x hxq (Finset.mem_insert_of_mem hxW)
            exact huW (hxu ▸ hxW)
          have hv_in_CA : v ∈ CA := by
            simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hvW, a, ha, hq1'_noW a q1'.start_mem_support, q1', hq1'_noW⟩
          exact hvCA hv_in_CA
        obtain ⟨q', hq'sup⟩ := walk_in_deleteEdges q hq_no_e
        obtain ⟨x, hxq', hxX⟩ := hX a ha z hzWu q'
        exact ⟨x, hqSup x (hq'sup ▸ hxq'), hxX⟩
      -- Claim 2: every (insert v W, B)-separator in G' has card >= k
      have hsep_R : ∀ Y : Finset (Fin n), IsSeparator G' (insert v W) B Y → k ≤ Y.card := by
        intro Y hY
        apply hsep Y
        intro a ha b hb p
        obtain ⟨z, hzWv, q, hqPath, hqSup, _, hqOnly⟩ :=
          walk_suffix_from_mem p (insert v W) (hWv_sep_G a ha b hb p)
        have hq_no_e : s(u0, v0) ∉ q.edges := by
          rw [← heuv]
          intro hmem
          have hu_in : u ∈ q.support := q.fst_mem_support_of_mem_edges hmem
          have hv_in : v ∈ q.support := q.snd_mem_support_of_mem_edges hmem
          have hzv : v = z := hqOnly v hv_in (Finset.mem_insert_self _ _)
          subst hzv
          let q2 : G.Walk u b := q.dropUntil u hu_in
          have hv_not_q2 : v ∉ q2.support := by
            intro hv2
            have hsp := congrArg SimpleGraph.Walk.support (q.take_spec hu_in)
            rw [SimpleGraph.Walk.support_append] at hsp
            have hnd : ((q.takeUntil u hu_in).support ++ q2.support.tail).Nodup := by
              dsimp only [q2]; rw [hsp]; exact hqPath.support_nodup
            have hv_tail : v ∈ q2.support.tail := by
              rw [walk_support_cons_tail q2, List.mem_cons] at hv2
              rcases hv2 with hvu | hvt
              · exact (G.ne_of_adj huv hvu.symm).elim
              · exact hvt
            exact (List.nodup_append.mp hnd).2.2 v (q.takeUntil u hu_in).start_mem_support v hv_tail rfl
          have hq2_no_e : s(u0, v0) ∉ q2.edges := by
            rw [← heuv]
            intro hm
            exact hv_not_q2 (q2.snd_mem_support_of_mem_edges hm)
          obtain ⟨q2', hq2'sup⟩ := walk_in_deleteEdges q2 hq2_no_e
          have hq2'_noW : ∀ x ∈ q2'.support, x ∉ W := by
            intro x hx hxW
            have hxq : x ∈ q.support :=
              SimpleGraph.Walk.support_dropUntil_subset_support q hu_in (hq2'sup ▸ hx)
            have hxv : x = v := hqOnly x hxq (Finset.mem_insert_of_mem hxW)
            exact hvW (hxv ▸ hxW)
          simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and] at huCA
          obtain ⟨_, a1, ha1A, _, p1, hp1_av⟩ := huCA
          obtain ⟨w, hw_app, hwW⟩ := hW_sep a1 ha1A b hb (p1.append q2')
          rw [SimpleGraph.Walk.support_append, List.mem_append] at hw_app
          rcases hw_app with hw1 | hw2
          · exact hp1_av w hw1 hwW
          · exact hq2'_noW w (List.mem_of_mem_tail hw2) hwW
        obtain ⟨q', hq'sup⟩ := walk_in_deleteEdges q hq_no_e
        obtain ⟨y, hyq', hyY⟩ := hY z hzWv b hb q'
        exact ⟨y, hqSup y (hq'sup ▸ hyq'), hyY⟩
      -- Apply IH to both sides and trim!
      obtain ⟨dpL0⟩ := ih G'.edgeSet.ncard hcard_lt G' A (insert u W) k rfl hsep_L
      obtain ⟨dpR0⟩ := ih G'.edgeSet.ncard hcard_lt G' (insert v W) B k rfl hsep_R
      obtain ⟨dpL, hL_only⟩ := disjPaths_trim_dst dpL0
      obtain ⟨dpR, hR_only⟩ := disjPaths_trim_src dpR0
      -- Bijections onto insert u W and insert v W
      have hL_inj : Function.Injective dpL.dst := fun i j h => by
        by_contra hne
        have hj_mem : dpL.dst i ∈ (dpL.path j).support :=
          Eq.subst (motive := fun x => x ∈ (dpL.path j).support) h.symm (dpL.path j).end_mem_support
        exact dpL.disj i j hne (dpL.dst i) (dpL.path i).end_mem_support hj_mem
      have hR_inj : Function.Injective dpR.src := fun i j h => by
        by_contra hne
        have hj_mem : dpR.src i ∈ (dpR.path j).support :=
          Eq.subst (motive := fun x => x ∈ (dpR.path j).support) h.symm (dpR.path j).start_mem_support
        exact dpR.disj i j hne (dpR.src i) (dpR.path i).start_mem_support hj_mem
      have hL_surj : ∀ w ∈ insert u W, ∃ i : Fin k, dpL.dst i = w := by
        have hsub : Finset.univ.image dpL.dst ⊆ insert u W := fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact dpL.dst_mem i
        have hcard_eq : (Finset.univ.image dpL.dst).card = (insert u W).card := by
          rw [Finset.card_image_of_injective _ hL_inj, Finset.card_univ, Fintype.card_fin,
            Finset.card_insert_of_notMem huW, hW_card]
        have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        intro w hw
        rw [← heq] at hw
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw
        exact ⟨i, hi⟩
      have hR_surj : ∀ w ∈ insert v W, ∃ j : Fin k, dpR.src j = w := by
        have hsub : Finset.univ.image dpR.src ⊆ insert v W := fun x hx => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact dpR.src_mem j
        have hcard_eq : (Finset.univ.image dpR.src).card = (insert v W).card := by
          rw [Finset.card_image_of_injective _ hR_inj, Finset.card_univ, Fintype.card_fin,
            Finset.card_insert_of_notMem hvW, hW_card]
        have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        intro w hw
        rw [← heq] at hw
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hw
        exact ⟨j, hj⟩
      -- Side membership properties: dpL lives in CA ∪ W, dpR lives in CAᶜ ∪ W!
      have hL_side : ∀ i x, x ∈ (dpL.path i).support → x = dpL.dst i ∨ x ∈ CA := by
        intro i x hx
        by_cases hxe : x = dpL.dst i
        · exact Or.inl hxe
        · right
          have hnotWu : ∀ z ∈ ((dpL.path i).takeUntil x hx).support, z ∉ insert u W := by
            intro z hz hzWu
            have hzq : z ∈ (dpL.path i).support :=
              SimpleGraph.Walk.support_takeUntil_subset_support _ hx hz
            have hzd : z = dpL.dst i := hL_only i z hzq hzWu
            subst hzd
            have hsp := congrArg SimpleGraph.Walk.support ((dpL.path i).take_spec hx)
            rw [SimpleGraph.Walk.support_append] at hsp
            have hnd : (((dpL.path i).takeUntil x hx).support ++
                ((dpL.path i).dropUntil x hx).support.tail).Nodup := by
              rw [hsp]; exact (dpL.isPath i).support_nodup
            have hd_tail : dpL.dst i ∈ ((dpL.path i).dropUntil x hx).support.tail :=
              end_mem_tail_support_of_pos _ (walk_pos_of_ne _ hxe)
            exact (List.nodup_append.mp hnd).2.2 (dpL.dst i) hz (dpL.dst i) hd_tail rfl
          simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun hxW => hnotWu x ((dpL.path i).takeUntil x hx).end_mem_support
              (Finset.mem_insert_of_mem hxW),
            dpL.src i, dpL.src_mem i,
            fun haW => hnotWu (dpL.src i) ((dpL.path i).takeUntil x hx).start_mem_support
              (Finset.mem_insert_of_mem haW),
            (dpL.path i).takeUntil x hx,
            fun z hz hzW => hnotWu z hz (Finset.mem_insert_of_mem hzW)⟩
      have hR_side : ∀ j x, x ∈ (dpR.path j).support → x ≠ dpR.src j → x ∉ W ∧ x ∉ CA := by
        intro j x hx hxs
        have hnotWv : ∀ z ∈ ((dpR.path j).dropUntil x hx).support, z ∉ insert v W := by
          intro z hz hzWv
          have hzq : z ∈ (dpR.path j).support :=
            SimpleGraph.Walk.support_dropUntil_subset_support _ hx hz
          have hzd : z = dpR.src j := hR_only j z hzq hzWv
          subst hzd
          have hsp := congrArg SimpleGraph.Walk.support ((dpR.path j).take_spec hx)
          rw [SimpleGraph.Walk.support_append] at hsp
          have hnd : (((dpR.path j).takeUntil x hx).support ++
              ((dpR.path j).dropUntil x hx).support.tail).Nodup := by
            rw [hsp]; exact (dpR.isPath j).support_nodup
          have hs_tail : dpR.src j ∈ ((dpR.path j).dropUntil x hx).support.tail := by
            rw [walk_support_cons_tail ((dpR.path j).dropUntil x hx), List.mem_cons] at hz
            rcases hz with hEq | ht
            · exact (hxs hEq.symm).elim
            · exact ht
          exact (List.nodup_append.mp hnd).2.2 (dpR.src j)
            ((dpR.path j).takeUntil x hx).start_mem_support (dpR.src j) hs_tail rfl
        refine ⟨fun hxW => hnotWv x ((dpR.path j).dropUntil x hx).start_mem_support
            (Finset.mem_insert_of_mem hxW), ?_⟩
        intro hxCA
        simp only [CA, Finset.mem_filter, Finset.mem_univ, true_and] at hxCA
        obtain ⟨_, a1, ha1A, _, p1, hp1_av⟩ := hxCA
        obtain ⟨w, hw_app, hwW⟩ := hW_sep a1 ha1A (dpR.dst j) (dpR.dst_mem j)
          (p1.append ((dpR.path j).dropUntil x hx))
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw_app
        rcases hw_app with hw1 | hw2
        · exact hp1_av w hw1 hwW
        · exact hnotWv w (List.mem_of_mem_tail hw2) (Finset.mem_insert_of_mem hwW)
      -- Match each i : Fin k to mate i : Fin k
      have hmate_ex : ∀ i : Fin k, ∃ j : Fin k,
          (dpL.dst i = u ∧ dpR.src j = v) ∨ (dpL.dst i ∈ W ∧ dpR.src j = dpL.dst i) := by
        intro i
        have hi := dpL.dst_mem i
        rw [Finset.mem_insert] at hi
        rcases hi with hiu | hiW
        · obtain ⟨j, hj⟩ := hR_surj v (Finset.mem_insert_self _ _)
          exact ⟨j, Or.inl ⟨hiu, hj⟩⟩
        · obtain ⟨j, hj⟩ := hR_surj (dpL.dst i) (Finset.mem_insert_of_mem hiW)
          exact ⟨j, Or.inr ⟨hiW, hj⟩⟩
      choose mate hmate using hmate_ex
      have hmate_inj : Function.Injective mate := fun i₁ i₂ heq => by
        rcases hmate i₁ with ⟨h1u, h1v⟩ | ⟨h1W, h1w⟩ <;>
        rcases hmate i₂ with ⟨h2u, h2v⟩ | ⟨h2W, h2w⟩
        · exact hL_inj (h1u.trans h2u.symm)
        · exact (hvW (by rw [← h1v, heq, h2w]; exact h2W)).elim
        · exact (hvW (by rw [← h2v, ← heq, h1w]; exact h1W)).elim
        · exact hL_inj (h1w.symm.trans (by rw [heq, h2w]))
      -- Lift paths to G and glue!
      have hglue : ∀ i : Fin k, ∃ q : G.Walk (dpL.src i) (dpR.dst (mate i)),
          q.IsPath ∧
          ∀ w, w ∈ q.support ↔ w ∈ (dpL.path i).support ∨ w ∈ (dpR.path (mate i)).support := by
        intro i
        obtain ⟨qL, hqL_sup, _⟩ := walk_lift_le hle (dpL.path i)
        obtain ⟨qR, hqR_sup, _⟩ := walk_lift_le hle (dpR.path (mate i))
        have hqL_path : qL.IsPath :=
          (SimpleGraph.Walk.isPath_def _).mpr (by rw [hqL_sup]; exact (dpL.isPath i).support_nodup)
        have hqR_path : qR.IsPath :=
          (SimpleGraph.Walk.isPath_def _).mpr (by rw [hqR_sup]; exact (dpR.isPath (mate i)).support_nodup)
        rcases hmate i with ⟨hiu, hjv⟩ | ⟨hiW, hjw⟩
        · -- Join via edge huv : G.Adj u v
          have hadj_i : G.Adj (dpL.dst i) (dpR.src (mate i)) := by rw [hiu, hjv]; exact huv
          have hdisj_LR : ∀ x, x ∈ qL.support → x ∉ qR.support := by
            intro x hxL hxR
            rw [hqL_sup] at hxL; rw [hqR_sup] at hxR
            have hxCA : x ∈ CA := by
              rcases hL_side i x hxL with rfl | h1
              · rwa [hiu]
              · exact h1
            by_cases hxs : x = dpR.src (mate i)
            · rw [hxs, hjv] at hxCA; exact hvCA hxCA
            · exact (hR_side (mate i) x hxR hxs).2 hxCA
          let qL' : G.Walk (dpL.src i) (dpR.src (mate i)) := qL.concat hadj_i
          have hqL'_path : qL'.IsPath :=
            isPath_concat_of_notMem hqL_path hadj_i (fun h => hdisj_LR _ h qR.start_mem_support)
          refine ⟨qL'.append qR, isPath_append_of_inter_eq hqL'_path hqR_path ?_, ?_⟩
          · intro w hw1 hw2
            rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw1
            rcases hw1 with h | h
            · exact (hdisj_LR w h hw2).elim
            · exact h
          · intro w
            rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat,
              List.mem_append, List.mem_append, List.mem_singleton, ← hqL_sup, ← hqR_sup]
            constructor
            · rintro ((h | rfl) | h)
              · exact Or.inl h
              · exact Or.inr qR.start_mem_support
              · exact Or.inr (List.mem_of_mem_tail h)
            · rintro (h | h)
              · exact Or.inl (Or.inl h)
              · rw [walk_support_cons_tail qR, List.mem_cons] at h
                rcases h with rfl | ht
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr ht
        · -- Join at shared vertex dpL.dst i = dpR.src (mate i) ∈ W
          let qR' : G.Walk (dpL.dst i) (dpR.dst (mate i)) := qR.copy hjw rfl
          have hqR'_sup : qR'.support = (dpR.path (mate i)).support := by
            simp [qR', hqR_sup]
          have hqR'_path : qR'.IsPath :=
            (SimpleGraph.Walk.isPath_def _).mpr (by rw [hqR'_sup]; exact (dpR.isPath (mate i)).support_nodup)
          have hinter : ∀ x, x ∈ qL.support → x ∈ qR'.support → x = dpL.dst i := by
            intro x hxL hxR
            rw [hqL_sup] at hxL; rw [hqR'_sup] at hxR
            by_cases hxs : x = dpR.src (mate i)
            · exact hxs.trans hjw
            · have hsideR := hR_side (mate i) x hxR hxs
              rcases hL_side i x hxL with rfl | hxCA
              · rfl
              · exact (hsideR.2 hxCA).elim
          refine ⟨qL.append qR', isPath_append_of_inter_eq hqL_path hqR'_path hinter, ?_⟩
          intro w
          rw [SimpleGraph.Walk.support_append, List.mem_append, ← hqL_sup]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (hqR'_sup ▸ List.mem_of_mem_tail h)
          · rintro (h | h)
            · exact Or.inl h
            · rw [← hqR'_sup, walk_support_cons_tail qR', List.mem_cons] at h
              rcases h with rfl | ht
              · exact Or.inl qL.end_mem_support
              · exact Or.inr ht
      choose q hqPath hqSup using hglue
      -- Pairwise disjointness of the glued paths!
      refine ⟨⟨dpL.src, fun i => dpR.dst (mate i), q, dpL.src_mem, fun i => dpR.dst_mem (mate i),
        hqPath, ?_⟩⟩
      intro i j hij w hwi hwj
      rw [hqSup i] at hwi; rw [hqSup j] at hwj
      have hm_ne : mate i ≠ mate j := fun h => hij (hmate_inj h)
      rcases hwi with hLi | hRi <;> rcases hwj with hLj | hRj
      · exact dpL.disj i j hij w hLi hLj
      · -- w ∈ dpL.path i and w ∈ dpR.path (mate j)
        by_cases hws : w = dpR.src (mate j)
        · -- w = dpR.src (mate j) ∈ insert v W
          rcases hmate j with ⟨_, hjv⟩ | ⟨hjW, hjw⟩
          · -- w = v
            have hwv : w = v := hws.trans hjv
            rcases hL_side i w hLi with rfl | hwCA
            · have h1 := dpL.dst_mem i
              rw [hwv, Finset.mem_insert] at h1
              rcases h1 with hvu | hvW'
              · exact G.ne_of_adj huv hvu.symm
              · exact hvW hvW'
            · exact hvCA (hwv ▸ hwCA)
          · -- w = dpL.dst j ∈ W
            have hww : w = dpL.dst j := hws.trans hjw
            have hw_eq := hL_only i w hLi (Finset.mem_insert_of_mem (hww ▸ hjW))
            exact hij (hL_inj (hw_eq.symm.trans hww))
        · have hR := hR_side (mate j) w hRj hws
          rcases hL_side i w hLi with rfl | hwCA
          · rcases hmate i with ⟨hiu, _⟩ | ⟨hiW, _⟩
            · exact hR.2 (by rwa [hiu])
            · exact hR.1 hiW
          · exact hR.2 hwCA
      · -- Symmetric: w ∈ dpR.path (mate i) and w ∈ dpL.path j
        by_cases hws : w = dpR.src (mate i)
        · rcases hmate i with ⟨_, hiv⟩ | ⟨hiW, hiw⟩
          · have hwv : w = v := hws.trans hiv
            rcases hL_side j w hLj with rfl | hwCA
            · have h1 := dpL.dst_mem j
              rw [hwv, Finset.mem_insert] at h1
              rcases h1 with hvu | hvW'
              · exact G.ne_of_adj huv hvu.symm
              · exact hvW hvW'
            · exact hvCA (hwv ▸ hwCA)
          · have hww : w = dpL.dst i := hws.trans hiw
            have hw_eq := hL_only j w hLj (Finset.mem_insert_of_mem (hww ▸ hiW))
            exact hij (hL_inj (hww.symm.trans hw_eq))
        · have hR := hR_side (mate i) w hRi hws
          rcases hL_side j w hLj with rfl | hwCA
          · rcases hmate j with ⟨hju, _⟩ | ⟨hjW, _⟩
            · exact hR.2 (by rwa [hju])
            · exact hR.1 hjW
          · exact hR.2 hwCA
      · exact dpR.disj (mate i) (mate j) hm_ne w hRi hRj

/-- Proposition 2 (Fan Lemma): in a `k`-connected graph, from any `v ∉ S` with `|S| ≥ k` there
exist `k` paths to distinct vertices of `S`, each meeting `S` only at its endpoint and pairwise
meeting only at `v`. -/
private lemma fan_lemma {n k : ℕ} {G : SimpleGraph (Fin n)}
    (hconn : IsKConnected G k) (v : Fin n) (S : Finset (Fin n))
    (hvS : v ∉ S) (hSk : k ≤ S.card) :
    ∃ (ends : Fin k ↪ Fin n) (P : ∀ i : Fin k, G.Walk v (ends i)),
      (∀ i, ends i ∈ S) ∧
      (∀ i, (P i).IsPath) ∧
      (∀ i w, w ∈ (P i).support → w ∈ S → w = ends i) ∧
      (∀ i j, i ≠ j → ∀ w, w ∈ (P i).support → w ∈ (P j).support → w = v) := by
  let Gv : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ≠ v ∧ y ≠ v ∧ G.Adj x y
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.2.2⟩ }
  have hGv_le : Gv ≤ G := fun _ _ h => h.2.2
  let A : Finset (Fin n) := G.neighborFinset v
  have hvA : v ∉ A := by simp [A, G.mem_neighborFinset]
  have hsep : ∀ W : Finset (Fin n), IsSeparator Gv A S W → k ≤ W.card := by
    intro W hW
    by_contra hlt
    have hWk : W.card < k := lt_of_not_ge hlt
    let W' : Finset (Fin n) := W.erase v
    have hW'k : W'.card < k := lt_of_le_of_lt (Finset.card_erase_le) hWk
    have hSdiff : (S \ W').Nonempty := by
      have hcard : 0 < (S \ W').card := by
        have h1 := Finset.card_sdiff_add_card_inter S W'
        have h2 : (S ∩ W').card ≤ W'.card := Finset.card_le_card Finset.inter_subset_right
        omega
      exact Finset.card_pos.mp hcard
    obtain ⟨s0, hs0⟩ := hSdiff
    rcases Finset.mem_sdiff.mp hs0 with ⟨hs0S, hs0W'⟩
    have hv_notW' : v ∉ (W' : Set (Fin n)) := Finset.notMem_erase v W
    have hs0_notW' : s0 ∉ (W' : Set (Fin n)) := hs0W'
    obtain ⟨p_ind⟩ := hconn.2 W' hW'k ⟨v, hv_notW'⟩ ⟨s0, hs0_notW'⟩
    have hlift : ∀ {x y : ↑((W' : Set (Fin n))ᶜ)},
        (G.induce ((W' : Set (Fin n))ᶜ)).Walk x y →
        ∃ q : G.Walk x.1 y.1, ∀ z ∈ q.support, z ∉ W' := by
      intro x y r
      induction r with
      | @nil z => exact ⟨.nil, fun t ht => by simp at ht; rw [ht]; exact z.2⟩
      | @cons x1 y1 _ hxy _ ih =>
        obtain ⟨q, hq⟩ := ih
        have hxy' : G.Adj x1.1 y1.1 := hxy
        exact ⟨.cons hxy' q, fun t ht => by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht'
          · exact x1.2
          · exact hq t ht'⟩
    obtain ⟨p0, hp0_av⟩ := hlift p_ind
    obtain ⟨z, hzV, q0, hq0Path, hq0Sup, _, _⟩ :=
      walk_suffix_from_mem p0 {v} ⟨v, p0.start_mem_support, Finset.mem_singleton_self v⟩
    have hzv : z = v := Finset.mem_singleton.mp hzV
    let q : G.Walk v s0 := q0.copy hzv rfl
    have hqPath : q.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by simpa [q] using hq0Path.support_nodup)
    have hqSup : ∀ w ∈ q.support, w ∈ p0.support := fun w hw => hq0Sup w (by simpa [q] using hw)
    have hq_len : 1 ≤ q.length := walk_pos_of_ne q (fun h => hvS (h ▸ hs0S))
    obtain ⟨a, hva, r, hq_eq⟩ := walk_uncons_of_pos q hq_len
    rw [hq_eq] at hqPath hqSup
    have haA : a ∈ A := (G.mem_neighborFinset v a).mpr hva
    have hr_no_v : ∀ x ∈ r.support, x ≠ v := fun x hx hxv =>
      (List.nodup_cons.mp hqPath.support_nodup).1 (hxv ▸ hx)
    have hlift_Gv : ∀ {x y : Fin n} (r' : G.Walk x y),
        (∀ t ∈ r'.support, t ≠ v) → ∃ r'' : Gv.Walk x y, r''.support = r'.support := by
      intro x y r' hnv
      induction r' with
      | nil => exact ⟨.nil, rfl⟩
      | @cons x1 y1 _ hxy r1 ih =>
        obtain ⟨r'', hs⟩ := ih (fun t ht => hnv t (List.mem_cons_of_mem x1 ht))
        have hadj : Gv.Adj x1 y1 :=
          ⟨hnv x1 (SimpleGraph.Walk.start_mem_support _),
           hnv y1 (List.mem_cons_of_mem x1 r1.start_mem_support), hxy⟩
        exact ⟨.cons hadj r'', by simp [hs]⟩
    obtain ⟨rGv, hrGv_sup⟩ := hlift_Gv r hr_no_v
    obtain ⟨w, hwr, hwW⟩ := hW a haA s0 hs0S rGv
    have hwr' : w ∈ r.support := hrGv_sup ▸ hwr
    have hw_ne_v : w ≠ v := hr_no_v w hwr'
    have hwW' : w ∈ W' := Finset.mem_erase.mpr ⟨hw_ne_v, hwW⟩
    exact hp0_av w (hqSup w (List.mem_cons_of_mem v hwr')) hwW'
  obtain ⟨dp0⟩ := menger_vertex Gv.edgeSet.ncard Gv A S k rfl hsep
  obtain ⟨dp, hdp_S⟩ := disjPaths_trim_dst dp0
  have hlift : ∀ i : Fin k, ∃ q : G.Walk (dp.src i) (dp.dst i), q.support = (dp.path i).support :=
    fun i => let ⟨q, hs, _⟩ := walk_lift_le hGv_le (dp.path i); ⟨q, hs⟩
  choose q hq using hlift
  have hq_no_v : ∀ i, v ∉ (q i).support := by
    have hall : ∀ {a b : Fin n} (r' : Gv.Walk a b), a ≠ v → ∀ t ∈ r'.support, t ≠ v := by
      intro a b r' ha
      induction r' with
      | nil => intro t ht; simp at ht; rwa [ht]
      | @cons x1 y1 _ hxy1 r1 ih =>
        intro t ht
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht'
        · exact ha
        · exact ih hxy1.2.1 t ht'
    intro i hvq
    rw [hq i] at hvq
    exact hall (dp.path i) (fun h => hvA (h ▸ dp.src_mem i)) v hvq rfl
  let ends : Fin k ↪ Fin n :=
    ⟨dp.dst, fun i j h => by
      by_contra hne
      have hj_mem : dp.dst i ∈ (dp.path j).support :=
        Eq.subst (motive := fun x => x ∈ (dp.path j).support) h.symm (dp.path j).end_mem_support
      exact dp.disj i j hne (dp.dst i) (dp.path i).end_mem_support hj_mem⟩
  let P : ∀ i : Fin k, G.Walk v (ends i) :=
    fun i => SimpleGraph.Walk.cons ((G.mem_neighborFinset v (dp.src i)).mp (dp.src_mem i)) (q i)
  refine ⟨ends, P, dp.dst_mem, ?_, ?_, ?_⟩
  · intro i
    have hqi : (q i).IsPath :=
      (SimpleGraph.Walk.isPath_def _).mpr (by rw [hq i]; exact (dp.isPath i).support_nodup)
    exact SimpleGraph.Walk.IsPath.cons hqi (hq_no_v i)
  · intro i w hw hwS
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwq
    · exact (hvS hwS).elim
    · exact hdp_S i w (hq i ▸ hwq) hwS
  · intro i j hij w hwi hwj
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hwi hwj
    rcases hwi with rfl | hwi'
    · rfl
    · rcases hwj with rfl | hwj'
      · rfl
      · exact (dp.disj i j hij w (hq i ▸ hwi') (hq j ▸ hwj')).elim

end Menger

-- Section 2: Cycle indexing, exchange rule, attachments, routing, and cyclic segments

section CycleGeometry

/-- Cyclic distance from `i` to `j` modulo `L`. -/
private def cycDist (L : ℕ) (i j : Fin L) : ℕ := (j.val + L - i.val) % L

private lemma cycDist_pos {L : ℕ} {i j : Fin L} (hij : i ≠ j) : 0 < cycDist L i j := by
  unfold cycDist
  have hi := i.isLt; have hj := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases h : i.val < j.val
  · have : j.val + L - i.val = (j.val - i.val) + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycDist_lt {L : ℕ} (i j : Fin L) : cycDist L i j < L :=
  Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.isLt; omega))

private lemma cycDist_add_symm {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    cycDist L i j + cycDist L j i = L := by
  unfold cycDist
  have hi := i.isLt; have hj := j.isLt
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases h : i.val < j.val
  · have h1 : (j.val + L - i.val) % L = j.val - i.val := by
      have : j.val + L - i.val = (j.val - i.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.val + L - j.val) % L = i.val + L - j.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have h1 : (j.val + L - i.val) % L = j.val + L - i.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (i.val + L - j.val) % L = i.val - j.val := by
      have : i.val + L - j.val = (i.val - j.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma cycDist_add_mod {L : ℕ} (i j : Fin L) :
    (i.val + cycDist L i j) % L = j.val := by
  unfold cycDist
  have hi := i.isLt; have hj := j.isLt
  by_cases h : i.val ≤ j.val
  · have h1 : (j.val + L - i.val) % L = j.val - i.val := by
      have : j.val + L - i.val = (j.val - i.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · have h1 : (j.val + L - i.val) % L = j.val + L - i.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.val + (j.val + L - i.val) = j.val + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

/-- Indexed representation of a cycle `c` of length `L`. -/
private structure CycleRep {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) where
  pos : 3 ≤ L
  vert : Fin L ↪ Fin n
  adj : ∀ i : Fin L, G.Adj (vert i) (vert ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)

private def CycleRep.verts {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L) : Finset (Fin n) :=
  Finset.univ.image cr.vert

private lemma CycleRep.card_verts {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L) :
    cr.verts.card = L := by
  rw [CycleRep.verts, Finset.card_image_of_injective _ cr.vert.injective, Finset.card_univ, Fintype.card_fin]

private lemma CycleRep.ofCycle {n : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ cr : CycleRep G c.length, cr.verts = c.support.toFinset := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hLpos : 0 < c.length := by omega
  have hsup_len : c.support.length = c.length + 1 := c.length_support
  have htail_eq : c.support = u :: c.support.tail := walk_support_cons_tail c
  have htail_len : c.support.tail.length = c.length := by
    have := hsup_len; rw [htail_eq, List.length_cons] at this; omega
  have hget_tail : ∀ i : ℕ, (hi : i < c.length) → c.getVert (i + 1) = c.support.tail[i]'(by omega) := by
    intro i hi
    rw [SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : i + 1 ≤ c.length)]
    have h1 := congrArg (fun l : List (Fin n) => l[i + 1]?) htail_eq
    simp only [List.getElem?_eq_getElem (by omega : i + 1 < c.support.length),
      List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega : i < c.support.tail.length)] at h1
    exact Option.some.inj h1
  have hget0 : c.getVert 0 = c.getVert c.length := by
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
  have hinj : Function.Injective (fun i : Fin c.length => c.getVert i.val) := by
    intro i j hij
    have hidx : ∀ k : Fin c.length, c.getVert k.val =
        c.support.tail[(k.val + c.length - 1) % c.length]'(by rw [htail_len]; exact Nat.mod_lt _ hLpos) := by
      intro k
      by_cases hk0 : k.val = 0
      · have h1 : (k.val + c.length - 1) % c.length = c.length - 1 := by
          rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
        conv_lhs => rw [hk0, hget0, show c.length = (c.length - 1) + 1 by omega, hget_tail (c.length - 1) (by omega)]
        congr 1; exact h1.symm
      · have h1 : (k.val + c.length - 1) % c.length = k.val - 1 := by
          have : k.val + c.length - 1 = (k.val - 1) + c.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        conv_lhs => rw [show k.val = (k.val - 1) + 1 by omega, hget_tail (k.val - 1) (by omega)]
        congr 1; exact h1.symm
    dsimp only at hij
    rw [hidx i, hidx j] at hij
    have hpos_eq := (List.Nodup.getElem_inj_iff hc.support_nodup).mp hij
    have hi := i.isLt; have hj := j.isLt
    apply Fin.ext
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · have h1 : (i.val + c.length - 1) % c.length = c.length - 1 := by
        rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.val + c.length - 1) % c.length = j.val - 1 := by
        have : j.val + c.length - 1 = (j.val - 1) + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (i.val + c.length - 1) % c.length = i.val - 1 := by
        have : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.val + c.length - 1) % c.length = c.length - 1 := by
        rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (i.val + c.length - 1) % c.length = i.val - 1 := by
        have : i.val + c.length - 1 = (i.val - 1) + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.val + c.length - 1) % c.length = j.val - 1 := by
        have : j.val + c.length - 1 = (j.val - 1) + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  let cr : CycleRep G c.length :=
    { pos := h3
      vert := ⟨fun i => c.getVert i.val, hinj⟩
      adj := fun i => by
        dsimp
        by_cases hlast : i.val + 1 = c.length
        · have hmod : (i.val + 1) % c.length = 0 := by rw [hlast, Nat.mod_self]
          rw [hmod, hget0]
          conv_rhs => rw [← hlast]
          exact c.adj_getVert_succ (by omega)
        · have hmod : (i.val + 1) % c.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          exact c.adj_getVert_succ (by omega) }
  refine ⟨cr, ?_⟩
  ext w
  simp only [CycleRep.verts, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, cr]
  constructor
  · rintro ⟨i, rfl⟩
    exact c.getVert_mem_support i.val
  · intro hw
    obtain ⟨k, rfl, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
    by_cases hkl : k = c.length
    · rw [hkl]; exact ⟨⟨0, hLpos⟩, hget0⟩
    · exact ⟨⟨k, by omega⟩, rfl⟩

/-- Forward walk of length `m` along `cr` starting at `i`. -/
private def CycleRep.fwdWalk {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L) :
    ∀ (m : ℕ) (i : Fin L), G.Walk (cr.vert i) (cr.vert ⟨(i.val + m) % L, Nat.mod_lt _ (by have := cr.pos; omega)⟩)
  | 0, i => .copy .nil rfl (by congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt])
  | m + 1, i =>
    let i1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by have := cr.pos; omega)⟩
    have hmod : (i1.val + m) % L = (i.val + (m + 1)) % L := by
      dsimp [i1]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 m]
    (SimpleGraph.Walk.cons (cr.adj i) (cr.fwdWalk m i1)).copy rfl (by congr 1; exact Fin.ext hmod)

private lemma CycleRep.fwdWalk_length {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (m : ℕ) (i : Fin L) : (cr.fwdWalk m i).length = m := by
  induction m generalizing i with
  | zero => simp [CycleRep.fwdWalk]
  | succ m ih => simp [CycleRep.fwdWalk, ih]

private lemma CycleRep.fwdWalk_support {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (m : ℕ) (i : Fin L) (w : Fin n) :
    w ∈ (cr.fwdWalk m i).support ↔
      ∃ t ≤ m, w = cr.vert ⟨(i.val + t) % L, Nat.mod_lt _ (by have := cr.pos; omega)⟩ := by
  induction m generalizing i with
  | zero =>
    simp only [CycleRep.fwdWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
      List.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨0, rfl, by congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]⟩
    · rintro ⟨t, rfl, rfl⟩; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  | succ m ih =>
    simp only [CycleRep.fwdWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      List.mem_cons]
    rw [ih]
    constructor
    · rintro (rfl | ⟨t, htm, rfl⟩)
      · exact ⟨0, Nat.zero_le _, by congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]⟩
      · refine ⟨t + 1, by omega, ?_⟩
        congr 1; apply Fin.ext; dsimp
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 t]
    · rintro ⟨t, htm, rfl⟩
      cases t with
      | zero => left; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
      | succ t =>
        right; refine ⟨t, by omega, ?_⟩
        congr 1; apply Fin.ext; dsimp
        symm
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 t]

private lemma CycleRep.fwdWalk_isPath {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (m : ℕ) (hm : m < L) (i : Fin L) : (cr.fwdWalk m i).IsPath := by
  induction m generalizing i with
  | zero =>
    rw [SimpleGraph.Walk.isPath_def]
    simp [CycleRep.fwdWalk]
  | succ m ih =>
    have hL : 0 < L := by have := cr.pos; omega
    let i1 : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩
    have hsub := ih (by omega) i1
    have hnot : cr.vert i ∉ (cr.fwdWalk m i1).support := by
      rw [cr.fwdWalk_support]
      rintro ⟨t, htm, heq⟩
      have h1 := congrArg Fin.val (cr.vert.injective heq)
      dsimp [i1] at h1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 t] at h1
      have h2 : i.val % L = (i.val + (t + 1)) % L := by rwa [Nat.mod_eq_of_lt i.isLt]
      have hdiv : L ∣ t + 1 := by
        have := Nat.modEq_iff_dvd.mp (show i.val ≡ i.val + (t + 1) [MOD L] from h2)
        have h3 : ((i.val + (t + 1) : ℕ) : ℤ) - (i.val : ℤ) = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h3] at this
        exact Int.natCast_dvd_natCast.mp this
      have hle := Nat.le_of_dvd (by omega) hdiv
      omega
    rw [SimpleGraph.Walk.isPath_def, CycleRep.fwdWalk, SimpleGraph.Walk.support_copy,
      SimpleGraph.Walk.support_cons, List.nodup_cons]
    exact ⟨hnot, hsub.support_nodup⟩

/-- Forward arc from `cr.vert i` to `cr.vert j` of length `cycDist L i j`. -/
private def CycleRep.arcWalk {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (i j : Fin L) : G.Walk (cr.vert i) (cr.vert j) :=
  (cr.fwdWalk (cycDist L i j) i).copy rfl (by congr 1; exact Fin.ext (cycDist_add_mod i j))

private lemma CycleRep.arcWalk_length {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (i j : Fin L) : (cr.arcWalk i j).length = cycDist L i j := by
  simp [CycleRep.arcWalk, cr.fwdWalk_length]

private lemma CycleRep.arcWalk_isPath {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (i j : Fin L) : (cr.arcWalk i j).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, CycleRep.arcWalk, SimpleGraph.Walk.support_copy]
  exact (cr.fwdWalk_isPath (cycDist L i j) (cycDist_lt i j) i).support_nodup

private lemma CycleRep.arcWalk_support {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (i j : Fin L) (w : Fin n) :
    w ∈ (cr.arcWalk i j).support ↔
      ∃ t ≤ cycDist L i j, w = cr.vert ⟨(i.val + t) % L, Nat.mod_lt _ (by have := cr.pos; omega)⟩ := by
  simp [CycleRep.arcWalk, cr.fwdWalk_support]

private lemma CycleRep.arcWalk_subset_verts {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (i j : Fin L) (w : Fin n) (hw : w ∈ (cr.arcWalk i j).support) : w ∈ cr.verts := by
  rw [cr.arcWalk_support] at hw
  obtain ⟨t, _, rfl⟩ := hw
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Proposition 3 (basic exchange rule): an exterior `cr.vert i`--`cr.vert j` path has length at
most `cycDist L i j`. -/
private lemma prop_basica {n L : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : IsLongestCycle G c)
    (cr : CycleRep G L) (hL : L = c.length) (_hV : cr.verts = c.support.toFinset)
    {i j : Fin L} (hij : i ≠ j) (R : G.Walk (cr.vert i) (cr.vert j))
    (hR_path : R.IsPath)
    (hR_ext : ∀ w ∈ R.support, w ∈ cr.verts → w = cr.vert i ∨ w = cr.vert j) :
    R.length ≤ cycDist L i j := by
  let B : G.Walk (cr.vert j) (cr.vert i) := cr.arcWalk j i
  have hB_path : B.IsPath := cr.arcWalk_isPath j i
  have hR_pos : 1 ≤ R.length := walk_pos_of_ne R (fun h => hij (cr.vert.injective h))
  have hB_pos : 1 ≤ B.length := by rw [cr.arcWalk_length]; exact cycDist_pos hij.symm
  -- If R.length = 1 and B.length = 1, impossible since L ≥ 3!
  have hsum_L : cycDist L i j + cycDist L j i = L := cycDist_add_symm hij
  -- Splice R and B into a cycle (if R.length ≥ 2 or B.length ≥ 2, and here if R.length = 1 then
  -- cycDist L i j ≥ 1 = R.length immediately!).
  by_cases hR1 : R.length ≤ 1
  · have := cycDist_pos hij; omega
  have hR2 : 2 ≤ R.length := by omega
  -- Split R at its first step so we can use splice_three_paths_isCycle!
  obtain ⟨z, hiz, R2, hR_eq⟩ := walk_uncons_of_pos R (by omega)
  subst hR_eq
  have hR2_path : R2.IsPath := hR_path.of_cons
  have hi_not_R2 : cr.vert i ∉ R2.support := (List.nodup_cons.mp hR_path.support_nodup).1
  have hz_ne_i : z ≠ cr.vert i := G.ne_of_adj hiz |>.symm
  have hz_ne_j : z ≠ cr.vert j := by
    intro hzj
    have hR2_pos : 1 ≤ R2.length := by simp at hR2; omega
    obtain ⟨w2, _, R3, hR2_eq⟩ := walk_uncons_of_pos R2 hR2_pos
    rw [hR2_eq] at hR2_path
    exact (List.nodup_cons.mp hR2_path.support_nodup).1 (hzj ▸ R3.end_mem_support)
  have hz_not_C : z ∉ cr.verts := by
    intro hzC
    rcases hR_ext z (List.mem_cons_of_mem _ R2.start_mem_support) hzC with h | h
    · exact hz_ne_i h
    · exact hz_ne_j h
  let p1 : G.Walk (cr.vert i) z := SimpleGraph.Walk.cons hiz .nil
  have hp1_path : p1.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hz_ne_i.symm])
  have hcyc : ((p1.append R2).append B).IsCycle := by
    refine splice_three_paths_isCycle hp1_path hR2_path hB_path hz_ne_i.symm ?_ ?_ ?_
    · intro w hw1 hw2
      simp only [p1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw1
      rcases hw1 with rfl | rfl
      · exact (hi_not_R2 hw2).elim
      · rfl
    · intro w hw2 hwB
      have hwC : w ∈ cr.verts := cr.arcWalk_subset_verts j i w hwB
      rcases hR_ext w (List.mem_cons_of_mem _ hw2) hwC with rfl | rfl
      · exact (hi_not_R2 hw2).elim
      · rfl
    · intro w hw1 hwB
      simp only [p1, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw1
      rcases hw1 with rfl | rfl
      · rfl
      · exact (hz_not_C (cr.arcWalk_subset_verts j i w hwB)).elim
  have hle := hc.2 (cr.vert i) ((p1.append R2).append B) hcyc
  simp only [SimpleGraph.Walk.length_append, p1, B, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_nil, cr.arcWalk_length] at hle ⊢
  omega

/-- Proposition 5 (routing lemma): given `x ≠ y` on `C`, exterior path `R` from `a` to `b`,
internally disjoint `a`-to-`x` and `a`-to-`y` paths `P, P'`, and `b`-to-`y` path `Q`, all
internally disjoint from `R` and `C`, we have `2 + R.length ≤ cycDist L ix iy`. -/
private lemma prop_routing {n L : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : IsLongestCycle G c)
    (cr : CycleRep G L) (hL : L = c.length) (hV : cr.verts = c.support.toFinset)
    {ix iy : Fin L} (hxy : ix ≠ iy) {a b : Fin n}
    (R : G.Walk a b) (hR_path : R.IsPath) (hR_disjC : ∀ w ∈ R.support, w ∉ cr.verts)
    (P : G.Walk a (cr.vert ix)) (hP_path : P.IsPath)
    (hP_C : ∀ w ∈ P.support, w ∈ cr.verts → w = cr.vert ix)
    (hP_R : ∀ w ∈ P.support, w ∈ R.support → w = a)
    (P' : G.Walk a (cr.vert iy)) (hP'_path : P'.IsPath)
    (hP'_C : ∀ w ∈ P'.support, w ∈ cr.verts → w = cr.vert iy)
    (hP'_R : ∀ w ∈ P'.support, w ∈ R.support → w = a)
    (hPP' : ∀ w ∈ P.support, w ∈ P'.support → w = a)
    (Q : G.Walk b (cr.vert iy)) (hQ_path : Q.IsPath)
    (hQ_C : ∀ w ∈ Q.support, w ∈ cr.verts → w = cr.vert iy)
    (hQ_R : ∀ w ∈ Q.support, w ∈ R.support → w = b) :
    2 + R.length ≤ cycDist L ix iy := by
  have hP_pos : 1 ≤ P.length := walk_pos_of_ne P (fun h =>
    hR_disjC a R.start_mem_support (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hP'_pos : 1 ≤ P'.length := walk_pos_of_ne P' (fun h =>
    hR_disjC a R.start_mem_support (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  by_cases hab : a = b
  · subst hab
    have hR0 : R.length = 0 := by
      cases R with
      | nil => rfl
      | cons _ r =>
        exact ((List.nodup_cons.mp hR_path.support_nodup).1 r.end_mem_support).elim
    let W : G.Walk (cr.vert ix) (cr.vert iy) := P.reverse.append P'
    have hW_path : W.IsPath := isPath_append_of_inter_eq hP_path.reverse hP'_path (fun w hw1 hw2 => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
      exact hPP' w hw1 hw2)
    have hW_ext : ∀ w ∈ W.support, w ∈ cr.verts → w = cr.vert ix ∨ w = cr.vert iy := by
      intro w hw hwC
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
      rcases hw with hw1 | hw2
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
        exact Or.inl (hP_C w hw1 hwC)
      · exact Or.inr (hP'_C w (List.mem_of_mem_tail hw2) hwC)
    have hle := prop_basica hc cr hL hV hxy W hW_path hW_ext
    simp only [W, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hle
    omega
  · let U : Finset (Fin n) := P.support.toFinset ∪ P'.support.toFinset
    have hQ_hits : ∃ w ∈ Q.support, w ∈ U :=
      ⟨cr.vert iy, Q.end_mem_support, Finset.mem_union_right _ (List.mem_toFinset.mpr P'.end_mem_support)⟩
    obtain ⟨z, hzU, q, hqPath, hqSup, _, hqOnly⟩ := walk_prefix_to_mem Q U hQ_hits
    have hzb : z ≠ b := by
      intro h
      rw [h] at hzU
      rcases Finset.mem_union.mp hzU with hbP | hbP'
      · exact hab (hP_R b (List.mem_toFinset.mp hbP) R.end_mem_support).symm
      · exact hab (hP'_R b (List.mem_toFinset.mp hbP') R.end_mem_support).symm
    have hza : z ≠ a := fun h => hab (hQ_R a (h ▸ hqSup z q.end_mem_support) R.start_mem_support)
    have hq_pos : 1 ≤ q.length := walk_pos_of_ne q hzb.symm
    have hq_R : ∀ w ∈ q.support, w ∈ R.support → w = b := fun w hw hwR => hQ_R w (hqSup w hw) hwR
    have hq_C : ∀ w ∈ q.support, w ∈ cr.verts → w = cr.vert iy := fun w hw hwC => hQ_C w (hqSup w hw) hwC
    have hq_P : ∀ w ∈ q.support, w ∈ P.support → w = z := fun w hw hwP =>
      hqOnly w hw (Finset.mem_union_left _ (List.mem_toFinset.mpr hwP))
    have hq_P' : ∀ w ∈ q.support, w ∈ P'.support → w = z := fun w hw hwP' =>
      hqOnly w hw (Finset.mem_union_right _ (List.mem_toFinset.mpr hwP'))
    rcases Finset.mem_union.mp hzU with hzP | hzP'
    · have hzP' : z ∈ P.support := List.mem_toFinset.mp hzP
      let P1 : G.Walk (cr.vert ix) z := (P.dropUntil z hzP').reverse
      have hP1_path : P1.IsPath := (hP_path.dropUntil hzP').reverse
      have hP1_sub : ∀ w ∈ P1.support, w ∈ P.support := fun w hw => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
        exact SimpleGraph.Walk.support_dropUntil_subset_support P hzP' hw
      have ha_not_P1 : a ∉ P1.support := by
        intro ha1
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha1
        have hsp := congrArg SimpleGraph.Walk.support (P.take_spec hzP')
        rw [SimpleGraph.Walk.support_append] at hsp
        have hnd : ((P.takeUntil z hzP').support ++ (P.dropUntil z hzP').support.tail).Nodup := by
          rw [hsp]; exact hP_path.support_nodup
        have ha_tail : a ∈ (P.dropUntil z hzP').support.tail := by
          rw [walk_support_cons_tail (P.dropUntil z hzP'), List.mem_cons] at ha1
          rcases ha1 with rfl | ht
          · exact (hza rfl).elim
          · exact ht
        exact (List.nodup_append.mp hnd).2.2 a (P.takeUntil z hzP').start_mem_support a ha_tail rfl
      let W1 : G.Walk (cr.vert ix) b := P1.append q.reverse
      have hW1_path : W1.IsPath := isPath_append_of_inter_eq hP1_path hqPath.reverse (fun w hw1 hw2 => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw2
        exact hq_P w hw2 (hP1_sub w hw1))
      let W2 : G.Walk (cr.vert ix) a := W1.append R.reverse
      have hW2_path : W2.IsPath := isPath_append_of_inter_eq hW1_path hR_path.reverse (fun w hw1 hw2 => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw2
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw1
        rcases hw1 with hwP1 | hwq
        · exact (ha_not_P1 (hP_R w (hP1_sub w hwP1) hw2 ▸ hwP1)).elim
        · have hwq' : w ∈ q.support := by
            have := List.mem_of_mem_tail hwq
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact hq_R w hwq' hw2)
      let W : G.Walk (cr.vert ix) (cr.vert iy) := W2.append P'
      have hW_path : W.IsPath := isPath_append_of_inter_eq hW2_path hP'_path (fun w hw1 hw2 => by
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw1
        rcases hw1 with hwW1 | hwR
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hwW1
          rcases hwW1 with hwP1 | hwq
          · exact (ha_not_P1 (hPP' w (hP1_sub w hwP1) hw2 ▸ hwP1)).elim
          · have hwq' : w ∈ q.support := by
              have := List.mem_of_mem_tail hwq
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
            have hwz : w = z := hq_P' w hwq' hw2
            exact (hza (hwz ▸ hPP' w (hwz ▸ hzP') hw2)).elim
        · have hwR' : w ∈ R.support := by
            have := List.mem_of_mem_tail hwR
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
          exact hP'_R w hw2 hwR')
      have hW_ext : ∀ w ∈ W.support, w ∈ cr.verts → w = cr.vert ix ∨ w = cr.vert iy := by
        intro w hw hwC
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
        rcases hw with hwW2 | hwP'
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hwW2
          rcases hwW2 with hwW1 | hwR
          · rw [SimpleGraph.Walk.support_append, List.mem_append] at hwW1
            rcases hwW1 with hwP1 | hwq
            · exact Or.inl (hP_C w (hP1_sub w hwP1) hwC)
            · have hwq' : w ∈ q.support := by
                have := List.mem_of_mem_tail hwq
                rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
              exact Or.inr (hq_C w hwq' hwC)
          · have hwR' : w ∈ R.support := by
              have := List.mem_of_mem_tail hwR
              rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
            exact (hR_disjC w hwR' hwC).elim
        · exact Or.inr (hP'_C w (List.mem_of_mem_tail hwP') hwC)
      have hle := prop_basica hc cr hL hV hxy W hW_path hW_ext
      simp only [W, W2, W1, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hle
      omega
    · have hzP'' : z ∈ P'.support := List.mem_toFinset.mp hzP'
      let P'2 : G.Walk z (cr.vert iy) := P'.dropUntil z hzP''
      have hP'2_path : P'2.IsPath := hP'_path.dropUntil hzP''
      have hP'2_sub : ∀ w ∈ P'2.support, w ∈ P'.support :=
        SimpleGraph.Walk.support_dropUntil_subset_support P' hzP''
      have ha_not_P'2 : a ∉ P'2.support := by
        intro ha1
        have hsp := congrArg SimpleGraph.Walk.support (P'.take_spec hzP'')
        rw [SimpleGraph.Walk.support_append] at hsp
        have hnd : ((P'.takeUntil z hzP'').support ++ P'2.support.tail).Nodup := by
          dsimp only [P'2]; rw [hsp]; exact hP'_path.support_nodup
        have ha_tail : a ∈ P'2.support.tail := by
          rw [walk_support_cons_tail P'2, List.mem_cons] at ha1
          rcases ha1 with rfl | ht
          · exact (hza rfl).elim
          · exact ht
        exact (List.nodup_append.mp hnd).2.2 a (P'.takeUntil z hzP'').start_mem_support a ha_tail rfl
      let W1 : G.Walk (cr.vert ix) b := P.reverse.append R
      have hW1_path : W1.IsPath := isPath_append_of_inter_eq hP_path.reverse hR_path (fun w hw1 hw2 => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw1
        exact hP_R w hw1 hw2)
      let W2 : G.Walk (cr.vert ix) z := W1.append q
      have hW2_path : W2.IsPath := isPath_append_of_inter_eq hW1_path hqPath (fun w hw1 hw2 => by
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw1
        rcases hw1 with hwP | hwR
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwP
          have hwz : w = z := hq_P w hw2 hwP
          exact (hza (hwz ▸ hPP' w hwP (hwz ▸ hzP''))).elim
        · exact hq_R w hw2 (List.mem_of_mem_tail hwR))
      let W : G.Walk (cr.vert ix) (cr.vert iy) := W2.append P'2
      have hW_path : W.IsPath := isPath_append_of_inter_eq hW2_path hP'2_path (fun w hw1 hw2 => by
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw1
        rcases hw1 with hwW1 | hwq
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hwW1
          rcases hwW1 with hwP | hwR
          · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwP
            exact (ha_not_P'2 (hPP' w hwP (hP'2_sub w hw2) ▸ hw2)).elim
          · exact (ha_not_P'2 (hP'_R w (hP'2_sub w hw2) (List.mem_of_mem_tail hwR) ▸ hw2)).elim
        · exact hq_P' w (List.mem_of_mem_tail hwq) (hP'2_sub w hw2))
      have hW_ext : ∀ w ∈ W.support, w ∈ cr.verts → w = cr.vert ix ∨ w = cr.vert iy := by
        intro w hw hwC
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
        rcases hw with hwW2 | hwP'2
        · rw [SimpleGraph.Walk.support_append, List.mem_append] at hwW2
          rcases hwW2 with hwW1 | hwq
          · rw [SimpleGraph.Walk.support_append, List.mem_append] at hwW1
            rcases hwW1 with hwP | hwR
            · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hwP
              exact Or.inl (hP_C w hwP hwC)
            · exact (hR_disjC w (List.mem_of_mem_tail hwR) hwC).elim
          · exact Or.inr (hq_C w (List.mem_of_mem_tail hwq) hwC)
        · exact Or.inr (hP'_C w (hP'2_sub w (List.mem_of_mem_tail hwP'2)) hwC)
      have hle := prop_basica hc cr hL hV hxy W hW_path hW_ext
      simp only [W, W2, W1, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at hle
      omega

/-- Cyclic successor in `Fin f`. -/
private def cycNext {f : ℕ} (hf : 0 < f) (i : Fin f) : Fin f :=
  ⟨(i.val + 1) % f, Nat.mod_lt _ hf⟩

private lemma cycNext_bijective {f : ℕ} (hf : 0 < f) : Function.Bijective (cycNext hf) := by
  refine Finite.injective_iff_bijective.mp (fun i j h => ?_)
  have hv := congrArg Fin.val h
  dsimp [cycNext] at hv
  have hi := i.isLt; have hj := j.isLt
  apply Fin.ext
  by_cases hi' : i.val + 1 = f <;> by_cases hj' : j.val + 1 = f
  · omega
  · rw [hi', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [hj', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Sum of cyclic segment lengths for any `F ⊆ Fin L` of size `f ≥ 2` equals `L`. -/
private lemma cyclic_segLen_sum {L : ℕ} (F : Finset (Fin L)) (hF2 : 2 ≤ F.card) :
    let ord := F.orderEmbOfFin rfl
    ∑ i : Fin F.card, cycDist L (ord i) (ord (cycNext (by omega) i)) = L := by
  intro ord
  have hFpos : 0 < F.card := by omega
  have hLpos : 0 < L := by
    have hle : F.card ≤ L := by simpa using Finset.card_le_univ F
    omega
  have hstep : ∀ i : Fin F.card,
      cycDist L (ord i) (ord (cycNext hFpos i)) =
        if h : i.val + 1 < F.card then
          (ord ⟨i.val + 1, h⟩).val - (ord i).val
        else
          (ord ⟨0, hFpos⟩).val + L - (ord i).val := by
    intro i
    unfold cycDist cycNext
    by_cases h : i.val + 1 < F.card
    · rw [dif_pos h]
      have hmod : (i.val + 1) % F.card = i.val + 1 := Nat.mod_eq_of_lt h
      have hlt : (ord i).val < (ord ⟨i.val + 1, h⟩).val := ord.strictMono (by show i.val < i.val + 1; omega)
      have hltL := (ord ⟨i.val + 1, h⟩).isLt
      have heq_idx : (⟨(i.val + 1) % F.card, Nat.mod_lt _ hFpos⟩ : Fin F.card) = ⟨i.val + 1, h⟩ :=
        Fin.ext hmod
      rw [heq_idx]
      have h1 : (ord ⟨i.val + 1, h⟩).val + L - (ord i).val =
          ((ord ⟨i.val + 1, h⟩).val - (ord i).val) + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [dif_neg h]
      have hi_last : i.val + 1 = F.card := by have := i.isLt; omega
      have hmod : (i.val + 1) % F.card = 0 := by rw [hi_last, Nat.mod_self]
      have heq_idx : (⟨(i.val + 1) % F.card, Nat.mod_lt _ hFpos⟩ : Fin F.card) = ⟨0, hFpos⟩ :=
        Fin.ext hmod
      rw [heq_idx]
      have hlt : (ord ⟨0, hFpos⟩).val < (ord i).val := ord.strictMono (by show 0 < i.val; omega)
      have hltL := (ord i).isLt
      exact Nat.mod_eq_of_lt (by omega)
  have hsum_cast : (∑ i : Fin F.card, (cycDist L (ord i) (ord (cycNext hFpos i)) : ℤ)) = (L : ℤ) := by
    have hterm : ∀ i : Fin F.card,
        (cycDist L (ord i) (ord (cycNext hFpos i)) : ℤ) =
          ((ord (cycNext hFpos i)).val : ℤ) - ((ord i).val : ℤ) +
          if i.val + 1 < F.card then 0 else (L : ℤ) := by
      intro i
      rw [hstep i]
      by_cases h : i.val + 1 < F.card
      · rw [dif_pos h, if_pos h]
        have hmod : (i.val + 1) % F.card = i.val + 1 := Nat.mod_eq_of_lt h
        have heq_idx : cycNext hFpos i = ⟨i.val + 1, h⟩ := Fin.ext hmod
        rw [heq_idx]
        have hlt : (ord i).val < (ord ⟨i.val + 1, h⟩).val := ord.strictMono (by show i.val < i.val + 1; omega)
        omega
      · rw [dif_neg h, if_neg h]
        have hi_last : i.val + 1 = F.card := by have := i.isLt; omega
        have heq_idx : cycNext hFpos i = ⟨0, hFpos⟩ := Fin.ext (by simp [cycNext, hi_last])
        rw [heq_idx]
        have hlt : (ord ⟨0, hFpos⟩).val < (ord i).val := ord.strictMono (by show 0 < i.val; omega)
        have hltL := (ord i).isLt
        omega
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hshift : (∑ i : Fin F.card, ((ord (cycNext hFpos i)).val : ℤ)) =
        ∑ i : Fin F.card, ((ord i).val : ℤ) :=
      Fintype.sum_bijective (cycNext hFpos) (cycNext_bijective hFpos) _ _ (fun _ => rfl)
    rw [hshift, sub_self, zero_add]
    have hlast : (∑ i : Fin F.card, if i.val + 1 < F.card then (0 : ℤ) else (L : ℤ)) = (L : ℤ) := by
      rw [Finset.sum_eq_single ⟨F.card - 1, by omega⟩]
      · simp [show ¬ (F.card - 1 + 1 < F.card) by omega]
      · intro i _ hne
        have hi := i.isLt
        have hne' : i.val ≠ F.card - 1 := fun h => hne (Fin.ext h)
        rw [if_pos (by omega)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact hlast
  exact_mod_cast hsum_cast

/-- Connected component of `x0 ∉ C` in `G - C`. -/
private def extComp {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (x0 : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun y => y ∉ C ∧ ∃ p : G.Walk x0 y, ∀ w ∈ p.support, w ∉ C

private lemma mem_extComp_self {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {x0 : Fin n} (hx0 : x0 ∉ C) : x0 ∈ extComp G C x0 := by
  simp only [extComp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hx0, .nil, fun w hw => by simp at hw; rwa [hw]⟩

private lemma extComp_adj_closed {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {x0 y z : Fin n} (hy : y ∈ extComp G C x0) (hzC : z ∉ C) (hyz : G.Adj y z) :
    z ∈ extComp G C x0 := by
  simp only [extComp, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  obtain ⟨_, p, hp⟩ := hy
  refine ⟨hzC, p.concat hyz, fun w hw => ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
  rcases hw with h | rfl
  · exact hp w h
  · exact hzC

private lemma extComp_path_between {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {x0 y z : Fin n} (hy : y ∈ extComp G C x0) (hz : z ∈ extComp G C x0) :
    ∃ p : G.Walk y z, p.IsPath ∧ ∀ w ∈ p.support, w ∈ extComp G C x0 := by
  simp only [extComp, Finset.mem_filter, Finset.mem_univ, true_and] at hy hz
  obtain ⟨_, py, hpy⟩ := hy
  obtain ⟨_, pz, hpz⟩ := hz
  let q : G.Walk y z := py.reverse.append pz
  have hq_av : ∀ w ∈ q.support, w ∉ C := by
    intro w hw
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hw
    rcases hw with h1 | h2
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact hpy w h1
    · exact hpz w (List.mem_of_mem_tail h2)
  refine ⟨q.toPath, q.toPath.2, fun w hw => ?_⟩
  have h1 : w ∈ q.support := SimpleGraph.Walk.support_toPath_subset_support q hw
  simp only [extComp, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hq_av w h1, ?_⟩
  -- Build walk from x0 to w avoiding C
  rw [SimpleGraph.Walk.support_append, List.mem_append] at h1
  rcases h1 with h1' | h2'
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1'
    exact ⟨py.takeUntil w h1', fun t ht => hpy t (SimpleGraph.Walk.support_takeUntil_subset_support py h1' ht)⟩
  · have h2'' : w ∈ pz.support := List.mem_of_mem_tail h2'
    exact ⟨pz.takeUntil w h2'', fun t ht => hpz t (SimpleGraph.Walk.support_takeUntil_subset_support pz h2'' ht)⟩

private def compAttach {n : ℕ} (G : SimpleGraph (Fin n)) (C H : Finset (Fin n)) : Finset (Fin n) :=
  C.filter fun u => ∃ y ∈ H, G.Adj u y

/-- Proposition 4: for any exterior component `H = extComp G C x0`, we have `|N_C(H)| ≥ k`,
every pair of distinct attachments has cyclic distance `≥ 2`, and `|C| ≥ 2 * k`. -/
private lemma prop_attachments {n k L : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : IsLongestCycle G c) (hconn : IsKConnected G k) (hk2 : 2 ≤ k)
    (cr : CycleRep G L) (hL : L = c.length) (hV : cr.verts = c.support.toFinset)
    {x0 : Fin n} (hx0 : x0 ∉ cr.verts) :
    let H := extComp G cr.verts x0
    let N := compAttach G cr.verts H
    k ≤ N.card ∧
    (∀ i j : Fin L, i ≠ j → cr.vert i ∈ N → cr.vert j ∈ N → 2 ≤ cycDist L i j) ∧
    2 * k ≤ L := by
  intro H N
  have hN_card : k ≤ N.card := by
    by_contra hlt
    have hNk : N.card < k := lt_of_not_ge hlt
    -- First show k < L so C \ N is nonempty! Wait: if L ≤ k, then C.card ≤ k, impossible since
    -- degree ≥ k implies cycle of length ≥ k + 1? Even simpler: check N ⊂ cr.verts!
    -- Wait: if N = cr.verts, then cr.verts.card = N.card < k, so we need k < L!
    -- Let's prove k + 1 ≤ L directly using longest path from degree_ge_of_isKConnected!
    have hk_lt_L : k < L := by
      have hdeg := degree_ge_of_isKConnected hconn
      -- Existence of a path of maximum length
      have hex_len : ∃ m : ℕ, ∃ (a b : Fin n) (p : G.Walk a b), p.IsPath ∧ p.length = m :=
        ⟨0, x0, x0, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
      have hbdd : ∀ m, (∃ (a b : Fin n) (p : G.Walk a b), p.IsPath ∧ p.length = m) → m ≤ n := by
        rintro m ⟨a, b, p, hp, rfl⟩
        have hnd := hp.support_nodup
        have hlen := p.length_support
        have hle : p.support.toFinset.card ≤ n := by simpa using Finset.card_le_univ p.support.toFinset
        rw [List.toFinset_card_of_nodup hnd] at hle
        omega
      let S_len : Finset ℕ := (Finset.range (n + 1)).filter fun m =>
        ∃ (a b : Fin n) (p : G.Walk a b), p.IsPath ∧ p.length = m
      have hSne : S_len.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        x0, x0, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩⟩
      let m_max := S_len.max' hSne
      have hm_mem := Finset.max'_mem S_len hSne
      obtain ⟨a, b, p, hp_path, hp_len⟩ := (Finset.mem_filter.mp hm_mem).2
      have hall_nb : ∀ w ∈ G.neighborFinset a, w ∈ p.support := by
        intro w hw
        by_contra hnot
        have hwa : G.Adj w a := ((G.mem_neighborFinset a w).mp hw).symm
        let p' : G.Walk w b := .cons hwa p
        have hp'_path : p'.IsPath := SimpleGraph.Walk.IsPath.cons hp_path hnot
        have hmem' : p'.length ∈ S_len := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := hbdd p'.length ⟨w, b, p', hp'_path, rfl⟩; omega),
           w, b, p', hp'_path, rfl⟩
        have hle' := Finset.le_max' S_len _ hmem'
        simp only [p', SimpleGraph.Walk.length_cons, hp_len] at hle'
        omega
      -- Pick farthest neighbor of a along p!
      have hnb_pos : k ≤ (G.neighborFinset a).card := hdeg a
      have hex_idx : ∀ w ∈ G.neighborFinset a, ∃ idx ≤ p.length, p.getVert idx = w := by
        intro w hw
        obtain ⟨idx, h1, h2⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hall_nb w hw)
        exact ⟨idx, h2, h1⟩
      let Idxs : Finset ℕ := (Finset.range (p.length + 1)).filter fun idx => G.Adj a (p.getVert idx)
      have hIdxs_card : k ≤ Idxs.card := by
        have hsub : G.neighborFinset a ⊆ Idxs.image (fun idx => p.getVert idx) := by
          intro w hw
          obtain ⟨idx, hle, rfl⟩ := hex_idx w hw
          exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), (G.mem_neighborFinset a _).mp hw⟩, rfl⟩
        exact (hnb_pos.trans (Finset.card_le_card hsub)).trans Finset.card_image_le
      have hIdxs_ne : Idxs.Nonempty := Finset.card_pos.mp (by omega)
      let jmax := Idxs.max' hIdxs_ne
      have hjmax_mem := Finset.max'_mem Idxs hIdxs_ne
      have hjmax_le : jmax ≤ p.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hjmax_mem).1; omega
      have hjmax_adj : G.Adj a (p.getVert jmax) := (Finset.mem_filter.mp hjmax_mem).2
      have h0_not : 0 ∉ Idxs := by
        intro h0
        have := (Finset.mem_filter.mp h0).2
        rw [SimpleGraph.Walk.getVert_zero] at this
        exact G.loopless.irrefl a this
      have hjmax_ge : k ≤ jmax := by
        have hsub : Idxs ⊆ Finset.Icc 1 jmax := by
          intro x hx
          have hx0 : x ≠ 0 := fun h => h0_not (h ▸ hx)
          exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_max' Idxs x hx⟩
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hle
        omega
      let z := p.getVert jmax
      have hz_mem : z ∈ p.support := p.getVert_mem_support jmax
      let q : G.Walk a z := p.takeUntil z hz_mem
      have hq_path : q.IsPath := hp_path.takeUntil hz_mem
      have hq_len : q.length = jmax := by
        -- Since p is a path, p.getVert is injective on [0..p.length], so q.length = jmax
        have h1 : p.getVert q.length = z := by
          have := congrArg (fun w : G.Walk a b => w.getVert q.length) (p.take_spec hz_mem)
          rw [SimpleGraph.Walk.getVert_append] at this
          simp [q] at this
          exact this.symm
        have hq_le : q.length ≤ p.length := by
          have := congrArg SimpleGraph.Walk.length (p.take_spec hz_mem)
          rw [SimpleGraph.Walk.length_append] at this
          change q.length + (p.dropUntil z hz_mem).length = p.length at this
          omega
        change p.getVert q.length = p.getVert jmax at h1
        rw [SimpleGraph.Walk.getVert_eq_support_getElem p hq_le,
          SimpleGraph.Walk.getVert_eq_support_getElem p hjmax_le] at h1
        exact (List.Nodup.getElem_inj_iff hp_path.support_nodup).mp h1
      have hcyc : (q.concat hjmax_adj.symm).IsCycle := by
        have hq_pos : 2 ≤ q.length := by omega
        have h1 : (SimpleGraph.Walk.cons hjmax_adj q.reverse).IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          have hqr : q.reverse.IsPath := hq_path.reverse
          have hne_nil : SimpleGraph.Walk.cons hjmax_adj q.reverse ≠ .nil := by simp
          have hnot_edg : s(a, z) ∉ q.reverse.edges := by
            intro he
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
            obtain ⟨v1, hav1, r1, hq_eq⟩ := walk_uncons_of_pos q (by omega)
            rw [hq_eq] at he hq_path hq_pos
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
            rcases he with h_eq | he_r1
            · have hv1z : v1 = z := by
                rcases Sym2.eq_iff.mp h_eq with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact h2.symm
                · exact (G.ne_of_adj hav1 h1).elim
              have hr1_pos : 1 ≤ r1.length := by simp at hq_pos; omega
              obtain ⟨v2, _, r2, hr1_eq⟩ := walk_uncons_of_pos r1 hr1_pos
              rw [hr1_eq] at hq_path
              exact (List.nodup_cons.mp hq_path.of_cons.support_nodup).1 (hv1z ▸ r2.end_mem_support)
            · exact (List.nodup_cons.mp hq_path.support_nodup).1 (r1.fst_mem_support_of_mem_edges he_r1)
          have htrail : (SimpleGraph.Walk.cons hjmax_adj q.reverse).IsTrail := by
            rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
            exact ⟨hnot_edg, (SimpleGraph.Walk.isTrail_def _).mp hqr.isTrail⟩
          refine ⟨htrail, hne_nil, ?_⟩
          simpa using hqr.support_nodup
        have heq_rev : (SimpleGraph.Walk.cons hjmax_adj q.reverse).reverse = q.concat hjmax_adj.symm := by
          rw [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.concat_eq_append]
        rw [← heq_rev]
        exact h1.reverse
      have hle_c := hc.2 a (q.concat hjmax_adj.symm) hcyc
      rw [SimpleGraph.Walk.length_concat, hq_len] at hle_c
      omega
    -- Now since N.card < k < L = cr.verts.card, pick y0 ∈ cr.verts \ N
    have hdiff_ne : (cr.verts \ N).Nonempty := by
      have hcard : 0 < (cr.verts \ N).card := by
        have h1 := Finset.card_sdiff_add_card_inter cr.verts N
        have h2 : (cr.verts ∩ N).card ≤ N.card := Finset.card_le_card Finset.inter_subset_right
        rw [cr.card_verts] at h1
        omega
      exact Finset.card_pos.mp hcard
    obtain ⟨y0, hy0⟩ := hdiff_ne
    rcases Finset.mem_sdiff.mp hy0 with ⟨hy0C, hy0N⟩
    have hx0N : x0 ∉ N := fun h => hx0 (Finset.mem_filter.mp h).1
    obtain ⟨p_ind⟩ := hconn.2 N hNk ⟨x0, hx0N⟩ ⟨y0, hy0N⟩
    have hlift : ∀ {a b : ↑((N : Set (Fin n))ᶜ)},
        (G.induce ((N : Set (Fin n))ᶜ)).Walk a b →
        ∃ q : G.Walk a.1 b.1, ∀ w ∈ q.support, w ∉ N := by
      intro a b r
      induction r with
      | @nil z => exact ⟨.nil, fun w hw => by simp at hw; rw [hw]; exact z.2⟩
      | @cons x1 y1 _ hxy _ ih =>
        obtain ⟨q, hq⟩ := ih
        have hxy' : G.Adj x1.1 y1.1 := hxy
        exact ⟨.cons hxy' q, fun w hw => by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact x1.2
          · exact hq w hw'⟩
    obtain ⟨p0, hp0_av⟩ := hlift p_ind
    obtain ⟨z, hzC, q, hqPath, hqSup, _, hqOnly⟩ :=
      walk_prefix_to_mem p0 cr.verts ⟨y0, p0.end_mem_support, hy0C⟩
    have hq_pos : 1 ≤ q.length := walk_pos_of_ne q (fun h => hx0 (by change x0 = z at h; exact h ▸ hzC))
    obtain ⟨y, q', hyz, hq_eq⟩ := walk_unsnoc_of_pos q hq_pos
    have hq'_noC : ∀ w ∈ q'.support, w ∉ cr.verts := by
      intro w hw hwC
      have hwq : w ∈ q.support := by
        rw [hq_eq, SimpleGraph.Walk.support_concat, List.mem_append]; exact Or.inl hw
      have hwz : w = z := hqOnly w hwq hwC
      have hnd := hqPath.support_nodup
      rw [hq_eq, SimpleGraph.Walk.support_concat] at hnd
      exact (List.nodup_append.mp hnd).2.2 z (hwz ▸ hw) z (List.mem_singleton_self z) rfl
    have hyH : y ∈ H := by
      simp only [H, extComp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hq'_noC y q'.end_mem_support, q', hq'_noC⟩
    have hzN : z ∈ N := Finset.mem_filter.mpr ⟨hzC, y, hyH, hyz.symm⟩
    exact hp0_av z (hqSup z q.end_mem_support) hzN
  have hdist2 : ∀ i j : Fin L, i ≠ j → cr.vert i ∈ N → cr.vert j ∈ N → 2 ≤ cycDist L i j := by
    intro i j hij hiN hjN
    obtain ⟨y1, hy1H, hi1⟩ := (Finset.mem_filter.mp hiN).2
    obtain ⟨y2, hy2H, hj2⟩ := (Finset.mem_filter.mp hjN).2
    obtain ⟨p, hp_path, hp_H⟩ := extComp_path_between hy1H hy2H
    have hi_not_p : cr.vert i ∉ p.support := fun h =>
      (Finset.mem_filter.mp (hp_H _ h)).2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hj_not_p : cr.vert j ∉ p.support := fun h =>
      (Finset.mem_filter.mp (hp_H _ h)).2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    let q1 : G.Walk (cr.vert i) y2 := .cons hi1 p
    have hq1_path : q1.IsPath := SimpleGraph.Walk.IsPath.cons hp_path hi_not_p
    have hj_not_q1 : cr.vert j ∉ q1.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨fun h => hij (cr.vert.injective h.symm), hj_not_p⟩
    let R : G.Walk (cr.vert i) (cr.vert j) := q1.concat hj2.symm
    have hR_path : R.IsPath := isPath_concat_of_notMem hq1_path hj2.symm hj_not_q1
    have hR_ext : ∀ w ∈ R.support, w ∈ cr.verts → w = cr.vert i ∨ w = cr.vert j := by
      intro w hw hwC
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with h1 | rfl
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
        rcases h1 with rfl | h2
        · exact Or.inl rfl
        · exact ((Finset.mem_filter.mp (hp_H w h2)).2.1 hwC).elim
      · exact Or.inr rfl
    have hle := prop_basica hc cr hL hV hij R hR_path hR_ext
    simp only [R, q1, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons] at hle
    omega
  refine ⟨hN_card, hdist2, ?_⟩
  -- Pull back N to Fin L and sum segment lengths!
  let F : Finset (Fin L) := Finset.univ.filter fun i => cr.vert i ∈ N
  have hF_card : F.card = N.card := by
    have himg : F.image cr.vert = N := by
      ext w; simp only [F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hwN
        have hwC : w ∈ cr.verts := (Finset.mem_filter.mp hwN).1
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
        exact ⟨i, hwN, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ cr.vert.injective]
  have hF2 : 2 ≤ F.card := by omega
  have hsum := cyclic_segLen_sum F hF2
  dsimp only at hsum
  let ord := F.orderEmbOfFin rfl
  have hge2 : ∀ idx : Fin F.card, 2 ≤ cycDist L (ord idx) (ord (cycNext (by omega) idx)) := by
    intro idx
    have hne : idx ≠ cycNext (by omega) idx := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [cycNext] at hv
      have hi := idx.isLt
      by_cases h1 : idx.val + 1 = F.card
      · rw [h1, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hord_ne : ord idx ≠ ord (cycNext (by omega) idx) := fun h => hne (ord.injective h)
    have hm1 : cr.vert (ord idx) ∈ N := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl idx)).2
    have hm2 : cr.vert (ord (cycNext (by omega) idx)) ∈ N :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl _)).2
    exact hdist2 _ _ hord_ne hm1 hm2
  have hbound : 2 * F.card ≤ ∑ idx : Fin F.card, cycDist L (ord idx) (ord (cycNext (by omega) idx)) := by
    calc 2 * F.card = ∑ _idx : Fin F.card, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun idx _ => hge2 idx
  dsimp only [ord] at hbound
  omega

/-- Half-open cyclic segment from `ord idx` (exclusive) to `ord (cycNext idx)` (inclusive). -/
private def cycSegSet {L : ℕ} (F : Finset (Fin L)) (hF2 : 2 ≤ F.card) (idx : Fin F.card) :
    Finset (Fin L) :=
  let ord := F.orderEmbOfFin rfl
  let len := cycDist L (ord idx) (ord (cycNext (by omega) idx))
  (Finset.Icc 1 len).image fun t =>
    ⟨((ord idx).val + t) % L, Nat.mod_lt _ (by have := (ord idx).isLt; omega)⟩

private lemma cycSegSet_card {L : ℕ} (F : Finset (Fin L)) (hF2 : 2 ≤ F.card) (idx : Fin F.card) :
    (cycSegSet F hF2 idx).card =
      cycDist L (F.orderEmbOfFin rfl idx) (F.orderEmbOfFin rfl (cycNext (by omega) idx)) := by
  let ord := F.orderEmbOfFin rfl
  let len := cycDist L (ord idx) (ord (cycNext (by omega) idx))
  have hL : 0 < L := by have := (ord idx).isLt; omega
  have hlen_lt : len < L := cycDist_lt _ _
  have hinj : Set.InjOn (fun t : ℕ => (⟨((ord idx).val + t) % L, Nat.mod_lt _ hL⟩ : Fin L))
      (Finset.Icc 1 len : Set ℕ) := by
    intro t1 ht1 t2 ht2 heq
    rw [Finset.mem_coe, Finset.mem_Icc] at ht1 ht2
    have hval := congrArg Fin.val heq
    dsimp at hval
    have hmod : (ord idx).val + t1 ≡ (ord idx).val + t2 [MOD L] := hval
    rcases le_total t1 t2 with hle | hle
    · have hd := Nat.modEq_iff_dvd.mp hmod
      have hsub : (((ord idx).val + t2 : ℕ) : ℤ) - (((ord idx).val + t1 : ℕ) : ℤ) = ((t2 - t1 : ℕ) : ℤ) := by
        omega
      rw [hsub] at hd
      have hd' := Int.natCast_dvd_natCast.mp hd
      by_cases h0 : t2 - t1 = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hd'; omega
    · have hd := Nat.modEq_iff_dvd.mp hmod.symm
      have hsub : (((ord idx).val + t1 : ℕ) : ℤ) - (((ord idx).val + t2 : ℕ) : ℤ) = ((t1 - t2 : ℕ) : ℤ) := by
        omega
      rw [hsub] at hd
      have hd' := Int.natCast_dvd_natCast.mp hd
      by_cases h0 : t1 - t2 = 0
      · omega
      · have := Nat.le_of_dvd (by omega) hd'; omega
  unfold cycSegSet
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  dsimp only [len, ord]
  omega

private lemma cycSegSet_mem_F_iff {L : ℕ} (F : Finset (Fin L)) (hF2 : 2 ≤ F.card)
    (idx : Fin F.card) (x : Fin L) (hx : x ∈ cycSegSet F hF2 idx) :
    x ∈ F ↔ x = F.orderEmbOfFin rfl (cycNext (by omega) idx) := by
  let ord := F.orderEmbOfFin rfl
  have hFpos : 0 < F.card := by omega
  have hL : 0 < L := by have := (ord idx).isLt; omega
  unfold cycSegSet at hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  rw [Finset.mem_Icc] at ht
  constructor
  · intro hxF
    have himg : Finset.univ.image ord = F := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.orderEmbOfFin_mem F rfl j
      · rw [Finset.card_image_of_injective _ ord.injective, Finset.card_univ, Fintype.card_fin]
    have hximg : (⟨((F.orderEmbOfFin rfl idx).val + t) % L, Nat.mod_lt _ hL⟩ : Fin L) ∈ Finset.univ.image ord :=
      himg.symm ▸ hxF
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hximg
    have hval := congrArg Fin.val hj
    dsimp at hval
    change 1 ≤ t ∧ t ≤ cycDist L (ord idx) (ord (cycNext hFpos idx)) at ht
    change (ord j).val = ((ord idx).val + t) % L at hval
    replace hval := hval.symm
    by_cases hlast : idx.val + 1 < F.card
    · have hnext : cycNext hFpos idx = ⟨idx.val + 1, hlast⟩ := Fin.ext (Nat.mod_eq_of_lt hlast)
      have hlen : cycDist L (ord idx) (ord (cycNext hFpos idx)) = (ord ⟨idx.val + 1, hlast⟩).val - (ord idx).val := by
        rw [hnext]; unfold cycDist
        have hlt := ord.strictMono (show idx < ⟨idx.val + 1, hlast⟩ from by show idx.val < idx.val + 1; omega)
        have h1 : (ord ⟨idx.val + 1, hlast⟩).val + L - (ord idx).val =
            ((ord ⟨idx.val + 1, hlast⟩).val - (ord idx).val) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := (ord ⟨idx.val + 1, hlast⟩).isLt; omega)]
      have hltL : (ord idx).val + t < L := by have := (ord ⟨idx.val + 1, hlast⟩).isLt; omega
      rw [Nat.mod_eq_of_lt hltL] at hval
      have hj_gt : idx < j := by
        by_contra hle; push Not at hle
        have := ord.monotone hle
        have : (ord j).val ≤ (ord idx).val := this
        omega
      have hj_le : j ≤ ⟨idx.val + 1, hlast⟩ := by
        by_contra hgt; push Not at hgt
        have := ord.strictMono hgt
        have : (ord ⟨idx.val + 1, hlast⟩).val < (ord j).val := this
        omega
      have hj_eq : j = ⟨idx.val + 1, hlast⟩ := by
        have h1 : idx.val < j.val := hj_gt
        have h2 : j.val ≤ idx.val + 1 := hj_le
        exact Fin.ext (by dsimp; omega)
      rw [← hj, hj_eq, ← hnext]
    · have hi_last : idx.val + 1 = F.card := by have := idx.isLt; omega
      have hnext : cycNext hFpos idx = ⟨0, hFpos⟩ := Fin.ext (by simp [cycNext, hi_last])
      have h0lt : (ord ⟨0, hFpos⟩).val < (ord idx).val :=
        ord.strictMono (show (⟨0, hFpos⟩ : Fin F.card) < idx from by show 0 < idx.val; omega)
      have hlen : cycDist L (ord idx) (ord (cycNext hFpos idx)) = (ord ⟨0, hFpos⟩).val + L - (ord idx).val := by
        rw [hnext]; unfold cycDist; exact Nat.mod_eq_of_lt (by have := (ord idx).isLt; omega)
      have hj_le_idx : j ≤ idx := Fin.le_iff_val_le_val.mpr (by have := j.isLt; omega)
      have hj_ge_0 : (⟨0, hFpos⟩ : Fin F.card) ≤ j := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
      have hord_le : (ord j).val ≤ (ord idx).val := ord.monotone hj_le_idx
      have hord_ge : (ord ⟨0, hFpos⟩).val ≤ (ord j).val := ord.monotone hj_ge_0
      by_cases hwrap : (ord idx).val + t < L
      · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
      · have hwrap2 : ((ord idx).val + t) % L = (ord idx).val + t - L := by
          have hsub : (ord idx).val + t = ((ord idx).val + t - L) + L := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := (ord ⟨0, hFpos⟩).isLt; omega)]
        rw [hwrap2] at hval
        have hjeq0 : (ord j).val = (ord ⟨0, hFpos⟩).val := by omega
        rw [← hj]
        change ord j = ord (cycNext hFpos idx)
        rw [hnext]
        exact Fin.ext hjeq0
  · intro heq
    rw [heq]; exact Finset.orderEmbOfFin_mem F rfl _

private lemma cycSegSet_disjoint {L : ℕ} (F : Finset (Fin L)) (hF2 : 2 ≤ F.card)
    {i j : Fin F.card} (hij : i ≠ j) :
    Disjoint (cycSegSet F hF2 i) (cycSegSet F hF2 j) := by
  -- Total sum of cardinalities of all cycSegSet equals L = |Fin L|, and every x ∈ Fin L is in some cycSegSet!
  -- Actually direct proof via orderEmbOfFin is just 15 lines!
  rw [Finset.disjoint_left]
  intro x hxi hxj
  let ord := F.orderEmbOfFin rfl
  have hFpos : 0 < F.card := by omega
  have hL : 0 < L := by have := (ord i).isLt; omega
  have hmem_range : ∀ (k : Fin F.card), x ∈ cycSegSet F hF2 k →
      if h : k.val + 1 < F.card then
        (ord k).val < x.val ∧ x.val ≤ (ord ⟨k.val + 1, h⟩).val
      else
        (ord k).val < x.val ∨ x.val ≤ (ord ⟨0, hFpos⟩).val := by
    intro k hxk
    unfold cycSegSet at hxk
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hxk
    rw [Finset.mem_Icc] at ht
    have hval := congrArg Fin.val htx
    dsimp at hval
    change 1 ≤ t ∧ t ≤ cycDist L (ord k) (ord (cycNext hFpos k)) at ht
    change ((ord k).val + t) % L = x.val at hval
    by_cases h : k.val + 1 < F.card
    · rw [dif_pos h]
      have hnext : cycNext hFpos k = ⟨k.val + 1, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
      have hlt := ord.strictMono (show k < ⟨k.val + 1, h⟩ from by show k.val < k.val + 1; omega)
      have hlen : cycDist L (ord k) (ord (cycNext hFpos k)) = (ord ⟨k.val + 1, h⟩).val - (ord k).val := by
        rw [hnext]; unfold cycDist
        have h1 : (ord ⟨k.val + 1, h⟩).val + L - (ord k).val =
            ((ord ⟨k.val + 1, h⟩).val - (ord k).val) + L := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := (ord ⟨k.val + 1, h⟩).isLt; omega)]
      have hltL : (ord k).val + t < L := by have := (ord ⟨k.val + 1, h⟩).isLt; omega
      rw [Nat.mod_eq_of_lt hltL] at hval
      omega
    · rw [dif_neg h]
      have hk_last : k.val + 1 = F.card := by have := k.isLt; omega
      have hnext : cycNext hFpos k = ⟨0, hFpos⟩ := Fin.ext (by simp [cycNext, hk_last])
      have h0lt : (ord ⟨0, hFpos⟩).val < (ord k).val :=
        ord.strictMono (show (⟨0, hFpos⟩ : Fin F.card) < k from by show 0 < k.val; omega)
      have hlen : cycDist L (ord k) (ord (cycNext hFpos k)) = (ord ⟨0, hFpos⟩).val + L - (ord k).val := by
        rw [hnext]; unfold cycDist; exact Nat.mod_eq_of_lt (by have := (ord k).isLt; omega)
      by_cases hwrap : (ord k).val + t < L
      · rw [Nat.mod_eq_of_lt hwrap] at hval; left; omega
      · have hwrap2 : ((ord k).val + t) % L = (ord k).val + t - L := by
          have hsub : (ord k).val + t = ((ord k).val + t - L) + L := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := (ord ⟨0, hFpos⟩).isLt; omega)]
        rw [hwrap2] at hval; right; omega
  have hi := hmem_range i hxi
  have hj := hmem_range j hxj
  by_cases hi' : i.val + 1 < F.card <;> by_cases hj' : j.val + 1 < F.card
  · rw [dif_pos hi'] at hi; rw [dif_pos hj'] at hj
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (⟨i.val + 1, hi'⟩ : Fin F.card) ≤ j := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      have := ord.monotone hle
      have : (ord ⟨i.val + 1, hi'⟩).val ≤ (ord j).val := this
      omega
    · have hle : (⟨j.val + 1, hj'⟩ : Fin F.card) ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      have := ord.monotone hle
      have : (ord ⟨j.val + 1, hj'⟩).val ≤ (ord i).val := this
      omega
  · rw [dif_pos hi'] at hi; rw [dif_neg hj'] at hj
    have h1 : (ord ⟨0, hFpos⟩).val ≤ (ord i).val := ord.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    have h2 : (ord ⟨i.val + 1, hi'⟩).val ≤ (ord j).val :=
      ord.monotone (Fin.le_iff_val_le_val.mpr (by have := j.isLt; omega))
    omega
  · rw [dif_neg hi'] at hi; rw [dif_pos hj'] at hj
    have h1 : (ord ⟨0, hFpos⟩).val ≤ (ord j).val := ord.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    have h2 : (ord ⟨j.val + 1, hj'⟩).val ≤ (ord i).val :=
      ord.monotone (Fin.le_iff_val_le_val.mpr (by have := i.isLt; omega))
    omega
  · have hi_last : i.val + 1 = F.card := by have := i.isLt; omega
    have hj_last : j.val + 1 = F.card := by have := j.isLt; omega
    exact hij (Fin.ext (by omega))

end CycleGeometry

-- Section 3: Four-fan lemma (Lemma 6 of arXiv:2611.07145)

section FourFan

private lemma prop_routing_both {n L : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : IsLongestCycle G c)
    (cr : CycleRep G L) (hL : L = c.length) (hV : cr.verts = c.support.toFinset)
    {ix iy : Fin L} (hxy : ix ≠ iy) {a b : Fin n}
    (R : G.Walk a b) (hR_path : R.IsPath) (hR_disjC : ∀ w ∈ R.support, w ∉ cr.verts)
    (P : G.Walk a (cr.vert ix)) (hP_path : P.IsPath)
    (hP_C : ∀ w ∈ P.support, w ∈ cr.verts → w = cr.vert ix)
    (hP_R : ∀ w ∈ P.support, w ∈ R.support → w = a)
    (P' : G.Walk a (cr.vert iy)) (hP'_path : P'.IsPath)
    (hP'_C : ∀ w ∈ P'.support, w ∈ cr.verts → w = cr.vert iy)
    (hP'_R : ∀ w ∈ P'.support, w ∈ R.support → w = a)
    (hPP' : ∀ w ∈ P.support, w ∈ P'.support → w = a)
    (Q : G.Walk b (cr.vert iy)) (hQ_path : Q.IsPath)
    (hQ_C : ∀ w ∈ Q.support, w ∈ cr.verts → w = cr.vert iy)
    (hQ_R : ∀ w ∈ Q.support, w ∈ R.support → w = b) :
    2 + R.length ≤ cycDist L ix iy ∧ 2 + R.length ≤ cycDist L iy ix := by
  -- Both directions follow because prop_basica works for any exterior ix--iy path AND its reverse!
  -- Rather than duplicating prop_routing, note we can run prop_routing on reversed CycleRep!
  let revIdx : Fin L ≃ Fin L :=
    ⟨fun i => ⟨(L - 1) - i.val, by omega⟩, fun i => ⟨(L - 1) - i.val, by omega⟩,
     fun i => Fin.ext (by dsimp; omega), fun i => Fin.ext (by dsimp; omega)⟩
  let crRev : CycleRep G L :=
    { pos := cr.pos
      vert := revIdx.toEmbedding.trans cr.vert
      adj := fun i => by
        have hLpos : 0 < L := by have := cr.pos; omega
        by_cases hi : i.val + 1 = L
        · have hidx_eq : (⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨0, hLpos⟩ :=
            Fin.ext (by dsimp; rw [hi, Nat.mod_self])
          change G.Adj (cr.vert (revIdx i)) (cr.vert (revIdx ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩))
          rw [hidx_eq]
          have h0 : revIdx i = ⟨0, hLpos⟩ := Fin.ext (by dsimp [revIdx]; omega)
          have h1 : revIdx ⟨0, hLpos⟩ = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp [revIdx])
          have hadj := (cr.adj ⟨L - 1, by omega⟩).symm
          have h2 : (⟨(L - 1 + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨0, hLpos⟩ :=
            Fin.ext (by dsimp; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
          rw [h2] at hadj
          rwa [h0, h1]
        · have hidx_eq : (⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨i.val + 1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          change G.Adj (cr.vert (revIdx i)) (cr.vert (revIdx ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩))
          rw [hidx_eq]
          let j : Fin L := ⟨L - 1 - (i.val + 1), by omega⟩
          have hadj := (cr.adj j).symm
          have h2 : (⟨(j.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = revIdx i :=
            Fin.ext (by dsimp [j, revIdx]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
          have h3 : revIdx ⟨i.val + 1, by omega⟩ = j := rfl
          rw [h2] at hadj
          rw [h3]
          exact hadj }
  have hverts_rev : crRev.verts = cr.verts := by
    ext w
    simp only [CycleRep.verts, crRev, Finset.mem_image, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨revIdx i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨revIdx.symm i, by simp⟩
  have hdist_rev : cycDist L (revIdx ix) (revIdx iy) = cycDist L iy ix := by
    unfold cycDist
    dsimp [revIdx]
    have hx := ix.isLt; have hy := iy.isLt
    have hne : ix.val ≠ iy.val := fun h => hxy (Fin.ext h)
    by_cases h : ix.val < iy.val
    · have h1 : L - 1 - iy.val + L - (L - 1 - ix.val) = ix.val + L - iy.val := by omega
      rw [h1]
    · have h1 : L - 1 - iy.val + L - (L - 1 - ix.val) = (ix.val - iy.val) + L := by omega
      have h2 : ix.val + L - iy.val = (ix.val - iy.val) + L := by omega
      rw [h1, h2]
  refine ⟨prop_routing hc cr hL hV hxy R hR_path hR_disjC P hP_path hP_C hP_R P' hP'_path hP'_C hP'_R hPP' Q hQ_path hQ_C hQ_R, ?_⟩
  rw [← hdist_rev]
  have hxy_rev : revIdx ix ≠ revIdx iy := fun h => hxy (revIdx.injective h)
  have hcrRev_ix : crRev.vert (revIdx ix) = cr.vert ix := by
    change cr.vert (revIdx (revIdx ix)) = cr.vert ix
    congr 1; exact Fin.ext (by dsimp [revIdx]; omega)
  have hcrRev_iy : crRev.vert (revIdx iy) = cr.vert iy := by
    change cr.vert (revIdx (revIdx iy)) = cr.vert iy
    congr 1; exact Fin.ext (by dsimp [revIdx]; omega)
  exact prop_routing hc crRev hL (hverts_rev.trans hV) hxy_rev R hR_path
    (fun w hw => hverts_rev ▸ hR_disjC w hw)
    (P.copy rfl hcrRev_ix.symm) ((SimpleGraph.Walk.isPath_def _).mpr (by simpa using hP_path.support_nodup))
    (fun w hw hwC => hcrRev_ix.symm ▸ hP_C w (by simpa using hw) (hverts_rev ▸ hwC))
    (fun w hw => hP_R w (by simpa using hw))
    (P'.copy rfl hcrRev_iy.symm) ((SimpleGraph.Walk.isPath_def _).mpr (by simpa using hP'_path.support_nodup))
    (fun w hw hwC => hcrRev_iy.symm ▸ hP'_C w (by simpa using hw) (hverts_rev ▸ hwC))
    (fun w hw => hP'_R w (by simpa using hw))
    (fun w hw1 hw2 => hPP' w (by simpa using hw1) (by simpa using hw2))
    (Q.copy rfl hcrRev_iy.symm) ((SimpleGraph.Walk.isPath_def _).mpr (by simpa using hQ_path.support_nodup))
    (fun w hw hwC => hcrRev_iy.symm ▸ hQ_C w (by simpa using hw) (hverts_rev ▸ hwC))
    (fun w hw => hQ_R w (by simpa using hw))

private def w4 (S : Finset (Fin 4)) : ℕ :=
  ∑ j ∈ S, if j.val = 0 ∨ j.val = 3 then 3 else 2

private lemma weight4_disjoint (A B : Finset (Fin 4)) (h : Disjoint A B) :
    w4 A + w4 B ≤ 12 := by
  revert A B h; decide

private lemma weight4_overlap (A B : Finset (Fin 4)) (hne : (A ∩ B).Nonempty) :
    ∃ a ∈ A ∩ B, ∃ b ∈ A ∪ B, w4 A + w4 B ≤ 4 * (2 + Int.natAbs ((a.val : ℤ) - b.val)) := by
  revert A B hne; decide

private structure FourFanData {n k L : ℕ} (G : SimpleGraph (Fin n)) (cr : CycleRep G L)
    (v : Fin 4 ↪ Fin n) where
  ends : Fin 4 → Fin (k - 3) ↪ Fin L
  path : ∀ (j : Fin 4) (r : Fin (k - 3)), G.Walk (v j) (cr.vert (ends j r))
  isPath : ∀ j r, (path j r).IsPath
  hitC : ∀ j r w, w ∈ (path j r).support → w ∈ cr.verts → w = cr.vert (ends j r)
  hitR : ∀ j r w, w ∈ (path j r).support → (∃ j' : Fin 4, w = v j') → w = v j
  disj : ∀ j r₁ r₂, r₁ ≠ r₂ → ∀ w, w ∈ (path j r₁).support → w ∈ (path j r₂).support → w = v j

private def FourFanData.F {n k L : ℕ} {G : SimpleGraph (Fin n)} {cr : CycleRep G L}
    {v : Fin 4 ↪ Fin n} (ff : FourFanData (k := k) G cr v) : Finset (Fin L) :=
  Finset.univ.biUnion fun j : Fin 4 => Finset.univ.image (ff.ends j)

private def FourFanData.S {n k L : ℕ} {G : SimpleGraph (Fin n)} {cr : CycleRep G L}
    {v : Fin 4 ↪ Fin n} (ff : FourFanData (k := k) G cr v) (x : Fin L) : Finset (Fin 4) :=
  Finset.univ.filter fun j : Fin 4 => ∃ r : Fin (k - 3), ff.ends j r = x

private lemma p4_subpath {n : ℕ} {G : SimpleGraph (Fin n)} (v : Fin 4 ↪ Fin n)
    (hvAdj : ∀ j : Fin 3, G.Adj (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩))
    (a b : Fin 4) :
    ∃ R : G.Walk (v a) (v b), R.IsPath ∧ R.length = Int.natAbs ((a.val : ℤ) - b.val) ∧
      ∀ w ∈ R.support, ∃ j : Fin 4, w = v j := by
  have h01 : G.Adj (v 0) (v 1) := hvAdj 0
  have h12 : G.Adj (v 1) (v 2) := hvAdj 1
  have h23 : G.Adj (v 2) (v 3) := hvAdj 2
  have hne : ∀ i j : Fin 4, i ≠ j → v i ≠ v j := fun i j h => fun he => h (v.injective he)
  fin_cases a <;> fin_cases b
  · exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun w hw => by simp at hw; exact ⟨0, hw⟩⟩
  · exact ⟨.cons h01 .nil, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 0 1 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩⟩
  · exact ⟨.cons h01 (.cons h12 .nil),
      SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 1 2 (by decide)]))
        (by simp [hne 0 1 (by decide), hne 0 2 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩⟩
  · exact ⟨.cons h01 (.cons h12 (.cons h23 .nil)),
      SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
        (by simp [hne 2 3 (by decide)])) (by simp [hne 1 2 (by decide), hne 1 3 (by decide)]))
        (by simp [hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl | rfl; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩⟩
  · exact ⟨.cons h01.symm .nil, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 1 0 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩⟩
  · exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun w hw => by simp at hw; exact ⟨1, hw⟩⟩
  · exact ⟨.cons h12 .nil, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 1 2 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩⟩
  · exact ⟨.cons h12 (.cons h23 .nil),
      SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 2 3 (by decide)]))
        (by simp [hne 1 2 (by decide), hne 1 3 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩⟩
  · exact ⟨.cons h12.symm (.cons h01.symm .nil),
      SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 1 0 (by decide)]))
        (by simp [hne 2 1 (by decide), hne 2 0 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩⟩
  · exact ⟨.cons h12.symm .nil, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 2 1 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩⟩
  · exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun w hw => by simp at hw; exact ⟨2, hw⟩⟩
  · exact ⟨.cons h23 .nil, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 2 3 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩⟩
  · exact ⟨.cons h23.symm (.cons h12.symm (.cons h01.symm .nil)),
      SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
        (by simp [hne 1 0 (by decide)])) (by simp [hne 2 1 (by decide), hne 2 0 (by decide)]))
        (by simp [hne 3 2 (by decide), hne 3 1 (by decide), hne 3 0 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl | rfl; exact ⟨3, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩⟩
  · exact ⟨.cons h23.symm (.cons h12.symm .nil),
      SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 2 1 (by decide)]))
        (by simp [hne 3 2 (by decide), hne 3 1 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl; exact ⟨3, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩⟩
  · exact ⟨.cons h23.symm .nil, SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne 3 2 (by decide)]),
      rfl, fun w hw => by simp at hw; rcases hw with rfl | rfl; exact ⟨3, rfl⟩; exact ⟨2, rfl⟩⟩
  · exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun w hw => by simp at hw; exact ⟨3, hw⟩⟩

/-- Lemma 6 (arXiv:2611.07145): if `G - C` contains a 4-vertex path, then `|C| ≥ 5 * (k - 3)`. -/
private lemma lem_fourfan {n k L : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : IsLongestCycle G c) (hconn : IsKConnected G k) (hk6 : 6 ≤ k)
    (cr : CycleRep G L) (hL : L = c.length) (hV : cr.verts = c.support.toFinset)
    (v : Fin 4 ↪ Fin n)
    (hvC : ∀ j : Fin 4, v j ∉ cr.verts)
    (hvAdj : ∀ j : Fin 3, G.Adj (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩)) :
    5 * (k - 3) ≤ L := by
  have h2k : 2 * k ≤ L := (prop_attachments hc hconn (by omega) cr hL hV (hvC 0)).2.2
  -- Step 1: Build an initial FourFanData from 4 applications of fan_lemma
  have hex_ff : ∃ m : ℕ, ∃ ff : FourFanData (k := k) G cr v, ff.F.card = m := by
    have hper_j : ∀ j : Fin 4,
        ∃ (e : Fin (k - 3) ↪ Fin L) (P : ∀ r : Fin (k - 3), G.Walk (v j) (cr.vert (e r))),
          (∀ r, (P r).IsPath) ∧
          (∀ r w, w ∈ (P r).support → w ∈ cr.verts → w = cr.vert (e r)) ∧
          (∀ r w, w ∈ (P r).support → (∃ j' : Fin 4, w = v j') → w = v j) ∧
          (∀ r₁ r₂, r₁ ≠ r₂ → ∀ w, w ∈ (P r₁).support → w ∈ (P r₂).support → w = v j) := by
      intro j
      obtain ⟨ends0, P0, hmem0, hpath0, hhitC0, hdisj0⟩ :=
        fan_lemma hconn (v j) cr.verts (hvC j) (by rw [cr.card_verts]; omega)
      -- At most 3 paths in P0 hit {v j' | j' ≠ j}
      let bad : Finset (Fin k) := Finset.univ.filter fun i => ∃ j' : Fin 4, j' ≠ j ∧ v j' ∈ (P0 i).support
      have hbad_le : bad.card ≤ 3 := by
        let other : Finset (Fin 4) := Finset.univ.erase j
        have hother_card : other.card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        have hmap : ∀ i ∈ bad, ∃ j' ∈ other, v j' ∈ (P0 i).support := fun i hi => by
          obtain ⟨j', hne, hmem⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨j', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j'⟩, hmem⟩
        choose f hf_mem hf_sup using hmap
        have hfinj : Set.InjOn (fun i => if hi : i ∈ bad then f i hi else j) (bad : Set (Fin k)) := by
          intro i1 hi1 i2 hi2 heq
          rw [Finset.mem_coe] at hi1 hi2
          simp only [dif_pos hi1, dif_pos hi2] at heq
          by_contra hne
          have h1 := hf_sup i1 hi1
          have h2 := hf_sup i2 hi2
          rw [← heq] at h2
          have hveq := hdisj0 i1 i2 hne (v (f i1 hi1)) h1 h2
          exact (Finset.mem_erase.mp (hf_mem i1 hi1)).1 (v.injective hveq)
        have hsub : bad.image (fun i => if hi : i ∈ bad then f i hi else j) ⊆ other := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          rw [dif_pos hi]; exact hf_mem i hi
        have hc1 := Finset.card_image_of_injOn hfinj
        have hc2 := Finset.card_le_card hsub
        omega
      let good : Finset (Fin k) := Finset.univ \ bad
      have hgood_card : k - 3 ≤ good.card := by
        have h1 : good.card = k - bad.card := by
          dsimp [good]
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      let pick : Fin (k - 3) ↪ Fin k :=
        ⟨fun r => good.orderEmbOfFin rfl ⟨r.val, lt_of_lt_of_le r.isLt hgood_card⟩,
         fun r1 r2 h => Fin.ext (congrArg (fun z : Fin good.card => z.val) ((good.orderEmbOfFin rfl).injective h))⟩
      have hpick_good : ∀ r : Fin (k - 3), pick r ∈ good := fun r => Finset.orderEmbOfFin_mem good rfl _
      -- Pull back ends0 (pick r) from cr.verts to Fin L
      have hidx_ex : ∀ r : Fin (k - 3), ∃ idx : Fin L, cr.vert idx = ends0 (pick r) := fun r => by
        obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp (hmem0 (pick r))
        exact ⟨idx, hidx⟩
      choose eFun heFun using hidx_ex
      let e : Fin (k - 3) ↪ Fin L :=
        ⟨eFun, fun r1 r2 h => pick.injective (ends0.injective ((heFun r1).symm.trans (by rw [h]; exact heFun r2)))⟩
      let P : ∀ r : Fin (k - 3), G.Walk (v j) (cr.vert (e r)) :=
        fun r => (P0 (pick r)).copy rfl (heFun r).symm
      refine ⟨e, P, ?_, ?_, ?_, ?_⟩
      · intro r
        exact (SimpleGraph.Walk.isPath_def _).mpr (by simpa [P] using (hpath0 (pick r)).support_nodup)
      · intro r w hw hwC
        have h1 := hhitC0 (pick r) w (by simpa [P] using hw) hwC
        exact h1.trans (heFun r).symm
      · intro r w hw ⟨j', hj'⟩
        by_cases hjj : j' = j
        · rwa [hjj] at hj'
        · exfalso
          have hmem_bad : pick r ∈ bad := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, j', hjj, by simpa [P, ← hj'] using hw⟩
          exact (Finset.mem_sdiff.mp (hpick_good r)).2 hmem_bad
      · intro r1 r2 hr w hw1 hw2
        exact hdisj0 (pick r1) (pick r2) (fun h => hr (pick.injective h)) w
          (by simpa [P] using hw1) (by simpa [P] using hw2)
    choose ends path hP hC hR hD using hper_j
    exact ⟨_, ⟨ends, path, hP, hC, hR, hD⟩, rfl⟩
  -- Step 2: Choose ff minimizing ff.F.card
  let m0 : ℕ := Nat.find hex_ff
  obtain ⟨ff, hF_card⟩ := Nat.find_spec hex_ff
  have hF_min : ∀ ff' : FourFanData (k := k) G cr v, ff.F.card ≤ ff'.F.card := fun ff' => by
    rw [hF_card]
    exact Nat.find_min' hex_ff ⟨ff', rfl⟩
  have hF2 : 2 ≤ ff.F.card := by
    have hsub : Finset.univ.image (ff.ends 0) ⊆ ff.F := fun x hx =>
      Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, hx⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (ff.ends 0).injective, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hFpos : 0 < ff.F.card := by omega
  let ord := ff.F.orderEmbOfFin rfl
  -- Helper: every path vertex other than the C-end lies in H := extComp G cr.verts (v 0)
  let H : Finset (Fin n) := extComp G cr.verts (v 0)
  have hv_in_H : ∀ j : Fin 4, v j ∈ H := by
    intro j
    obtain ⟨R0j, _, _, hR0j_sub⟩ := p4_subpath v hvAdj 0 j
    simp only [H, extComp, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hvC j, R0j, fun w hw => ?_⟩
    obtain ⟨j', rfl⟩ := hR0j_sub w hw
    exact hvC j'
  have hpath_in_H : ∀ (j : Fin 4) (r : Fin (k - 3)) (w : Fin n),
      w ∈ (ff.path j r).support → w ≠ cr.vert (ff.ends j r) → w ∈ H := by
    intro j r w hw hne
    have hw_notC : w ∉ cr.verts := fun hC => hne (ff.hitC j r w hw hC)
    obtain ⟨_, p0j, hp0j_av⟩ := (Finset.mem_filter.mp (hv_in_H j)).2
    let pre : G.Walk (v j) w := (ff.path j r).takeUntil w hw
    have hpre_av : ∀ z ∈ pre.support, z ∉ cr.verts := by
      intro z hz hzC
      have hzp : z ∈ (ff.path j r).support := SimpleGraph.Walk.support_takeUntil_subset_support _ hw hz
      have hze := ff.hitC j r z hzp hzC
      have hsp := congrArg SimpleGraph.Walk.support ((ff.path j r).take_spec hw)
      rw [SimpleGraph.Walk.support_append] at hsp
      have hnd : (pre.support ++ ((ff.path j r).dropUntil w hw).support.tail).Nodup := by
        dsimp only [pre]; rw [hsp]; exact (ff.isPath j r).support_nodup
      have he_tail : cr.vert (ff.ends j r) ∈ ((ff.path j r).dropUntil w hw).support.tail :=
        end_mem_tail_support_of_pos _ (walk_pos_of_ne _ hne)
      exact (List.nodup_append.mp hnd).2.2 _ (hze ▸ hz) _ he_tail rfl
    simp only [H, extComp, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hw_notC, p0j.append pre, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact hp0j_av z h1
    · exact hpre_av z (List.mem_of_mem_tail h2)
  -- Claim 1 (cl:overlap): if a ∈ S(ix) ∩ S(iy) and b ∈ S(ix) ∪ S(iy), then 2 + |a - b| ≤ cycDist L ix iy
  have hcl_overlap : ∀ (ix iy : Fin L), ix ≠ iy →
      ∀ (a b : Fin 4), a ∈ ff.S ix → a ∈ ff.S iy → (b ∈ ff.S ix ∨ b ∈ ff.S iy) →
        2 + Int.natAbs ((a.val : ℤ) - b.val) ≤ cycDist L ix iy := by
    intro ix iy hxy a b ha_x ha_y hb
    obtain ⟨rax, hrax⟩ := (Finset.mem_filter.mp ha_x).2
    obtain ⟨ray, hray⟩ := (Finset.mem_filter.mp ha_y).2
    have hrax_ne_ray : rax ≠ ray := fun h => hxy (hrax.symm.trans (by rw [h]; exact hray))
    obtain ⟨R, hR_path, hR_len, hR_sub⟩ := p4_subpath v hvAdj a b
    have hR_disjC : ∀ w ∈ R.support, w ∉ cr.verts := fun w hw => by
      obtain ⟨j', rfl⟩ := hR_sub w hw; exact hvC j'
    let P : G.Walk (v a) (cr.vert ix) := (ff.path a rax).copy rfl (by rw [hrax])
    let P' : G.Walk (v a) (cr.vert iy) := (ff.path a ray).copy rfl (by rw [hray])
    have hP_path : P.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by simpa [P] using (ff.isPath a rax).support_nodup)
    have hP'_path : P'.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by simpa [P'] using (ff.isPath a ray).support_nodup)
    have hP_C : ∀ w ∈ P.support, w ∈ cr.verts → w = cr.vert ix := fun w hw hwC => by
      have := ff.hitC a rax w (by simpa [P] using hw) hwC; rwa [hrax] at this
    have hP'_C : ∀ w ∈ P'.support, w ∈ cr.verts → w = cr.vert iy := fun w hw hwC => by
      have := ff.hitC a ray w (by simpa [P'] using hw) hwC; rwa [hray] at this
    have hP_R : ∀ w ∈ P.support, w ∈ R.support → w = v a := fun w hw hwR =>
      ff.hitR a rax w (by simpa [P] using hw) (hR_sub w hwR)
    have hP'_R : ∀ w ∈ P'.support, w ∈ R.support → w = v a := fun w hw hwR =>
      ff.hitR a ray w (by simpa [P'] using hw) (hR_sub w hwR)
    have hPP' : ∀ w ∈ P.support, w ∈ P'.support → w = v a := fun w hw1 hw2 =>
      ff.disj a rax ray hrax_ne_ray w (by simpa [P] using hw1) (by simpa [P'] using hw2)
    rcases hb with hb_x | hb_y
    · obtain ⟨rbx, hrbx⟩ := (Finset.mem_filter.mp hb_x).2
      let Q : G.Walk (v b) (cr.vert ix) := (ff.path b rbx).copy rfl (by rw [hrbx])
      have hQ_path : Q.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by simpa [Q] using (ff.isPath b rbx).support_nodup)
      have hQ_C : ∀ w ∈ Q.support, w ∈ cr.verts → w = cr.vert ix := fun w hw hwC => by
        have := ff.hitC b rbx w (by simpa [Q] using hw) hwC; rwa [hrbx] at this
      have hQ_R : ∀ w ∈ Q.support, w ∈ R.support → w = v b := fun w hw hwR =>
        ff.hitR b rbx w (by simpa [Q] using hw) (hR_sub w hwR)
      have hboth := prop_routing_both hc cr hL hV hxy.symm R hR_path hR_disjC
        P' hP'_path hP'_C hP'_R P hP_path hP_C hP_R (fun w h1 h2 => hPP' w h2 h1)
        Q hQ_path hQ_C hQ_R
      rw [hR_len] at hboth
      exact hboth.2
    · obtain ⟨rby, hrby⟩ := (Finset.mem_filter.mp hb_y).2
      let Q : G.Walk (v b) (cr.vert iy) := (ff.path b rby).copy rfl (by rw [hrby])
      have hQ_path : Q.IsPath := (SimpleGraph.Walk.isPath_def _).mpr (by simpa [Q] using (ff.isPath b rby).support_nodup)
      have hQ_C : ∀ w ∈ Q.support, w ∈ cr.verts → w = cr.vert iy := fun w hw hwC => by
        have := ff.hitC b rby w (by simpa [Q] using hw) hwC; rwa [hrby] at this
      have hQ_R : ∀ w ∈ Q.support, w ∈ R.support → w = v b := fun w hw hwR =>
        ff.hitR b rby w (by simpa [Q] using hw) (hR_sub w hwR)
      have hboth := prop_routing_both hc cr hL hV hxy R hR_path hR_disjC
        P hP_path hP_C hP_R P' hP'_path hP'_C hP'_R hPP' Q hQ_path hQ_C hQ_R
      rw [hR_len] at hboth
      exact hboth.1
  -- Claim 2 (cl:shortbad): if ix, iy ∈ ff.F, ix ≠ iy, Disjoint (ff.S ix) (ff.S iy), then 3 ≤ cycDist L ix iy
  have hcl_shortbad : ∀ (ix iy : Fin L), ix ∈ ff.F → iy ∈ ff.F → ix ≠ iy →
      Disjoint (ff.S ix) (ff.S iy) → 3 ≤ cycDist L ix iy := by
    intro ix iy hixF hiyF hxy hdisjS
    -- First show cr.vert ix, cr.vert iy ∈ compAttach G cr.verts H
    have hattach : ∀ x ∈ ff.F, ∃ y ∈ H, G.Adj (cr.vert x) y := by
      intro x hxF
      obtain ⟨j, _, hx_img⟩ := Finset.mem_biUnion.mp hxF
      obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp hx_img
      have hlen_pos : 1 ≤ (ff.path j r).length := walk_pos_of_ne _ (fun h =>
        hvC j (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      obtain ⟨y, q, hy_adj, hpeq⟩ := walk_unsnoc_of_pos (ff.path j r) hlen_pos
      have hy_ne : y ≠ cr.vert (ff.ends j r) := G.ne_of_adj hy_adj
      have hy_sup : y ∈ (ff.path j r).support := by
        rw [hpeq, SimpleGraph.Walk.support_concat, List.mem_append]; exact Or.inl q.end_mem_support
      exact ⟨y, hpath_in_H j r y hy_sup hy_ne, hr_eq ▸ hy_adj.symm⟩
    obtain ⟨y0, hy0H, hix_y0⟩ := hattach ix hixF
    obtain ⟨y1, hy1H, hiy_y1⟩ := hattach iy hiyF
    have hge2 : 2 ≤ cycDist L ix iy :=
      (prop_attachments hc hconn (by omega) cr hL hV (hvC 0)).2.1 ix iy hxy
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), y0, hy0H, hix_y0⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), y1, hy1H, hiy_y1⟩)
    by_contra hlt3
    have hdist2 : cycDist L ix iy = 2 := by omega
    -- Any neighbor of cr.vert iy in H must equal y0 (else path of length ≥ 3 in H!)
    have huniq_y : ∀ y ∈ H, G.Adj (cr.vert iy) y → y = y0 := by
      intro y hyH hiy_y
      by_contra hne_y
      obtain ⟨pH, hpH_path, hpH_in⟩ := extComp_path_between hy0H hyH
      have hpH_pos : 1 ≤ pH.length := walk_pos_of_ne pH (Ne.symm hne_y)
      have hix_not : cr.vert ix ∉ pH.support := fun h =>
        (Finset.mem_filter.mp (hpH_in _ h)).2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hiy_not : cr.vert iy ∉ pH.support := fun h =>
        (Finset.mem_filter.mp (hpH_in _ h)).2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      let W1 : G.Walk (cr.vert ix) y := .cons hix_y0 pH
      have hW1_path : W1.IsPath := SimpleGraph.Walk.IsPath.cons hpH_path hix_not
      have hiy_not1 : cr.vert iy ∉ W1.support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        exact ⟨fun h => hxy (cr.vert.injective h.symm), hiy_not⟩
      let W : G.Walk (cr.vert ix) (cr.vert iy) := W1.concat hiy_y.symm
      have hW_path : W.IsPath := isPath_concat_of_notMem hW1_path hiy_y.symm hiy_not1
      have hW_ext : ∀ w ∈ W.support, w ∈ cr.verts → w = cr.vert ix ∨ w = cr.vert iy := by
        intro w hw hwC
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
        rcases hw with h1 | rfl
        · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
          rcases h1 with rfl | h2
          · exact Or.inl rfl
          · exact ((Finset.mem_filter.mp (hpH_in w h2)).2.1 hwC).elim
        · exact Or.inr rfl
      have hle := prop_basica hc cr hL hV hxy W hW_path hW_ext
      simp only [W, W1, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons] at hle
      omega
    -- Redirect every path of ff ending at iy to end at ix via y0!
    have hredirect : ∀ (j : Fin 4) (r : Fin (k - 3)),
        let end' : Fin L := if ff.ends j r = iy then ix else ff.ends j r
        ∃ P' : G.Walk (v j) (cr.vert end'),
          P'.IsPath ∧
          (∀ w ∈ P'.support, w ∈ (ff.path j r).support ∨ w = cr.vert ix) ∧
          (∀ w ∈ P'.support, w ∈ cr.verts → w = cr.vert end') ∧
          (∀ w ∈ P'.support, (∃ j' : Fin 4, w = v j') → w = v j) := by
      intro j r
      dsimp only
      by_cases he : ff.ends j r = iy
      · rw [if_pos he]
        have hlen_pos : 1 ≤ (ff.path j r).length := walk_pos_of_ne _ (fun h =>
          hvC j (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        obtain ⟨y, q, hy_adj, hpeq⟩ := walk_unsnoc_of_pos (ff.path j r) hlen_pos
        have hy_ne : y ≠ cr.vert (ff.ends j r) := G.ne_of_adj hy_adj
        have hy_sup : y ∈ (ff.path j r).support := by
          rw [hpeq, SimpleGraph.Walk.support_concat, List.mem_append]; exact Or.inl q.end_mem_support
        have hy_eq : y = y0 := huniq_y y (hpath_in_H j r y hy_sup hy_ne) (he ▸ hy_adj.symm)
        have hq_sub : ∀ w ∈ q.support, w ∈ (ff.path j r).support := fun w hw => by
          rw [hpeq, SimpleGraph.Walk.support_concat, List.mem_append]; exact Or.inl hw
        have hq_path : q.IsPath := by
          have hnd := (ff.isPath j r).support_nodup
          rw [hpeq, SimpleGraph.Walk.support_concat] at hnd
          exact (SimpleGraph.Walk.isPath_def _).mpr (List.nodup_append.mp hnd).1
        have hq_noC : ∀ w ∈ q.support, w ∉ cr.verts := by
          intro w hw hwC
          have hw_end := ff.hitC j r w (hq_sub w hw) hwC
          have hnd := (ff.isPath j r).support_nodup
          rw [hpeq, SimpleGraph.Walk.support_concat] at hnd
          exact (List.nodup_append.mp hnd).2.2 _ (hw_end ▸ hw) _ (List.mem_singleton_self _) rfl
        have hadj_new : G.Adj y (cr.vert ix) := hy_eq ▸ hix_y0.symm
        let P' : G.Walk (v j) (cr.vert ix) := q.concat hadj_new
        have hix_not_q : cr.vert ix ∉ q.support := fun h => hq_noC _ h (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        refine ⟨P', isPath_concat_of_notMem hq_path hadj_new hix_not_q, ?_, ?_, ?_⟩
        · intro w hw
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · exact Or.inl (hq_sub w h1)
          · exact Or.inr rfl
        · intro w hw hwC
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · exact (hq_noC w h1 hwC).elim
          · rfl
        · intro w hw hR
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
          rcases hw with h1 | rfl
          · exact ff.hitR j r w (hq_sub w h1) hR
          · obtain ⟨j', hj'⟩ := hR
            exact (hvC j' (hj' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
      · rw [if_neg he]
        exact ⟨ff.path j r, ff.isPath j r, fun _ hw => Or.inl hw, ff.hitC j r, ff.hitR j r⟩
    choose path' hP' hSub' hC' hR' using hredirect
    let ends' : Fin 4 → Fin (k - 3) ↪ Fin L := fun j =>
      ⟨fun r => if ff.ends j r = iy then ix else ff.ends j r, fun r1 r2 h => by
        dsimp only at h
        by_cases h1 : ff.ends j r1 = iy <;> by_cases h2 : ff.ends j r2 = iy
        · exact (ff.ends j).injective (h1.trans h2.symm)
        · rw [if_pos h1, if_neg h2] at h
          have hjx : j ∈ ff.S ix := Finset.mem_filter.mpr ⟨Finset.mem_univ j, r2, h.symm⟩
          have hjy : j ∈ ff.S iy := Finset.mem_filter.mpr ⟨Finset.mem_univ j, r1, h1⟩
          exact (Finset.disjoint_left.mp hdisjS hjx hjy).elim
        · rw [if_neg h1, if_pos h2] at h
          have hjx : j ∈ ff.S ix := Finset.mem_filter.mpr ⟨Finset.mem_univ j, r1, h⟩
          have hjy : j ∈ ff.S iy := Finset.mem_filter.mpr ⟨Finset.mem_univ j, r2, h2⟩
          exact (Finset.disjoint_left.mp hdisjS hjx hjy).elim
        · rw [if_neg h1, if_neg h2] at h
          exact (ff.ends j).injective h⟩
    have hdisj' : ∀ j r1 r2, r1 ≠ r2 → ∀ w, w ∈ (path' j r1).support → w ∈ (path' j r2).support → w = v j := by
      intro j r1 r2 hne w hw1 hw2
      rcases hSub' j r1 w hw1 with h1 | h1 <;> rcases hSub' j r2 w hw2 with h2 | h2
      · exact ff.disj j r1 r2 hne w h1 h2
      · have he1 : cr.vert ix = cr.vert (ff.ends j r1) := ff.hitC j r1 _ (h2 ▸ h1) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hix1 : ff.ends j r1 = ix := cr.vert.injective he1.symm
        have he2 : cr.vert ix = cr.vert (ends' j r2) := hC' j r2 _ (h2 ▸ hw2) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hix2 : ends' j r2 = ix := cr.vert.injective he2.symm
        have h1' : ends' j r1 = ix := by
          change (if ff.ends j r1 = iy then ix else ff.ends j r1) = ix
          rw [if_neg (by rw [hix1]; exact hxy), hix1]
        exact (hne ((ends' j).injective (h1'.trans hix2.symm))).elim
      · have he2 : cr.vert ix = cr.vert (ff.ends j r2) := ff.hitC j r2 _ (h1 ▸ h2) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hix2 : ff.ends j r2 = ix := cr.vert.injective he2.symm
        have he1 : cr.vert ix = cr.vert (ends' j r1) := hC' j r1 _ (h1 ▸ hw1) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hix1 : ends' j r1 = ix := cr.vert.injective he1.symm
        have h2' : ends' j r2 = ix := by
          change (if ff.ends j r2 = iy then ix else ff.ends j r2) = ix
          rw [if_neg (by rw [hix2]; exact hxy), hix2]
        exact (hne ((ends' j).injective (hix1.trans h2'.symm))).elim
      · have he1 : cr.vert ix = cr.vert (ends' j r1) := hC' j r1 _ (h1 ▸ hw1) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have he2 : cr.vert ix = cr.vert (ends' j r2) := hC' j r2 _ (h2 ▸ hw2) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        exact (hne ((ends' j).injective ((cr.vert.injective he1.symm).trans (cr.vert.injective he2)))).elim
    let ff' : FourFanData (k := k) G cr v := ⟨ends', path', hP', hC', hR', hdisj'⟩
    have hsubF : ff'.F ⊆ ff.F.erase iy := by
      intro x hx
      obtain ⟨j, _, hx_img⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx_img
      change (if ff.ends j r = iy then ix else ff.ends j r) ∈ ff.F.erase iy
      by_cases he : ff.ends j r = iy
      · rw [if_pos he]
        exact Finset.mem_erase.mpr ⟨hxy, hixF⟩
      · rw [if_neg he]
        exact Finset.mem_erase.mpr ⟨he, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩⟩
    have hltF : ff'.F.card < ff.F.card := by
      have h1 := Finset.card_le_card hsubF
      rw [Finset.card_erase_of_mem hiyF] at h1
      omega
    exact not_lt.mpr (hF_min ff') hltF
  -- Step 3: Per-segment inequality 4 * segLen i ≥ w4 (S i) + w4 (S (next i))
  have hseg_ineq : ∀ idx : Fin ff.F.card,
      w4 (ff.S (ord idx)) + w4 (ff.S (ord (cycNext hFpos idx))) ≤
        4 * cycDist L (ord idx) (ord (cycNext hFpos idx)) := by
    intro idx
    let ix := ord idx
    let iy := ord (cycNext hFpos idx)
    have hixF : ix ∈ ff.F := Finset.orderEmbOfFin_mem ff.F rfl idx
    have hiyF : iy ∈ ff.F := Finset.orderEmbOfFin_mem ff.F rfl (cycNext hFpos idx)
    have hne_idx : idx ≠ cycNext hFpos idx := by
      intro h
      have hv := congrArg Fin.val h; dsimp [cycNext] at hv; have hi := idx.isLt
      by_cases h1 : idx.val + 1 = ff.F.card
      · rw [h1, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hxy : ix ≠ iy := fun h => hne_idx (ord.injective h)
    change w4 (ff.S ix) + w4 (ff.S iy) ≤ 4 * cycDist L ix iy
    by_cases hinter : (ff.S ix ∩ ff.S iy).Nonempty
    · obtain ⟨a, ha, b, hb, hw⟩ := weight4_overlap (ff.S ix) (ff.S iy) hinter
      rcases Finset.mem_inter.mp ha with ⟨ha_x, ha_y⟩
      have hb' := Finset.mem_union.mp hb
      have hlen := hcl_overlap ix iy hxy a b ha_x ha_y hb'
      omega
    · have hdisj : Disjoint (ff.S ix) (ff.S iy) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
      have hw := weight4_disjoint (ff.S ix) (ff.S iy) hdisj
      have hlen := hcl_shortbad ix iy hixF hiyF hxy hdisj
      omega
  -- Step 4: Sum over all segments!
  have hsum_L := cyclic_segLen_sum ff.F hF2
  dsimp only at hsum_L
  have h4L : ∑ idx : Fin ff.F.card, (w4 (ff.S (ord idx)) + w4 (ff.S (ord (cycNext hFpos idx)))) ≤ 4 * L := by
    calc ∑ idx : Fin ff.F.card, (w4 (ff.S (ord idx)) + w4 (ff.S (ord (cycNext hFpos idx))))
        ≤ ∑ idx : Fin ff.F.card, 4 * cycDist L (ord idx) (ord (cycNext hFpos idx)) :=
          Finset.sum_le_sum fun idx _ => hseg_ineq idx
      _ = 4 * ∑ idx : Fin ff.F.card, cycDist L (ord idx) (ord (cycNext hFpos idx)) := by
          rw [← Finset.mul_sum]
      _ = 4 * L := by dsimp only [ord]; rw [hsum_L]
  have hsum_w : ∑ idx : Fin ff.F.card, (w4 (ff.S (ord idx)) + w4 (ff.S (ord (cycNext hFpos idx)))) =
      2 * ∑ x ∈ ff.F, w4 (ff.S x) := by
    rw [Finset.sum_add_distrib]
    have hshift : (∑ idx : Fin ff.F.card, w4 (ff.S (ord (cycNext hFpos idx)))) =
        ∑ idx : Fin ff.F.card, w4 (ff.S (ord idx)) :=
      Fintype.sum_bijective (cycNext hFpos) (cycNext_bijective hFpos) _ _ (fun _ => rfl)
    rw [hshift, ← two_mul]
    congr 1
    have himg : Finset.univ.image ord = ff.F := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.orderEmbOfFin_mem ff.F rfl j
      · rw [Finset.card_image_of_injective _ ord.injective, Finset.card_univ, Fintype.card_fin]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun a _ b _ h => ord.injective h)]
  have hdouble : ∑ x ∈ ff.F, w4 (ff.S x) = 10 * (k - 3) := by
    let wt : Fin 4 → ℕ := fun j => if j.val = 0 ∨ j.val = 3 then 3 else 2
    have hw_eq : ∀ x, w4 (ff.S x) = ∑ j : Fin 4, if j ∈ ff.S x then wt j else 0 := fun x => by
      simp [w4, wt]
    simp_rw [hw_eq]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin 4, (∑ x ∈ ff.F, if j ∈ ff.S x then wt j else 0) = wt j * (k - 3) := by
      intro j
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      congr 1
      have hfilt : ff.F.filter (fun x => j ∈ ff.S x) = Finset.univ.image (ff.ends j) := by
        ext x
        simp only [Finset.mem_filter, FourFanData.S, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨_, r, rfl⟩; exact ⟨r, rfl⟩
        · rintro ⟨r, rfl⟩
          exact ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩, r, rfl⟩
      rw [hfilt, Finset.card_image_of_injective _ (ff.ends j).injective, Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner, ← Finset.sum_mul]
    have h10 : ∑ j : Fin 4, wt j = 10 := by decide
    rw [h10]
  omega

end FourFan

-- Section 4: No-P4 intersection lower bound (Proposition 7 and Lemma 8 of arXiv:2611.07145)

section NoP4

private def HasExtPath {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (m : ℕ) : Prop :=
  ∃ v : Fin m ↪ Fin n, (∀ j : Fin m, v j ∉ C) ∧
    ∀ j : Fin (m - 1), G.Adj (v ⟨j.val, by omega⟩) (v ⟨j.val + 1, by omega⟩)

private lemma mkP4 {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (haC : a ∉ C) (hbC : b ∉ C) (hcC : c ∉ C) (hdC : d ∉ C)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) :
    HasExtPath G C 4 := by
  let f : Fin 4 → Fin n := fun j =>
    if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else d
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢
    all_goals first | exact (hab h).elim | exact (hac h).elim | exact (had h).elim |
      exact (hab h.symm).elim | exact (hbc h).elim | exact (hbd h).elim |
      exact (hac h.symm).elim | exact (hbc h.symm).elim | exact (hcd h).elim |
      exact (had h.symm).elim | exact (hbd h.symm).elim | exact (hcd h.symm).elim
  refine ⟨⟨f, hinj⟩, fun j => ?_, fun j => ?_⟩
  · fin_cases j <;> simp [f, haC, hbC, hcC, hdC]
  · fin_cases j <;> simp [f, h1, h2, h3]

private lemma mkP3 {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haC : a ∉ C) (hbC : b ∉ C) (hcC : c ∉ C)
    (h1 : G.Adj a b) (h2 : G.Adj b c) :
    HasExtPath G C 3 := by
  let f : Fin 3 → Fin n := fun j =>
    if j.val = 0 then a else if j.val = 1 then b else c
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢
    all_goals first | exact (hab h).elim | exact (hac h).elim |
      exact (hab h.symm).elim | exact (hbc h).elim |
      exact (hac h.symm).elim | exact (hbc h.symm).elim
  refine ⟨⟨f, hinj⟩, fun j => ?_, fun j => ?_⟩
  · fin_cases j <;> simp [f, haC, hbC, hcC]
  · fin_cases j <;> simp [f, h1, h2]

private lemma cycStep_injOn {L : ℕ} (i0 : Fin L) :
    Set.InjOn (fun t : ℕ => (⟨(i0.val + t) % L, Nat.mod_lt _ (by have := i0.isLt; omega)⟩ : Fin L))
      (Finset.Icc 1 (L - 1) : Set ℕ) := by
  intro t1 ht1 t2 ht2 heq
  rw [Finset.mem_coe, Finset.mem_Icc] at ht1 ht2
  have hL : 0 < L := by have := i0.isLt; omega
  have hval := congrArg Fin.val heq
  dsimp at hval
  have hmod : i0.val + t1 ≡ i0.val + t2 [MOD L] := hval
  rcases le_total t1 t2 with hle | hle
  · have hd := Nat.modEq_iff_dvd.mp hmod
    have hsub : ((i0.val + t2 : ℕ) : ℤ) - ((i0.val + t1 : ℕ) : ℤ) = ((t2 - t1 : ℕ) : ℤ) := by omega
    rw [hsub] at hd
    have hd' := Int.natCast_dvd_natCast.mp hd
    by_cases h0 : t2 - t1 = 0
    · omega
    · have := Nat.le_of_dvd (by omega) hd'; omega
  · have hd := Nat.modEq_iff_dvd.mp hmod.symm
    have hsub : ((i0.val + t1 : ℕ) : ℤ) - ((i0.val + t2 : ℕ) : ℤ) = ((t1 - t2 : ℕ) : ℤ) := by omega
    rw [hsub] at hd
    have hd' := Int.natCast_dvd_natCast.mp hd
    by_cases h0 : t1 - t2 = 0
    · omega
    · have := Nat.le_of_dvd (by omega) hd'; omega

private def cycSegVert {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (i0 : Fin L) (m : ℕ) (hm : m < L) : Fin m ↪ Fin n :=
  ⟨fun j => cr.vert ⟨(i0.val + (j.val + 1)) % L, Nat.mod_lt _ (by have := cr.pos; omega)⟩,
   fun j1 j2 heq => by
     have hidx := cr.vert.injective heq
     have h1 : j1.val + 1 ∈ (Finset.Icc 1 (L - 1) : Set ℕ) := by
       rw [Finset.mem_coe, Finset.mem_Icc]; have := j1.isLt; omega
     have h2 : j2.val + 1 ∈ (Finset.Icc 1 (L - 1) : Set ℕ) := by
       rw [Finset.mem_coe, Finset.mem_Icc]; have := j2.isLt; omega
     have := cycStep_injOn i0 h1 h2 hidx
     exact Fin.ext (by omega)⟩

private lemma cycSegVert_adj {n L : ℕ} {G : SimpleGraph (Fin n)} (cr : CycleRep G L)
    (i0 : Fin L) (m : ℕ) (hm : m < L) (j : Fin (m - 1)) :
    G.Adj (cycSegVert cr i0 m hm ⟨j.val, by omega⟩)
          (cycSegVert cr i0 m hm ⟨j.val + 1, by omega⟩) := by
  have hL : 0 < L := by have := cr.pos; omega
  let a : Fin L := ⟨(i0.val + (j.val + 1)) % L, Nat.mod_lt _ hL⟩
  have hadj := cr.adj a
  have hmod : (a.val + 1) % L = (i0.val + (j.val + 1 + 1)) % L := by
    dsimp [a]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hfin : (⟨(a.val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
      ⟨(i0.val + (j.val + 1 + 1)) % L, Nat.mod_lt _ hL⟩ := Fin.ext hmod
  rw [hfin] at hadj
  exact hadj

private lemma cycSegSet_biUnion_univ {L : ℕ} (F : Finset (Fin L)) (hF2 : 2 ≤ F.card) :
    ∀ x : Fin L, ∃ idx : Fin F.card, x ∈ cycSegSet F hF2 idx := by
  have hL : 0 < L := by
    have hle : F.card ≤ L := by simpa using Finset.card_le_univ F
    omega
  have hcard : (Finset.univ.biUnion (cycSegSet F hF2)).card = Fintype.card (Fin L) := by
    rw [Finset.card_biUnion (fun i _ j _ hij => cycSegSet_disjoint F hF2 hij)]
    simp_rw [cycSegSet_card F hF2]
    have hsum := cyclic_segLen_sum F hF2
    dsimp only at hsum
    rw [hsum, Fintype.card_fin]
  have huniv : Finset.univ.biUnion (cycSegSet F hF2) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  intro x
  have hx : x ∈ Finset.univ.biUnion (cycSegSet F hF2) := huniv ▸ Finset.mem_univ x
  obtain ⟨idx, _, hmem⟩ := Finset.mem_biUnion.mp hx
  exact ⟨idx, hmem⟩

private lemma cycSegSet_internal_notMem_F {L : ℕ} (F : Finset (Fin L)) (hF2 : 2 ≤ F.card)
    (idx : Fin F.card) (t : ℕ) (ht1 : 1 ≤ t)
    (ht2 : t < cycDist L (F.orderEmbOfFin rfl idx) (F.orderEmbOfFin rfl (cycNext (by omega) idx))) :
    (⟨((F.orderEmbOfFin rfl idx).val + t) % L,
      Nat.mod_lt _ (by have := (F.orderEmbOfFin rfl idx).isLt; omega)⟩ : Fin L) ∉ F := by
  let ord := F.orderEmbOfFin rfl
  let len := cycDist L (ord idx) (ord (cycNext (by omega) idx))
  have hL : 0 < L := by have := (ord idx).isLt; omega
  have hlen_lt : len < L := cycDist_lt _ _
  let x : Fin L := ⟨((ord idx).val + t) % L, Nat.mod_lt _ hL⟩
  have hx_seg : x ∈ cycSegSet F hF2 idx := by
    unfold cycSegSet
    exact Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, by omega⟩, rfl⟩
  intro hxF
  have hx_end : x = ord (cycNext (by omega) idx) := (cycSegSet_mem_F_iff F hF2 idx x hx_seg).mp hxF
  have hlen_eq : (⟨((ord idx).val + len) % L, Nat.mod_lt _ hL⟩ : Fin L) = ord (cycNext (by omega) idx) :=
    Fin.ext (cycDist_add_mod (ord idx) (ord (cycNext (by omega) idx)))
  change t < len at ht2
  have h1 : t ∈ (Finset.Icc 1 (L - 1) : Set ℕ) := by rw [Finset.mem_coe, Finset.mem_Icc]; omega
  have h2 : len ∈ (Finset.Icc 1 (L - 1) : Set ℕ) := by rw [Finset.mem_coe, Finset.mem_Icc]; omega
  have heq : t = len := cycStep_injOn (ord idx) h1 h2 (hx_end.trans hlen_eq.symm)
  omega

private lemma cycle_len_le_of_no_HasExtPath {n L : ℕ} {G : SimpleGraph (Fin n)}
    (cr : CycleRep G L) (C : Finset (Fin n)) (m : ℕ) (_hm : 1 ≤ m)
    (hX2 : 2 ≤ (C ∩ cr.verts).card)
    (hno : ¬ HasExtPath G C m) :
    L ≤ m * (C ∩ cr.verts).card := by
  let F : Finset (Fin L) := Finset.univ.filter fun i => cr.vert i ∈ C
  have hF_img : F.image cr.vert = C ∩ cr.verts := by
    ext w
    simp only [F, CycleRep.verts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
    · rintro ⟨hwC, i, rfl⟩; exact ⟨i, hwC, rfl⟩
  have hF_card : F.card = (C ∩ cr.verts).card := by
    rw [← hF_img, Finset.card_image_of_injective _ cr.vert.injective]
  have hF2 : 2 ≤ F.card := by omega
  have hFpos : 0 < F.card := by omega
  let ord := F.orderEmbOfFin rfl
  have hseg_le : ∀ idx : Fin F.card, cycDist L (ord idx) (ord (cycNext hFpos idx)) ≤ m := by
    intro idx
    by_contra hgt
    have hlen_lt : cycDist L (ord idx) (ord (cycNext hFpos idx)) < L := cycDist_lt _ _
    have hmL : m < L := by omega
    apply hno
    refine ⟨cycSegVert cr (ord idx) m hmL, fun j => ?_, fun j => cycSegVert_adj cr (ord idx) m hmL j⟩
    have hj_lt : j.val + 1 < cycDist L (ord idx) (ord (cycNext hFpos idx)) := by have := j.isLt; omega
    have hnotF := cycSegSet_internal_notMem_F F hF2 idx (j.val + 1) (by omega) hj_lt
    intro hmemC
    exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemC⟩)
  have hsum := cyclic_segLen_sum F hF2
  dsimp only at hsum
  have hbound : ∑ idx : Fin F.card, cycDist L (ord idx) (ord (cycNext hFpos idx)) ≤ ∑ _idx : Fin F.card, m :=
    Finset.sum_le_sum fun idx _ => hseg_le idx
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hbound
  dsimp only [ord] at hbound
  rw [hsum, hF_card, Nat.mul_comm] at hbound
  exact hbound

private lemma cyclic_block_count {f : ℕ} (hf2 : 2 ≤ f) (P : Fin f → Prop) [DecidablePred P] :
    let hfpos : 0 < f := by omega
    (Finset.univ.filter fun i : Fin f => P i ∨ P (cycNext hfpos i)).card =
      (Finset.univ.filter fun i : Fin f => P i).card +
      (Finset.univ.filter fun i : Fin f => P i ∧ ¬ P (cycNext hfpos i)).card := by
  intro hfpos
  let A := Finset.univ.filter fun i : Fin f => P i
  let B := Finset.univ.filter fun i : Fin f => ¬ P i ∧ P (cycNext hfpos i)
  let H := Finset.univ.filter fun i : Fin f => P i ∧ ¬ P (cycNext hfpos i)
  have hunion : (Finset.univ.filter fun i : Fin f => P i ∨ P (cycNext hfpos i)) = A ∪ B := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    exact (Finset.mem_filter.mp hiB).2.1 (Finset.mem_filter.mp hiA).2
  have hcard_eq : B.card = H.card := by
    have hsum0 : (∑ i : Fin f, ((if P i then (1 : ℤ) else 0) - (if P (cycNext hfpos i) then 1 else 0))) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hshift : (∑ i : Fin f, if P (cycNext hfpos i) then (1 : ℤ) else 0) =
          ∑ i : Fin f, if P i then (1 : ℤ) else 0 :=
        Fintype.sum_bijective (cycNext hfpos) (cycNext_bijective hfpos) _ _ (fun _ => rfl)
      rw [hshift, sub_self]
    have hterm : ∀ i : Fin f,
        (if P i then (1 : ℤ) else 0) - (if P (cycNext hfpos i) then 1 else 0) =
        (if P i ∧ ¬ P (cycNext hfpos i) then (1 : ℤ) else 0) -
        (if ¬ P i ∧ P (cycNext hfpos i) then 1 else 0) := by
      intro i
      by_cases h1 : P i <;> by_cases h2 : P (cycNext hfpos i) <;> simp [h1, h2]
    simp_rw [hterm, Finset.sum_sub_distrib] at hsum0
    have hH : (∑ i : Fin f, if P i ∧ ¬ P (cycNext hfpos i) then (1 : ℤ) else 0) = (H.card : ℤ) := by
      simp [H, Finset.sum_boole]
    have hB : (∑ i : Fin f, if ¬ P i ∧ P (cycNext hfpos i) then (1 : ℤ) else 0) = (B.card : ℤ) := by
      simp [B, Finset.sum_boole]
    rw [hH, hB] at hsum0
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]

private lemma cyclic_transition_exists {f : ℕ} (hf : 0 < f) (P : Fin f → Prop)
    (h1 : ∃ i : Fin f, P i) (h0 : ∃ i : Fin f, ¬ P i) :
    ∃ i : Fin f, P i ∧ ¬ P (cycNext hf i) := by
  by_contra hnone
  push Not at hnone
  obtain ⟨i0, hi0⟩ := h1
  obtain ⟨i1, hi1⟩ := h0
  have hwalk : ∀ m : ℕ, P ⟨(i0.val + m) % f, Nat.mod_lt _ hf⟩ := by
    intro m
    induction m with
    | zero =>
      have : (⟨(i0.val + 0) % f, Nat.mod_lt _ hf⟩ : Fin f) = i0 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i0.isLt])
      rwa [this]
    | succ m ih =>
      have hnext := hnone ⟨(i0.val + m) % f, Nat.mod_lt _ hf⟩ ih
      have heq : cycNext hf ⟨(i0.val + m) % f, Nat.mod_lt _ hf⟩ =
          ⟨(i0.val + (m + 1)) % f, Nat.mod_lt _ hf⟩ := by
        apply Fin.ext
        dsimp [cycNext]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [heq] at hnext
  have hreach := hwalk (cycDist f i0 i1)
  have heq : (⟨(i0.val + cycDist f i0 i1) % f, Nat.mod_lt _ hf⟩ : Fin f) = i1 :=
    Fin.ext (cycDist_add_mod i0 i1)
  rw [heq] at hreach
  exact hi1 hreach

/-- Proposition 7 (arXiv:2611.07145): leaf-end path segment inequality. -/
private lemma prop_leaf_ends {n k L : ℕ} {G : SimpleGraph (Fin n)} {u : Fin n}
    {c : G.Walk u u} (hc : IsLongestCycle G c) (hconn : IsKConnected G k) (hk3 : 3 ≤ k)
    (cr : CycleRep G L) (hL : L = c.length) (hV : cr.verts = c.support.toFinset)
    {p r : Fin n} (R : G.Walk p r) (hR_path : R.IsPath) (_hR_pos : 1 ≤ R.length)
    (hR_out : ∀ w ∈ R.support, w ∉ cr.verts)
    (hpC : k - 1 ≤ (G.neighborFinset p ∩ cr.verts).card)
    (hrC : k - 1 ≤ (G.neighborFinset r ∩ cr.verts).card) :
    let F : Finset (Fin L) := Finset.univ.filter fun i => G.Adj (cr.vert i) p ∨ G.Adj (cr.vert i) r
    let J : Finset (Fin L) := Finset.univ.filter fun i => G.Adj (cr.vert i) p ∧ G.Adj (cr.vert i) r
    k - 1 ≤ F.card ∧
    2 * (k - 1) ≤ F.card + J.card ∧
    (∀ (hFpos : 0 < F.card) (idx : Fin F.card),
      2 ≤ cycDist L (F.orderEmbOfFin rfl idx) (F.orderEmbOfFin rfl (cycNext hFpos idx))) ∧
    (∀ (hFpos : 0 < F.card) (idx : Fin F.card),
      (F.orderEmbOfFin rfl idx ∈ J ∨ F.orderEmbOfFin rfl (cycNext hFpos idx) ∈ J) →
      2 + R.length ≤ cycDist L (F.orderEmbOfFin rfl idx) (F.orderEmbOfFin rfl (cycNext hFpos idx))) ∧
    (∀ (hFpos : 0 < F.card),
      4 * (k - 1) + R.length *
        (Finset.univ.filter fun idx : Fin F.card =>
          F.orderEmbOfFin rfl idx ∈ J ∨ F.orderEmbOfFin rfl (cycNext hFpos idx) ∈ J).card ≤
      2 * J.card + L) := by
  intro F J
  let Fp : Finset (Fin L) := Finset.univ.filter fun i => G.Adj (cr.vert i) p
  let Fr : Finset (Fin L) := Finset.univ.filter fun i => G.Adj (cr.vert i) r
  have hFp_card : Fp.card = (G.neighborFinset p ∩ cr.verts).card := by
    have himg : Fp.image cr.vert = G.neighborFinset p ∩ cr.verts := by
      ext w
      simp only [Fp, CycleRep.verts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, G.mem_neighborFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi.symm, i, rfl⟩
      · rintro ⟨hadj, i, rfl⟩; exact ⟨i, hadj.symm, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ cr.vert.injective]
  have hFr_card : Fr.card = (G.neighborFinset r ∩ cr.verts).card := by
    have himg : Fr.image cr.vert = G.neighborFinset r ∩ cr.verts := by
      ext w
      simp only [Fr, CycleRep.verts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter, G.mem_neighborFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi.symm, i, rfl⟩
      · rintro ⟨hadj, i, rfl⟩; exact ⟨i, hadj.symm, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ cr.vert.injective]
  have hFunion : F = Fp ∪ Fr := by
    ext i; simp only [F, Fp, Fr, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hJinter : J = Fp ∩ Fr := by
    ext i; simp only [J, Fp, Fr, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  have hF_ge : k - 1 ≤ F.card := by
    have hsub : Fp ⊆ F := by rw [hFunion]; exact Finset.subset_union_left
    have := Finset.card_le_card hsub
    omega
  have hFJ_sum : 2 * (k - 1) ≤ F.card + J.card := by
    have h := Finset.card_union_add_card_inter Fp Fr
    rw [← hFunion, ← hJinter, hFp_card, hFr_card] at h
    omega
  have hF2 : 2 ≤ F.card := by omega
  have hp_notC : p ∉ cr.verts := hR_out p R.start_mem_support
  let H := extComp G cr.verts p
  have hpH : p ∈ H := mem_extComp_self hp_notC
  have hrH : r ∈ H := by
    simp only [H, extComp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hR_out r R.end_mem_support, R, hR_out⟩
  have hF_in_N : ∀ i ∈ F, cr.vert i ∈ compAttach G cr.verts H := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    rcases (Finset.mem_filter.mp hi).2 with hap | har
    · exact ⟨p, hpH, hap⟩
    · exact ⟨r, hrH, har⟩
  have hdist2 : ∀ (hFpos : 0 < F.card) (idx : Fin F.card),
      2 ≤ cycDist L (F.orderEmbOfFin rfl idx) (F.orderEmbOfFin rfl (cycNext hFpos idx)) := by
    intro hFpos idx
    have hne : idx ≠ cycNext hFpos idx := by
      intro h; have hv := congrArg Fin.val h; dsimp [cycNext] at hv; have hi := idx.isLt
      by_cases h1 : idx.val + 1 = F.card
      · rw [h1, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    exact (prop_attachments hc hconn (by omega) cr hL hV hp_notC).2.1 _ _
      (fun h => hne ((F.orderEmbOfFin rfl).injective h))
      (hF_in_N _ (Finset.orderEmbOfFin_mem F rfl idx))
      (hF_in_N _ (Finset.orderEmbOfFin_mem F rfl _))
  -- Direct 2-edge extension helper: if ix ≠ iy, G.Adj (cr.vert ix) p, G.Adj (cr.vert iy) r → 2 + R.length ≤ cycDist L ix iy
  have hroute_pr : ∀ {ix iy : Fin L}, ix ≠ iy → G.Adj (cr.vert ix) p → G.Adj (cr.vert iy) r →
      2 + R.length ≤ cycDist L ix iy := by
    intro ix iy hxy hxp hyr
    have hx_notR : cr.vert ix ∉ R.support := fun h =>
      hR_out _ h (Finset.mem_image_of_mem _ (Finset.mem_univ ix))
    have hy_notR : cr.vert iy ∉ R.support := fun h =>
      hR_out _ h (Finset.mem_image_of_mem _ (Finset.mem_univ iy))
    let W1 : G.Walk (cr.vert ix) r := .cons hxp R
    have hW1_path : W1.IsPath := SimpleGraph.Walk.IsPath.cons hR_path hx_notR
    have hy_notW1 : cr.vert iy ∉ W1.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨fun h => hxy (cr.vert.injective h.symm), hy_notR⟩
    let W : G.Walk (cr.vert ix) (cr.vert iy) := W1.concat hyr.symm
    have hW_path : W.IsPath := isPath_concat_of_notMem hW1_path hyr.symm hy_notW1
    have hW_ext : ∀ w ∈ W.support, w ∈ cr.verts → w = cr.vert ix ∨ w = cr.vert iy := by
      intro w hw hwC
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with h1 | rfl
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
        rcases h1 with rfl | h2
        · exact Or.inl rfl
        · exact (hR_out w h2 hwC).elim
      · exact Or.inr rfl
    have hle := prop_basica hc cr hL hV hxy W hW_path hW_ext
    simp only [W, W1, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons] at hle
    omega
  have hroute_rp : ∀ {ix iy : Fin L}, ix ≠ iy → G.Adj (cr.vert ix) r → G.Adj (cr.vert iy) p →
      2 + R.length ≤ cycDist L ix iy := by
    intro ix iy hxy hxr hyp
    have hRrev_out : ∀ w ∈ R.reverse.support, w ∉ cr.verts := fun w hw => by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw; exact hR_out w hw
    have hx_notR : cr.vert ix ∉ R.reverse.support := fun h =>
      hRrev_out _ h (Finset.mem_image_of_mem _ (Finset.mem_univ ix))
    have hy_notR : cr.vert iy ∉ R.reverse.support := fun h =>
      hRrev_out _ h (Finset.mem_image_of_mem _ (Finset.mem_univ iy))
    let W1 : G.Walk (cr.vert ix) p := .cons hxr R.reverse
    have hW1_path : W1.IsPath := SimpleGraph.Walk.IsPath.cons hR_path.reverse hx_notR
    have hy_notW1 : cr.vert iy ∉ W1.support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨fun h => hxy (cr.vert.injective h.symm), hy_notR⟩
    let W : G.Walk (cr.vert ix) (cr.vert iy) := W1.concat hyp.symm
    have hW_path : W.IsPath := isPath_concat_of_notMem hW1_path hyp.symm hy_notW1
    have hW_ext : ∀ w ∈ W.support, w ∈ cr.verts → w = cr.vert ix ∨ w = cr.vert iy := by
      intro w hw hwC
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      rcases hw with h1 | rfl
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h1
        rcases h1 with rfl | h2
        · exact Or.inl rfl
        · exact (hRrev_out w h2 hwC).elim
      · exact Or.inr rfl
    have hle := prop_basica hc cr hL hV hxy W hW_path hW_ext
    simp only [W, W1, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse] at hle
    omega
  have hdistJ : ∀ (hFpos : 0 < F.card) (idx : Fin F.card),
      (F.orderEmbOfFin rfl idx ∈ J ∨ F.orderEmbOfFin rfl (cycNext hFpos idx) ∈ J) →
      2 + R.length ≤ cycDist L (F.orderEmbOfFin rfl idx) (F.orderEmbOfFin rfl (cycNext hFpos idx)) := by
    intro hFpos idx hJ
    have hne : idx ≠ cycNext hFpos idx := by
      intro h; have hv := congrArg Fin.val h; dsimp [cycNext] at hv; have hi := idx.isLt
      by_cases h1 : idx.val + 1 = F.card
      · rw [h1, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hxy : F.orderEmbOfFin rfl idx ≠ F.orderEmbOfFin rfl (cycNext hFpos idx) :=
      fun h => hne ((F.orderEmbOfFin rfl).injective h)
    have hixF := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl idx)).2
    have hiyF := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl (cycNext hFpos idx))).2
    rcases hJ with hxJ | hyJ
    · rcases (Finset.mem_filter.mp hxJ).2 with ⟨hxp, hxr⟩
      rcases hiyF with hyp | hyr
      · exact hroute_rp hxy hxr hyp
      · exact hroute_pr hxy hxp hyr
    · rcases (Finset.mem_filter.mp hyJ).2 with ⟨hyp, hyr⟩
      rcases hixF with hxp | hxr
      · exact hroute_pr hxy hxp hyr
      · exact hroute_rp hxy hxr hyp
  refine ⟨hF_ge, hFJ_sum, hdist2, hdistJ, ?_⟩
  intro hFpos
  let ord := F.orderEmbOfFin rfl
  let T : Finset (Fin F.card) := Finset.univ.filter fun idx => ord idx ∈ J ∨ ord (cycNext hFpos idx) ∈ J
  have hterm : ∀ idx : Fin F.card,
      2 + (if ord idx ∈ J ∨ ord (cycNext hFpos idx) ∈ J then R.length else 0) ≤
        cycDist L (ord idx) (ord (cycNext hFpos idx)) := by
    intro idx
    by_cases h : ord idx ∈ J ∨ ord (cycNext hFpos idx) ∈ J
    · rw [if_pos h]; exact hdistJ hFpos idx h
    · rw [if_neg h, add_zero]; exact hdist2 hFpos idx
  have hsum := cyclic_segLen_sum F hF2
  dsimp only at hsum
  have hle := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hterm idx
  rw [Finset.sum_add_distrib] at hle
  have h1 : (∑ _idx : Fin F.card, 2) = 2 * F.card := by simp [mul_comm]
  have h2 : (∑ idx : Fin F.card, if ord idx ∈ J ∨ ord (cycNext hFpos idx) ∈ J then R.length else 0) =
      R.length * T.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, h2] at hle
  have hsum' : (∑ idx : Fin F.card, cycDist L (ord idx) (ord (cycNext hFpos idx))) = L := hsum
  rw [hsum'] at hle
  change 4 * (k - 1) + R.length * T.card ≤ 2 * J.card + L
  omega

/-- Structure of a connected `P_4`-free exterior component containing a 3-vertex path `p - q - r`. -/
private lemma p3_no_p4_star_or_triangle {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {p q r : Fin n} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpC : p ∉ C) (hqC : q ∉ C) (hrC : r ∉ C)
    (h1 : G.Adj p q) (h2 : G.Adj q r) (hno4 : ¬ HasExtPath G C 4) :
    let H := extComp G C p
    ((∀ z ∈ H, z ≠ q → G.Adj q z) ∧
     (∀ z1 ∈ H, ∀ z2 ∈ H, z1 ≠ q → z2 ≠ q → ¬ G.Adj z1 z2)) ∨
    (G.Adj p r ∧ H = {p, q, r}) := by
  intro H
  have hpH : p ∈ H := mem_extComp_self hpC
  have hqH : q ∈ H := extComp_adj_closed hpH hqC h1
  have hrH : r ∈ H := extComp_adj_closed hqH hrC h2
  have hH_notC : ∀ z ∈ H, z ∉ C := fun z hz => (Finset.mem_filter.mp hz).2.1
  by_cases hadj_pr : G.Adj p r
  · right
    refine ⟨hadj_pr, ?_⟩
    apply Finset.Subset.antisymm
    · intro z hz
      by_contra hz_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
      obtain ⟨s, hs_path, hs_H⟩ := extComp_path_between hz hpH
      let T : Finset (Fin n) := {p, q, r}
      obtain ⟨w, hwT, pre, hpre_path, hpre_sub, _, hpre_only⟩ :=
        walk_prefix_to_mem s T ⟨p, s.end_mem_support, by simp [T]⟩
      have hpre_pos : 1 ≤ pre.length := walk_pos_of_ne pre (fun h => by
        subst h; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
        rcases hwT with rfl | rfl | rfl <;> tauto)
      obtain ⟨y, pre', hyw, hpre_eq⟩ := walk_unsnoc_of_pos pre hpre_pos
      have hy_sup : y ∈ pre.support := by
        rw [hpre_eq, SimpleGraph.Walk.support_concat, List.mem_append]; exact Or.inl pre'.end_mem_support
      have hyH : y ∈ H := hs_H y (hpre_sub y hy_sup)
      have hyC : y ∉ C := hH_notC y hyH
      have hy_notT : y ∉ T := by
        intro hyT
        have hyw_eq := hpre_only y hy_sup hyT
        exact G.ne_of_adj hyw hyw_eq
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hy_notT
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
      rcases hwT with rfl | rfl | rfl
      · exact hno4 (mkP4 hy_notT.1 hy_notT.2.1 hy_notT.2.2 hpq hpr hqr hyC hpC hqC hrC hyw h1 h2)
      · exact hno4 (mkP4 hy_notT.2.1 hy_notT.2.2 hy_notT.1 hqr hpq.symm hpr.symm hyC hqC hrC hpC hyw h2 hadj_pr.symm)
      · exact hno4 (mkP4 hy_notT.2.2 hy_notT.2.1 hy_notT.1 hqr.symm hpr.symm hpq.symm hyC hrC hqC hpC hyw h2.symm h1.symm)
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hpH
      · exact hqH
      · exact hrH
  · left
    -- No z ∈ H \ {q} is adjacent to p or r
    have hno_p : ∀ z ∈ H, z ≠ q → ¬ G.Adj p z := by
      intro z hz hzq hpz
      have hzp : z ≠ p := (G.ne_of_adj hpz).symm
      have hzr : z ≠ r := fun h => hadj_pr (h ▸ hpz)
      exact hno4 (mkP4 hzp hzq hzr hpq hpr hqr (hH_notC z hz) hpC hqC hrC hpz.symm h1 h2)
    have hno_r : ∀ z ∈ H, z ≠ q → ¬ G.Adj r z := by
      intro z hz hzq hrz
      have hzr : z ≠ r := (G.ne_of_adj hrz).symm
      have hzp : z ≠ p := fun h => hadj_pr (h ▸ hrz.symm)
      exact hno4 (mkP4 hpq hpr hzp.symm hqr hzq.symm hzr.symm hpC hqC hrC (hH_notC z hz) h1 h2 hrz)
    have hstar : ∀ z ∈ H, z ≠ q → G.Adj q z := by
      intro z hz hzq
      by_contra hnot_adj
      obtain ⟨s, hs_path, hs_H⟩ := extComp_path_between hqH hz
      have hs_pos : 1 ≤ s.length := walk_pos_of_ne s hzq.symm
      obtain ⟨x, hqx, s1, hs_eq⟩ := walk_uncons_of_pos s hs_pos
      have hxH : x ∈ H := hs_H x (by rw [hs_eq, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ s1.start_mem_support)
      have hxC : x ∉ C := hH_notC x hxH
      have hqx_ne : q ≠ x := G.ne_of_adj hqx
      have hx_ne_z : x ≠ z := fun h => hnot_adj (h ▸ hqx)
      have hs1_pos : 1 ≤ s1.length := walk_pos_of_ne s1 hx_ne_z
      obtain ⟨y, hxy, s2, hs1_eq⟩ := walk_uncons_of_pos s1 hs1_pos
      have hyH : y ∈ H := hs_H y (by
        rw [hs_eq, hs1_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ s2.start_mem_support))
      have hyC : y ∉ C := hH_notC y hyH
      have hxy_ne : x ≠ y := G.ne_of_adj hxy
      have hqy_ne : q ≠ y := by
        intro h; subst h
        rw [hs_eq, hs1_eq] at hs_path
        exact (List.nodup_cons.mp hs_path.support_nodup).1
          (by rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr s2.start_mem_support)
      by_cases hxp : x = p
      · exact hno_p y hyH hqy_ne.symm (hxp ▸ hxy)
      · by_cases hxr : x = r
        · exact hno_r y hyH hqy_ne.symm (hxr ▸ hxy)
        · by_cases hyp : y = p
          · exact hno_p x hxH hqx_ne.symm (hyp ▸ hxy.symm)
          · by_cases hyr : y = r
            · exact hno_r x hxH hqx_ne.symm (hyr ▸ hxy.symm)
            · exact hno4 (mkP4 hpq (Ne.symm hxp) (Ne.symm hyp) hqx_ne hqy_ne hxy_ne hpC hqC hxC hyC h1 hqx hxy)
    refine ⟨hstar, ?_⟩
    intro z1 hz1 z2 hz2 hz1q hz2q h12
    have h12_ne : z1 ≠ z2 := G.ne_of_adj h12
    by_cases hp12 : p ≠ z1 ∧ p ≠ z2
    · exact hno4 (mkP4 hpq hp12.1 hp12.2 hz1q.symm hz2q.symm h12_ne hpC hqC (hH_notC z1 hz1) (hH_notC z2 hz2)
        h1 (hstar z1 hz1 hz1q) h12)
    · have hr12 : r ≠ z1 ∧ r ≠ z2 := by
        constructor
        · intro h; subst h
          rcases not_and_or.mp hp12 with hp1 | hp2
          · exact hpr (not_not.mp hp1)
          · exact hadj_pr ((not_not.mp hp2) ▸ h12.symm)
        · intro h; subst h
          rcases not_and_or.mp hp12 with hp1 | hp2
          · exact hadj_pr ((not_not.mp hp1) ▸ h12)
          · exact hpr (not_not.mp hp2)
      exact hno4 (mkP4 hqr.symm hr12.1 hr12.2 hz1q.symm hz2q.symm h12_ne hrC hqC (hH_notC z1 hz1) (hH_notC z2 hz2)
        h2.symm (hstar z1 hz1 hz1q) h12)

/-- Helper: Lemma 8 Subcase A (neither `G - C` nor `G - D` contains a `P_3`). -/
private lemma lem_nop4_subA {n k L : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {c : G.Walk u u} {d : G.Walk v v}
    (hc : IsLongestCycle G c) (hd : IsLongestCycle G d)
    (hconn : IsKConnected G k) (hk3 : 3 ≤ k)
    (crC : CycleRep G L) (hLC : L = c.length) (hVC : crC.verts = c.support.toFinset)
    (crD : CycleRep G L) (hLD : L = d.length) (hVD : crD.verts = d.support.toFinset)
    (hLn : L < n)
    (hX2 : 2 ≤ (crC.verts ∩ crD.verts).card)
    (hnoC3 : ¬ HasExtPath G crC.verts 3) (hnoD3 : ¬ HasExtPath G crD.verts 3) :
    k ≤ (crC.verts ∩ crD.verts).card := by
  have hdeg : ∀ w : Fin n, k ≤ G.degree w := degree_ge_of_isKConnected hconn
  have hx0_ex : ∃ x0 : Fin n, x0 ∉ crC.verts := by
    by_contra hall; push Not at hall
    have hu : (Finset.univ : Finset (Fin n)) ⊆ crC.verts := fun w _ => hall w
    have hle := Finset.card_le_card hu
    rw [Finset.card_univ, Fintype.card_fin, crC.card_verts] at hle
    omega
  obtain ⟨x0, hx0⟩ := hx0_ex
  have h2k : 2 * k ≤ L := (prop_attachments hc hconn (by omega) crC hLC hVC hx0).2.2
  have h3x : L ≤ 3 * (crC.verts ∩ crD.verts).card :=
    cycle_len_le_of_no_HasExtPath crD crC.verts 3 (by omega) hX2 hnoC3
  have hLpos : 0 < L := by have := crD.pos; omega
  by_cases hedge : ∃ i : Fin L, crD.vert i ∉ crC.verts ∧
      crD.vert ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ ∉ crC.verts
  · obtain ⟨iD, hpC, hrC⟩ := hedge
    let iD1 : Fin L := ⟨(iD.val + 1) % L, Nat.mod_lt _ hLpos⟩
    let p : Fin n := crD.vert iD
    let r : Fin n := crD.vert iD1
    have hpr : G.Adj p r := crD.adj iD
    have hpr_ne : p ≠ r := G.ne_of_adj hpr
    have hiD_ne : iD ≠ iD1 := fun h => hpr_ne (congrArg crD.vert h)
    -- Every neighbor of p outside C must be r (else P_3 in G - C)
    have hp_out : (G.neighborFinset p \ crC.verts) ⊆ {r} := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwp, hwC⟩
      have hadj := (G.mem_neighborFinset p w).mp hwp
      by_contra hwr
      rw [Finset.mem_singleton] at hwr
      exact hnoC3 (mkP3 (G.ne_of_adj hadj.symm) hwr hpr_ne hwC hpC hrC hadj.symm hpr)
    have hr_out : (G.neighborFinset r \ crC.verts) ⊆ {p} := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwr, hwC⟩
      have hadj := (G.mem_neighborFinset r w).mp hwr
      by_contra hwp
      rw [Finset.mem_singleton] at hwp
      exact hnoC3 (mkP3 hpr_ne (Ne.symm hwp) (G.ne_of_adj hadj) hpC hrC hwC hpr hadj)
    have hp_degC : k - 1 ≤ (G.neighborFinset p ∩ crC.verts).card := by
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset p) crC.verts
      have h2 := Finset.card_le_card hp_out
      rw [Finset.card_singleton] at h2
      have h3 : k ≤ (G.neighborFinset p).card := hdeg p
      omega
    have hr_degC : k - 1 ≤ (G.neighborFinset r ∩ crC.verts).card := by
      have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset r) crC.verts
      have h2 := Finset.card_le_card hr_out
      rw [Finset.card_singleton] at h2
      have h3 : k ≤ (G.neighborFinset r).card := hdeg r
      omega
    -- Component H := extComp G crC.verts p equals {p, r}
    let H := extComp G crC.verts p
    have hH_eq : H = {p, r} := by
      apply Finset.Subset.antisymm
      · intro z hz
        obtain ⟨_, s, hs⟩ := (Finset.mem_filter.mp hz).2
        have hstep : ∀ {a b : Fin n} (q : G.Walk a b), (∀ w ∈ q.support, w ∉ crC.verts) →
            a ∈ ({p, r} : Finset (Fin n)) → b ∈ ({p, r} : Finset (Fin n)) := by
          intro a b q hq ha
          induction q with
          | nil => exact ha
          | @cons x y _ hxy q1 ih =>
            apply ih (fun w hw => hq w (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hw))
            have hyC : y ∉ crC.verts := hq y (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ q1.start_mem_support)
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
            rcases ha with rfl | rfl
            · right
              have := hp_out (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset p y).mpr hxy, hyC⟩)
              exact Finset.mem_singleton.mp this
            · left
              have := hr_out (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset r y).mpr hxy, hyC⟩)
              exact Finset.mem_singleton.mp this
        exact hstep s hs (by simp)
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_extComp_self hpC
        · exact extComp_adj_closed (mem_extComp_self hpC) hrC hpr
    let R : G.Walk p r := .cons hpr .nil
    have hR_path : R.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hpr_ne])
    have hR_out : ∀ w ∈ R.support, w ∉ crC.verts := fun w hw => by
      simp [R] at hw; rcases hw with rfl | rfl; exact hpC; exact hrC
    have hprop7 := prop_leaf_ends hc hconn hk3 crC hLC hVC R hR_path (by simp [R]) hR_out hp_degC hr_degC
    let F : Finset (Fin L) := Finset.univ.filter fun i => G.Adj (crC.vert i) p ∨ G.Adj (crC.vert i) r
    let J : Finset (Fin L) := Finset.univ.filter fun i => G.Adj (crC.vert i) p ∧ G.Adj (crC.vert i) r
    -- F.image crC.vert = compAttach G crC.verts H, so k ≤ F.card!
    have hF_k : k ≤ F.card := by
      have himg : F.image crC.vert = compAttach G crC.verts H := by
        ext w
        simp only [F, compAttach, CycleRep.verts, hH_eq, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, rfl⟩
          refine ⟨⟨i, rfl⟩, ?_⟩
          rcases hi with h1 | h2
          · exact ⟨p, Or.inl rfl, h1⟩
          · exact ⟨r, Or.inr rfl, h2⟩
        · rintro ⟨⟨i, rfl⟩, y, rfl | rfl, hadj⟩
          · exact ⟨i, Or.inl hadj, rfl⟩
          · exact ⟨i, Or.inr hadj, rfl⟩
      have hkN := (prop_attachments hc hconn (by omega) crC hLC hVC hpC).1
      rw [← himg, Finset.card_image_of_injective _ crC.vert.injective] at hkN
      exact hkN
    have hF2 : 2 ≤ F.card := by omega
    have hFpos : 0 < F.card := by omega
    -- Every ix ∈ J satisfies crC.vert ix ∈ crD.verts!
    have hJ_in_D : ∀ ix ∈ J, crC.vert ix ∈ crD.verts := by
      intro ix hixJ
      by_contra hnotD
      rcases (Finset.mem_filter.mp hixJ).2 with ⟨hxp, hxr⟩
      let u0 := crC.vert ix
      have hpu0 : p ≠ crC.vert ix := G.ne_of_adj hxp.symm
      have hu0r : crC.vert ix ≠ r := G.ne_of_adj hxr
      let W : G.Walk p r := .cons hxp.symm (.cons hxr .nil)
      have hW_path : W.IsPath :=
        SimpleGraph.Walk.IsPath.cons
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
            intro hm; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hm; exact hu0r hm))
          (by
            intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.mem_nil_iff, or_false] at hm; rcases hm with h | h; exact hpu0 h; exact hpr_ne h)
      have hW_ext : ∀ w ∈ W.support, w ∈ crD.verts → w = p ∨ w = r := by
        intro w hw hwD
        dsimp only [W] at hw
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.mem_nil_iff, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hnotD hwD).elim
        · exact Or.inr rfl
      have hle := prop_basica hd crD hLD hVD hiD_ne W hW_path hW_ext
      have hdist1 : cycDist L iD iD1 = 1 := by
        unfold cycDist
        dsimp [iD1]
        have hiD := iD.isLt
        by_cases hlast : iD.val + 1 = L
        · have hmod : (iD.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
          rw [hmod, zero_add]
          have hsub : L - iD.val = 1 := by omega
          rw [hsub, Nat.mod_eq_of_lt (by have := crD.pos; omega)]
        · have hmod : (iD.val + 1) % L = iD.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have hsub : iD.val + 1 + L - iD.val = 1 + L := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := crD.pos; omega)]
      simp only [W, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
      omega
    have hineq : 4 * (k - 1) + 1 *
        (Finset.univ.filter fun idx : Fin F.card =>
          F.orderEmbOfFin rfl idx ∈ J ∨ F.orderEmbOfFin rfl (cycNext hFpos idx) ∈ J).card ≤
        2 * J.card + L := by
      have h0 := hprop7.2.2.2.2 hFpos
      simpa [R, F, J] using h0
    rw [one_mul] at hineq
    by_cases hJe : J = ∅
    · rw [hJe, Finset.card_empty] at hineq
      omega
    · by_cases hJF : J = F
      · have hsub : F.image crC.vert ⊆ crC.verts ∩ crD.verts := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hJ_in_D i (hJF.symm ▸ hi)⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ crC.vert.injective] at hle
        omega
      · -- ∅ ≠ J ≠ F
        let ord := F.orderEmbOfFin rfl
        have hJ_sub_F : J ⊆ F := fun i hi => by
          rcases (Finset.mem_filter.mp hi).2 with ⟨h1, _⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl h1⟩
        have hexJ : ∃ idx : Fin F.card, ord idx ∈ J := by
          obtain ⟨x, hxJ⟩ := Finset.nonempty_iff_ne_empty.mpr hJe
          have hxF : x ∈ F := hJ_sub_F hxJ
          have himg : Finset.univ.image ord = F := by
            apply Finset.eq_of_subset_of_card_le
            · intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.orderEmbOfFin_mem F rfl j
            · rw [Finset.card_image_of_injective _ ord.injective, Finset.card_univ, Fintype.card_fin]
          obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp (himg.symm ▸ hxF)
          exact ⟨idx, hidx ▸ hxJ⟩
        have hexNotJ : ∃ idx : Fin F.card, ord idx ∉ J := by
          by_contra hall; push Not at hall
          apply hJF
          apply Finset.Subset.antisymm hJ_sub_F
          intro x hxF
          have himg : Finset.univ.image ord = F := by
            apply Finset.eq_of_subset_of_card_le
            · intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.orderEmbOfFin_mem F rfl j
            · rw [Finset.card_image_of_injective _ ord.injective, Finset.card_univ, Fintype.card_fin]
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hxF)
          exact hall idx
        have hbc := cyclic_block_count hF2 (fun idx : Fin F.card => ord idx ∈ J)
        dsimp only at hbc
        let B : Finset (Fin F.card) := Finset.univ.filter fun idx => ord idx ∈ J ∧ ord (cycNext hFpos idx) ∉ J
        have hB_pos : 1 ≤ B.card := by
          obtain ⟨idx0, h0⟩ := cyclic_transition_exists hFpos (fun idx : Fin F.card => ord idx ∈ J) hexJ hexNotJ
          exact Finset.card_pos.mpr ⟨idx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
        have hJ_ord_card : (Finset.univ.filter fun idx : Fin F.card => ord idx ∈ J).card = J.card := by
          have himg : (Finset.univ.filter fun idx : Fin F.card => ord idx ∈ J).image ord = J := by
            ext x
            constructor
            · intro hx
              obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hx
              exact (Finset.mem_filter.mp hidx).2
            · intro hxJ
              have hxF : x ∈ F := hJ_sub_F hxJ
              have himgF : Finset.univ.image ord = F := by
                apply Finset.eq_of_subset_of_card_le
                · intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.orderEmbOfFin_mem F rfl j
                · rw [Finset.card_image_of_injective _ ord.injective, Finset.card_univ, Fintype.card_fin]
              obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp (himgF.symm ▸ hxF)
              exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx ▸ hxJ⟩, hidx⟩
          conv_rhs => rw [← himg]
          rw [Finset.card_image_of_injective _ ord.injective]
        -- For every idx ∈ B, cycSegSet F hF2 idx contains a vertex x with crC.vert x ∈ crD.verts and x ∉ J
        have hpick_ex : ∀ idx ∈ B, ∃ x ∈ cycSegSet F hF2 idx, crC.vert x ∈ crD.verts ∧ x ∉ J := by
          intro idx hidxB
          rcases (Finset.mem_filter.mp hidxB).2 with ⟨hinJ, hnextNotJ⟩
          have hlen3 : 3 ≤ cycDist L (ord idx) (ord (cycNext hFpos idx)) := by
            have := hprop7.2.2.2.1 hFpos idx (Or.inl hinJ)
            simp only [R, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
            exact this
          have hlen_lt : cycDist L (ord idx) (ord (cycNext hFpos idx)) < L := cycDist_lt _ _
          have hexD : ∃ x ∈ cycSegSet F hF2 idx, crC.vert x ∈ crD.verts := by
            by_contra hnone; push Not at hnone
            apply hnoD3
            refine ⟨cycSegVert crC (ord idx) 3 (by omega), fun j => ?_,
              fun j => cycSegVert_adj crC (ord idx) 3 (by omega) j⟩
            have hj_seg : (⟨((ord idx).val + (j.val + 1)) % L, Nat.mod_lt _ hLpos⟩ : Fin L) ∈ cycSegSet F hF2 idx := by
              unfold cycSegSet
              refine Finset.mem_image.mpr ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, rfl⟩
              change j.val + 1 ≤ cycDist L (ord idx) (ord (cycNext hFpos idx))
              have := j.isLt; omega
            exact hnone _ hj_seg
          obtain ⟨x, hx_seg, hxD⟩ := hexD
          refine ⟨x, hx_seg, hxD, fun hxJ => ?_⟩
          have hxF : x ∈ F := hJ_sub_F hxJ
          have hx_end := (cycSegSet_mem_F_iff F hF2 idx x hx_seg).mp hxF
          exact hnextNotJ (hx_end ▸ hxJ)
        choose f hf_seg hf_D hf_notJ using hpick_ex
        let extr : Finset (Fin n) := B.attach.image fun b => crC.vert (f b.1 b.2)
        have hextr_card : extr.card = B.card := by
          have hinj : Function.Injective (fun b : {idx // idx ∈ B} => crC.vert (f b.1 b.2)) := by
            intro b1 b2 heq
            have hxeq := crC.vert.injective heq
            apply Subtype.ext
            by_contra hne
            exact Finset.disjoint_left.mp (cycSegSet_disjoint F hF2 hne) (hf_seg b1.1 b1.2) (hxeq ▸ hf_seg b2.1 b2.2)
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
        have hdisj_Je : Disjoint (J.image crC.vert) extr := by
          rw [Finset.disjoint_left]
          intro w hwJ hwE
          obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hwJ
          obtain ⟨b, _, hbeq⟩ := Finset.mem_image.mp hwE
          exact hf_notJ b.1 b.2 (crC.vert.injective hbeq ▸ hiJ)
        have hsub_X : (J.image crC.vert) ∪ extr ⊆ crC.verts ∩ crD.verts := by
          intro w hw
          rcases Finset.mem_union.mp hw with hwJ | hwE
          · obtain ⟨i, hiJ, rfl⟩ := Finset.mem_image.mp hwJ
            exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hJ_in_D i hiJ⟩
          · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hwE
            exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hf_D b.1 b.2⟩
        have hx_ge : J.card + B.card ≤ (crC.verts ∩ crD.verts).card := by
          have h1 := Finset.card_le_card hsub_X
          rw [Finset.card_union_of_disjoint hdisj_Je, Finset.card_image_of_injective _ crC.vert.injective, hextr_card] at h1
          exact h1
        rw [hJ_ord_card] at hbc
        have hbc' : (Finset.univ.filter fun idx : Fin F.card =>
            F.orderEmbOfFin rfl idx ∈ J ∨ F.orderEmbOfFin rfl (cycNext hFpos idx) ∈ J).card = J.card + B.card := hbc
        omega
  · -- No edge of D has both ends outside C, so every X_D-segment on D has length ≤ 2!
    push Not at hedge
    let XD : Finset (Fin L) := Finset.univ.filter fun i => crD.vert i ∈ crC.verts
    have hXD_img : XD.image crD.vert = crC.verts ∩ crD.verts := by
      ext w
      simp only [XD, CycleRep.verts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
      · rintro ⟨hwC, i, rfl⟩; exact ⟨i, hwC, rfl⟩
    have hXD_card : XD.card = (crC.verts ∩ crD.verts).card := by
      rw [← hXD_img, Finset.card_image_of_injective _ crD.vert.injective]
    have hXD2 : 2 ≤ XD.card := by omega
    have hXDpos : 0 < XD.card := by omega
    let ord := XD.orderEmbOfFin rfl
    have hseg2 : ∀ idx : Fin XD.card, cycDist L (ord idx) (ord (cycNext hXDpos idx)) ≤ 2 := by
      intro idx
      by_contra hgt
      dsimp only [ord] at hgt
      have h1 : (⟨((ord idx).val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) ∉ XD :=
        cycSegSet_internal_notMem_F XD hXD2 idx 1 (by omega) (by omega)
      have h2 : (⟨((ord idx).val + 2) % L, Nat.mod_lt _ hLpos⟩ : Fin L) ∉ XD :=
        cycSegSet_internal_notMem_F XD hXD2 idx 2 (by omega) (by omega)
      let i1 : Fin L := ⟨((ord idx).val + 1) % L, Nat.mod_lt _ hLpos⟩
      have hi1_notC : crD.vert i1 ∉ crC.verts := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hi2_eq : (⟨(i1.val + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) =
          ⟨((ord idx).val + 2) % L, Nat.mod_lt _ hLpos⟩ := by
        apply Fin.ext; dsimp [i1]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hi2_notC : crD.vert ⟨(i1.val + 1) % L, Nat.mod_lt _ hLpos⟩ ∉ crC.verts := by
        rw [hi2_eq]; exact fun h => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact hi2_notC (hedge i1 hi1_notC)
    have hsum := cyclic_segLen_sum XD hXD2
    dsimp only at hsum
    have hle := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hseg2 idx
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    dsimp only [ord] at hle
    rw [hsum, hXD_card] at hle
    omega

/-- Helper: Lemma 8 Subcase B (`G - C` has a `P_3`, neither `G - C` nor `G - D` has a `P_4`). -/
private lemma lem_nop4_subB {n k L : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {c : G.Walk u u} {d : G.Walk v v}
    (hc : IsLongestCycle G c) (_hd : IsLongestCycle G d)
    (hconn : IsKConnected G k) (hk3 : 3 ≤ k)
    (crC : CycleRep G L) (hLC : L = c.length) (hVC : crC.verts = c.support.toFinset)
    (crD : CycleRep G L) (_hLD : L = d.length) (_hVD : crD.verts = d.support.toFinset)
    (hX2 : 2 ≤ (crC.verts ∩ crD.verts).card)
    (hP3C : HasExtPath G crC.verts 3)
    (hnoC4 : ¬ HasExtPath G crC.verts 4) :
    k ≤ (crC.verts ∩ crD.verts).card := by
  have hdeg : ∀ w : Fin n, k ≤ G.degree w := degree_ge_of_isKConnected hconn
  have h4x : L ≤ 4 * (crC.verts ∩ crD.verts).card :=
    cycle_len_le_of_no_HasExtPath crD crC.verts 4 (by omega) hX2 hnoC4
  obtain ⟨v3, hv3C, hv3Adj⟩ := hP3C
  let p := v3 0
  let q := v3 1
  let r := v3 2
  have hpq : p ≠ q := fun h => by have := v3.injective h; omega
  have hpr : p ≠ r := fun h => by have := v3.injective h; omega
  have hqr : q ≠ r := fun h => by have := v3.injective h; omega
  have hpC : p ∉ crC.verts := hv3C 0
  have hqC : q ∉ crC.verts := hv3C 1
  have hrC : r ∉ crC.verts := hv3C 2
  have h1 : G.Adj p q := hv3Adj 0
  have h2 : G.Adj q r := hv3Adj 1
  let H := extComp G crC.verts p
  have hpH : p ∈ H := mem_extComp_self hpC
  have hqH : q ∈ H := extComp_adj_closed hpH hqC h1
  have hrH : r ∈ H := extComp_adj_closed hqH hrC h2
  have hH_notC : ∀ z ∈ H, z ∉ crC.verts := fun z hz => (Finset.mem_filter.mp hz).2.1
  have hLpos : 0 < L := by have := crC.pos; omega
  rcases p3_no_p4_star_or_triangle hpq hpr hqr hpC hqC hrC h1 h2 hnoC4 with ⟨hstar, hind⟩ | ⟨hadj_pr, hH_tri⟩
  · -- Subcase B1: H is a star centered at q
    have hp_out : G.neighborFinset p \ crC.verts ⊆ {q} := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwp, hwC⟩
      have hadj := (G.mem_neighborFinset p w).mp hwp
      have hwH : w ∈ H := extComp_adj_closed hpH hwC hadj
      rw [Finset.mem_singleton]
      by_contra hwq
      exact hind p hpH w hwH hpq hwq hadj
    have hr_out : G.neighborFinset r \ crC.verts ⊆ {q} := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwr, hwC⟩
      have hadj := (G.mem_neighborFinset r w).mp hwr
      have hwH : w ∈ H := extComp_adj_closed hrH hwC hadj
      rw [Finset.mem_singleton]
      by_contra hwq
      exact hind r hrH w hwH hqr.symm hwq hadj
    have hp_degC : k - 1 ≤ (G.neighborFinset p ∩ crC.verts).card := by
      have h1' := Finset.card_sdiff_add_card_inter (G.neighborFinset p) crC.verts
      have h2' := Finset.card_le_card hp_out
      rw [Finset.card_singleton] at h2'
      have h3' : k ≤ (G.neighborFinset p).card := hdeg p
      omega
    have hr_degC : k - 1 ≤ (G.neighborFinset r ∩ crC.verts).card := by
      have h1' := Finset.card_sdiff_add_card_inter (G.neighborFinset r) crC.verts
      have h2' := Finset.card_le_card hr_out
      rw [Finset.card_singleton] at h2'
      have h3' : k ≤ (G.neighborFinset r).card := hdeg r
      omega
    let R : G.Walk p r := .cons h1 (.cons h2 .nil)
    have hR_path : R.IsPath :=
      SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hqr]))
        (by simp [hpq, hpr])
    have hR_out : ∀ w ∈ R.support, w ∉ crC.verts := fun w hw => by
      simp [R] at hw; rcases hw with rfl | rfl | rfl; exact hpC; exact hqC; exact hrC
    have hprop7 := prop_leaf_ends hc hconn hk3 crC hLC hVC R hR_path (by simp [R]) hR_out hp_degC hr_degC
    let F : Finset (Fin L) := Finset.univ.filter fun i => G.Adj (crC.vert i) p ∨ G.Adj (crC.vert i) r
    let J : Finset (Fin L) := Finset.univ.filter fun i => G.Adj (crC.vert i) p ∧ G.Adj (crC.vert i) r
    have hF_ge : k - 1 ≤ F.card := hprop7.1
    have hFJ_sum : 2 * (k - 1) ≤ F.card + J.card := hprop7.2.1
    have hF2 : 2 ≤ F.card := by omega
    have hFpos : 0 < F.card := by omega
    let ord := F.orderEmbOfFin rfl
    have hineq : 4 * (k - 1) + 2 *
        (Finset.univ.filter fun idx : Fin F.card => ord idx ∈ J ∨ ord (cycNext hFpos idx) ∈ J).card ≤
        2 * J.card + L := by
      have h0 := hprop7.2.2.2.2 hFpos
      simpa [R, F, J, ord] using h0
    have hbc := cyclic_block_count hF2 (fun idx : Fin F.card => ord idx ∈ J)
    dsimp only at hbc
    have hJ_sub_F : J ⊆ F := fun i hi => by
      rcases (Finset.mem_filter.mp hi).2 with ⟨ha, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl ha⟩
    have himgF : Finset.univ.image ord = F := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.orderEmbOfFin_mem F rfl j
      · rw [Finset.card_image_of_injective _ ord.injective, Finset.card_univ, Fintype.card_fin]
    have hJ_ord_card : (Finset.univ.filter fun idx : Fin F.card => ord idx ∈ J).card = J.card := by
      have himg : (Finset.univ.filter fun idx : Fin F.card => ord idx ∈ J).image ord = J := by
        ext x
        constructor
        · intro hx
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hidx).2
        · intro hxJ
          obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp (himgF.symm ▸ hJ_sub_F hxJ)
          exact Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx ▸ hxJ⟩, hidx⟩
      conv_rhs => rw [← himg]
      rw [Finset.card_image_of_injective _ ord.injective]
    rw [hJ_ord_card] at hbc
    let hcnt := (Finset.univ.filter fun idx : Fin F.card => ord idx ∈ J ∧ ord (cycNext hFpos idx) ∉ J).card
    have hbc' : (Finset.univ.filter fun idx : Fin F.card => ord idx ∈ J ∨ ord (cycNext hFpos idx) ∈ J).card =
        J.card + hcnt := hbc
    by_cases hh_pos : 1 ≤ hcnt
    · omega
    · -- hcnt = 0; suppose x < k, then x = k - 1 and L = 4 * (k - 1)
      by_contra hlt_k
      have hL_eq : L = 4 * (k - 1) := by omega
      by_cases hJe : J = ∅
      · -- J = ∅: Fp and Fr are nonempty & disjoint, so there is an F-segment from Fp to Fr of len ≥ 4!
        have hex_p : ∃ idx : Fin F.card, G.Adj (crC.vert (ord idx)) p := by
          have hne : (G.neighborFinset p ∩ crC.verts).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨w, hw⟩ := hne
          rcases Finset.mem_inter.mp hw with ⟨hwp, hwC⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
          have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ((G.mem_neighborFinset p _).mp hwp).symm⟩
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp (himgF.symm ▸ hiF)
          exact ⟨idx, ((G.mem_neighborFinset p _).mp hwp).symm⟩
        have hex_notp : ∃ idx : Fin F.card, ¬ G.Adj (crC.vert (ord idx)) p := by
          have hne : (G.neighborFinset r ∩ crC.verts).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨w, hw⟩ := hne
          rcases Finset.mem_inter.mp hw with ⟨hwr, hwC⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
          have hadj_r : G.Adj (crC.vert i) r := ((G.mem_neighborFinset r _).mp hwr).symm
          have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hadj_r⟩
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp (himgF.symm ▸ hiF)
          refine ⟨idx, fun hadj_p => ?_⟩
          have : ord idx ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_p, hadj_r⟩
          rw [hJe] at this; exact Finset.notMem_empty _ this
        obtain ⟨idx0, h0p, h0notp⟩ := cyclic_transition_exists hFpos
          (fun idx : Fin F.card => G.Adj (crC.vert (ord idx)) p) hex_p hex_notp
        have h0r : G.Adj (crC.vert (ord (cycNext hFpos idx0))) r := by
          have hFnext := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl (cycNext hFpos idx0))).2
          exact hFnext.resolve_left h0notp
        have hidx0_ne : ord idx0 ≠ ord (cycNext hFpos idx0) := by
          intro h
          have h1' := ord.injective h
          have hv := congrArg Fin.val h1'; dsimp [cycNext] at hv; have hi := idx0.isLt
          by_cases hl : idx0.val + 1 = F.card
          · rw [hl, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
        -- Direct path ord idx0 - p - q - r - ord (cycNext idx0) of length 4
        have hlen4_0 : 4 ≤ cycDist L (ord idx0) (ord (cycNext hFpos idx0)) := by
          let W1 : G.Walk (crC.vert (ord idx0)) r := .cons h0p R
          have hx_notR : crC.vert (ord idx0) ∉ R.support := fun h =>
            hR_out _ h (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hy_notR : crC.vert (ord (cycNext hFpos idx0)) ∉ R.support := fun h =>
            hR_out _ h (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hW1_path : W1.IsPath := SimpleGraph.Walk.IsPath.cons hR_path hx_notR
          have hy_notW1 : crC.vert (ord (cycNext hFpos idx0)) ∉ W1.support := by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
            exact ⟨fun h => hidx0_ne (crC.vert.injective h.symm), hy_notR⟩
          let W : G.Walk (crC.vert (ord idx0)) (crC.vert (ord (cycNext hFpos idx0))) := W1.concat h0r.symm
          have hW_path : W.IsPath := isPath_concat_of_notMem hW1_path h0r.symm hy_notW1
          have hW_ext : ∀ w ∈ W.support, w ∈ crC.verts →
              w = crC.vert (ord idx0) ∨ w = crC.vert (ord (cycNext hFpos idx0)) := by
            intro w hw hwC
            rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
            rcases hw with ha | rfl
            · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
              rcases ha with rfl | hb
              · exact Or.inl rfl
              · exact (hR_out w hb hwC).elim
            · exact Or.inr rfl
          have hle := prop_basica hc crC hLC hVC hidx0_ne W hW_path hW_ext
          simp only [W, W1, R, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_nil] at hle
          omega
        have hterm : ∀ idx : Fin F.card,
            2 + (if idx = idx0 then 2 else 0) ≤ cycDist L (ord idx) (ord (cycNext hFpos idx)) := by
          intro idx
          by_cases h : idx = idx0
          · rw [if_pos h, h]; exact hlen4_0
          · rw [if_neg h, add_zero]; exact hprop7.2.2.1 hFpos idx
        have hsum := cyclic_segLen_sum F hF2
        dsimp only at hsum
        have hle := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hterm idx
        rw [Finset.sum_add_distrib] at hle
        have h1' : (∑ _idx : Fin F.card, 2) = 2 * F.card := by simp [mul_comm]
        have h2' : (∑ idx : Fin F.card, if idx = idx0 then 2 else 0) = 2 := by simp
        dsimp only [ord] at hle
        rw [h1', h2', hsum] at hle
        rw [hJe, Finset.card_empty] at hFJ_sum
        omega
      · -- J.Nonempty and hcnt = 0 → J = F → F.card = k - 1 and every F-segment has length 4!
        have hJF : J = F := by
          by_contra hne_JF
          have hexJ : ∃ idx : Fin F.card, ord idx ∈ J := by
            obtain ⟨x, hxJ⟩ := Finset.nonempty_iff_ne_empty.mpr hJe
            obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp (himgF.symm ▸ hJ_sub_F hxJ)
            exact ⟨idx, hidx ▸ hxJ⟩
          have hexNotJ : ∃ idx : Fin F.card, ord idx ∉ J := by
            by_contra hall; push Not at hall
            apply hne_JF
            apply Finset.Subset.antisymm hJ_sub_F
            intro x hxF
            obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp (himgF.symm ▸ hxF)
            exact hall idx
          obtain ⟨idx0, h0⟩ := cyclic_transition_exists hFpos (fun idx : Fin F.card => ord idx ∈ J) hexJ hexNotJ
          have : 1 ≤ hcnt := Finset.card_pos.mpr ⟨idx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
          omega
        have hall4 : ∀ idx : Fin F.card, 4 ≤ cycDist L (ord idx) (ord (cycNext hFpos idx)) := by
          intro idx
          have hinJ : ord idx ∈ J := hJF.symm ▸ Finset.orderEmbOfFin_mem F rfl idx
          have := hprop7.2.2.2.1 hFpos idx (Or.inl hinJ)
          simp only [R, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at this
          exact this
        have hsum := cyclic_segLen_sum F hF2
        dsimp only at hsum
        have hF_eq : F.card = k - 1 := by
          have hle := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hall4 idx
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
          dsimp only [ord] at hle
          rw [hsum] at hle
          omega
        have hall4_eq : ∀ idx : Fin F.card, cycDist L (ord idx) (ord (cycNext hFpos idx)) = 4 := by
          intro idx
          by_contra hne4
          have hge5 : 5 ≤ cycDist L (ord idx) (ord (cycNext hFpos idx)) := by have := hall4 idx; omega
          have hle : ∑ i : Fin F.card, (4 + if i = idx then 1 else 0) ≤
              ∑ i : Fin F.card, cycDist L (ord i) (ord (cycNext hFpos i)) :=
            Finset.sum_le_sum fun i _ => by
              by_cases h : i = idx
              · rw [if_pos h, h]; exact hge5
              · rw [if_neg h, add_zero]; exact hall4 i
          rw [Finset.sum_add_distrib] at hle
          have h1' : (∑ _i : Fin F.card, 4) = 4 * F.card := by simp [mul_comm]
          have h2' : (∑ i : Fin F.card, if i = idx then 1 else 0) = 1 := by simp
          dsimp only [ord] at hle
          rw [h1', h2', hsum] at hle
          omega
        -- Prop 4 gives k ≤ |N_C(H)|, so ∃ w ∈ N_C(H) \ F.image crC.vert!
        have hN_k : k ≤ (compAttach G crC.verts H).card :=
          (prop_attachments hc hconn (by omega) crC hLC hVC hpC).1
        have hF_sub_N : F.image crC.vert ⊆ compAttach G crC.verts H := by
          intro w hw
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
          rcases (Finset.mem_filter.mp hi).2 with ha | hb
          · exact ⟨p, hpH, ha⟩
          · exact ⟨r, hrH, hb⟩
        have hex_w : ∃ w ∈ compAttach G crC.verts H, w ∉ F.image crC.vert := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (show compAttach G crC.verts H ⊆ F.image crC.vert from hall)
          rw [Finset.card_image_of_injective _ crC.vert.injective] at hle
          omega
        obtain ⟨w, hwN, hw_notF⟩ := hex_w
        obtain ⟨iw, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hwN).1
        have hiw_notF : iw ∉ F := fun h => hw_notF (Finset.mem_image_of_mem _ h)
        obtain ⟨idx, hiw_seg⟩ := cycSegSet_biUnion_univ F hF2 iw
        unfold cycSegSet at hiw_seg
        obtain ⟨t0, ht0_mem, ht0_eq⟩ := Finset.mem_image.mp hiw_seg
        rw [Finset.mem_Icc] at ht0_mem
        change 1 ≤ t0 ∧ t0 ≤ cycDist L (ord idx) (ord (cycNext hFpos idx)) at ht0_mem
        rw [hall4_eq idx] at ht0_mem
        have ht0_lt4 : t0 < 4 := by
          by_contra hge4
          have ht0_4 : t0 = 4 := by omega
          have heq_end : iw = ord (cycNext hFpos idx) := by
            rw [← ht0_eq]
            apply Fin.ext
            dsimp
            rw [ht0_4, ← hall4_eq idx]
            exact cycDist_add_mod (ord idx) (ord (cycNext hFpos idx))
          exact hiw_notF (heq_end ▸ Finset.orderEmbOfFin_mem F rfl _)
        have h4ltL : 4 < L := by
          have := hall4_eq idx
          have hlt := cycDist_lt (ord idx) (ord (cycNext hFpos idx))
          omega
        have hdist_left : cycDist L (ord idx) iw = t0 := by
          unfold cycDist
          rw [← ht0_eq]
          dsimp
          have hmod : (((ord idx).val + t0) % L + L - (ord idx).val) % L = t0 := by
            by_cases hwrap : (ord idx).val + t0 < L
            · rw [Nat.mod_eq_of_lt hwrap]
              have : (ord idx).val + t0 + L - (ord idx).val = t0 + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hsub : ((ord idx).val + t0) % L = (ord idx).val + t0 - L := by
                have h1' : (ord idx).val + t0 = ((ord idx).val + t0 - L) + L := by omega
                conv_lhs => rw [h1']
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := (ord idx).isLt; omega)]
              rw [hsub]
              have h2' : (ord idx).val + t0 - L + L - (ord idx).val = t0 := by have := (ord idx).isLt; omega
              rw [h2', Nat.mod_eq_of_lt (by omega)]
          exact hmod
        have hdist_right : cycDist L iw (ord (cycNext hFpos idx)) = 4 - t0 := by
          have hadd : (iw.val + (4 - t0)) % L = (ord (cycNext hFpos idx)).val := by
            rw [← ht0_eq]; dsimp
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
              show t0 + (4 - t0) = 4 by omega, ← hall4_eq idx]
            exact cycDist_add_mod (ord idx) (ord (cycNext hFpos idx))
          unfold cycDist
          rw [← hadd]
          by_cases hwrap : iw.val + (4 - t0) < L
          · rw [Nat.mod_eq_of_lt hwrap]
            have : iw.val + (4 - t0) + L - iw.val = (4 - t0) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hsub : (iw.val + (4 - t0)) % L = iw.val + (4 - t0) - L := by
              have h1' : iw.val + (4 - t0) = (iw.val + (4 - t0) - L) + L := by omega
              conv_lhs => rw [h1']
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := iw.isLt; omega)]
            rw [hsub]
            have h2' : iw.val + (4 - t0) - L + L - iw.val = 4 - t0 := by have := iw.isLt; omega
            rw [h2', Nat.mod_eq_of_lt (by omega)]
        have hiw_ne_l : ord idx ≠ iw := fun h => hiw_notF (h ▸ Finset.orderEmbOfFin_mem F rfl idx)
        have hiw_ne_r : iw ≠ ord (cycNext hFpos idx) := fun h => hiw_notF (h.symm ▸ Finset.orderEmbOfFin_mem F rfl _)
        have hidx_J : ord idx ∈ J := by rw [hJF]; exact Finset.orderEmbOfFin_mem F rfl idx
        have hnext_J : ord (cycNext hFpos idx) ∈ J := by rw [hJF]; exact Finset.orderEmbOfFin_mem F rfl (cycNext hFpos idx)
        have hidx_p : G.Adj (crC.vert (ord idx)) p := (Finset.mem_filter.mp hidx_J).2.1
        have hnext_r : G.Adj (crC.vert (ord (cycNext hFpos idx))) r := (Finset.mem_filter.mp hnext_J).2.2
        obtain ⟨z, hzH, hiw_z⟩ := (Finset.mem_filter.mp hwN).2
        have hzC : z ∉ crC.verts := hH_notC z hzH
        have hzp : z ≠ p := fun h => hiw_notF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (h ▸ hiw_z)⟩)
        have hzr : z ≠ r := fun h => hiw_notF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (h ▸ hiw_z)⟩)
        have hge3_l : 3 ≤ cycDist L (ord idx) iw := by
          by_cases hzq : z = q
          · have hiw_q : G.Adj (crC.vert iw) q := hzq ▸ hiw_z
            let W : G.Walk (crC.vert (ord idx)) (crC.vert iw) := .cons hidx_p (.cons h1 (.cons hiw_q.symm .nil))
            have hW_path : W.IsPath := by
              refine SimpleGraph.Walk.IsPath.cons
                (SimpleGraph.Walk.IsPath.cons
                  (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
                    intro hm; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hm
                    exact G.ne_of_adj hiw_q.symm hm))
                  (by
                    intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                      List.mem_nil_iff, or_false] at hm
                    rcases hm with h' | h'
                    · exact hpq h'
                    · exact hpC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))))
                (by
                  intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                    List.mem_nil_iff, or_false] at hm
                  rcases hm with h' | h' | h'
                  · exact G.ne_of_adj hidx_p h'
                  · exact hqC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
                  · exact hiw_ne_l (crC.vert.injective h'))
            have hW_ext : ∀ y ∈ W.support, y ∈ crC.verts → y = crC.vert (ord idx) ∨ y = crC.vert iw := by
              intro y hy hyC
              dsimp only [W] at hy
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact (hpC hyC).elim
              · exact (hqC hyC).elim
              · exact Or.inr rfl
            have hle := prop_basica hc crC hLC hVC hiw_ne_l W hW_path hW_ext
            simp only [W, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
            omega
          · have hqz : G.Adj q z := hstar z hzH hzq
            let W : G.Walk (crC.vert (ord idx)) (crC.vert iw) :=
              .cons hidx_p (.cons h1 (.cons hqz (.cons hiw_z.symm .nil)))
            have hW_path : W.IsPath := by
              refine SimpleGraph.Walk.IsPath.cons
                (SimpleGraph.Walk.IsPath.cons
                  (SimpleGraph.Walk.IsPath.cons
                    (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
                      intro hm; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hm
                      exact G.ne_of_adj hiw_z.symm hm))
                    (by
                      intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                        List.mem_nil_iff, or_false] at hm
                      rcases hm with h' | h'
                      · exact G.ne_of_adj hqz h'
                      · exact hqC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))))
                  (by
                    intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                      List.mem_nil_iff, or_false] at hm
                    rcases hm with h' | h' | h'
                    · exact hpq h'
                    · exact hzp.symm h'
                    · exact hpC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))))
                (by
                  intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                    List.mem_nil_iff, or_false] at hm
                  rcases hm with h' | h' | h' | h'
                  · exact G.ne_of_adj hidx_p h'
                  · exact hqC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
                  · exact hzC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
                  · exact hiw_ne_l (crC.vert.injective h'))
            have hW_ext : ∀ y ∈ W.support, y ∈ crC.verts → y = crC.vert (ord idx) ∨ y = crC.vert iw := by
              intro y hy hyC
              dsimp only [W] at hy
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact (hpC hyC).elim
              · exact (hqC hyC).elim
              · exact (hzC hyC).elim
              · exact Or.inr rfl
            have hle := prop_basica hc crC hLC hVC hiw_ne_l W hW_path hW_ext
            simp only [W, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
            omega
        have hge3_r : 3 ≤ cycDist L iw (ord (cycNext hFpos idx)) := by
          by_cases hzq : z = q
          · have hiw_q : G.Adj (crC.vert iw) q := hzq ▸ hiw_z
            let W : G.Walk (crC.vert iw) (crC.vert (ord (cycNext hFpos idx))) :=
              .cons hiw_q (.cons h2 (.cons hnext_r.symm .nil))
            have hW_path : W.IsPath := by
              refine SimpleGraph.Walk.IsPath.cons
                (SimpleGraph.Walk.IsPath.cons
                  (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
                    intro hm; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hm
                    exact G.ne_of_adj hnext_r.symm hm))
                  (by
                    intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                      List.mem_nil_iff, or_false] at hm
                    rcases hm with h' | h'
                    · exact hqr h'
                    · exact hqC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))))
                (by
                  intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                    List.mem_nil_iff, or_false] at hm
                  rcases hm with h' | h' | h'
                  · exact G.ne_of_adj hiw_q h'
                  · exact hrC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
                  · exact hiw_ne_r (crC.vert.injective h'))
            have hW_ext : ∀ y ∈ W.support, y ∈ crC.verts → y = crC.vert iw ∨ y = crC.vert (ord (cycNext hFpos idx)) := by
              intro y hy hyC
              dsimp only [W] at hy
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact (hqC hyC).elim
              · exact (hrC hyC).elim
              · exact Or.inr rfl
            have hle := prop_basica hc crC hLC hVC hiw_ne_r W hW_path hW_ext
            simp only [W, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
            omega
          · have hqz : G.Adj q z := hstar z hzH hzq
            let W : G.Walk (crC.vert iw) (crC.vert (ord (cycNext hFpos idx))) :=
              .cons hiw_z (.cons hqz.symm (.cons h2 (.cons hnext_r.symm .nil)))
            have hW_path : W.IsPath := by
              refine SimpleGraph.Walk.IsPath.cons
                (SimpleGraph.Walk.IsPath.cons
                  (SimpleGraph.Walk.IsPath.cons
                    (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
                      intro hm; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hm
                      exact G.ne_of_adj hnext_r.symm hm))
                    (by
                      intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                        List.mem_nil_iff, or_false] at hm
                      rcases hm with h' | h'
                      · exact hqr h'
                      · exact hqC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))))
                  (by
                    intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                      List.mem_nil_iff, or_false] at hm
                    rcases hm with h' | h' | h'
                    · exact hzq h'
                    · exact hzr h'
                    · exact hzC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))))
                (by
                  intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                    List.mem_nil_iff, or_false] at hm
                  rcases hm with h' | h' | h' | h'
                  · exact G.ne_of_adj hiw_z h'
                  · exact hqC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
                  · exact hrC (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
                  · exact hiw_ne_r (crC.vert.injective h'))
            have hW_ext : ∀ y ∈ W.support, y ∈ crC.verts → y = crC.vert iw ∨ y = crC.vert (ord (cycNext hFpos idx)) := by
              intro y hy hyC
              dsimp only [W] at hy
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
              rcases hy with rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact (hzC hyC).elim
              · exact (hqC hyC).elim
              · exact (hrC hyC).elim
              · exact Or.inr rfl
            have hle := prop_basica hc crC hLC hVC hiw_ne_r W hW_path hW_ext
            simp only [W, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
            omega
        omega
  · -- Subcase B2: H is a triangle {p, q, r}
    let tri : Fin 3 → Fin n := fun j => if j.val = 0 then p else if j.val = 1 then q else r
    have htri_inj : Function.Injective tri := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp [tri] at h ⊢
      all_goals first | exact (hpq h).elim | exact (hpr h).elim | exact (hpq h.symm).elim |
        exact (hqr h).elim | exact (hpr h.symm).elim | exact (hqr h.symm).elim
    have htri_notC : ∀ j : Fin 3, tri j ∉ crC.verts := by
      intro j; fin_cases j <;> simp [tri, hpC, hqC, hrC]
    have htri_inH : ∀ j : Fin 3, tri j ∈ H := by
      intro j; fin_cases j <;> simp [tri, hpH, hqH, hrH]
    have htri_adj : ∀ a b : Fin 3, a ≠ b → G.Adj (tri a) (tri b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [tri] at hab ⊢
      · exact h1
      · exact hadj_pr
      · exact h1.symm
      · exact h2
      · exact hadj_pr.symm
      · exact h2.symm
    let N := compAttach G crC.verts H
    let F : Finset (Fin L) := Finset.univ.filter fun i => crC.vert i ∈ N
    have hF_img : F.image crC.vert = N := by
      ext w; simp only [F, N, compAttach, CycleRep.verts, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · rintro ⟨⟨i, rfl⟩, hy⟩; exact ⟨i, ⟨⟨i, rfl⟩, hy⟩, rfl⟩
    have hF_card : F.card = N.card := by
      rw [← hF_img, Finset.card_image_of_injective _ crC.vert.injective]
    have hN_k : k ≤ N.card := (prop_attachments hc hconn (by omega) crC hLC hVC hpC).1
    have hFk : k ≤ F.card := by omega
    have hF2 : 2 ≤ F.card := by omega
    have hFpos : 0 < F.card := by omega
    let ord := F.orderEmbOfFin rfl
    have himgF : Finset.univ.image ord = F := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.orderEmbOfFin_mem F rfl j
      · rw [Finset.card_image_of_injective _ ord.injective, Finset.card_univ, Fintype.card_fin]
    let S : Fin L → Finset (Fin 3) := fun i => Finset.univ.filter fun j => G.Adj (crC.vert i) (tri j)
    have hH_tri' : H = {p, q, r} := hH_tri
    have hS_ne : ∀ i ∈ F, (S i).Nonempty := by
      intro i hi
      obtain ⟨y, hyH, hiy⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
      rw [hH_tri'] at hyH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyH
      rcases hyH with rfl | rfl | rfl
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy⟩⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy⟩⟩
      · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy⟩⟩
    -- Degree of each tri j into F is at least k - 2
    have hdeg_tri : ∀ j : Fin 3, k - 2 ≤ (Finset.univ.filter fun idx : Fin F.card => j ∈ S (ord idx)).card := by
      intro j
      have hout : G.neighborFinset (tri j) \ crC.verts ⊆ H.erase (tri j) := by
        intro w hw
        rcases Finset.mem_sdiff.mp hw with ⟨hwj, hwC⟩
        have hadj := (G.mem_neighborFinset (tri j) w).mp hwj
        refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, ?_⟩
        -- Since tri j ∈ H and w ∉ crC.verts and G.Adj (tri j) w, w ∈ H!
        exact extComp_adj_closed (htri_inH j) hwC hadj
      have hH_card : H.card = 3 := by
        rw [hH_tri', Finset.card_insert_of_notMem (by simp [hpq, hpr]),
          Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
      have hout_le : (G.neighborFinset (tri j) \ crC.verts).card ≤ 2 := by
        have h1' := Finset.card_le_card hout
        rw [Finset.card_erase_of_mem (htri_inH j), hH_card] at h1'
        exact h1'
      have hC_ge : k - 2 ≤ (G.neighborFinset (tri j) ∩ crC.verts).card := by
        have h1' := Finset.card_sdiff_add_card_inter (G.neighborFinset (tri j)) crC.verts
        have h2' : k ≤ (G.neighborFinset (tri j)).card := hdeg (tri j)
        omega
      have himg_j : (Finset.univ.filter fun idx : Fin F.card => j ∈ S (ord idx)).image (fun idx => crC.vert (ord idx)) =
          G.neighborFinset (tri j) ∩ crC.verts := by
        ext w
        simp only [S, CycleRep.verts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter, G.mem_neighborFinset]
        constructor
        · rintro ⟨idx, hadj, rfl⟩; exact ⟨hadj.symm, ord idx, rfl⟩
        · rintro ⟨hadj, i, rfl⟩
          have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), tri j, htri_inH j, hadj.symm⟩⟩
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp (himgF.symm ▸ hiF)
          exact ⟨idx, hadj.symm, rfl⟩
      have hinj_j : Function.Injective (fun idx : Fin F.card => crC.vert (ord idx)) :=
        crC.vert.injective.comp ord.injective
      rw [← himg_j, Finset.card_image_of_injective _ hinj_j] at hC_ge
      exact hC_ge
    let I : ℕ := ∑ idx : Fin F.card, (S (ord idx)).card
    have hI_ge : 3 * (k - 2) ≤ I := by
      have hdouble : I = ∑ j : Fin 3, (Finset.univ.filter fun idx : Fin F.card => j ∈ S (ord idx)).card := by
        dsimp only [I]
        have h1' : ∀ idx : Fin F.card, (S (ord idx)).card = ∑ j : Fin 3, if j ∈ S (ord idx) then 1 else 0 :=
          fun idx => by simp
        simp_rw [h1']
        rw [Finset.sum_comm]
        congr 1; ext j
        simp [Finset.sum_boole]
      rw [hdouble]
      have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hdeg_tri j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    let M : Fin 3 → Finset (Fin F.card) := fun c0 => Finset.univ.filter fun idx => S (ord idx) = {c0}
    let T : Fin 3 → Finset (Fin F.card) := fun c0 =>
      Finset.univ.filter fun idx => S (ord idx) = {c0} ∧ S (ord (cycNext hFpos idx)) = {c0}
    let Mono : Finset (Fin F.card) := Finset.univ.filter fun idx => (S (ord idx)).card = 1
    let MonoSeg : Finset (Fin F.card) := Finset.univ.filter fun idx =>
      (S (ord idx)).card = 1 ∧ S (ord idx) = S (ord (cycNext hFpos idx))
    let s : ℕ := Mono.card
    let h : ℕ := MonoSeg.card
    have hM_disj : ∀ a b : Fin 3, a ≠ b → Disjoint (M a) (M b) := by
      intro a b hab
      rw [Finset.disjoint_left]
      intro idx ha hb
      have h1' := (Finset.mem_filter.mp ha).2
      have h2' := (Finset.mem_filter.mp hb).2
      exact hab (Finset.singleton_injective (h1'.symm.trans h2'))
    have hT_disj : ∀ a b : Fin 3, a ≠ b → Disjoint (T a) (T b) := by
      intro a b hab
      rw [Finset.disjoint_left]
      intro idx ha hb
      have h1' := (Finset.mem_filter.mp ha).2.1
      have h2' := (Finset.mem_filter.mp hb).2.1
      exact hab (Finset.singleton_injective (h1'.symm.trans h2'))
    have hs_sum : s = ∑ c0 : Fin 3, (M c0).card := by
      have heq : Mono = Finset.univ.biUnion M := by
        ext idx
        simp only [Mono, M, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.card_eq_one
      dsimp only [s]
      rw [heq, Finset.card_biUnion (fun a _ b _ hab => hM_disj a b hab)]
    have hh_sum : h = ∑ c0 : Fin 3, (T c0).card := by
      have heq : MonoSeg = Finset.univ.biUnion T := by
        ext idx
        simp only [MonoSeg, T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hc1, hseq⟩
          obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hc1
          exact ⟨c0, hc0, hseq.symm.trans hc0⟩
        · rintro ⟨c0, h1', h2'⟩
          exact ⟨by rw [h1', Finset.card_singleton], h1'.trans h2'.symm⟩
      dsimp only [h]
      rw [heq, Finset.card_biUnion (fun a _ b _ hab => hT_disj a b hab)]
    have hT_sub_M : ∀ c0 : Fin 3, T c0 ⊆ M c0 := fun c0 idx hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    have hT_strict : ∀ c0 : Fin 3, (M c0).Nonempty → (T c0).card + 1 ≤ (M c0).card := by
      intro c0 hne
      obtain ⟨idx1, hidx1⟩ := hne
      let c1 : Fin 3 := ⟨(c0.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hc1_ne : c1 ≠ c0 := by
        intro heq; have hv := congrArg Fin.val heq; dsimp [c1] at hv; have := c0.isLt; omega
      have hex_c1 : (Finset.univ.filter fun idx : Fin F.card => c1 ∈ S (ord idx)).Nonempty :=
        Finset.card_pos.mp (by have := hdeg_tri c1; omega)
      obtain ⟨idx2, hidx2⟩ := hex_c1
      have hidx2_not : S (ord idx2) ≠ {c0} := by
        intro heq
        have hc1_in := (Finset.mem_filter.mp hidx2).2
        rw [heq, Finset.mem_singleton] at hc1_in
        exact hc1_ne hc1_in
      obtain ⟨idx0, h0in, h0out⟩ := cyclic_transition_exists hFpos
        (fun idx : Fin F.card => S (ord idx) = {c0})
        ⟨idx1, (Finset.mem_filter.mp hidx1).2⟩ ⟨idx2, hidx2_not⟩
      have hsub : T c0 ⊆ (M c0).erase idx0 := by
        intro idx hi
        refine Finset.mem_erase.mpr ⟨fun heq => h0out (heq ▸ (Finset.mem_filter.mp hi).2.2), hT_sub_M c0 hi⟩
      have h0M : idx0 ∈ M c0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0in⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0M] at hle
      have hpos := Finset.card_pos.mpr ⟨idx0, h0M⟩
      omega
    -- Segment lengths: ≥ 2 always, ≥ 4 if idx ∉ MonoSeg
    have hseg_ge2 : ∀ idx : Fin F.card, 2 ≤ cycDist L (ord idx) (ord (cycNext hFpos idx)) := by
      intro idx
      have hne : idx ≠ cycNext hFpos idx := by
        intro heq; have hv := congrArg Fin.val heq; dsimp [cycNext] at hv; have hi := idx.isLt
        by_cases h1' : idx.val + 1 = F.card
        · rw [h1', Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      exact (prop_attachments hc hconn (by omega) crC hLC hVC hpC).2.1 _ _
        (fun heq => hne (ord.injective heq))
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl idx)).2
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem F rfl (cycNext hFpos idx))).2
    have hseg_ge4 : ∀ idx : Fin F.card, idx ∉ MonoSeg →
        4 ≤ cycDist L (ord idx) (ord (cycNext hFpos idx)) := by
      intro idx hnotM
      have hne : idx ≠ cycNext hFpos idx := by
        intro heq; have hv := congrArg Fin.val heq; dsimp [cycNext] at hv; have hi := idx.isLt
        by_cases h1' : idx.val + 1 = F.card
        · rw [h1', Nat.mod_self] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hxy : ord idx ≠ ord (cycNext hFpos idx) := fun heq => hne (ord.injective heq)
      -- Exists a ∈ S (ord idx), b ∈ S (ord (cycNext idx)) with a ≠ b!
      have hab_ex : ∃ a ∈ S (ord idx), ∃ b ∈ S (ord (cycNext hFpos idx)), a ≠ b := by
        obtain ⟨a0, ha0⟩ := hS_ne (ord idx) (Finset.orderEmbOfFin_mem F rfl idx)
        obtain ⟨b0, hb0⟩ := hS_ne (ord (cycNext hFpos idx)) (Finset.orderEmbOfFin_mem F rfl (cycNext hFpos idx))
        by_cases hab0 : a0 ≠ b0
        · exact ⟨a0, ha0, b0, hb0, hab0⟩
        · push Not at hab0
          subst hab0
          by_cases h1' : (S (ord idx)).card = 1
          · have hSa0 : S (ord idx) = {a0} := by
              obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp h1'
              have ha0' : a0 ∈ ({c0} : Finset (Fin 3)) := hc0 ▸ ha0
              rw [Finset.mem_singleton] at ha0'; subst ha0'; exact hc0
            have hne_sets : S (ord idx) ≠ S (ord (cycNext hFpos idx)) :=
              fun heq => hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', heq⟩)
            have hex_b : ∃ b ∈ S (ord (cycNext hFpos idx)), b ≠ a0 := by
              by_contra hall; push Not at hall
              apply hne_sets; rw [hSa0]
              apply Finset.Subset.antisymm
              · intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact hb0
              · intro x hx; rw [Finset.mem_singleton]; exact hall x hx
            obtain ⟨b, hb, hba⟩ := hex_b
            exact ⟨a0, ha0, b, hb, hba.symm⟩
          · have hge2 : 2 ≤ (S (ord idx)).card := by
              have hpos := Finset.card_pos.mpr ⟨a0, ha0⟩; omega
            have hex_a : ∃ a ∈ S (ord idx), a ≠ a0 := by
              have hcard_e : 0 < ((S (ord idx)).erase a0).card := by
                rw [Finset.card_erase_of_mem ha0]; omega
              obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_e
              exact ⟨a, (Finset.mem_erase.mp ha).2, (Finset.mem_erase.mp ha).1⟩
            obtain ⟨a, ha, haa0⟩ := hex_a
            exact ⟨a, ha, a0, hb0, haa0⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hab_ex
      have hthird_ex : ∃ c3 : Fin 3, c3 ≠ a ∧ c3 ≠ b := by
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact (hab rfl).elim
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact (hab rfl).elim
      obtain ⟨c3, hc3a, hc3b⟩ := hthird_ex
      have hxa : G.Adj (crC.vert (ord idx)) (tri a) := (Finset.mem_filter.mp ha).2
      have hyb : G.Adj (crC.vert (ord (cycNext hFpos idx))) (tri b) := (Finset.mem_filter.mp hb).2
      have hac3 : G.Adj (tri a) (tri c3) := htri_adj a c3 hc3a.symm
      have hc3b : G.Adj (tri c3) (tri b) := htri_adj c3 b hc3b
      let W : G.Walk (crC.vert (ord idx)) (crC.vert (ord (cycNext hFpos idx))) :=
        .cons hxa (.cons hac3 (.cons hc3b (.cons hyb.symm .nil)))
      have hW_path : W.IsPath := by
        refine SimpleGraph.Walk.IsPath.cons
          (SimpleGraph.Walk.IsPath.cons
            (SimpleGraph.Walk.IsPath.cons
              (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
                intro hm; simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hm
                exact G.ne_of_adj hyb.symm hm))
              (by
                intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                  List.mem_nil_iff, or_false] at hm
                rcases hm with h' | h'
                · exact G.ne_of_adj hc3b h'
                · exact htri_notC c3 (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            (by
              intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
                List.mem_nil_iff, or_false] at hm
              rcases hm with h' | h' | h'
              · exact G.ne_of_adj hac3 h'
              · exact hab (htri_inj h')
              · exact htri_notC a (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))))
          (by
            intro hm; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
              List.mem_nil_iff, or_false] at hm
            rcases hm with h' | h' | h' | h'
            · exact G.ne_of_adj hxa h'
            · exact htri_notC c3 (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            · exact htri_notC b (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            · exact hxy (crC.vert.injective h'))
      have hW_ext : ∀ y ∈ W.support, y ∈ crC.verts →
          y = crC.vert (ord idx) ∨ y = crC.vert (ord (cycNext hFpos idx)) := by
        intro y hy hyC
        dsimp only [W] at hy
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (htri_notC a hyC).elim
        · exact (htri_notC c3 hyC).elim
        · exact (htri_notC b hyC).elim
        · exact Or.inr rfl
      have hle := prop_basica hc crC hLC hVC hxy W hW_path hW_ext
      simp only [W, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
      omega
    -- Sum segment lengths: 4 * F.card ≤ L + 2 * h
    have h4z_le : 4 * F.card ≤ L + 2 * h := by
      have hterm : ∀ idx : Fin F.card,
          4 ≤ cycDist L (ord idx) (ord (cycNext hFpos idx)) + (if idx ∈ MonoSeg then 2 else 0) := by
        intro idx
        by_cases hm : idx ∈ MonoSeg
        · rw [if_pos hm]; have := hseg_ge2 idx; omega
        · rw [if_neg hm, add_zero]; exact hseg_ge4 idx hm
      have hsum := cyclic_segLen_sum F hF2
      dsimp only at hsum
      have hle := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hterm idx
      rw [Finset.sum_add_distrib] at hle
      have h1' : (∑ _idx : Fin F.card, 4) = 4 * F.card := by simp [mul_comm]
      have h2' : (∑ idx : Fin F.card, if idx ∈ MonoSeg then 2 else 0) = 2 * h := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_comm]
      dsimp only [ord] at hle
      rw [h1', h2', hsum] at hle
      exact hle
    -- Incidence bound: I + 2 * s ≤ 3 * F.card
    have hI_le : I + 2 * s ≤ 3 * F.card := by
      have hterm : ∀ idx : Fin F.card,
          (S (ord idx)).card + (if idx ∈ Mono then 2 else 0) ≤ 3 := by
        intro idx
        have hle3 : (S (ord idx)).card ≤ 3 := by simpa using Finset.card_le_univ (S (ord idx))
        by_cases hm : idx ∈ Mono
        · rw [if_pos hm]; have := (Finset.mem_filter.mp hm).2; omega
        · rw [if_neg hm, add_zero]; exact hle3
      have hle := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hterm idx
      rw [Finset.sum_add_distrib] at hle
      have h1' : (∑ _idx : Fin F.card, 3) = 3 * F.card := by simp [mul_comm]
      have h2' : (∑ idx : Fin F.card, if idx ∈ Mono then 2 else 0) = 2 * s := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1', h2'] at hle
      exact hle
    by_cases hs0 : s = 0
    · have hh0 : h = 0 := by
        have hle : h ≤ s := by
          rw [hh_sum, hs_sum]
          exact Finset.sum_le_sum fun c0 _ => Finset.card_le_card (hT_sub_M c0)
        omega
      omega
    · -- s ≥ 1: count non-empty color classes among Fin 3
      let active : Finset (Fin 3) := Finset.univ.filter fun c0 => (M c0).Nonempty
      have hact_le : h + active.card ≤ s := by
        rw [hh_sum, hs_sum]
        have h1' : active.card = ∑ c0 : Fin 3, if (M c0).Nonempty then 1 else 0 := by
          simp [active, Finset.sum_boole]
        rw [h1', ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun c0 _ => ?_
        by_cases hne : (M c0).Nonempty
        · rw [if_pos hne]; exact hT_strict c0 hne
        · rw [if_neg hne, add_zero]; exact Finset.card_le_card (hT_sub_M c0)
      have hact_pos : 1 ≤ active.card := by
        by_contra h0
        have he : active = ∅ := Finset.card_eq_zero.mp (by omega)
        have hs0' : s = 0 := by
          rw [hs_sum]
          apply Finset.sum_eq_zero
          intro c0 _
          have hnot : ¬ (M c0).Nonempty := fun hne => by
            have : c0 ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
            rw [he] at this; exact Finset.notMem_empty _ this
          exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
        exact hs0 hs0'
      by_contra hlt_k
      -- Equality forced: F.card = k, s = 3, h = 2, active.card = 1!
      have hF_eq : F.card = k := by omega
      have hs_eq : s = 3 := by omega
      have hh_eq : h = 2 := by omega
      have hact_eq : active.card = 1 := by omega
      obtain ⟨c0, hc0_eq⟩ := Finset.card_eq_one.mp hact_eq
      have hMc0_card : (M c0).card = 3 := by
        have hsum_single : ∑ c1 : Fin 3, (M c1).card = (M c0).card := by
          rw [Finset.sum_eq_single c0]
          · intro c1 _ hne
            have hnot : c1 ∉ active := by rw [hc0_eq, Finset.mem_singleton]; exact hne
            have hnot_ne : ¬ (M c1).Nonempty := fun hne' =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩)
            exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot_ne)
          · intro h1'; exact (h1' (Finset.mem_univ c0)).elim
        rw [← hs_sum] at hsum_single
        omega
      let c1 : Fin 3 := ⟨(c0.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
      have hc1_ne : c1 ≠ c0 := by
        intro heq; have hv := congrArg Fin.val heq; dsimp [c1] at hv; have := c0.isLt; omega
      let Fc1 : Finset (Fin F.card) := Finset.univ.filter fun idx => c1 ∈ S (ord idx)
      have hdisj_c1 : Disjoint Fc1 (M c0) := by
        rw [Finset.disjoint_left]
        intro idx h1' h2'
        have hc1_in := (Finset.mem_filter.mp h1').2
        have hseq := (Finset.mem_filter.mp h2').2
        rw [hseq, Finset.mem_singleton] at hc1_in
        exact hc1_ne hc1_in
      have hsum_le : Fc1.card + (M c0).card ≤ F.card := by
        rw [← Finset.card_union_of_disjoint hdisj_c1]
        simpa using Finset.card_le_univ (Fc1 ∪ M c0)
      have hc1_ge := hdeg_tri c1
      dsimp only [Fc1] at hsum_le
      omega

/-- Lemma 8 (arXiv:2611.07145): if neither `G - C` nor `G - D` contains a 4-vertex path,
then `|V(C) ∩ V(D)| ≥ k`. -/
private lemma lem_nop4 {n k L : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    {c : G.Walk u u} {d : G.Walk v v}
    (hc : IsLongestCycle G c) (hd : IsLongestCycle G d)
    (hconn : IsKConnected G k) (hk3 : 3 ≤ k)
    (crC : CycleRep G L) (hLC : L = c.length) (hVC : crC.verts = c.support.toFinset)
    (crD : CycleRep G L) (hLD : L = d.length) (hVD : crD.verts = d.support.toFinset)
    (hLn : L < n)
    (hnoC4 : ¬ HasExtPath G crC.verts 4) (hnoD4 : ¬ HasExtPath G crD.verts 4) :
    k ≤ (crC.verts ∩ crD.verts).card := by
  have hX2 : 2 ≤ (crC.verts ∩ crD.verts).card := by
    rw [hVC, hVD]
    exact case_k_eq_two (isKConnected_mono (by omega) hconn) hc hd
  by_cases hP3C : HasExtPath G crC.verts 3
  · exact lem_nop4_subB hc hd hconn hk3 crC hLC hVC crD hLD hVD hX2 hP3C hnoC4
  · by_cases hP3D : HasExtPath G crD.verts 3
    · rw [Finset.inter_comm]
      have hX2' : 2 ≤ (crD.verts ∩ crC.verts).card := by rwa [Finset.inter_comm]
      exact lem_nop4_subB hd hc hconn hk3 crD hLD hVD crC hLC hVC hX2' hP3D hnoD4
    · exact lem_nop4_subA hc hd hconn hk3 crC hLC hVC crD hLD hVD hLn hX2 hP3C hP3D

end NoP4

-- Section 5: Main proof of H1 (Theorem 1 of arXiv:2611.07145)

private def CycleRep.castLen {n L1 L2 : ℕ} {G : SimpleGraph (Fin n)} (h : L1 = L2)
    (cr : CycleRep G L1) : CycleRep G L2 := h ▸ cr

private lemma CycleRep.castLen_verts {n L1 L2 : ℕ} {G : SimpleGraph (Fin n)} (h : L1 = L2)
    (cr : CycleRep G L1) : (cr.castLen h).verts = cr.verts := by
  subst h; rfl

private theorem proof_H1 : OMA.R_smith_longest_cycles_conjecture_R1_H2_R1.H1 := by
  intro n k hk9 hn G hconn _hdeg u v c d hc hd _hlen3 hlen hsparse
  obtain ⟨crC, hVC⟩ := CycleRep.ofCycle hc.1
  obtain ⟨crD0, hVD0⟩ := CycleRep.ofCycle hd.1
  let crD : CycleRep G c.length := crD0.castLen hlen.symm
  have hVD : crD.verts = d.support.toFinset := (crD0.castLen_verts hlen.symm).trans hVD0
  have hLn : c.length < n := by
    have hkn : k < n := hconn.1
    have hle : c.length ≤ n := by
      have := crC.card_verts
      have h1 : crC.verts.card ≤ n := by simpa using Finset.card_le_univ crC.verts
      omega
    omega
  by_cases hP4C : HasExtPath G crC.verts 4
  · obtain ⟨v4, hv4C, hv4Adj⟩ := hP4C
    have h5 := lem_fourfan hc hconn (by omega) crC rfl hVC v4 hv4C hv4Adj
    omega
  · by_cases hP4D : HasExtPath G crD.verts 4
    · obtain ⟨v4, hv4D, hv4Adj⟩ := hP4D
      have h5 := lem_fourfan hd hconn (by omega) crD hlen hVD v4 hv4D hv4Adj
      omega
    · rw [← hVC, ← hVD]
      exact lem_nop4 hc hd hconn (by omega) crC rfl hVC crD hlen hVD hLn hP4C hP4D

end

end OMA.P_smith_longest_cycles_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_smith_longest_cycles_conjecture_R1_H2_R1.H1 :=
  OMA.P_smith_longest_cycles_conjecture_R1_H2_R1_H1.proof_H1
