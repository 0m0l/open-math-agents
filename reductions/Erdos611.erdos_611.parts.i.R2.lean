-- Credit: @MBimrose
-- Idea source: brief note #805125 (join decomposition) and its 2026-11-30 correction.
import FormalConjectures.ErdosProblems.«611»

/-!
# Reduction `R2` for Erdős Problem 611 (i): complement connectivity (joins)

Erdős Problem 611 (i) asks: if every maximal clique of a graph `G` on `n` vertices has at least
`c n` vertices, is `τ(G) = o_c(n)` (uniformly in `n`)?

Maximal cliques of `G` are maximal independent sets of the complement `H = Gᶜ`. This file records
the **join reduction**: it suffices to prove the target for graphs whose complement is connected,
i.e. for graphs that are not a nontrivial *join*.

* `H2` (`PrimeCase`) is that remaining statement: the target with the extra hypothesis
  `¬ IsJoin G`. It is a *restricted / equivalent remaining case*, not a weaker one: it is a
  special case of the target, of the same difficulty (e.g. the clique-plus-reservoir graph has
  connected complement and is already prime, so it is an example satisfying `¬ IsJoin`).
* `H1` is the join-restricted target, proved by `join_case_of_prime`; `prime_implies_target` proves
  `PrimeCase → target`. The join case is handled inside this file: if `G` is a nontrivial join `P ⊔ Q`, then the
  maximal cliques of `G` are the unions of a maximal clique of `G[P]` with one of `G[Q]`; at least
  one part is "hollow at its own scale" (if both parts had a maximal clique smaller than `c|P|`,
  resp. `c|Q|`, their union would be a maximal clique of `G` of size `< c n`); a transversal of
  that part lifts to a transversal of `G`. Iterating the decomposition along the components of the
  complement (the vertex set strictly shrinks) either reaches a part that is not a join, where
  `H2` applies, or a part of bounded size, where the crude bound `τ ≤ n + 1 − k` is a constant.
  The `max (ε m) D` bound with a constant `D` absorbs every small-piece case, so the induction
  closes with `τ ≤ ε n` for all `n ≥ max N ⌈D/ε⌉ + 1`.
* `main` is the formal assembly `H1 → H2 → target`.

`H2` is **not** a restatement of the target: it is the target restricted to a proper, structurally
characterised class of graphs, and `H1` is proved (not assumed).
-/

open Filter

namespace OMA.R_Erdos611_erdos_611_parts_i_R2

variable {V : Type} [Fintype V] [DecidableEq V]

/- ## Joins, maximal cliques inside a vertex set, and hollowness -/

/-- `G` splits as the join of `P` and `Q` over `A`: `P, Q` are nonempty, disjoint, cover `A`, and
all `P`–`Q` edges are present. -/
private def IsJoinSplit (G : SimpleGraph V) (A P Q : Finset V) : Prop :=
  P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧ P ∪ Q = A ∧ ∀ u ∈ P, ∀ v ∈ Q, G.Adj u v

/-- `G` is a nontrivial join, i.e. the complement `Gᶜ` is disconnected. -/
private def IsJoin (G : SimpleGraph V) : Prop :=
  ∃ P Q : Finset V, IsJoinSplit G Finset.univ P Q

/-- `t` is a maximal clique of the subgraph of `G` induced on `A`. -/
private def IsMaxCliqueIn (G : SimpleGraph V) (A t : Finset V) : Prop :=
  t ⊆ A ∧ G.IsClique (t : Set V) ∧ ∀ a ∈ A, a ∉ t → ∃ c ∈ t, ¬ G.Adj a c

/-- Every maximal clique of `G[A]` has at least `c * |A|` vertices. -/
private def HollowIn (G : SimpleGraph V) (A : Finset V) (c : ℝ) : Prop :=
  ∀ t, IsMaxCliqueIn G A t → c * (A.card : ℝ) ≤ (t.card : ℝ)

/- ## Elementary maximality facts -/

lemma maximal_adj_all {G : SimpleGraph V} {s : Finset V}
    (hs : Maximal (fun t : Finset V => G.IsClique (t : Set V)) s) {a : V} (ha : a ∉ s) :
    ∃ c ∈ s, ¬ G.Adj a c := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ c ∈ s, G.Adj a c := hcon
  have hcl : G.IsClique ((insert a s : Finset V) : Set V) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
      · exact absurd rfl hxy
      · exact hall y hy'
    · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
      · exact (hall x hx').symm
      · exact hs.1 hx' hy' hxy
  exact ha (hs.2 hcl (Finset.subset_insert a s) (Finset.mem_insert_self a s))

lemma isMaxCliqueIn_adj_all {G : SimpleGraph V} {A t : Finset V} (ht : IsMaxCliqueIn G A t)
    {a : V} (ha : a ∈ A) (hat : a ∉ t) : ∃ c ∈ t, ¬ G.Adj a c := ht.2.2 a ha hat

lemma isMaxCliqueIn_nonempty {G : SimpleGraph V} {A t : Finset V} (hA : A.Nonempty)
    (ht : IsMaxCliqueIn G A t) : t.Nonempty := by
  obtain ⟨a, ha⟩ := hA
  by_contra h
  have hempty : t = ∅ := by
    by_contra hne
    exact h (Finset.nonempty_iff_ne_empty.mpr hne)
  obtain ⟨c, hc, -⟩ := ht.2.2 a ha (by rw [hempty]; exact Finset.notMem_empty a)
  rw [hempty] at hc
  exact Finset.notMem_empty c hc

lemma isMaxCliqueIn_univ_iff {G : SimpleGraph V} {s : Finset V} :
    IsMaxCliqueIn G Finset.univ s ↔ Maximal (fun t : Finset V => G.IsClique (t : Set V)) s := by
  constructor
  · rintro ⟨-, hcl, hmax⟩
    refine ⟨hcl, ?_⟩
    intro t ht hsub x hx
    by_contra hxs
    obtain ⟨c, hc, hnac⟩ := hmax x (Finset.mem_univ x) hxs
    have hxc : x ≠ c := fun h => hxs (by rw [h]; exact hc)
    exact hnac (ht hx (hsub hc) hxc)
  · rintro ⟨hcl, hmax⟩
    exact ⟨Finset.subset_univ s, hcl, fun a _ hat => maximal_adj_all ⟨hcl, hmax⟩ hat⟩

/-- Maximal-in-`A` cliques of a join `A = P ⊔ Q` restrict to maximal-in-`P` cliques. -/
lemma restrict_max_clique_in {G : SimpleGraph V} {A P Q s : Finset V} (h : IsJoinSplit G A P Q)
    (hs : IsMaxCliqueIn G A s) : IsMaxCliqueIn G P (s ∩ P) := by
  refine ⟨Finset.inter_subset_right, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hs.2.1 (Finset.mem_inter.mp (Finset.mem_coe.mp hx)).1
      (Finset.mem_inter.mp (Finset.mem_coe.mp hy)).1 hxy
  · intro a ha hat
    by_contra hcon
    push_neg at hcon
    have hamem : a ∉ s := fun has => hat (Finset.mem_inter.mpr ⟨has, ha⟩)
    have haA : a ∈ A := by
      rw [← h.2.2.2.1]
      exact Finset.mem_union.mpr (Or.inl ha)
    obtain ⟨c, hc, hnac⟩ := isMaxCliqueIn_adj_all hs haA hamem
    by_cases hcP : c ∈ P
    · exact hnac (hcon c (Finset.mem_inter.mpr ⟨hc, hcP⟩))
    · have hcQ : c ∈ Q := by
        have hmem : c ∈ P ∪ Q := by rw [h.2.2.2.1]; exact hs.1 hc
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact absurd h1 hcP
        · exact h2
      exact hnac (h.2.2.2.2 a ha c hcQ)

/-- The union of a maximal clique in `P` and one in `Q` is a maximal clique of the join. -/
lemma join_union_max {G : SimpleGraph V} {A P Q tP tQ : Finset V} (h : IsJoinSplit G A P Q)
    (hP : IsMaxCliqueIn G P tP) (hQ : IsMaxCliqueIn G Q tQ) :
    IsMaxCliqueIn G A (tP ∪ tQ) := by
  have hsub : tP ∪ tQ ⊆ A := by
    rw [← h.2.2.2.1]
    exact Finset.union_subset_union hP.1 hQ.1
  refine ⟨hsub, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxP | hxQ <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyP | hyQ
    · exact hP.2.1 hxP hyP hxy
    · exact h.2.2.2.2 x (hP.1 hxP) y (hQ.1 hyQ)
    · exact (h.2.2.2.2 y (hP.1 hyP) x (hQ.1 hxQ)).symm
    · exact hQ.2.1 hxQ hyQ hxy
  · intro a ha hanot
    by_contra hcon
    push_neg at hcon
    have ha' : a ∈ P ∪ Q := by rw [h.2.2.2.1]; exact ha
    rcases Finset.mem_union.mp ha' with haP | haQ
    · by_cases hatP : a ∈ tP
      · exact hanot (Finset.mem_union.mpr (Or.inl hatP))
      · obtain ⟨c, hc, hnac⟩ := isMaxCliqueIn_adj_all hP haP hatP
        exact hnac (hcon c (Finset.mem_union.mpr (Or.inl hc)))
    · by_cases hatQ : a ∈ tQ
      · exact hanot (Finset.mem_union.mpr (Or.inr hatQ))
      · obtain ⟨c, hc, hnac⟩ := isMaxCliqueIn_adj_all hQ haQ hatQ
        exact hnac (hcon c (Finset.mem_union.mpr (Or.inr hc)))

lemma isJoinSplit_card {G : SimpleGraph V} {A P Q : Finset V} (h : IsJoinSplit G A P Q) :
    P.card + Q.card = A.card := by
  rw [← h.2.2.2.1, Finset.card_union_of_disjoint h.2.2.1]

lemma isJoinSplit_swap {G : SimpleGraph V} {A P Q : Finset V} (h : IsJoinSplit G A P Q) :
    IsJoinSplit G A Q P :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Finset.union_comm, h.2.2.2.1],
    fun u hu v hv => (h.2.2.2.2 v hv u hu).symm⟩

lemma isJoinSplit_lt_left {G : SimpleGraph V} {A P Q : Finset V} (h : IsJoinSplit G A P Q) :
    P.card < A.card := by
  have := isJoinSplit_card h
  have hQ : 0 < Q.card := Finset.card_pos.mpr h.2.1
  omega

lemma isJoinSplit_lt_right {G : SimpleGraph V} {A P Q : Finset V} (h : IsJoinSplit G A P Q) :
    Q.card < A.card := by
  have := isJoinSplit_card h
  have hP : 0 < P.card := Finset.card_pos.mpr h.1
  omega

/-- **One part of a hollow join is hollow at its own scale.** -/
lemma exists_hollow_part {G : SimpleGraph V} {A P Q : Finset V} (h : IsJoinSplit G A P Q)
    {c : ℝ} (hA : HollowIn G A c) : HollowIn G P c ∨ HollowIn G Q c := by
  by_contra hcon
  simp only [HollowIn] at hcon
  push_neg at hcon
  obtain ⟨⟨tP, htP, hPt⟩, ⟨tQ, htQ, hQt⟩⟩ := hcon
  have hmax : IsMaxCliqueIn G A (tP ∪ tQ) := join_union_max h htP htQ
  have hge : c * (A.card : ℝ) ≤ ((tP ∪ tQ).card : ℝ) := hA _ hmax
  have hdisj : Disjoint tP tQ :=
    Finset.disjoint_left.mpr fun x hxP hxQ =>
      Finset.disjoint_left.mp h.2.2.1 (htP.1 hxP) (htQ.1 hxQ)
  have hcards : ((tP ∪ tQ).card : ℝ) = (tP.card : ℝ) + (tQ.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj]
    push_cast
    ring
  have hAcards : (A.card : ℝ) = (P.card : ℝ) + (Q.card : ℝ) := by
    rw [← isJoinSplit_card h]
    push_cast
    ring
  have hsum : (tP.card : ℝ) + (tQ.card : ℝ) < c * ((P.card : ℝ) + (Q.card : ℝ)) := by
    have := add_lt_add hPt hQt
    calc (tP.card : ℝ) + (tQ.card : ℝ) < c * (P.card : ℝ) + c * (Q.card : ℝ) := this
      _ = c * ((P.card : ℝ) + (Q.card : ℝ)) := by ring
  rw [hAcards] at hge
  rw [hcards] at hge
  linarith

/- ## Bridges to the induced graph on a vertex set -/

lemma card_image_val {A : Finset V} (t : Finset ↥(A : Set V)) :
    (t.image Subtype.val).card = t.card :=
  Finset.card_image_of_injective t Subtype.val_injective

lemma induce_isClique_iff {G : SimpleGraph V} {A : Finset V} {t : Finset ↥(A : Set V)} :
    (G.induce (A : Set V)).IsClique (t : Set ↥(A : Set V)) ↔
      G.IsClique ((t.image Subtype.val : Finset V) : Set V) := by
  constructor
  · rintro ht x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact ht hx' hy' fun h => hxy (by rw [h])
  · rintro ht x hx y hy hxy
    exact ht (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
      fun h => hxy (Subtype.ext h)

lemma induce_maximal_iff {G : SimpleGraph V} {A : Finset V} {t : Finset ↥(A : Set V)} :
    Maximal (fun u : Finset ↥(A : Set V) =>
        (G.induce (A : Set V)).IsClique (u : Set ↥(A : Set V))) t ↔
      IsMaxCliqueIn G A (t.image Subtype.val) := by
  constructor
  · rintro ⟨hcl, hmax⟩
    refine ⟨?_, induce_isClique_iff.mp hcl, ?_⟩
    · intro a ha
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      exact x.2
    · intro a ha hanot
      by_contra hcon
      push_neg at hcon
      have hins : (G.induce (A : Set V)).IsClique
          ((insert ⟨a, ha⟩ t : Finset ↥(A : Set V)) : Set ↥(A : Set V)) := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
          · exact absurd rfl hxy
          · exact hcon y.1 (Finset.mem_image.mpr ⟨y, hy', rfl⟩)
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
          · exact (hcon x.1 (Finset.mem_image.mpr ⟨x, hx', rfl⟩)).symm
          · exact hcl hx' hy' hxy
      have hsub := hmax hins (Finset.subset_insert _ t)
      have hmem := hsub (Finset.mem_insert_self _ t)
      exact hanot (Finset.mem_image.mpr ⟨⟨a, ha⟩, hmem, rfl⟩)
  · rintro ⟨-, hcl, hmax⟩
    refine ⟨induce_isClique_iff.mpr hcl, ?_⟩
    intro u hu htu x hx
    by_contra hxt
    have hxnot : x.1 ∉ t.image Subtype.val := by
      intro hmem
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
      exact hxt (Subtype.ext hyx ▸ hy)
    obtain ⟨c, hc, hnac⟩ := hmax x.1 x.2 hxnot
    obtain ⟨y, hyt, rfl⟩ := Finset.mem_image.mp hc
    have hyu : y ∈ u := htu hyt
    have hxy : x ≠ y := fun h => hxt (h ▸ hyt)
    exact hnac (hu (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hyu) hxy)

/-- The vertices of `A` that lie in `t`, viewed inside the subtype `↥A`. -/
private def inA (A t : Finset V) : Finset ↥(A : Set V) :=
  A.attach.filter fun x => x.1 ∈ t

lemma inA_image {A t : Finset V} (h : t ⊆ A) : (inA A t).image Subtype.val = t := by
  ext a
  constructor
  · intro ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hx).2
  · intro ha
    exact Finset.mem_image.mpr
      ⟨⟨a, h ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ha⟩, rfl⟩

/-- Maximality of `inA A t` in the induced graph, in terms of `G[A]`. -/
lemma inA_maximal_iff {G : SimpleGraph V} {A : Finset V} {t : Finset V} (h : t ⊆ A) :
    Maximal (fun u : Finset ↥(A : Set V) =>
        (G.induce (A : Set V)).IsClique (u : Set ↥(A : Set V))) (inA A t) ↔
      IsMaxCliqueIn G A t := by
  have hcl : ∀ u : Finset ↥(A : Set V),
      (G.induce (A : Set V)).IsClique (u : Set ↥(A : Set V)) ↔
        G.IsClique ((u.image Subtype.val : Finset V) : Set V) := fun u =>
    induce_isClique_iff
  constructor
  · rintro ⟨h1, h2⟩
    have hclq : G.IsClique (t : Set V) := by
      have := (hcl (inA A t)).mp h1
      rwa [inA_image h] at this
    refine ⟨h, hclq, ?_⟩
    intro a ha hanot
    by_contra hcon
    push_neg at hcon
    have hins : (G.induce (A : Set V)).IsClique
        ((insert ⟨a, ha⟩ (inA A t) : Finset ↥(A : Set V)) : Set ↥(A : Set V)) := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx'
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · exact absurd rfl hxy
        · exact hcon y.1 ((Finset.mem_filter.mp hy').2)
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
        · exact (hcon x.1 ((Finset.mem_filter.mp hx').2)).symm
        · exact h1 hx' hy' hxy
    have hsub := h2 hins (Finset.subset_insert _ _)
    exact hanot (Finset.mem_filter.mp (hsub (Finset.mem_insert_self _ _))).2
  · rintro ⟨-, hclq, hmax⟩
    refine ⟨(hcl (inA A t)).mpr ?_, ?_⟩
    · rwa [inA_image h]
    · intro u hu htu x hx
      have hxmem : x.1 ∈ t := by
        by_contra hxt
        obtain ⟨c, hc, hnac⟩ := hmax x.1 x.2 hxt
        have hcA : c ∈ A := h hc
        have hcin : (⟨c, hcA⟩ : ↥(A : Set V)) ∈ inA A t :=
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hc⟩
        have hcu : (⟨c, hcA⟩ : ↥(A : Set V)) ∈ u := htu hcin
        exact hnac (hu (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hcu)
          (fun hxy => hxt (by rw [hxy]; exact hc)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hxmem⟩

/-- A nontrivial join of the induced graph on `A` is a join split of `A`. -/
lemma isJoin_induce {G : SimpleGraph V} {A : Finset V} (h : IsJoin (G.induce (A : Set V))) :
    ∃ P Q : Finset V, IsJoinSplit G A P Q := by
  obtain ⟨P, Q, hPne, hQne, hdisj, hunion, hcross⟩ := h
  refine ⟨P.image Subtype.val, Q.image Subtype.val, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.Nonempty.image hPne _
  · exact Finset.Nonempty.image hQne _
  · refine Finset.disjoint_left.mpr fun a haP haQ => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp haP
    obtain ⟨q, hq, hpq⟩ := Finset.mem_image.mp haQ
    have hqp : p = q := Subtype.ext hpq.symm
    subst hqp
    exact Finset.disjoint_left.mp hdisj hp hq
  · ext a
    constructor
    · intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h1
        exact p.2
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp h2
        exact q.2
    · intro ha
      have hmem : (⟨a, ha⟩ : ↥(A : Set V)) ∈ (Finset.univ : Finset ↥(A : Set V)) :=
        Finset.mem_univ _
      rw [← hunion] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨_, h1, rfl⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_, h2, rfl⟩))
  · intro u hu v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    exact hcross p hp q hq

/- ## Lifting a transversal of the induced graph -/

/-- If every maximal clique of `G[A]` has at least two vertices, then a small clique transversal
of the induced graph on `A` gives a small set meeting every maximal clique of `G[A]`. -/
lemma induce_transversal_of_small_tau {G : SimpleGraph V} {A : Finset V} {k : ℝ}
    (hno : ∀ t, IsMaxCliqueIn G A t → t.Nonempty → 2 ≤ t.card)
    (hτ : ((G.induce (A : Set V)).cliqueTransversalNumber : ℝ) ≤ k) :
    ∃ T : Finset V, T ⊆ A ∧ (T.card : ℝ) ≤ k ∧
      ∀ t, IsMaxCliqueIn G A t → t.Nonempty → (T ∩ t).Nonempty := by
  classical
  have hne : {m : ℕ | ∃ T : Finset ↥(A : Set V),
      (G.induce (A : Set V)).IsCliqueTransversal T ∧ T.card = m}.Nonempty := by
    refine ⟨(Finset.univ : Finset ↥(A : Set V)).card, ?_⟩
    refine ⟨Finset.univ, ?_, rfl⟩
    intro s hs
    obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) hs.2)
    exact ⟨v, hv, Finset.mem_univ _⟩
  obtain ⟨T', hT', hT'card⟩ := Nat.sInf_mem hne
  refine ⟨T'.image Subtype.val, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    exact x.2
  · have h1 : (T'.image Subtype.val).card = T'.card := card_image_val T'
    have h2 : (T'.card : ℝ) = ((G.induce (A : Set V)).cliqueTransversalNumber : ℝ) := by
      exact_mod_cast hT'card
    rw [h1, h2]
    exact hτ
  · intro t ht hne'
    have hsub : t ⊆ A := ht.1
    have hmax : Maximal (fun u : Finset ↥(A : Set V) =>
        (G.induce (A : Set V)).IsClique (u : Set ↥(A : Set V))) (inA A t) :=
      (inA_maximal_iff hsub).mpr ht
    have hcard : 2 ≤ (inA A t).card := by
      have h1 : ((inA A t).image Subtype.val).card = (inA A t).card := card_image_val _
      rw [← h1, inA_image hsub]
      exact hno t ht hne'
    obtain ⟨v, hv, hvt⟩ := hT' _ ⟨hmax, hcard⟩
    exact ⟨v.1, Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨v, hvt, rfl⟩, (Finset.mem_filter.mp hv).2⟩⟩

lemma max_le_max_of_le {a b d : ℝ} (h : a ≤ b) : max a d ≤ max b d := by
  rcases le_total a d with h' | h'
  · rw [max_eq_right h']; exact le_max_right _ _
  · rw [max_eq_left h']; exact le_max_of_le_left h

/- ## The induction: removing joins -/

/-- **The join induction.** Let `G` be a graph in which every maximal clique of `G[A]` has at
least `c * |A|` vertices. Then `G[A]` has a set of at most `max (ε |A|) D` vertices meeting every
maximal clique of `G[A]`, where `D = N + 1/c + 1` is a constant. -/
lemma exists_transversal {G : SimpleGraph V} {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) {N : ℕ}
    (hN : ∀ {W : Type} [Fintype W] [DecidableEq W], N ≤ Fintype.card W → ∀ G' : SimpleGraph W,
      Erdos611.AllMaximalCliquesAtLeast G' (c * (Fintype.card W : ℝ)) → ¬ IsJoin G' →
        (G'.cliqueTransversalNumber : ℝ) ≤ ε * (Fintype.card W : ℝ))
    (A : Finset V) (hA : HollowIn G A c) :
    ∃ T : Finset V, T ⊆ A ∧ (T.card : ℝ) ≤ max (ε * (A.card : ℝ)) ((N : ℝ) + 1 / c + 1) ∧
      ∀ t, IsMaxCliqueIn G A t → t.Nonempty → (T ∩ t).Nonempty := by
  classical
  have key : ∀ m : ℕ, ∀ A : Finset V, A.card = m → HollowIn G A c →
      ∃ T : Finset V, T ⊆ A ∧
        (T.card : ℝ) ≤ max (ε * (m : ℝ)) ((N : ℝ) + 1 / c + 1) ∧
        ∀ t, IsMaxCliqueIn G A t → t.Nonempty → (T ∩ t).Nonempty := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A hAcard hhol
      by_cases hjoin : ∃ P Q : Finset V, IsJoinSplit G A P Q
      · obtain ⟨P, Q, hPQ⟩ := hjoin
        have hPA : P ⊆ A := by
          rw [← hPQ.2.2.2.1]
          exact Finset.subset_union_left
        have hQA : Q ⊆ A := by
          rw [← hPQ.2.2.2.1]
          exact Finset.subset_union_right
        have hPcard : (P.card : ℝ) ≤ (A.card : ℝ) := by
          exact_mod_cast Nat.le_of_lt (isJoinSplit_lt_left hPQ)
        have hQcard : (Q.card : ℝ) ≤ (A.card : ℝ) := by
          exact_mod_cast Nat.le_of_lt (isJoinSplit_lt_right hPQ)
        rcases exists_hollow_part hPQ hhol with hPhol | hQhol
        · obtain ⟨T, hTsub, hTcard, hThit⟩ :=
            ih P.card (by rw [← hAcard]; exact isJoinSplit_lt_left hPQ) P rfl hPhol
          refine ⟨T, Finset.Subset.trans hTsub hPA, ?_, ?_⟩
          · refine le_trans hTcard (max_le_max_of_le ?_)
            exact mul_le_mul_of_nonneg_left (hPcard.trans (le_of_eq (by rw [hAcard]))) (le_of_lt hε)
          · intro t ht hne
            have htP : IsMaxCliqueIn G P (t ∩ P) := restrict_max_clique_in hPQ ht
            obtain ⟨x, hx⟩ := hThit (t ∩ P) htP (isMaxCliqueIn_nonempty hPQ.1 htP)
            obtain ⟨hxT, hxtP⟩ := Finset.mem_inter.mp hx
            obtain ⟨hxt, -⟩ := Finset.mem_inter.mp hxtP
            exact ⟨x, Finset.mem_inter.mpr ⟨hxT, hxt⟩⟩
        · obtain ⟨T, hTsub, hTcard, hThit⟩ :=
            ih Q.card (by rw [← hAcard]; exact isJoinSplit_lt_right hPQ) Q rfl hQhol
          refine ⟨T, Finset.Subset.trans hTsub hQA, ?_, ?_⟩
          · refine le_trans hTcard (max_le_max_of_le ?_)
            exact mul_le_mul_of_nonneg_left (hQcard.trans (le_of_eq (by rw [hAcard]))) (le_of_lt hε)
          · intro t ht hne
            have htQ : IsMaxCliqueIn G Q (t ∩ Q) :=
              restrict_max_clique_in (isJoinSplit_swap hPQ) ht
            obtain ⟨x, hx⟩ := hThit (t ∩ Q) htQ (isMaxCliqueIn_nonempty hPQ.2.1 htQ)
            obtain ⟨hxT, hxtQ⟩ := Finset.mem_inter.mp hx
            obtain ⟨hxt, -⟩ := Finset.mem_inter.mp hxtQ
            exact ⟨x, Finset.mem_inter.mpr ⟨hxT, hxt⟩⟩
      · by_cases hsmall : m < N
        · refine ⟨A, Finset.Subset.refl A, ?_, ?_⟩
          · rw [hAcard]
            refine le_max_of_le_right ?_
            have h1 : (0 : ℝ) < 1 / c := by positivity
            have h2 : (m : ℝ) < (N : ℝ) := by exact_mod_cast hsmall
            linarith
          · intro t ht hne
            exact ⟨hne.choose, Finset.mem_inter.mpr ⟨ht.1 hne.choose_spec, hne.choose_spec⟩⟩
        · push_neg at hsmall
          by_cases hsingle : ∃ a ∈ A, IsMaxCliqueIn G A {a}
          · obtain ⟨a, ha, hsingleA⟩ := hsingle
            have hle : (A.card : ℝ) ≤ 1 / c := by
              have h := hhol {a} hsingleA
              rw [Finset.card_singleton] at h
              have h2 : (A.card : ℝ) * c ≤ 1 := by
                rw [mul_comm]
                simpa using h
              exact (le_div_iff₀ hc).mpr h2
            have hle' : (m : ℝ) ≤ 1 / c := by rw [← hAcard]; exact hle
            refine ⟨A, Finset.Subset.refl A, ?_, ?_⟩
            · calc (A.card : ℝ) = (m : ℝ) := by rw [hAcard]
                _ ≤ 1 / c := hle'
                _ ≤ max (ε * (m : ℝ)) ((N : ℝ) + 1 / c + 1) := by
                    refine le_max_of_le_right ?_
                    have h1 : (0 : ℝ) < 1 / c := by positivity
                    linarith
            · intro t ht hne
              exact ⟨hne.choose, Finset.mem_inter.mpr ⟨ht.1 hne.choose_spec, hne.choose_spec⟩⟩
          · push_neg at hsingle
            rcases Nat.eq_zero_or_pos m with hm0 | hmpos
            · have hAempty : A = ∅ := Finset.card_eq_zero.mp (by rw [hAcard]; exact hm0)
              refine ⟨∅, Finset.empty_subset A, ?_, ?_⟩
              · simp only [Finset.card_empty, Nat.cast_zero]
                positivity
              · intro t ht hne
                have ht' : t = ∅ := by
                  rw [hAempty] at ht
                  exact Finset.subset_empty.mp ht.1
                rw [ht'] at hne
                exact absurd hne Finset.not_nonempty_empty
            · have hno : ∀ t, IsMaxCliqueIn G A t → t.Nonempty → 2 ≤ t.card := by
                intro t ht hne
                by_contra h2
                push_neg at h2
                have h1 : 0 < t.card := Finset.card_pos.mpr hne
                have hcard1 : t.card = 1 := le_antisymm (by omega) h1
                obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard1
                have hb' : IsMaxCliqueIn G A {b} := hb ▸ ht
                exact hsingle b (hb'.1 (Finset.mem_singleton.mpr rfl)) hb'
              have hcardA : Fintype.card ↥(A : Set V) = m :=
                (Fintype.card_coe A).trans hAcard
              have hcast : ((Fintype.card ↥(A : Set V) : ℕ) : ℝ) = (A.card : ℝ) :=
                congrArg (Nat.cast · : ℕ → ℝ) (Fintype.card_coe A)
              have hhollowInd : Erdos611.AllMaximalCliquesAtLeast (G.induce (A : Set V))
                  (c * (Fintype.card ↥(A : Set V) : ℝ)) := by
                intro s hs
                obtain ⟨S, hSmax, rfl⟩ := hs
                rw [hcast]
                have hS : IsMaxCliqueIn G A (S.image Subtype.val) := induce_maximal_iff.mp hSmax
                have h := hhol _ hS
                rwa [card_image_val] at h
              have hnotjoin : ¬ IsJoin (G.induce (A : Set V)) :=
                fun hj => hjoin (isJoin_induce hj)
              have hτ := hN (by rw [hcardA]; exact hsmall) (G.induce (A : Set V))
                hhollowInd hnotjoin
              obtain ⟨T, hTsub, hTcard, hThit⟩ := induce_transversal_of_small_tau hno hτ
              refine ⟨T, hTsub, le_max_of_le_left ?_, hThit⟩
              refine le_trans hTcard ?_
              rw [hcast, hAcard]
  exact key A.card A rfl hA

/- ## The reduction hypotheses and the assembly -/

/-- The prime case: the target for graphs whose complement is connected (`¬ IsJoin`). -/
private def PrimeCase : Prop :=
  ∀ (c ε : ℝ), 0 < c → 0 < ε → ∃ N : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W],
    N ≤ Fintype.card W → ∀ G : SimpleGraph W,
      Erdos611.AllMaximalCliquesAtLeast G (c * (Fintype.card W : ℝ)) → ¬ IsJoin G →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (Fintype.card W : ℝ)


/-- **`H2` (the remaining statement).** The target for graphs whose complement is connected,
i.e. that are not nontrivial joins (`private def PrimeCase`). A *restricted / equivalent
remaining case*: a special case of the target, of the same difficulty (the
clique-plus-reservoir graph is prime). -/
def H2 : Prop := PrimeCase

/-- **`H1` (the join case).** The target restricted to graphs that *are* nontrivial joins.
A restricted case of the target (a proper subclass). Proved from `H2` in this file. -/
def H1 : Prop :=
  ∀ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    Erdos611.AllMaximalCliquesAtLeast G (c * (n : ℝ)) → IsJoin G →
      (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ)

/-- **The join step, proved.** The prime case implies the whole target: iterating the join
decomposition along the components of the complement reaches either a prime induced piece (where
the prime case applies) or a piece of size `< N`, where the `max (ε m) D` bound with the constant
`D = N + 1/c + 1` absorbs it. -/
theorem prime_implies_target : PrimeCase → type_of% @Erdos611.erdos_611.parts.i := by
  intro hp c hc ε hε
  obtain ⟨N, hN⟩ := hp c ε hc hε
  rw [eventually_atTop]
  refine ⟨max N ⌈((N : ℝ) + 1 / c + 1) / ε⌉₊, fun n hn G hG => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hDn : (N : ℝ) + 1 / c + 1 ≤ ε * (n : ℝ) := by
    have h1 : ((N : ℝ) + 1 / c + 1) / ε ≤ (⌈((N : ℝ) + 1 / c + 1) / ε⌉₊ : ℝ) :=
      Nat.le_ceil _
    rw [div_le_iff₀ hε] at h1
    have h2 : (⌈((N : ℝ) + 1 / c + 1) / ε⌉₊ : ℝ) ≤ (n : ℝ) := by
      have hle : ⌈((N : ℝ) + 1 / c + 1) / ε⌉₊ ≤ n := le_trans (le_max_right _ _) hn
      exact_mod_cast hle
    have h3 : ((N : ℝ) + 1 / c + 1) ≤ ε * (⌈((N : ℝ) + 1 / c + 1) / ε⌉₊ : ℝ) := by
      linarith
    have h4 : ε * (⌈((N : ℝ) + 1 / c + 1) / ε⌉₊ : ℝ) ≤ ε * (n : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hε)
    linarith
  have hHollow : HollowIn G (Finset.univ : Finset (Fin n)) c := by
    intro t ht
    have hmax : Maximal (fun u : Finset (Fin n) => G.IsClique (u : Set (Fin n))) t :=
      isMaxCliqueIn_univ_iff.mp ht
    have hcl : t.card ∈ G.cliqueSizes := ⟨t, hmax, rfl⟩
    have h := hG t.card hcl
    simpa using h
  obtain ⟨T, hTsub, hTcard, hThit⟩ :=
    exists_transversal (G := G) hc hε hN Finset.univ hHollow
  have htrans : G.IsCliqueTransversal T := by
    intro s hs
    have hne : s.Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) hs.2)
    obtain ⟨v, hv⟩ := hThit s (isMaxCliqueIn_univ_iff.mpr hs.1) hne
    exact ⟨v, (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩
  have hτle : G.cliqueTransversalNumber ≤ T.card := Nat.sInf_le ⟨T, htrans, rfl⟩
  have hcard : (T.card : ℝ) ≤ max (ε * (n : ℝ)) ((N : ℝ) + 1 / c + 1) := by
    have h := hTcard
    simpa using h
  have hcastτ : (G.cliqueTransversalNumber : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hτle
  rcases le_max_iff.mp hcard with h | h
  · exact le_trans hcastτ h
  · exact le_trans hcastτ (le_trans h hDn)

/-- **The join case, proved.** `H1` follows from the prime case: the join case is a sub-case of
the target, which `prime_implies_target` derives from `H2`. -/
theorem join_case_of_prime (hp : PrimeCase) : H1 := by
  intro c hc ε hε
  filter_upwards [prime_implies_target hp c hc ε hε] with n hn G hG _
  exact hn G hG

/-- `H1 → H2 → target`: a `c`-hollow graph is either a nontrivial join (`H1`, proved above) or
its complement is connected (`H2`, the remaining open case). -/
theorem main : H1 → H2 → type_of% @Erdos611.erdos_611.parts.i := by
  intro h1 h2 c hc ε hε
  obtain ⟨N, hN⟩ := h2 c ε hc hε
  have h2' : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      Erdos611.AllMaximalCliquesAtLeast G (c * (n : ℝ)) → ¬ IsJoin G →
        (G.cliqueTransversalNumber : ℝ) ≤ ε * (n : ℝ) := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn G hG hnj => ?_⟩
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    have := hN (W := Fin n) (by simpa using hn) G (by simpa [hcard] using hG) hnj
    simpa [hcard] using this
  filter_upwards [h1 c hc ε hε, h2'] with n hn1 hn2 G hG
  by_cases hj : IsJoin G
  · exact hn1 G hG hj
  · exact hn2 G hG hj

end OMA.R_Erdos611_erdos_611_parts_i_R2
