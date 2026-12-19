import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1
import Mathlib

/-!
# Tight-forest, no-clique-cut, and non-complete-core reduction for low-`p` Conjecture 40

Reduces the low-path-cover residual `R1.H2.R1.H2.R1.H1` (`p(G) ≤ 3`) of Written on the Wall II,
Conjecture 40 into two sharpened residuals `H1` (`p(G) ≤ 2` → `p(G) ≤ 1`) and `H2`
(`p(G) ≤ 3` → `p(G) ≤ 2`), eliminating:

* **`p(G) = 1` and odd `b(G)` for `p(G) = 2`:** Every independent set `A` of a non-bipartite
  graph extends by one outside vertex to a star forest, giving `|A| + 1 ≤ f(G)` and hence
  `b(G) + 2 ≤ 2 f(G)`. Thus any counterexample has `p(G) ∈ {2, 3}`, exact forest tightness
  `b(G) + 2 = 2 f(G)` (for `p(G) = 2`) or `b(G) + 2 ≤ 2 f(G) ≤ b(G) + 3` (for `p(G) = 3`),
  and independence number `α(G) = f(G) - 1`.
* **Tight-forest obstructions at every maximum independent set `A` (`|A| + 1 = f(G)`):**
  1. `H_pair`: every nonadjacent pair outside `A` has at least two common neighbors in `A`.
  2. `H_adj`: every adjacent pair outside `A` has at least one common neighbor in `A`
     (otherwise `A ∪ {x, y}` is a double-star forest of size `f(G) + 1`).
  3. `D₂` bound: every independent set `I` disjoint from `A` with `|I| ≥ 2` has at least `|I|`
     vertices in `A` with at least two neighbors in `I` (otherwise deleting all but one such
     vertex yields a forest of size `≥ f(G) + 1`).
  4. Hall-tight swap rigidity: whenever `U` is independent, disjoint from `A`, and
     `|N_A(U)| = |U|`, swapping `U` into `A` yields another maximum independent set and forces
     every `d ∈ N_A(U)` to be adjacent to every outside vertex having no neighbor in `U`.
* **Complete bipartite maximum cores (`G[B] = K_{|X|,|Y|}`):** Using Hall's marriage theorem
  (with deficiency at most `1` on the possibly smaller side `Y`), the start and end vertices of
  a minimum path cover of `G[Bᶜ]` match into `X` and `Y` and stitch through `B` into a single
  Hamiltonian path of `G`, contradicting `p(G) ≥ 2`.
* **Clique cuts (in `p(G) = 2`):** Under `b(G) + 2 = 2 f(G)` and `H_pair` on both sides `X, Y`
  of a balanced maximum bipartite subgraph, no clique `S` can disconnect `G` (every component
  cut by `S` would collapse to two singletons `v₁, v₂`, yielding a Hamiltonian path through `S`).
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H1_R1

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1
  (nb0_card_le_forest nb0_exists_bip)

/-- Balanced `p ≤ 2` residual: 2-connected non-bipartite graphs with `p(G) ≤ 2`, strict
scattering, exact tightness `b(G) + 2 = 2 f(G)`, no clique cut, non-complete maximum
bipartite cores with `p(B) ≤ 1` and `p(Bᶜ) ≥ 3`, and the four tight-forest obstructions at
every maximum independent set. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    G.pathCoverNumber ≤ 2 →
    (∀ S : Finset V, Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 2 + S.card) →
    G.largestInducedBipartiteSubgraphSize + 2 = 2 * G.largestInducedForestSize →
    (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card + 1 ≤ G.largestInducedForestSize) →
    (∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber ≤ 1 ∧
      2 < (G.induce ((Bᶜ : Finset V) : Set V)).pathCoverNumber ∧
      ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = B →
        (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) → (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) →
        ∃ x ∈ X, ∃ y ∈ Y, ¬ G.Adj x y) →
    (∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
      (G.induce (S : Set V)ᶜ).Connected) →
    (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card + 1 = G.largestInducedForestSize →
      (∀ x y : V, x ∉ A → y ∉ A → x ≠ y → ¬ G.Adj x y →
        ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) ∧
      (∀ x y : V, x ∉ A → y ∉ A → G.Adj x y →
        ∃ a ∈ A, G.Adj x a ∧ G.Adj y a) ∧
      (∀ I : Finset V, Disjoint A I → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 2 ≤ I.card →
        I.card ≤ Set.ncard {a : V | a ∈ A ∧ 2 ≤ Set.ncard {u : V | u ∈ I ∧ G.Adj a u}}) ∧
      (∀ U : Finset V, Disjoint A U → (∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) →
        Set.ncard {a : V | a ∈ A ∧ ∃ u ∈ U, G.Adj a u} = U.card →
        ∀ d ∈ A, (∃ u ∈ U, G.Adj d u) →
        ∀ w : V, w ∉ A → w ∉ U → (∀ u ∈ U, ¬ G.Adj w u) → G.Adj d w)) →
    G.pathCoverNumber ≤ 1

/-- Tight `p ≤ 3` residual: 2-connected non-bipartite graphs with `p(G) ≤ 3`, strict
scattering, `b(G) + 2 ≤ 2 f(G) ≤ b(G) + 3`, non-complete maximum bipartite cores with
`p(B) ≤ 2` and `p(Bᶜ) ≥ 3`, and the four tight-forest obstructions at every maximum
independent set. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V →
    G.Connected →
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) →
    ¬ G.IsBipartite →
    G.pathCoverNumber ≤ 3 →
    (∀ S : Finset V, Nat.card (G.induce (S : Set V)ᶜ).ConnectedComponent < 3 + S.card) →
    G.largestInducedBipartiteSubgraphSize + 2 ≤ 2 * G.largestInducedForestSize →
    2 * G.largestInducedForestSize ≤ G.largestInducedBipartiteSubgraphSize + 3 →
    (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card + 1 ≤ G.largestInducedForestSize) →
    (∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
      B.card = G.largestInducedBipartiteSubgraphSize →
      (G.induce (B : Set V)).pathCoverNumber ≤ 2 ∧
      2 < (G.induce ((Bᶜ : Finset V) : Set V)).pathCoverNumber ∧
      ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = B →
        (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) → (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) →
        ∃ x ∈ X, ∃ y ∈ Y, ¬ G.Adj x y) →
    (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card + 1 = G.largestInducedForestSize →
      (∀ x y : V, x ∉ A → y ∉ A → x ≠ y → ¬ G.Adj x y →
        ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) ∧
      (∀ x y : V, x ∉ A → y ∉ A → G.Adj x y →
        ∃ a ∈ A, G.Adj x a ∧ G.Adj y a) ∧
      (∀ I : Finset V, Disjoint A I → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 2 ≤ I.card →
        I.card ≤ Set.ncard {a : V | a ∈ A ∧ 2 ≤ Set.ncard {u : V | u ∈ I ∧ G.Adj a u}}) ∧
      (∀ U : Finset V, Disjoint A U → (∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) →
        Set.ncard {a : V | a ∈ A ∧ ∃ u ∈ U, G.Adj a u} = U.card →
        ∀ d ∈ A, (∃ u ∈ U, G.Adj d u) →
        ∀ w : V, w ∉ A → w ∉ U → (∀ u ∈ U, ¬ G.Adj w u) → G.Adj d w)) →
    G.pathCoverNumber ≤ 2

section Helpers

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem acyclic_of_rank {W : Type*} (G : SimpleGraph W) (rank : W → ℕ)
    (lower : ∀ v a b, G.Adj v a → G.Adj v b → rank a ≤ rank v → rank b ≤ rank v → a = b) :
    G.IsAcyclic := by
  classical
  apply SimpleGraph.isAcyclic_iff_free_cycleGraph.mpr
  rintro n hn ⟨φ⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨v, _, hm⟩ := univ.exists_max_image (fun i : Fin (k + 3) => rank (φ i)) univ_nonempty
  have hd : 1 < ((cycleGraph (k + 3)).neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le]; decide
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hd
  apply hab
  apply φ.injective
  exact lower (φ v) (φ a) (φ b)
    (φ.toHom.map_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp ha))
    (φ.toHom.map_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hb))
    (hm _ (mem_univ _)) (hm _ (mem_univ _))

private lemma walk_first_step {W : Type*} {G : SimpleGraph W} {a b : W}
    (w : G.Walk a b) (hne : a ≠ b) : ∃ c : W, G.Adj a c := by
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ c _ h _ => exact ⟨c, h⟩

private lemma walk_head?_support {W : Type*} {G : SimpleGraph W} {u v : W}
    (q : G.Walk u v) : q.support.head? = some u := by
  cases q <;> rfl

private lemma walk_getLast?_support {W : Type*} {G : SimpleGraph W} {u v : W}
    (q : G.Walk u v) : q.support.getLast? = some v := by
  induction q with
  | nil => rfl
  | @cons a b c _ p ih =>
    rw [Walk.support_cons, List.getLast?_cons_of_ne_nil (Walk.support_ne_nil p)]
    exact ih

private lemma isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List α}, l.IsChain R → (l.map f).IsChain S
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: _ :: _, h => by
    cases h with
    | cons_cons hab htl => exact .cons_cons (hf _ _ hab) (isChain_map f hf htl)

private lemma indep_add_one_le_forest (G : SimpleGraph V) (A : Finset V)
    (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) {v : V} (hv : v ∉ A) :
    A.card + 1 ≤ G.largestInducedForestSize := by
  classical
  let S : Finset V := insert v A
  have hac : (G.induce (S : Set V)).IsAcyclic := by
    apply acyclic_of_rank _ (fun u : (S : Set V) => if u.val = v then 0 else 1)
    intro u a b hua hub ha hb
    by_cases huv : u.val = v
    · have hav : a.val ≠ v := fun h => hua.ne (Subtype.ext (huv.trans h.symm))
      simp [huv, hav] at ha
    · have huA : u.val ∈ A := (mem_insert.mp u.property).resolve_left huv
      have ha_eq : a.val = v := by
        rcases mem_insert.mp a.property with h | h
        · exact h
        · exact (hA u.val huA a.val h hua).elim
      have hb_eq : b.val = v := by
        rcases mem_insert.mp b.property with h | h
        · exact h
        · exact (hA u.val huA b.val h hub).elim
      exact Subtype.ext (ha_eq.trans hb_eq.symm)
  have hS : S.card = A.card + 1 := card_insert_of_notMem hv
  rw [← hS]
  exact nb0_card_le_forest G S hac

private lemma indep_add_one_le_forest_of_nonbip (G : SimpleGraph V) (hnb : ¬ G.IsBipartite)
    (A : Finset V) (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) :
    A.card + 1 ≤ G.largestInducedForestSize := by
  have hex : ∃ v : V, v ∉ A := by
    by_contra h
    push Not at h
    apply hnb
    refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) ?_⟩
    intro u v huv
    exact (hA u (h u) v (h v) huv).elim
  obtain ⟨v, hv⟩ := hex
  exact indep_add_one_le_forest G A hA hv

omit [Fintype V] in
private lemma exists_bipartition_of_isBipartite (G : SimpleGraph V) (B : Finset V)
    (hB : (G.induce (B : Set V)).IsBipartite) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = B ∧
      (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) ∧ (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) := by
  classical
  obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G B).mp hB
  let X := B.filter (fun v => c v = 0)
  let Y := B.filter (fun v => c v ≠ 0)
  refine ⟨X, Y, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvX hvY
    exact (mem_filter.mp hvY).2 (mem_filter.mp hvX).2
  · ext v
    simp only [X, Y, mem_union, mem_filter]
    tauto
  · intro a ha b hb hab
    exact hc a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  · intro a ha b hb hab
    have hca : c a = 1 := by
      have h0 := (mem_filter.mp ha).2
      have := (c a).isLt
      omega
    have hcb : c b = 1 := by
      have h0 := (mem_filter.mp hb).2
      have := (c b).isLt
      omega
    exact hc a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab (hca.trans hcb.symm)

private lemma bip_add_two_le_two_forest (G : SimpleGraph V) (hnb : ¬ G.IsBipartite) :
    G.largestInducedBipartiteSubgraphSize + 2 ≤ 2 * G.largestInducedForestSize := by
  obtain ⟨B, hB, hBcard⟩ := nb0_exists_bip G
  obtain ⟨X, Y, hdisj, hunion, hX, hY⟩ := exists_bipartition_of_isBipartite G B hB
  have hXY : X.card + Y.card = G.largestInducedBipartiteSubgraphSize := by
    rw [← card_union_of_disjoint hdisj, hunion, hBcard]
  have hXf := indep_add_one_le_forest_of_nonbip G hnb X hX
  have hYf := indep_add_one_le_forest_of_nonbip G hnb Y hY
  omega

private lemma one_le_pathCoverNumber (G : SimpleGraph V) (hn : 1 ≤ Fintype.card V) :
    1 ≤ G.pathCoverNumber := by
  classical
  have hneV : (Finset.univ : Finset V).Nonempty := Finset.card_pos.mp (by rw [card_univ]; omega)
  have hneS : { n : ℕ | ∃ P : Finset (Finset V), P.card = n ∧ G.IsPathCover P }.Nonempty := by
    let P : Finset (Finset V) := Finset.univ.image (fun v : V => ({v} : Finset V))
    refine ⟨P.card, P, rfl, ?_, ?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hne
      rcases mem_image.mp hs₁ with ⟨v₁, _, rfl⟩
      rcases mem_image.mp hs₂ with ⟨v₂, _, rfl⟩
      rw [disjoint_singleton]
      intro h; exact hne (by rw [h])
    · intro v _
      exact mem_biUnion.mpr ⟨{v}, mem_image.mpr ⟨v, mem_univ v, rfl⟩, mem_singleton_self v⟩
    · intro s hs
      rcases mem_image.mp hs with ⟨v, _, rfl⟩
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  unfold SimpleGraph.pathCoverNumber
  apply le_csInf hneS
  rintro n ⟨P, rfl, hP⟩
  obtain ⟨v, _⟩ := hneV
  obtain ⟨s, hs, _⟩ := mem_biUnion.mp (hP.2.1 (mem_univ v))
  exact Finset.card_pos.mpr ⟨s, hs⟩

private lemma pathCoverNumber_le_one_of_hamPath (G : SimpleGraph V) {u v : V}
    (q : G.Walk u v) (hq : q.IsPath) (hcov : q.support.toFinset = Finset.univ) :
    G.pathCoverNumber ≤ 1 := by
  unfold SimpleGraph.pathCoverNumber
  apply Nat.sInf_le
  refine ⟨{Finset.univ}, card_singleton _, ?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    rw [mem_singleton] at hs₁ hs₂
    exact (hne (hs₁.trans hs₂.symm)).elim
  · intro x hx
    exact mem_biUnion.mpr ⟨Finset.univ, mem_singleton_self _, hx⟩
  · intro s hs
    rw [mem_singleton] at hs
    subst hs
    exact ⟨u, v, q, hq, hcov.symm⟩

omit [Fintype V] [DecidableEq V] in
private lemma walk_of_list (G : SimpleGraph V) :
    ∀ (L : List V), L ≠ [] → L.Nodup → L.IsChain G.Adj →
      ∃ (u v : V) (q : G.Walk u v), q.IsPath ∧ q.support = L
  | [], hne, _, _ => (hne rfl).elim
  | [a], _, _, _ => ⟨a, a, Walk.nil, Walk.IsPath.nil, rfl⟩
  | a :: b :: rest, _, hnd, hch => by
    have hch' := List.isChain_cons.mp hch
    have hab : G.Adj a b := hch'.1 b rfl
    have hnd' := List.nodup_cons.mp hnd
    obtain ⟨u, v, q, hq, hsupp⟩ := walk_of_list G (b :: rest) (List.cons_ne_nil _ _) hnd'.2 hch'.2
    have hub : u = b := by
      have hhead : q.support.head? = some u := walk_head?_support q
      rw [hsupp] at hhead
      exact (Option.some.inj hhead).symm
    subst hub
    have hanot : a ∉ q.support := hsupp ▸ hnd'.1
    refine ⟨a, v, Walk.cons hab q, (Walk.cons_isPath_iff hab q).mpr ⟨hq, hanot⟩, ?_⟩
    rw [Walk.support_cons, hsupp]

private lemma pathCoverNumber_le_one_of_list (G : SimpleGraph V) (L : List V)
    (hne : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hmem : ∀ v : V, v ∈ L) : G.pathCoverNumber ≤ 1 := by
  obtain ⟨u, v, q, hq, hsupp⟩ := walk_of_list G L hne hnd hch
  apply pathCoverNumber_le_one_of_hamPath G q hq
  ext x
  simp [hsupp, hmem x]

/-- `H_adj`: in a tight graph (`|A| + 1 = f(G)`), any two adjacent outside vertices share a
neighbor in `A` (otherwise `A ∪ {x, y}` is a double-star forest of size `f(G) + 1`). -/
theorem adj_common_neighbor_of_tight (G : SimpleGraph V) (A : Finset V)
    (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hcard : A.card + 1 = G.largestInducedForestSize)
    {x y : V} (hx : x ∉ A) (hy : y ∉ A) (hxy : G.Adj x y) :
    ∃ a ∈ A, G.Adj x a ∧ G.Adj y a := by
  classical
  by_contra hno
  push Not at hno
  have hne : x ≠ y := hxy.ne
  let S : Finset V := insert x (insert y A)
  have hac : (G.induce (S : Set V)).IsAcyclic := by
    apply acyclic_of_rank _
      (fun u : (S : Set V) => if u.val = x then 0 else if u.val = y then 1 else 2)
    intro u a b hua hub ha hb
    by_cases hux : u.val = x
    · have hax : a.val ≠ x := fun h => hua.ne (Subtype.ext (hux.trans h.symm))
      by_cases hay : a.val = y
      · simp [hux, hay] at ha
        exact (hne ha.symm).elim
      · simp [hux, hax, hay] at ha
    · by_cases huy : u.val = y
      · have hay : a.val ≠ y := fun h => hua.ne (Subtype.ext (huy.trans h.symm))
        have hby : b.val ≠ y := fun h => hub.ne (Subtype.ext (huy.trans h.symm))
        have hax : a.val = x := by
          by_contra hax'; simp [huy, hax', hay, hne.symm] at ha
        have hbx : b.val = x := by
          by_contra hbx'; simp [huy, hbx', hby, hne.symm] at hb
        exact Subtype.ext (hax.trans hbx.symm)
      · have huA : u.val ∈ A :=
          (mem_insert.mp ((mem_insert.mp u.property).resolve_left hux)).resolve_left huy
        have hmem_xy : ∀ w : (S : Set V), G.Adj u.val w.val → w.val = x ∨ w.val = y := by
          intro w hw
          rcases mem_insert.mp w.property with h1 | h1
          · exact Or.inl h1
          · rcases mem_insert.mp h1 with h2 | h2
            · exact Or.inr h2
            · exact (hA u.val huA w.val h2 hw).elim
        rcases hmem_xy a hua with hax | hay <;> rcases hmem_xy b hub with hbx | hby
        · exact Subtype.ext (hax.trans hbx.symm)
        · exact (hno u.val huA (hax ▸ hua.symm) (hby ▸ hub.symm)).elim
        · exact (hno u.val huA (hbx ▸ hub.symm) (hay ▸ hua.symm)).elim
        · exact Subtype.ext (hay.trans hby.symm)
  have hS : S.card = A.card + 2 := by
    simp [S, hx, hy, hne, Nat.add_assoc]
  have hle := nb0_card_le_forest G S hac
  omega

/-- `D₂` bound: if `A` is independent with `|A| + 1 = f(G)` and `I` is an independent set
disjoint from `A` with `|I| ≥ 2`, then at least `|I|` vertices of `A` have at least two
neighbors in `I`. -/
theorem card_two_neighbors_ge_of_tight (G : SimpleGraph V) (A : Finset V)
    (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hcard : A.card + 1 = G.largestInducedForestSize)
    (I : Finset V) (hdisj : Disjoint A I)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) (hI2 : 2 ≤ I.card) :
    I.card ≤ Set.ncard {a : V | a ∈ A ∧ 2 ≤ Set.ncard {u : V | u ∈ I ∧ G.Adj a u}} := by
  classical
  have hnc_inner : ∀ a : V, Set.ncard {u : V | u ∈ I ∧ G.Adj a u} = (I.filter (G.Adj a)).card := by
    intro a
    have hset : {u : V | u ∈ I ∧ G.Adj a u} = ((I.filter (G.Adj a) : Finset V) : Set V) := by
      ext u; simp
    rw [hset, Set.ncard_coe_finset]
  let D2 : Finset V := A.filter (fun a => 2 ≤ (I.filter (G.Adj a)).card)
  have hnc_outer : Set.ncard {a : V | a ∈ A ∧ 2 ≤ Set.ncard {u : V | u ∈ I ∧ G.Adj a u}} = D2.card := by
    have hset : {a : V | a ∈ A ∧ 2 ≤ Set.ncard {u : V | u ∈ I ∧ G.Adj a u}} = (D2 : Set V) := by
      ext a; simp [D2, hnc_inner]
    rw [hset, Set.ncard_coe_finset]
  rw [hnc_outer]
  by_contra hlt
  push Not at hlt
  by_cases hD0 : D2 = ∅
  · let S : Finset V := A ∪ I
    have hac : (G.induce (S : Set V)).IsAcyclic := by
      apply acyclic_of_rank _ (fun u : (S : Set V) => if u.val ∈ I then 0 else 1)
      intro u a b hua hub ha hb
      by_cases huI : u.val ∈ I
      · have haI : a.val ∉ I := fun h => hI u.val huI a.val h hua
        simp [huI, haI] at ha
      · have huA : u.val ∈ A := (mem_union.mp u.property).resolve_right huI
        have haI : a.val ∈ I := by
          rcases mem_union.mp a.property with h | h
          · exact (hA u.val huA a.val h hua).elim
          · exact h
        have hbI : b.val ∈ I := by
          rcases mem_union.mp b.property with h | h
          · exact (hA u.val huA b.val h hub).elim
          · exact h
        have hnotD : u.val ∉ D2 := by simp [hD0]
        have hle1 : (I.filter (G.Adj u.val)).card ≤ 1 := by
          by_contra h2; push Not at h2
          exact hnotD (mem_filter.mpr ⟨huA, h2⟩)
        have hmem_a : a.val ∈ I.filter (G.Adj u.val) := mem_filter.mpr ⟨haI, hua⟩
        have hmem_b : b.val ∈ I.filter (G.Adj u.val) := mem_filter.mpr ⟨hbI, hub⟩
        by_contra hne
        have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
        have hgt : 1 < (I.filter (G.Adj u.val)).card :=
          Finset.one_lt_card.mpr ⟨a.val, hmem_a, b.val, hmem_b, hne'⟩
        omega
    have hS : S.card = A.card + I.card := card_union_of_disjoint hdisj
    have hle := nb0_card_le_forest G S hac
    omega
  · obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr hD0
    have hd0A : d0 ∈ A := (mem_filter.mp hd0).1
    have hd0notI : d0 ∉ I := Finset.disjoint_left.mp hdisj hd0A
    let A' : Finset V := A \ D2.erase d0
    let S : Finset V := A' ∪ I
    have hsub : D2.erase d0 ⊆ A := (erase_subset d0 D2).trans (filter_subset _ A)
    have hdisj' : Disjoint A' I := Finset.disjoint_of_subset_left sdiff_subset hdisj
    have hac : (G.induce (S : Set V)).IsAcyclic := by
      apply acyclic_of_rank _
        (fun u : (S : Set V) => if u.val = d0 then 0 else if u.val ∈ I then 1 else 2)
      intro u a b hua hub ha hb
      by_cases hud : u.val = d0
      · have had : a.val ≠ d0 := fun h => hua.ne (Subtype.ext (hud.trans h.symm))
        by_cases haI : a.val ∈ I <;> simp [hud, had, haI] at ha
      · by_cases huI : u.val ∈ I
        · have haI : a.val ∉ I := fun h => hI u.val huI a.val h hua
          have hbI : b.val ∉ I := fun h => hI u.val huI b.val h hub
          have had : a.val = d0 := by
            by_contra h'; simp [hud, huI, h', haI] at ha
          have hbd : b.val = d0 := by
            by_contra h'; simp [hud, huI, h', hbI] at hb
          exact Subtype.ext (had.trans hbd.symm)
        · have huA' : u.val ∈ A' := (mem_union.mp u.property).resolve_right huI
          have huA : u.val ∈ A := (mem_sdiff.mp huA').1
          have hunotE : u.val ∉ D2.erase d0 := (mem_sdiff.mp huA').2
          have hunotD : u.val ∉ D2 := fun h => hunotE (mem_erase.mpr ⟨hud, h⟩)
          have haI : a.val ∈ I := by
            rcases mem_union.mp a.property with h | h
            · exact (hA u.val huA a.val (mem_sdiff.mp h).1 hua).elim
            · exact h
          have hbI : b.val ∈ I := by
            rcases mem_union.mp b.property with h | h
            · exact (hA u.val huA b.val (mem_sdiff.mp h).1 hub).elim
            · exact h
          have hle1 : (I.filter (G.Adj u.val)).card ≤ 1 := by
            by_contra h2; push Not at h2
            exact hunotD (mem_filter.mpr ⟨huA, h2⟩)
          have hmem_a : a.val ∈ I.filter (G.Adj u.val) := mem_filter.mpr ⟨haI, hua⟩
          have hmem_b : b.val ∈ I.filter (G.Adj u.val) := mem_filter.mpr ⟨hbI, hub⟩
          by_contra hne
          have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
          have hgt : 1 < (I.filter (G.Adj u.val)).card :=
            Finset.one_lt_card.mpr ⟨a.val, hmem_a, b.val, hmem_b, hne'⟩
          omega
    have hD_pos : 1 ≤ D2.card := Finset.card_pos.mpr ⟨d0, hd0⟩
    have hEcard : (D2.erase d0).card = D2.card - 1 := card_erase_of_mem hd0
    have hA'card : A'.card = A.card - (D2.card - 1) := by
      rw [card_sdiff, inter_eq_left.mpr hsub, hEcard]
    have hDleA : D2.card ≤ A.card := card_le_card (filter_subset _ A)
    have hScard : S.card = A'.card + I.card := card_union_of_disjoint hdisj'
    have hle := nb0_card_le_forest G S hac
    omega

omit [Fintype V] in
/-- Hall-tight swap rigidity: if `A` is an eligible independent set (`b(G) ≤ 2 |A|`) under
`H_pair`, and `U` is an independent set disjoint from `A` with `|N_A(U)| = |U|`, then every
vertex of `N_A(U)` is adjacent to every outside vertex having no neighbor in `U`. -/
theorem hall_tight_swap_adj (G : SimpleGraph V)
    (hpair : ∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      G.largestInducedBipartiteSubgraphSize ≤ 2 * A.card →
      ∀ x y : V, x ∉ A → y ∉ A → x ≠ y → ¬ G.Adj x y →
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b)
    (A : Finset V) (hA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (hAsize : G.largestInducedBipartiteSubgraphSize ≤ 2 * A.card)
    (U : Finset V) (hdisj : Disjoint A U) (hU : ∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v)
    (htight : Set.ncard {a : V | a ∈ A ∧ ∃ u ∈ U, G.Adj a u} = U.card)
    {d : V} (hdA : d ∈ A) (hdU : ∃ u ∈ U, G.Adj d u)
    {w : V} (hwA : w ∉ A) (hwU : w ∉ U) (hwno : ∀ u ∈ U, ¬ G.Adj w u) :
    G.Adj d w := by
  classical
  let D : Finset V := A.filter (fun a => ∃ u ∈ U, G.Adj a u)
  have hDcard : D.card = U.card := by
    have hset : {a : V | a ∈ A ∧ ∃ u ∈ U, G.Adj a u} = (D : Set V) := by
      ext a; simp [D]
    rw [hset, Set.ncard_coe_finset] at htight
    exact htight
  let A' : Finset V := (A \ D) ∪ U
  have hDsub : D ⊆ A := filter_subset _ A
  have hDle : D.card ≤ A.card := card_le_card hDsub
  have hdisj' : Disjoint (A \ D) U := Finset.disjoint_of_subset_left sdiff_subset hdisj
  have hA'ind : ∀ a ∈ A', ∀ b ∈ A', ¬ G.Adj a b := by
    intro a ha b hb hab
    rcases mem_union.mp ha with ha1 | ha2 <;> rcases mem_union.mp hb with hb1 | hb2
    · exact hA a (mem_sdiff.mp ha1).1 b (mem_sdiff.mp hb1).1 hab
    · exact (mem_sdiff.mp ha1).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha1).1, b, hb2, hab⟩)
    · exact (mem_sdiff.mp hb1).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb1).1, a, ha2, hab.symm⟩)
    · exact hU a ha2 b hb2 hab
  have hA'card : A'.card = A.card := by
    rw [card_union_of_disjoint hdisj', card_sdiff, inter_eq_left.mpr hDsub]
    omega
  have hd_notA' : d ∉ A' := by
    intro h
    rcases mem_union.mp h with h1 | h2
    · exact (mem_sdiff.mp h1).2 (mem_filter.mpr ⟨hdA, hdU⟩)
    · exact Finset.disjoint_left.mp hdisj hdA h2
  have hw_notA' : w ∉ A' := by
    intro h
    rcases mem_union.mp h with h1 | h2
    · exact hwA (mem_sdiff.mp h1).1
    · exact hwU h2
  have hne : d ≠ w := fun h => hwA (h ▸ hdA)
  by_contra hnotadj
  obtain ⟨a, haA', _, _, _, hda, hwa, _, _⟩ :=
    hpair A' hA'ind (hA'card ▸ hAsize) d w hd_notA' hw_notA' hne hnotadj
  rcases mem_union.mp haA' with ha1 | ha2
  · exact hA d hdA a (mem_sdiff.mp ha1).1 hda
  · exact hwno a ha2 hwa

/-- Complete bipartite core theorem: if every independent set has size at most `m`, and
`B = X ∪ Y` is a complete bipartite subgraph with `|X| = m`, `m - 1 ≤ |Y| ≤ m`, and `Bᶜ`
nonempty, then Hall matching + stitching produces a Hamiltonian path of `G` (`p(G) ≤ 1`). -/
theorem pathCover_le_one_of_complete_bipartite_core (G : SimpleGraph V) (m : ℕ)
    (halpha : ∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) → A.card ≤ m)
    (X Y : Finset V) (hXY : Disjoint X Y)
    (hXind : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b)
    (hYind : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b)
    (hXcard : X.card = m) (hYlo : m - 1 ≤ Y.card) (hYhi : Y.card ≤ m)
    (hcomp : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y)
    (hZne : (X ∪ Y)ᶜ.Nonempty) :
    G.pathCoverNumber ≤ 1 := by
  classical
  let B : Finset V := X ∪ Y
  let Z : Finset V := Bᶜ
  let GZ : SimpleGraph (Z : Set V) := G.induce (Z : Set V)
  have hZcard_pos : 1 ≤ Fintype.card (Z : Set V) := by
    obtain ⟨z0, hz0⟩ := hZne
    have : Nonempty (Z : Set V) := ⟨⟨z0, hz0⟩⟩
    exact Fintype.card_pos
  -- Obtain a minimum path cover P of G[Z]
  have hneS : { n : ℕ | ∃ P : Finset (Finset (Z : Set V)), P.card = n ∧ GZ.IsPathCover P }.Nonempty := by
    let P0 : Finset (Finset (Z : Set V)) := Finset.univ.image (fun v => ({v} : Finset (Z : Set V)))
    refine ⟨P0.card, P0, rfl, ?_, ?_, ?_⟩
    · intro s₁ hs₁ s₂ hs₂ hne
      rcases mem_image.mp hs₁ with ⟨v₁, _, rfl⟩
      rcases mem_image.mp hs₂ with ⟨v₂, _, rfl⟩
      rw [disjoint_singleton]; intro h; exact hne (by rw [h])
    · intro v _
      exact mem_biUnion.mpr ⟨{v}, mem_image.mpr ⟨v, mem_univ v, rfl⟩, mem_singleton_self v⟩
    · intro s hs
      rcases mem_image.mp hs with ⟨v, _, rfl⟩
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  obtain ⟨P, hPcard, hPcov⟩ := Nat.sInf_mem hneS
  let k : ℕ := GZ.pathCoverNumber
  have hk_pos : 1 ≤ k := one_le_pathCoverNumber GZ hZcard_pos
  have hPk : P.card = k := hPcard
  -- Index the k paths of P by Fin k
  let eP : Fin k ≃ P := (Fintype.equivFinOfCardEq (by simp [hPk])).symm
  -- For each i : Fin k, pick an underlying path walk in GZ
  have hwalk : ∀ i : Fin k, ∃ (u v : (Z : Set V)) (q : GZ.Walk u v),
      q.IsPath ∧ (eP i).val = q.support.toFinset :=
    fun i => hPcov.2.2 (eP i).val (eP i).property
  choose uZ vZ qZ hqZp hqZs using hwalk
  -- Lift each walk support to a List V
  let L : Fin k → List V := fun i => (qZ i).support.map Subtype.val
  have hL_ne : ∀ i, L i ≠ [] := fun i h =>
    Walk.support_ne_nil (qZ i) (List.map_eq_nil_iff.mp h)
  have hL_nodup : ∀ i, (L i).Nodup := fun i =>
    (hqZp i).support_nodup.map Subtype.val_injective
  have hL_chain : ∀ i, (L i).IsChain G.Adj := fun i =>
    isChain_map Subtype.val (fun _ _ h => h) (Walk.isChain_adj_support (qZ i))
  have hL_subZ : ∀ i, ∀ w ∈ L i, w ∈ Z := fun i w hw => by
    rcases List.mem_map.mp hw with ⟨z, _, rfl⟩
    exact z.property
  have hL_disj : ∀ i j : Fin k, i ≠ j → ∀ w, w ∈ L i → w ∉ L j := by
    intro i j hij w hwi hwj
    rcases List.mem_map.mp hwi with ⟨zi, hzi, rfl⟩
    rcases List.mem_map.mp hwj with ⟨zj, hzj, heq⟩
    have hz_eq : zi = zj := Subtype.ext heq.symm
    subst hz_eq
    have hneP : (eP i).val ≠ (eP j).val := fun h => hij (eP.injective (Subtype.ext h))
    have hdisj := hPcov.1 (eP i).val (eP i).property (eP j).val (eP j).property hneP
    exact Finset.disjoint_left.mp hdisj
      (hqZs i ▸ List.mem_toFinset.mpr hzi) (hqZs j ▸ List.mem_toFinset.mpr hzj)
  have hL_covZ : ∀ w ∈ Z, ∃ i : Fin k, w ∈ L i := by
    intro w hwZ
    have hmem := hPcov.2.1 (mem_univ (⟨w, hwZ⟩ : (Z : Set V)))
    obtain ⟨s, hsP, hws⟩ := mem_biUnion.mp hmem
    let i : Fin k := eP.symm ⟨s, hsP⟩
    have his : (eP i).val = s := by simp [i]
    refine ⟨i, List.mem_map.mpr ⟨⟨w, hwZ⟩, ?_, rfl⟩⟩
    rw [← List.mem_toFinset, ← hqZs i, his]
    exact hws
  -- Start and end vertices of each path L i
  let a : Fin k → V := fun i => (uZ i).val
  let b : Fin k → V := fun i => (vZ i).val
  have ha_head : ∀ i, (L i).head? = some (a i) := fun i => by
    dsimp only [L, a]
    rw [List.head?_map, walk_head?_support (qZ i)]
    rfl
  have hb_last : ∀ i, (L i).getLast? = some (b i) := fun i => by
    dsimp only [L, b]
    rw [List.getLast?_map, walk_getLast?_support (qZ i)]
    rfl
  have ha_mem : ∀ i, a i ∈ L i := fun i => List.mem_of_head? (ha_head i)
  have hb_mem : ∀ i, b i ∈ L i := fun i => List.mem_of_getLast? (hb_last i)
  have ha_inj : Function.Injective a := by
    intro i j hij
    by_contra hne
    exact hL_disj i j hne (a i) (ha_mem i) (hij ▸ ha_mem j)
  have hb_inj : Function.Injective b := by
    intro i j hij
    by_contra hne
    exact hL_disj i j hne (b i) (hb_mem i) (hij ▸ hb_mem j)
  -- Helper: merging two distinct paths of P contradicts minimality of k
  have hno_merge : ∀ i j : Fin k, i ≠ j →
      ∀ (M : List (Z : Set V)), M ≠ [] → M.Nodup → M.IsChain GZ.Adj →
        M.toFinset = (eP i).val ∪ (eP j).val → False := by
    intro i j hij M hMne hMnd hMch hMfin
    obtain ⟨uM, vM, qM, hqMp, hqMs⟩ := walk_of_list GZ M hMne hMnd hMch
    let si := (eP i).val
    let sj := (eP j).val
    have hsiP : si ∈ P := (eP i).property
    have hsjP : sj ∈ P := (eP j).property
    have hsne : si ≠ sj := fun h => hij (eP.injective (Subtype.ext h))
    let P' : Finset (Finset (Z : Set V)) := insert (si ∪ sj) ((P.erase si).erase sj)
    have hP'cov : GZ.IsPathCover P' := by
      refine ⟨?_, ?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂ htne
        rcases mem_insert.mp ht₁ with rfl | ht₁ <;> rcases mem_insert.mp ht₂ with rfl | ht₂
        · exact (htne rfl).elim
        · have ht₂P : t₂ ∈ P := mem_of_mem_erase (mem_of_mem_erase ht₂)
          have hne_i : si ≠ t₂ := (ne_of_mem_erase (mem_of_mem_erase ht₂)).symm
          have hne_j : sj ≠ t₂ := (ne_of_mem_erase ht₂).symm
          exact Finset.disjoint_union_left.mpr
            ⟨hPcov.1 si hsiP t₂ ht₂P hne_i, hPcov.1 sj hsjP t₂ ht₂P hne_j⟩
        · have ht₁P : t₁ ∈ P := mem_of_mem_erase (mem_of_mem_erase ht₁)
          have hne_i : t₁ ≠ si := ne_of_mem_erase (mem_of_mem_erase ht₁)
          have hne_j : t₁ ≠ sj := ne_of_mem_erase ht₁
          exact Finset.disjoint_union_right.mpr
            ⟨hPcov.1 t₁ ht₁P si hsiP hne_i, hPcov.1 t₁ ht₁P sj hsjP hne_j⟩
        · exact hPcov.1 t₁ (mem_of_mem_erase (mem_of_mem_erase ht₁))
            t₂ (mem_of_mem_erase (mem_of_mem_erase ht₂)) htne
      · intro z hz
        obtain ⟨t, htP, hzt⟩ := mem_biUnion.mp (hPcov.2.1 hz)
        by_cases hti : t = si
        · exact mem_biUnion.mpr ⟨si ∪ sj, mem_insert_self _ _, mem_union_left _ (hti ▸ hzt)⟩
        · by_cases htj : t = sj
          · exact mem_biUnion.mpr ⟨si ∪ sj, mem_insert_self _ _, mem_union_right _ (htj ▸ hzt)⟩
          · exact mem_biUnion.mpr ⟨t, mem_insert_of_mem
              (mem_erase.mpr ⟨htj, mem_erase.mpr ⟨hti, htP⟩⟩), hzt⟩
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact ⟨uM, vM, qM, hqMp, by rw [hqMs, hMfin]⟩
        · exact hPcov.2.2 t (mem_of_mem_erase (mem_of_mem_erase ht))
    have hle : P.card ≤ P'.card := by
      rw [hPk]
      unfold k SimpleGraph.pathCoverNumber
      exact Nat.sInf_le ⟨P', rfl, hP'cov⟩
    have hsj_in : sj ∈ P.erase si := mem_erase.mpr ⟨hsne.symm, hsjP⟩
    have hcard_er : ((P.erase si).erase sj).card = P.card - 2 := by
      rw [card_erase_of_mem hsj_in, card_erase_of_mem hsiP]
      omega
    have hP2 : 2 ≤ P.card := by
      have : ({si, sj} : Finset _).card ≤ P.card := by
        apply card_le_card
        intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · exact hsiP
        · rw [mem_singleton.mp ht]; exact hsjP
      rw [card_pair hsne] at this; exact this
    have hcard_le : P'.card ≤ ((P.erase si).erase sj).card + 1 :=
      card_insert_le (si ∪ sj) ((P.erase si).erase sj)
    omega
  -- Ends a_i are pairwise nonadjacent, and ends b_i are pairwise nonadjacent
  have ha_ind : ∀ i j : Fin k, ¬ G.Adj (a i) (a j) := by
    intro i j hadj
    have hij : i ≠ j := fun h => hadj.ne (by rw [h])
    let M : List (Z : Set V) := (qZ i).support.reverse ++ (qZ j).support
    have hMne : M ≠ [] := by simp [M, Walk.support_ne_nil]
    have hMnd : M.Nodup := by
      rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (hqZp i).support_nodup, (hqZp j).support_nodup, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have hxi : x.val ∈ L i := List.mem_map.mpr ⟨x, List.mem_reverse.mp hx, rfl⟩
      have hxj : x.val ∈ L j := List.mem_map.mpr ⟨x, hy, rfl⟩
      exact hL_disj i j hij x.val hxi hxj
    have hMch : M.IsChain GZ.Adj := by
      rw [List.isChain_append]
      refine ⟨?_, Walk.isChain_adj_support (qZ j), ?_⟩
      · rw [List.isChain_reverse]
        exact (Walk.isChain_adj_support (qZ i)).imp (fun _ _ h => h.symm)
      · intro x hx y hy
        rw [List.getLast?_reverse, walk_head?_support (qZ i)] at hx
        rw [walk_head?_support (qZ j)] at hy
        injection hx with hx; injection hy with hy
        subst hx; subst hy
        exact hadj
    have hMfin : M.toFinset = (eP i).val ∪ (eP j).val := by
      simp [M, hqZs i, hqZs j, List.toFinset_append, List.toFinset_reverse]
    exact hno_merge i j hij M hMne hMnd hMch hMfin
  have hb_ind : ∀ i j : Fin k, ¬ G.Adj (b i) (b j) := by
    intro i j hadj
    have hij : i ≠ j := fun h => hadj.ne (by rw [h])
    let M : List (Z : Set V) := (qZ i).support ++ (qZ j).support.reverse
    have hMne : M ≠ [] := by simp [M, Walk.support_ne_nil]
    have hMnd : M.Nodup := by
      rw [List.nodup_append]
      refine ⟨(hqZp i).support_nodup, List.nodup_reverse.mpr (hqZp j).support_nodup, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have hxi : x.val ∈ L i := List.mem_map.mpr ⟨x, hx, rfl⟩
      have hxj : x.val ∈ L j := List.mem_map.mpr ⟨x, List.mem_reverse.mp hy, rfl⟩
      exact hL_disj i j hij x.val hxi hxj
    have hMch : M.IsChain GZ.Adj := by
      rw [List.isChain_append]
      refine ⟨Walk.isChain_adj_support (qZ i), ?_, ?_⟩
      · rw [List.isChain_reverse]
        exact (Walk.isChain_adj_support (qZ j)).imp (fun _ _ h => h.symm)
      · intro x hx y hy
        rw [walk_getLast?_support (qZ i)] at hx
        rw [List.head?_reverse, walk_getLast?_support (qZ j)] at hy
        injection hx with hx; injection hy with hy
        subst hx; subst hy
        exact hadj
    have hMfin : M.toFinset = (eP i).val ∪ (eP j).val := by
      simp [M, hqZs i, hqZs j, List.toFinset_append, List.toFinset_reverse]
    exact hno_merge i j hij M hMne hMnd hMch hMfin
  -- Hall matching of starts a_i into X
  have hHallX : ∀ S : Finset (Fin k),
      S.card ≤ (S.biUnion (fun i => X.filter (G.Adj (a i)))).card := by
    intro S
    let AS : Finset V := S.image a
    let NX : Finset V := S.biUnion (fun i => X.filter (G.Adj (a i)))
    have hNXsub : NX ⊆ X := by
      intro w hw
      obtain ⟨i, _, hiw⟩ := mem_biUnion.mp hw
      exact (mem_filter.mp hiw).1
    have hdisjAX : Disjoint AS (X \ NX) := by
      rw [Finset.disjoint_left]
      intro w hwA hwX
      rcases mem_image.mp hwA with ⟨i, _, rfl⟩
      have hwZ : a i ∈ Z := hL_subZ i (a i) (ha_mem i)
      exact (mem_compl.mp hwZ) (mem_union_left Y (mem_sdiff.mp hwX).1)
    have hind : ∀ u ∈ AS ∪ (X \ NX), ∀ v ∈ AS ∪ (X \ NX), ¬ G.Adj u v := by
      intro u hu v hv huv
      rcases mem_union.mp hu with hu1 | hu2 <;> rcases mem_union.mp hv with hv1 | hv2
      · rcases mem_image.mp hu1 with ⟨i, _, rfl⟩
        rcases mem_image.mp hv1 with ⟨j, _, rfl⟩
        exact ha_ind i j huv
      · rcases mem_image.mp hu1 with ⟨i, hiS, rfl⟩
        exact (mem_sdiff.mp hv2).2
          (mem_biUnion.mpr ⟨i, hiS, mem_filter.mpr ⟨(mem_sdiff.mp hv2).1, huv⟩⟩)
      · rcases mem_image.mp hv1 with ⟨i, hiS, rfl⟩
        exact (mem_sdiff.mp hu2).2
          (mem_biUnion.mpr ⟨i, hiS, mem_filter.mpr ⟨(mem_sdiff.mp hu2).1, huv.symm⟩⟩)
      · exact hXind u (mem_sdiff.mp hu2).1 v (mem_sdiff.mp hv2).1 huv
    have hcard_le := halpha (AS ∪ (X \ NX)) hind
    rw [card_union_of_disjoint hdisjAX, card_image_of_injective S ha_inj,
      card_sdiff, inter_eq_left.mpr hNXsub, hXcard] at hcard_le
    have hNXle : NX.card ≤ m := hXcard ▸ card_le_card hNXsub
    change S.card ≤ NX.card
    omega
  obtain ⟨x, hx_inj, hx_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun i : Fin k => X.filter (G.Adj (a i)))).mp hHallX
  have hxX : ∀ i, x i ∈ X := fun i => (mem_filter.mp (hx_mem i)).1
  have hxAdj : ∀ i, G.Adj (x i) (a i) := fun i => (mem_filter.mp (hx_mem i)).2.symm
  have hk_le_m : k ≤ m := by
    have := hHallX Finset.univ
    have hsub : (Finset.univ.biUnion (fun i : Fin k => X.filter (G.Adj (a i)))) ⊆ X := by
      intro w hw; obtain ⟨i, _, hiw⟩ := mem_biUnion.mp hw; exact (mem_filter.mp hiw).1
    have h1 := card_le_card hsub
    simp only [card_univ, Fintype.card_fin] at this
    omega
  -- Hall matching (deficiency ≤ 1) of ends b_i into Option V via Y
  have hHallY : ∀ S : Finset (Fin k),
      S.card ≤ (S.biUnion (fun i =>
        insert (none : Option V) ((Y.filter (G.Adj (b i))).image some))).card := by
    intro S
    by_cases hS0 : S = ∅
    · simp [hS0]
    · obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
      let BS : Finset V := S.image b
      let NY : Finset V := S.biUnion (fun i => Y.filter (G.Adj (b i)))
      have hNYsub : NY ⊆ Y := by
        intro w hw; obtain ⟨i, _, hiw⟩ := mem_biUnion.mp hw; exact (mem_filter.mp hiw).1
      have hdisjBY : Disjoint BS (Y \ NY) := by
        rw [Finset.disjoint_left]
        intro w hwB hwY
        rcases mem_image.mp hwB with ⟨i, _, rfl⟩
        have hwZ : b i ∈ Z := hL_subZ i (b i) (hb_mem i)
        exact (mem_compl.mp hwZ) (mem_union_right X (mem_sdiff.mp hwY).1)
      have hind : ∀ u ∈ BS ∪ (Y \ NY), ∀ v ∈ BS ∪ (Y \ NY), ¬ G.Adj u v := by
        intro u hu v hv huv
        rcases mem_union.mp hu with hu1 | hu2 <;> rcases mem_union.mp hv with hv1 | hv2
        · rcases mem_image.mp hu1 with ⟨i, _, rfl⟩
          rcases mem_image.mp hv1 with ⟨j, _, rfl⟩
          exact hb_ind i j huv
        · rcases mem_image.mp hu1 with ⟨i, hiS, rfl⟩
          exact (mem_sdiff.mp hv2).2
            (mem_biUnion.mpr ⟨i, hiS, mem_filter.mpr ⟨(mem_sdiff.mp hv2).1, huv⟩⟩)
        · rcases mem_image.mp hv1 with ⟨i, hiS, rfl⟩
          exact (mem_sdiff.mp hu2).2
            (mem_biUnion.mpr ⟨i, hiS, mem_filter.mpr ⟨(mem_sdiff.mp hu2).1, huv.symm⟩⟩)
        · exact hYind u (mem_sdiff.mp hu2).1 v (mem_sdiff.mp hv2).1 huv
      have hcard_le := halpha (BS ∪ (Y \ NY)) hind
      rw [card_union_of_disjoint hdisjBY, card_image_of_injective S hb_inj,
        card_sdiff, inter_eq_left.mpr hNYsub] at hcard_le
      have hNYle : NY.card ≤ Y.card := card_le_card hNYsub
      have hEqU : S.biUnion (fun i =>
          insert (none : Option V) ((Y.filter (G.Adj (b i))).image some)) =
          insert none (NY.image some) := by
        ext o
        simp only [mem_biUnion, mem_insert, mem_image, NY]
        constructor
        · rintro ⟨i, hiS, rfl | ⟨w, hw, rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨w, ⟨i, hiS, hw⟩, rfl⟩
        · rintro (rfl | ⟨w, ⟨i, hiS, hw⟩, rfl⟩)
          · exact ⟨i0, hi0, Or.inl rfl⟩
          · exact ⟨i, hiS, Or.inr ⟨w, hw, rfl⟩⟩
      rw [hEqU, card_insert_of_notMem (by simp), card_image_of_injective NY (Option.some_injective V)]
      omega
  obtain ⟨yOpt, hyOpt_inj, hyOpt_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun i : Fin k => insert (none : Option V) ((Y.filter (G.Adj (b i))).image some))).mp hHallY
  -- Choose the one index iLast that does not need a matched Y-vertex
  have hex_iLast : ∃ iLast : Fin k, ∀ i : Fin k, i ≠ iLast →
      ∃ yv : V, yOpt i = some yv ∧ yv ∈ Y ∧ G.Adj (b i) yv := by
    by_cases hnone : ∃ i0 : Fin k, yOpt i0 = none
    · obtain ⟨i0, hi0⟩ := hnone
      refine ⟨i0, fun i hne => ?_⟩
      rcases mem_insert.mp (hyOpt_mem i) with h | h
      · exact (hne (hyOpt_inj (h.trans hi0.symm))).elim
      · rcases mem_image.mp h with ⟨yv, hyv, heq⟩
        exact ⟨yv, heq.symm, (mem_filter.mp hyv).1, (mem_filter.mp hyv).2⟩
    · push Not at hnone
      refine ⟨⟨0, hk_pos⟩, fun i _ => ?_⟩
      rcases mem_insert.mp (hyOpt_mem i) with h | h
      · exact (hnone i h).elim
      · rcases mem_image.mp h with ⟨yv, hyv, heq⟩
        exact ⟨yv, heq.symm, (mem_filter.mp hyv).1, (mem_filter.mp hyv).2⟩
  obtain ⟨iLast, hiLast⟩ := hex_iLast
  -- Extract y : Fin k → V on indices ≠ iLast (arbitrary at iLast)
  let y : Fin k → V := fun i => (yOpt i).getD (b i)
  have hy : ∀ i : Fin k, i ≠ iLast →
      yOpt i = some (y i) ∧ y i ∈ Y ∧ G.Adj (b i) (y i) := by
    intro i hi
    obtain ⟨yv, h1, h2, h3⟩ := hiLast i hi
    have hy_eq : y i = yv := by simp [y, h1]
    rw [hy_eq]
    exact ⟨h1, h2, h3⟩
  let idxSet : Finset (Fin k) := Finset.univ.erase iLast
  have hy_injOn : Set.InjOn y (idxSet : Set (Fin k)) := by
    intro i hi j hj hij
    have hi' : i ≠ iLast := (mem_erase.mp hi).1
    have hj' : j ≠ iLast := (mem_erase.mp hj).1
    have h1 := (hy i hi').1
    have h2 := (hy j hj').1
    exact hyOpt_inj (h1.trans ((congrArg some hij).trans h2.symm))
  have hyY : ∀ i ∈ idxSet, y i ∈ Y := fun i hi => (hy i (mem_erase.mp hi).1).2.1
  have hyAdj : ∀ i ∈ idxSet, G.Adj (b i) (y i) := fun i hi => (hy i (mem_erase.mp hi).1).2.2
  -- Remaining X and Y vertices
  let Xused : Finset V := Finset.univ.image x
  let Xrem : Finset V := X \ Xused
  let Yused : Finset V := idxSet.image y
  let Yrem0 : Finset V := Y \ Yused
  have hXused_sub : Xused ⊆ X := by
    intro w hw; rcases mem_image.mp hw with ⟨i, _, rfl⟩; exact hxX i
  have hYused_sub : Yused ⊆ Y := by
    intro w hw; rcases mem_image.mp hw with ⟨i, hi, rfl⟩; exact hyY i hi
  have hXrem_card : Xrem.card = m - k := by
    rw [card_sdiff, inter_eq_left.mpr hXused_sub, hXcard, card_image_of_injective _ hx_inj]
    simp [Fintype.card_fin]
  have hYused_card : Yused.card = k - 1 := by
    rw [card_image_of_injOn hy_injOn, card_erase_of_mem (mem_univ iLast)]
    simp [Fintype.card_fin]
  have hYrem0_card : Yrem0.card = Y.card - (k - 1) := by
    rw [card_sdiff, inter_eq_left.mpr hYused_sub, hYused_card]
  -- Split off optional extra Y vertex when |Y| = m
  have hex_split : ∃ (pref : List V) (Yrem : Finset V),
      pref.Nodup ∧ (∀ v ∈ pref, v ∈ Yrem0) ∧ Yrem ⊆ Yrem0 ∧
      (∀ v, v ∈ Yrem0 ↔ v ∈ pref ∨ v ∈ Yrem) ∧
      (∀ v, v ∈ pref → v ∉ Yrem) ∧ Yrem.card = m - k ∧
      (pref.length ≤ 1) := by
    by_cases hYm : Y.card = m
    · have hpos : 0 < Yrem0.card := by omega
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hpos
      refine ⟨[y0], Yrem0.erase y0, List.nodup_singleton y0, ?_, erase_subset y0 Yrem0, ?_, ?_, ?_, by simp⟩
      · intro v hv; rw [List.mem_singleton.mp hv]; exact hy0
      · intro v
        simp only [List.mem_singleton, mem_erase]
        by_cases hv : v = y0
        · subst hv; simp [hy0]
        · simp [hv]
      · intro v hv; rw [List.mem_singleton.mp hv]; exact notMem_erase y0 Yrem0
      · rw [card_erase_of_mem hy0, hYrem0_card, hYm]; omega
    · have hYm1 : Y.card = m - 1 := by omega
      refine ⟨[], Yrem0, List.nodup_nil, by simp, Subset.refl _, by simp, by simp, ?_, by simp⟩
      rw [hYrem0_card, hYm1]; omega
  obtain ⟨pref, Yrem, hpref_nd, hpref_Y0, hYrem_sub, hY0_iff, hpref_disj, hYrem_card, hpref_len⟩ := hex_split
  -- Build the three parts + prefix and prove Nodup, IsChain G.Adj, and full coverage
  let idxs : List (Fin k) := idxSet.toList
  let block : Fin k → List V := fun i => x i :: (L i ++ [y i])
  let part1 : List V := idxs.flatMap block
  let remXList : List V := Xrem.toList
  let remYList : List V := Yrem.toList
  have hlenXY : remXList.length = remYList.length := by
    simp [remXList, remYList, hXrem_card, hYrem_card]
  let part2 : List V := (remXList.zip remYList).flatMap (fun p => [p.1, p.2])
  let part3 : List V := x iLast :: L iLast
  let H : List V := pref ++ part1 ++ part2 ++ part3
  -- Membership characterizations
  have hmem_part1 : ∀ w, w ∈ part1 ↔ ∃ i ∈ idxSet, w = x i ∨ w ∈ L i ∨ w = y i := by
    intro w
    simp only [part1, idxs, block, List.mem_flatMap, mem_toList, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false]
  have hmem_part2 : ∀ w, w ∈ part2 ↔ w ∈ Xrem ∨ w ∈ Yrem := by
    intro w
    simp only [part2, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨⟨u, v⟩, huv, rfl | rfl⟩
      · exact Or.inl (mem_toList.mp (List.of_mem_zip huv).1)
      · exact Or.inr (mem_toList.mp (List.of_mem_zip huv).2)
    · rintro (hwX | hwY)
      · have h1 : w ∈ remXList := mem_toList.mpr hwX
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h1
        have hn' : n < remYList.length := hlenXY ▸ hn
        refine ⟨(remXList[n], remYList[n]), ?_, Or.inl rfl⟩
        rw [List.mem_iff_getElem]
        exact ⟨n, by simp [hn, hn'], by simp⟩
      · have h2 : w ∈ remYList := mem_toList.mpr hwY
        obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h2
        have hn' : n < remXList.length := hlenXY.symm ▸ hn
        refine ⟨(remXList[n], remYList[n]), ?_, Or.inr rfl⟩
        rw [List.mem_iff_getElem]
        exact ⟨n, by simp [hn, hn'], by simp⟩
  have hmem_part3 : ∀ w, w ∈ part3 ↔ w = x iLast ∨ w ∈ L iLast := by
    intro w; simp [part3]
  -- Helper for head? of append when left list is nonempty
  have head?_append_left : ∀ (l₁ l₂ : List V), l₁ ≠ [] → (l₁ ++ l₂).head? = l₁.head? := by
    intro l₁ l₂ hne
    cases l₁ with
    | nil => exact (hne rfl).elim
    | cons _ _ => rfl
  -- Every vertex is in X, Y, or Z (disjoint!)
  have hXZ_disj : ∀ w, w ∈ X → w ∉ Z := fun w hwX hwZ => (mem_compl.mp hwZ) (mem_union_left Y hwX)
  have hYZ_disj : ∀ w, w ∈ Y → w ∉ Z := fun w hwY hwZ => (mem_compl.mp hwZ) (mem_union_right X hwY)
  have hXY_disj : ∀ w, w ∈ X → w ∉ Y := fun w hwX hwY => Finset.disjoint_left.mp hXY hwX hwY
  -- Chain property for part1 (by induction on arbitrary list of idxSet elements)
  have hchain_blocks : ∀ (l : List (Fin k)), (∀ i ∈ l, i ∈ idxSet) →
      (l.flatMap block).IsChain G.Adj ∧
      (∀ w ∈ (l.flatMap block).head?, w ∈ X) ∧
      (∀ w ∈ (l.flatMap block).getLast?, w ∈ Y) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨List.isChain_nil, by simp, by simp⟩
    | cons i tl ih =>
      intro hl
      have hi : i ∈ idxSet := hl i List.mem_cons_self
      have htl := ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
      have hblk_ch : (block i).IsChain G.Adj := by
        dsimp [block]
        rw [List.isChain_cons]
        refine ⟨?_, ?_⟩
        · intro w hw
          rw [head?_append_left (L i) [y i] (hL_ne i), ha_head i] at hw
          injection hw with hw; subst hw; exact hxAdj i
        · rw [List.isChain_append]
          refine ⟨hL_chain i, List.isChain_singleton _, ?_⟩
          intro u hu v hv
          rw [hb_last i] at hu
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
          injection hu with hu; subst hu; subst hv
          exact hyAdj i hi
      have hblk_ne : block i ≠ [] := List.cons_ne_nil _ _
      have hblk_head : (block i).head? = some (x i) := rfl
      have hblk_last : (block i).getLast? = some (y i) := by
        dsimp only [block]
        rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      rw [List.flatMap_cons]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hblk_ch, htl.1, ?_⟩
        intro u hu v hv
        rw [hblk_last] at hu; injection hu with hu; subst hu
        exact (hcomp v (htl.2.1 v hv) (y i) (hyY i hi)).symm
      · intro w hw
        rw [head?_append_left (block i) (tl.flatMap block) hblk_ne, hblk_head] at hw
        injection hw with hw; subst hw; exact hxX i
      · intro w hw
        by_cases htl0 : tl.flatMap block = []
        · rw [htl0, List.append_nil, hblk_last] at hw
          injection hw with hw; subst hw; exact hyY i hi
        · rw [List.getLast?_append_of_ne_nil _ htl0] at hw
          exact htl.2.2 w hw
  have hpart1_ch := hchain_blocks idxs (fun i hi => mem_toList.mp hi)
  -- Chain property for part2 (by induction on zipped pairs)
  have hchain_pairs : ∀ (ps : List (V × V)),
      (∀ p ∈ ps, p.1 ∈ X ∧ p.2 ∈ Y) →
      (ps.flatMap (fun p => [p.1, p.2])).IsChain G.Adj ∧
      (∀ w ∈ (ps.flatMap (fun p => [p.1, p.2])).head?, w ∈ X) ∧
      (∀ w ∈ (ps.flatMap (fun p => [p.1, p.2])).getLast?, w ∈ Y) := by
    intro ps
    induction ps with
    | nil => intro _; exact ⟨List.isChain_nil, by simp, by simp⟩
    | cons p tl ih =>
      intro hps
      have hp := hps p List.mem_cons_self
      have htl := ih (fun q hq => hps q (List.mem_cons_of_mem p hq))
      rw [List.flatMap_cons]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨List.isChain_pair.mpr (hcomp p.1 hp.1 p.2 hp.2), htl.1, ?_⟩
        intro u hu v hv
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hu
        subst hu
        exact (hcomp v (htl.2.1 v hv) p.2 hp.2).symm
      · intro w hw
        simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        subst hw; exact hp.1
      · intro w hw
        by_cases htl0 : tl.flatMap (fun q => [q.1, q.2]) = []
        · rw [htl0, List.append_nil] at hw
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hw
          subst hw; exact hp.2
        · rw [List.getLast?_append_of_ne_nil _ htl0] at hw
          exact htl.2.2 w hw
  have hpart2_ch := hchain_pairs (remXList.zip remYList) (fun p hp =>
    ⟨(mem_sdiff.mp (mem_toList.mp (List.of_mem_zip hp).1)).1,
     (mem_sdiff.mp (hYrem_sub (mem_toList.mp (List.of_mem_zip hp).2))).1⟩)
  -- Chain property for part3
  have hpart3_ch : part3.IsChain G.Adj := by
    dsimp [part3]
    rw [List.isChain_cons]
    refine ⟨?_, hL_chain iLast⟩
    intro w hw
    rw [ha_head iLast] at hw; injection hw with hw; subst hw; exact hxAdj iLast
  have hpart3_head : part3.head? = some (x iLast) := rfl
  -- Chain property for pref (length ≤ 1, all elements in Y)
  have hpref_ch : pref.IsChain G.Adj := by
    cases pref with
    | nil => exact List.isChain_nil
    | cons u tl =>
      cases tl with
      | nil => exact List.isChain_singleton u
      | cons v tl' => simp at hpref_len
  have hpref_lastY : ∀ w ∈ pref.getLast?, w ∈ Y := fun w hw =>
    (mem_sdiff.mp (hpref_Y0 w (List.mem_of_getLast? hw))).1
  -- Chain property for H = pref ++ part1 ++ part2 ++ part3
  have hH_ch : H.IsChain G.Adj := by
    have h23 : (part2 ++ part3).IsChain G.Adj ∧ ∀ w ∈ (part2 ++ part3).head?, w ∈ X := by
      refine ⟨?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hpart2_ch.1, hpart3_ch, ?_⟩
        intro u hu v hv
        rw [hpart3_head] at hv; injection hv with hv; subst hv
        exact (hcomp (x iLast) (hxX iLast) u (hpart2_ch.2.2 u hu)).symm
      · intro w hw
        by_cases h20 : part2 = []
        · rw [h20, List.nil_append, hpart3_head] at hw
          injection hw with hw; subst hw; exact hxX iLast
        · rw [head?_append_left part2 part3 h20] at hw
          exact hpart2_ch.2.1 w hw
    have h123 : (part1 ++ (part2 ++ part3)).IsChain G.Adj ∧
        ∀ w ∈ (part1 ++ (part2 ++ part3)).head?, w ∈ X := by
      refine ⟨?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨hpart1_ch.1, h23.1, ?_⟩
        intro u hu v hv
        exact (hcomp v (h23.2 v hv) u (hpart1_ch.2.2 u hu)).symm
      · intro w hw
        by_cases h10 : part1 = []
        · rw [h10, List.nil_append] at hw
          exact h23.2 w hw
        · rw [head?_append_left part1 (part2 ++ part3) h10] at hw
          exact hpart1_ch.2.1 w hw
    have h0123 : (pref ++ (part1 ++ (part2 ++ part3))).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hpref_ch, h123.1, ?_⟩
      intro u hu v hv
      exact (hcomp v (h123.2 v hv) u (hpref_lastY u hu)).symm
    simpa [H, List.append_assoc] using h0123
  -- Nodup property for H
  have hpart1_nd : part1.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i hi
      have hi' : i ∈ idxSet := mem_toList.mp hi
      dsimp [block]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hXZ_disj (x i) (hxX i) (hL_subZ i (x i) h1)
        · exact hXY_disj (x i) (hxX i) (List.mem_singleton.mp h2 ▸ hyY i hi')
      · rw [List.nodup_append]
        refine ⟨hL_nodup i, List.nodup_singleton _, ?_⟩
        intro u hu v hv heq
        subst heq
        exact hYZ_disj u (List.mem_singleton.mp hv ▸ hyY i hi') (hL_subZ i u hu)
    · refine List.Pairwise.imp_of_mem ?_ (nodup_toList idxSet)
      intro i j hi hj hij w hwi hwj
      have hi' : i ∈ idxSet := mem_toList.mp hi
      have hj' : j ∈ idxSet := mem_toList.mp hj
      simp only [block, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hwi hwj
      rcases hwi with rfl | hwi | rfl <;> rcases hwj with h2 | h2 | h2
      · exact hij (hx_inj h2)
      · exact hXZ_disj (x i) (hxX i) (hL_subZ j (x i) h2)
      · exact hXY_disj (x i) (hxX i) (h2 ▸ hyY j hj')
      · exact hXZ_disj w (h2 ▸ hxX j) (hL_subZ i w hwi)
      · exact hL_disj i j hij w hwi h2
      · exact hYZ_disj w (h2 ▸ hyY j hj') (hL_subZ i w hwi)
      · exact hXY_disj (y i) (h2 ▸ hxX j) (hyY i hi')
      · exact hYZ_disj (y i) (hyY i hi') (hL_subZ j (y i) h2)
      · exact hij (hy_injOn hi' hj' h2)
  have hpart2_nd : part2.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hpX : p.1 ∈ X := (mem_sdiff.mp (mem_toList.mp (List.of_mem_zip hp).1)).1
      have hpY : p.2 ∈ Y := (mem_sdiff.mp (hYrem_sub (mem_toList.mp (List.of_mem_zip hp).2))).1
      rw [List.nodup_cons, List.mem_singleton]
      exact ⟨fun h => hXY_disj p.1 hpX (h ▸ hpY), List.nodup_singleton _⟩
    · have hpw : (remXList.zip remYList).Pairwise (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        have hza : a < min remXList.length remYList.length := by simpa [List.length_zip] using ha
        have hzb : b < min remXList.length remYList.length := by simpa [List.length_zip] using hb
        have hax : a < remXList.length := lt_of_lt_of_le hza (min_le_left _ _)
        have hbx : b < remXList.length := lt_of_lt_of_le hzb (min_le_left _ _)
        have hay : a < remYList.length := lt_of_lt_of_le hza (min_le_right _ _)
        have hby : b < remYList.length := lt_of_lt_of_le hzb (min_le_right _ _)
        have hinjX := List.nodup_iff_injective_getElem.mp (nodup_toList Xrem)
        have hinjY := List.nodup_iff_injective_getElem.mp (nodup_toList Yrem)
        have h1 : (remXList.zip remYList)[a].1 ≠ (remXList.zip remYList)[b].1 := by
          simp only [List.getElem_zip]
          intro heq
          have := hinjX (a₁ := ⟨a, hax⟩) (a₂ := ⟨b, hbx⟩) heq
          have : a = b := congrArg Fin.val this
          omega
        have h2 : (remXList.zip remYList)[a].2 ≠ (remXList.zip remYList)[b].2 := by
          simp only [List.getElem_zip]
          intro heq
          have := hinjY (a₁ := ⟨a, hay⟩) (a₂ := ⟨b, hby⟩) heq
          have : a = b := congrArg Fin.val this
          omega
        exact ⟨h1, h2⟩
      refine List.Pairwise.imp_of_mem ?_ hpw
      intro p q hp hq ⟨h1, h2⟩ w hwp hwq
      have hpX : p.1 ∈ X := (mem_sdiff.mp (mem_toList.mp (List.of_mem_zip hp).1)).1
      have hpY : p.2 ∈ Y := (mem_sdiff.mp (hYrem_sub (mem_toList.mp (List.of_mem_zip hp).2))).1
      have hqX : q.1 ∈ X := (mem_sdiff.mp (mem_toList.mp (List.of_mem_zip hq).1)).1
      have hqY : q.2 ∈ Y := (mem_sdiff.mp (hYrem_sub (mem_toList.mp (List.of_mem_zip hq).2))).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwp hwq
      rcases hwp with rfl | rfl <;> rcases hwq with h | h
      · exact h1 h
      · exact hXY_disj p.1 hpX (h ▸ hqY)
      · exact hXY_disj q.1 hqX (h ▸ hpY)
      · exact h2 h
  have hpart3_nd : part3.Nodup := by
    dsimp [part3]
    rw [List.nodup_cons]
    exact ⟨fun h => hXZ_disj (x iLast) (hxX iLast) (hL_subZ iLast _ h), hL_nodup iLast⟩
  have hH_nd : H.Nodup := by
    have hd_01 : ∀ w ∈ pref, w ∉ part1 := by
      intro w hw0 hw1
      have hwY0 : w ∈ Yrem0 := hpref_Y0 w hw0
      have hwY : w ∈ Y := (mem_sdiff.mp hwY0).1
      have hwnotU : w ∉ Yused := (mem_sdiff.mp hwY0).2
      rcases (hmem_part1 w).mp hw1 with ⟨i, hi, rfl | hL | rfl⟩
      · exact hXY_disj (x i) (hxX i) hwY
      · exact hYZ_disj w hwY (hL_subZ i w hL)
      · exact hwnotU (mem_image.mpr ⟨i, hi, rfl⟩)
    have hd_02 : ∀ w ∈ pref, w ∉ part2 := by
      intro w hw0 hw2
      have hwY : w ∈ Y := (mem_sdiff.mp (hpref_Y0 w hw0)).1
      rcases (hmem_part2 w).mp hw2 with hX | hY
      · exact hXY_disj w (mem_sdiff.mp hX).1 hwY
      · exact hpref_disj w hw0 hY
    have hd_03 : ∀ w ∈ pref, w ∉ part3 := by
      intro w hw0 hw3
      have hwY : w ∈ Y := (mem_sdiff.mp (hpref_Y0 w hw0)).1
      rcases (hmem_part3 w).mp hw3 with rfl | hL
      · exact hXY_disj (x iLast) (hxX iLast) hwY
      · exact hYZ_disj w hwY (hL_subZ iLast w hL)
    have hd_12 : ∀ w ∈ part1, w ∉ part2 := by
      intro w hw1 hw2
      rcases (hmem_part1 w).mp hw1 with ⟨i, hi, rfl | hL | rfl⟩
      · rcases (hmem_part2 (x i)).mp hw2 with hX | hY
        · exact (mem_sdiff.mp hX).2 (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
        · exact hXY_disj (x i) (hxX i) (mem_sdiff.mp (hYrem_sub hY)).1
      · rcases (hmem_part2 w).mp hw2 with hX | hY
        · exact hXZ_disj w (mem_sdiff.mp hX).1 (hL_subZ i w hL)
        · exact hYZ_disj w (mem_sdiff.mp (hYrem_sub hY)).1 (hL_subZ i w hL)
      · rcases (hmem_part2 (y i)).mp hw2 with hX | hY
        · exact hXY_disj (y i) (mem_sdiff.mp hX).1 (hyY i hi)
        · exact (mem_sdiff.mp (hYrem_sub hY)).2 (mem_image.mpr ⟨i, hi, rfl⟩)
    have hd_13 : ∀ w ∈ part1, w ∉ part3 := by
      intro w hw1 hw3
      rcases (hmem_part1 w).mp hw1 with ⟨i, hi, rfl | hL | rfl⟩ <;>
      rcases (hmem_part3 _).mp hw3 with h3 | h3
      · exact (mem_erase.mp hi).1 (hx_inj h3)
      · exact hXZ_disj (x i) (hxX i) (hL_subZ iLast _ h3)
      · exact hXZ_disj w (h3 ▸ hxX iLast) (hL_subZ i w hL)
      · exact hL_disj i iLast (mem_erase.mp hi).1 w hL h3
      · exact hXY_disj (y i) (h3 ▸ hxX iLast) (hyY i hi)
      · exact hYZ_disj (y i) (hyY i hi) (hL_subZ iLast _ h3)
    have hd_23 : ∀ w ∈ part2, w ∉ part3 := by
      intro w hw2 hw3
      rcases (hmem_part2 w).mp hw2 with hX | hY <;> rcases (hmem_part3 w).mp hw3 with rfl | hL
      · exact (mem_sdiff.mp hX).2 (mem_image.mpr ⟨iLast, mem_univ iLast, rfl⟩)
      · exact hXZ_disj w (mem_sdiff.mp hX).1 (hL_subZ iLast w hL)
      · exact hXY_disj (x iLast) (hxX iLast) (mem_sdiff.mp (hYrem_sub hY)).1
      · exact hYZ_disj w (mem_sdiff.mp (hYrem_sub hY)).1 (hL_subZ iLast w hL)
    dsimp [H]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨hpref_nd, hpart1_nd, fun a ha b hb h => hd_01 a ha (h ▸ hb)⟩, hpart2_nd, ?_⟩, hpart3_nd, ?_⟩
    · intro a ha b hb h; subst h
      rcases List.mem_append.mp ha with h0 | h1
      · exact hd_02 a h0 hb
      · exact hd_12 a h1 hb
    · intro a ha b hb h; subst h
      rcases List.mem_append.mp ha with h01 | h2
      · rcases List.mem_append.mp h01 with h0 | h1
        · exact hd_03 a h0 hb
        · exact hd_13 a h1 hb
      · exact hd_23 a h2 hb
  -- Full vertex coverage of H
  have hH_mem : ∀ w : V, w ∈ H := by
    intro w
    dsimp [H]
    simp only [List.mem_append]
    by_cases hwB : w ∈ B
    · rcases mem_union.mp hwB with hwX | hwY
      · by_cases hwU : w ∈ Xused
        · rcases mem_image.mp hwU with ⟨i, _, rfl⟩
          by_cases hi : i = iLast
          · subst hi; exact Or.inr ((hmem_part3 _).mpr (Or.inl rfl))
          · exact Or.inl (Or.inl (Or.inr ((hmem_part1 _).mpr
              ⟨i, mem_erase.mpr ⟨hi, mem_univ i⟩, Or.inl rfl⟩)))
        · exact Or.inl (Or.inr ((hmem_part2 w).mpr (Or.inl (mem_sdiff.mpr ⟨hwX, hwU⟩))))
      · by_cases hwU : w ∈ Yused
        · rcases mem_image.mp hwU with ⟨i, hi, rfl⟩
          exact Or.inl (Or.inl (Or.inr ((hmem_part1 _).mpr ⟨i, hi, Or.inr (Or.inr rfl)⟩)))
        · have hwY0 : w ∈ Yrem0 := mem_sdiff.mpr ⟨hwY, hwU⟩
          rcases (hY0_iff w).mp hwY0 with h0 | hrem
          · exact Or.inl (Or.inl (Or.inl h0))
          · exact Or.inl (Or.inr ((hmem_part2 w).mpr (Or.inr hrem)))
    · have hwZ : w ∈ Z := mem_compl.mpr hwB
      obtain ⟨i, hi⟩ := hL_covZ w hwZ
      by_cases hiL : i = iLast
      · subst hiL; exact Or.inr ((hmem_part3 w).mpr (Or.inr hi))
      · exact Or.inl (Or.inl (Or.inr ((hmem_part1 w).mpr
          ⟨i, mem_erase.mpr ⟨hiL, mem_univ i⟩, Or.inr (Or.inl hi)⟩)))
  have hH_ne : H ≠ [] := by
    intro h0
    have := hH_mem (x iLast)
    rw [h0] at this; simp at this
  exact pathCoverNumber_le_one_of_list G H hH_ne hH_nd hH_ch hH_mem

/-- No-clique-cut theorem for balanced `p = 2` graphs under `H_pair`: if `G` is 2-connected
with `p(G) = 2`, balanced maximum bipartite subgraph `X ∪ Y` (`2 |X| = 2 |Y| = b(G)`), and
`H_pair`, then removing any clique `S` leaves a connected graph. -/
theorem connected_compl_of_clique (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (hconn : G.Connected) (h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected)
    (hp2 : 2 ≤ G.pathCoverNumber)
    (hpair : ∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      G.largestInducedBipartiteSubgraphSize ≤ 2 * A.card →
      ∀ x y : V, x ∉ A → y ∉ A → x ≠ y → ¬ G.Adj x y →
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b)
    (X Y : Finset V) (hXY : Disjoint X Y)
    (hXind : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) (hYind : ∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b)
    (hXsize : G.largestInducedBipartiteSubgraphSize ≤ 2 * X.card)
    (hYsize : G.largestInducedBipartiteSubgraphSize ≤ 2 * Y.card)
    (S : Finset V) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    (G.induce (S : Set V)ᶜ).Connected := by
  classical
  -- First, S ≠ univ (else G is complete and has a Hamiltonian path, contradicting hp2)
  have hSne : (Sᶜ : Finset V).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hSuniv : S = Finset.univ := by
      ext v; simp only [mem_univ, iff_true]
      by_contra hv; exact notMem_empty v (hemp ▸ mem_compl.mpr hv)
    let L : List V := Finset.univ.toList
    have hLne : L ≠ [] := by
      intro h0
      have hlen : L.length = Fintype.card V := by simp [L]
      rw [h0] at hlen; simp at hlen; omega
    have hLch : L.IsChain G.Adj := by
      have hpw : L.Pairwise (fun u v => u ≠ v) := nodup_toList Finset.univ
      exact List.Pairwise.isChain (List.Pairwise.imp (fun {u v} huv =>
        hS u (hSuniv ▸ mem_univ u) v (hSuniv ▸ mem_univ v) huv) hpw)
    have hle := pathCoverNumber_le_one_of_list G L hLne (nodup_toList Finset.univ) hLch
      (fun v => mem_toList.mpr (mem_univ v))
    omega
  -- Helper: for any disjoint split of Sᶜ with no crossing edges, every eligible independent
  -- set A (having ≤ 1 vertex in S) contains one of the two parts.
  have hsplit_sub : ∀ (A : Finset V), (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      G.largestInducedBipartiteSubgraphSize ≤ 2 * A.card →
      ∀ (C1 C2 : Finset V), Disjoint C1 C2 → C1 ∪ C2 = Sᶜ →
      (∀ u ∈ C1, ∀ v ∈ C2, ¬ G.Adj u v) → C1 ⊆ A ∨ C2 ⊆ A := by
    intro A hAind hAsize C1 C2 hCdisj hC12 hno
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    rw [Finset.not_subset] at h1 h2
    obtain ⟨x, hx1, hxA⟩ := h1
    obtain ⟨y, hy2, hyA⟩ := h2
    have hxy_ne : x ≠ y := fun heq => Finset.disjoint_left.mp hCdisj hx1 (heq ▸ hy2)
    have hxy_nadj : ¬ G.Adj x y := hno x hx1 y hy2
    obtain ⟨a, haA, b, hbA, hab_ne, hxa, hya, hxb, hyb⟩ :=
      hpair A hAind hAsize x y hxA hyA hxy_ne hxy_nadj
    have hmemS : ∀ z : V, G.Adj x z → G.Adj y z → z ∈ S := by
      intro z hxz hyz
      by_contra hzS
      have hzC : z ∈ C1 ∪ C2 := hC12.symm ▸ mem_compl.mpr hzS
      rcases mem_union.mp hzC with hz1 | hz2
      · exact hno z hz1 y hy2 hyz.symm
      · exact hno x hx1 z hz2 hxz
    exact hAind a haA b hbA (hS a (hmemS a hxa hya) b (hmemS b hxb hyb) hab_ne)
  -- Suppose G - S is not connected
  let T : Set V := (S : Set V)ᶜ
  let GS : SimpleGraph T := G.induce T
  have hneSub : Nonempty T := by
    obtain ⟨v0, hv0⟩ := hSne
    exact ⟨⟨v0, mem_compl.mp hv0⟩⟩
  by_contra hnotconn
  have hnotpre : ¬ GS.Preconnected := fun hp => hnotconn { preconnected := hp, nonempty := hneSub }
  unfold SimpleGraph.Preconnected at hnotpre
  push Not at hnotpre
  obtain ⟨u0, v0, hnotreach⟩ := hnotpre
  have huv_ne : u0.val ≠ v0.val := fun h => hnotreach (by rw [Subtype.ext h])
  let C1 : Finset V := Finset.univ.filter (fun w => ∃ hw : w ∈ (S : Set V)ᶜ, GS.Reachable u0 ⟨w, hw⟩)
  let C2 : Finset V := Sᶜ \ C1
  have hC1sub : C1 ⊆ Sᶜ := by
    intro w hw
    obtain ⟨hwS, _⟩ := (mem_filter.mp hw).2
    exact mem_compl.mpr hwS
  have hCdisj : Disjoint C1 C2 := disjoint_sdiff
  have hC12 : C1 ∪ C2 = Sᶜ := union_sdiff_of_subset hC1sub
  have hu0C1 : u0.val ∈ C1 := mem_filter.mpr ⟨mem_univ _, u0.property, Reachable.refl u0⟩
  have hv0C2 : v0.val ∈ C2 := by
    refine mem_sdiff.mpr ⟨mem_compl.mpr v0.property, ?_⟩
    intro h
    obtain ⟨_, hr⟩ := (mem_filter.mp h).2
    exact hnotreach hr
  have hno_cross : ∀ u ∈ C1, ∀ v ∈ C2, ¬ G.Adj u v := by
    intro u hu1 v hv2 hadj
    obtain ⟨huS, hru⟩ := (mem_filter.mp hu1).2
    have hvS : v ∈ (S : Set V)ᶜ := mem_compl.mp (mem_sdiff.mp hv2).1
    have hadj' : GS.Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
    have hrv : GS.Reachable u0 ⟨v, hvS⟩ := hru.trans hadj'.reachable
    exact (mem_sdiff.mp hv2).2 (mem_filter.mpr ⟨mem_univ _, hvS, hrv⟩)
  have hsubX := hsplit_sub X hXind hXsize C1 C2 hCdisj hC12 hno_cross
  have hsubY := hsplit_sub Y hYind hYsize C1 C2 hCdisj hC12 hno_cross
  -- Either (C1 ⊆ X ∧ C2 ⊆ Y) or (C1 ⊆ Y ∧ C2 ⊆ X)
  have hXY_parts : (C1 ⊆ X ∧ C2 ⊆ Y) ∨ (C1 ⊆ Y ∧ C2 ⊆ X) := by
    rcases hsubX with h1X | h2X <;> rcases hsubY with h1Y | h2Y
    · exact (Finset.disjoint_left.mp hXY (h1X hu0C1) (h1Y hu0C1)).elim
    · exact Or.inl ⟨h1X, h2Y⟩
    · exact Or.inr ⟨h1Y, h2X⟩
    · exact (Finset.disjoint_left.mp hXY (h2X hv0C2) (h2Y hv0C2)).elim
  -- There are NO edges inside Sᶜ at all
  have hno_Sc : ∀ u ∈ Sᶜ, ∀ v ∈ Sᶜ, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu12 : u ∈ C1 ∪ C2 := hC12.symm ▸ hu
    have hv12 : v ∈ C1 ∪ C2 := hC12.symm ▸ hv
    rcases mem_union.mp hu12 with hu1 | hu2 <;> rcases mem_union.mp hv12 with hv1 | hv2
    · rcases hXY_parts with ⟨h1X, _⟩ | ⟨h1Y, _⟩
      · exact hXind u (h1X hu1) v (h1X hv1) huv
      · exact hYind u (h1Y hu1) v (h1Y hv1) huv
    · exact hno_cross u hu1 v hv2 huv
    · exact hno_cross v hv1 u hu2 huv.symm
    · rcases hXY_parts with ⟨_, h2Y⟩ | ⟨_, h2X⟩
      · exact hYind u (h2Y hu2) v (h2Y hv2) huv
      · exact hXind u (h2X hu2) v (h2X hv2) huv
  -- Show Sᶜ = {u0.val, v0.val}
  have hSc_eq : Sᶜ = {u0.val, v0.val} := by
    ext w
    simp only [mem_insert, mem_singleton]
    constructor
    · intro hwSc
      by_contra hne
      push Not at hne
      obtain ⟨hwu, hwv⟩ := hne
      let D1 : Finset V := {w}
      let D2 : Finset V := Sᶜ.erase w
      have hDdisj : Disjoint D1 D2 := Finset.disjoint_singleton_left.mpr (notMem_erase w Sᶜ)
      have hD12 : D1 ∪ D2 = Sᶜ := by
        rw [Finset.singleton_union, insert_erase hwSc]
      have hDno : ∀ a ∈ D1, ∀ b ∈ D2, ¬ G.Adj a b := fun a ha b hb =>
        hno_Sc a (mem_singleton.mp ha ▸ hwSc) b (mem_of_mem_erase hb)
      have huD2 : u0.val ∈ D2 := mem_erase.mpr ⟨hwu.symm, mem_compl.mpr u0.property⟩
      have hvD2 : v0.val ∈ D2 := mem_erase.mpr ⟨hwv.symm, mem_compl.mpr v0.property⟩
      have hD2notX : ¬ D2 ⊆ X := by
        intro hsub
        rcases hXY_parts with ⟨_, h2Y⟩ | ⟨h1Y, _⟩
        · exact Finset.disjoint_left.mp hXY (hsub hvD2) (h2Y hv0C2)
        · exact Finset.disjoint_left.mp hXY (hsub huD2) (h1Y hu0C1)
      have hD2notY : ¬ D2 ⊆ Y := by
        intro hsub
        rcases hXY_parts with ⟨h1X, _⟩ | ⟨_, h2X⟩
        · exact Finset.disjoint_left.mp hXY (h1X hu0C1) (hsub huD2)
        · exact Finset.disjoint_left.mp hXY (h2X hv0C2) (hsub hvD2)
      have hwX : w ∈ X := (hsplit_sub X hXind hXsize D1 D2 hDdisj hD12 hDno).resolve_right hD2notX
        (mem_singleton_self w)
      have hwY : w ∈ Y := (hsplit_sub Y hYind hYsize D1 D2 hDdisj hD12 hDno).resolve_right hD2notY
        (mem_singleton_self w)
      exact Finset.disjoint_left.mp hXY hwX hwY
    · rintro (rfl | rfl)
      · exact mem_compl.mpr u0.property
      · exact mem_compl.mpr v0.property
  let v1 : V := u0.val
  let v2 : V := v0.val
  have hv1S : v1 ∉ S := u0.property
  have hv2S : v2 ∉ S := v0.property
  have hv12_nadj : ¬ G.Adj v1 v2 := hno_Sc v1 (mem_compl.mpr hv1S) v2 (mem_compl.mpr hv2S)
  -- Find s1 ∈ S adjacent to v1
  have hs1_ex : ∃ s1 ∈ S, G.Adj v1 s1 := by
    obtain ⟨w⟩ := hconn v1 v2
    obtain ⟨s1, hadj⟩ := walk_first_step w huv_ne
    refine ⟨s1, ?_, hadj⟩
    by_contra hs1
    have hs1c : s1 ∈ ({v1, v2} : Finset V) := hSc_eq ▸ mem_compl.mpr hs1
    rcases mem_insert.mp hs1c with rfl | h2
    · exact hadj.ne rfl
    · exact hv12_nadj (mem_singleton.mp h2 ▸ hadj)
  obtain ⟨s1, hs1S, hv1s1⟩ := hs1_ex
  -- Find s2 ∈ S with s2 ≠ s1 adjacent to v2 using 2-connectedness at s1
  have hs2_ex : ∃ s2 ∈ S, s2 ≠ s1 ∧ G.Adj s2 v2 := by
    have hv1_ne_s1 : v1 ∈ ({s1}ᶜ : Set V) := fun h => hv1S (h ▸ hs1S)
    have hv2_ne_s1 : v2 ∈ ({s1}ᶜ : Set V) := fun h => hv2S (h ▸ hs1S)
    obtain ⟨w⟩ := h2conn s1 ⟨v2, hv2_ne_s1⟩ ⟨v1, hv1_ne_s1⟩
    have hsub_ne : (⟨v2, hv2_ne_s1⟩ : ({s1}ᶜ : Set V)) ≠ ⟨v1, hv1_ne_s1⟩ :=
      fun h => huv_ne (congrArg Subtype.val h).symm
    obtain ⟨s2, hadj⟩ := walk_first_step w hsub_ne
    have hs2_ne : s2.val ≠ s1 := s2.property
    have hadjG : G.Adj v2 s2.val := hadj
    refine ⟨s2.val, ?_, hs2_ne, hadjG.symm⟩
    by_contra hs2
    have hs2c : s2.val ∈ ({v1, v2} : Finset V) := hSc_eq ▸ mem_compl.mpr hs2
    rcases mem_insert.mp hs2c with h1 | h2
    · exact hv12_nadj (h1 ▸ hadjG).symm
    · exact hadjG.ne (mem_singleton.mp h2).symm
  obtain ⟨s2, hs2S, hs2_ne_s1, hs2v2⟩ := hs2_ex
  -- Build Hamiltonian path [v1, s1] ++ mid ++ [s2, v2]
  let midS : Finset V := (S.erase s1).erase s2
  let mid : List V := midS.toList
  let L : List V := [v1, s1] ++ mid ++ [s2, v2]
  have hmid_subS : ∀ w ∈ mid, w ∈ S := fun w hw =>
    mem_of_mem_erase (mem_of_mem_erase (mem_toList.mp hw))
  have hmid_ne1 : ∀ w ∈ mid, w ≠ s1 := fun w hw =>
    ne_of_mem_erase (mem_of_mem_erase (mem_toList.mp hw))
  have hmid_ne2 : ∀ w ∈ mid, w ≠ s2 := fun w hw =>
    ne_of_mem_erase (mem_toList.mp hw)
  have hL_ch : L.IsChain G.Adj := by
    have hmid_ch : mid.IsChain G.Adj := by
      have hpw : mid.Pairwise (fun a b => a ≠ b) := nodup_toList midS
      exact List.Pairwise.isChain (List.Pairwise.imp_of_mem (fun {a b} ha hb hab =>
        hS a (hmid_subS a ha) b (hmid_subS b hb) hab) hpw)
    have h1 : ([v1, s1] ++ mid).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨List.isChain_pair.mpr hv1s1, hmid_ch, ?_⟩
      intro a ha b hb
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
      subst ha
      have hb_mem : b ∈ mid := List.mem_of_head? hb
      exact hS s1 hs1S b (hmid_subS b hb_mem) (hmid_ne1 b hb_mem).symm
    rw [List.isChain_append]
    refine ⟨h1, List.isChain_pair.mpr hs2v2, ?_⟩
    intro a ha b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    by_cases hmid0 : mid = []
    · rw [hmid0, List.append_nil] at ha
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact hS s1 hs1S s2 hs2S hs2_ne_s1.symm
    · rw [List.getLast?_append_of_ne_nil _ hmid0] at ha
      have ha_mem : a ∈ mid := List.mem_of_getLast? ha
      exact hS a (hmid_subS a ha_mem) s2 hs2S (hmid_ne2 a ha_mem)
  have hL_nd : L.Nodup := by
    have hv1_ne_s1 : v1 ≠ s1 := fun h => hv1S (h ▸ hs1S)
    have hv1_ne_s2 : v1 ≠ s2 := fun h => hv1S (h ▸ hs2S)
    have hv2_ne_s1 : v2 ≠ s1 := fun h => hv2S (h ▸ hs1S)
    have hv2_ne_s2 : v2 ≠ s2 := fun h => hv2S (h ▸ hs2S)
    dsimp [L]
    rw [List.nodup_cons, List.nodup_cons, List.nodup_append]
    refine ⟨?_, ?_, nodup_toList midS, ?_, ?_⟩
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      rintro (h | h | h | h)
      · exact hv1_ne_s1 h
      · exact hv1S (hmid_subS v1 h)
      · exact hv1_ne_s2 h
      · exact huv_ne h
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact hmid_ne1 s1 h rfl
      · exact hs2_ne_s1.symm h
      · exact hv2_ne_s1.symm h
    · rw [List.nodup_cons, List.mem_singleton]; exact ⟨hv2_ne_s2.symm, List.nodup_singleton _⟩
    · intro a ha b hb h; subst h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h2 | h2
      · exact hmid_ne2 a ha h2
      · exact hv2S (h2 ▸ hmid_subS a ha)
  have hL_mem : ∀ w : V, w ∈ L := by
    intro w
    dsimp [L]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    by_cases hwS : w ∈ S
    · by_cases h1 : w = s1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : w = s2
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
        · exact Or.inr (Or.inr (Or.inl (mem_toList.mpr (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hwS⟩⟩))))
    · have hwc : w ∈ ({v1, v2} : Finset V) := hSc_eq ▸ mem_compl.mpr hwS
      rcases mem_insert.mp hwc with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_singleton.mp h2))))
  have hL_ne : L ≠ [] := by simp [L]
  have hle := pathCoverNumber_le_one_of_list G L hL_ne hL_nd hL_ch hL_mem
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1.H1 := by
  intro hlow2 hlow3 V instF instD G hn hconn h2conn hnb hscat hbp hcp hp3 _ hpair
  classical
  by_contra hfail
  push Not at hfail
  have hbf : G.largestInducedBipartiteSubgraphSize + 2 ≤ 2 * G.largestInducedForestSize :=
    bip_add_two_le_two_forest G hnb
  have hind_le : ∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card + 1 ≤ G.largestInducedForestSize :=
    indep_add_one_le_forest_of_nonbip G hnb
  have hp1 : 1 ≤ G.pathCoverNumber := one_le_pathCoverNumber G (by omega)
  have htight_obs :
      (∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
        A.card + 1 = G.largestInducedForestSize →
        (∀ x y : V, x ∉ A → y ∉ A → x ≠ y → ¬ G.Adj x y →
          ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ G.Adj x a ∧ G.Adj y a ∧ G.Adj x b ∧ G.Adj y b) ∧
        (∀ x y : V, x ∉ A → y ∉ A → G.Adj x y →
          ∃ a ∈ A, G.Adj x a ∧ G.Adj y a) ∧
        (∀ I : Finset V, Disjoint A I → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 2 ≤ I.card →
          I.card ≤ Set.ncard {a : V | a ∈ A ∧ 2 ≤ Set.ncard {u : V | u ∈ I ∧ G.Adj a u}}) ∧
        (∀ U : Finset V, Disjoint A U → (∀ u ∈ U, ∀ v ∈ U, ¬ G.Adj u v) →
          Set.ncard {a : V | a ∈ A ∧ ∃ u ∈ U, G.Adj a u} = U.card →
          ∀ d ∈ A, (∃ u ∈ U, G.Adj d u) →
          ∀ w : V, w ∉ A → w ∉ U → (∀ u ∈ U, ¬ G.Adj w u) → G.Adj d w)) := by
    intro A hAind hAcard
    have hAsize : G.largestInducedBipartiteSubgraphSize ≤ 2 * A.card := by omega
    exact ⟨hpair A hAind hAsize,
      fun x y hx hy hxy => adj_common_neighbor_of_tight G A hAind hAcard hx hy hxy,
      fun I hdisj hI hI2 => card_two_neighbors_ge_of_tight G A hAind hAcard I hdisj hI hI2,
      fun U hdisj hU htight d hdA hdU w hwA hwU hwno =>
        hall_tight_swap_adj G hpair A hAind hAsize U hdisj hU htight hdA hdU hwA hwU hwno⟩
  have hf_pos : 1 ≤ G.largestInducedForestSize := by
    have := hind_le ∅ (by simp)
    omega
  have halpha_le : ∀ A : Finset V, (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) →
      A.card ≤ G.largestInducedForestSize - 1 := by
    intro A hAind
    have := hind_le A hAind
    omega
  -- Common non-complete bipartite core check (works for both p=2 and p=3!)
  have hnoncomp : 2 ≤ G.pathCoverNumber →
      2 * G.largestInducedForestSize ≤ G.largestInducedBipartiteSubgraphSize + 3 →
      ∀ B : Finset V, (G.induce (B : Set V)).IsBipartite →
        B.card = G.largestInducedBipartiteSubgraphSize →
        ∀ X Y : Finset V, Disjoint X Y → X ∪ Y = B →
          (∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b) → (∀ a ∈ Y, ∀ b ∈ Y, ¬ G.Adj a b) →
          ∃ x ∈ X, ∃ y ∈ Y, ¬ G.Adj x y := by
    intro hp2 h2fle B hBbip hBcard X Y hXY hXYB hXind hYind
    by_contra hall
    push Not at hall
    have hXYsum : X.card + Y.card = G.largestInducedBipartiteSubgraphSize := by
      rw [← card_union_of_disjoint hXY, hXYB, hBcard]
    have hXle := halpha_le X hXind
    have hYle := halpha_le Y hYind
    have hZne : (X ∪ Y)ᶜ.Nonempty := by
      rw [hXYB]
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hBuniv : B = Finset.univ := by
        ext v; simp only [mem_univ, iff_true]
        by_contra hv; exact notMem_empty v (hemp ▸ mem_compl.mpr hv)
      apply hnb
      obtain ⟨c, hc⟩ := (induce_isBipartite_iff_exists_coloring G B).mp hBbip
      refine ⟨SimpleGraph.Coloring.mk c ?_⟩
      intro u v huv
      exact hc u (hBuniv ▸ mem_univ u) v (hBuniv ▸ mem_univ v) huv
    set m := G.largestInducedForestSize - 1
    have hcases : (X.card = m ∧ m - 1 ≤ Y.card ∧ Y.card ≤ m) ∨
        (Y.card = m ∧ m - 1 ≤ X.card ∧ X.card ≤ m) := by omega
    rcases hcases with ⟨hXm, hYlo, hYhi⟩ | ⟨hYm, hXlo, hXhi⟩
    · have hle := pathCover_le_one_of_complete_bipartite_core G m halpha_le X Y hXY
        hXind hYind hXm hYlo hYhi hall hZne
      omega
    · have hZne' : (Y ∪ X)ᶜ.Nonempty := by rw [union_comm]; exact hZne
      have hle := pathCover_le_one_of_complete_bipartite_core G m halpha_le Y X hXY.symm
        hYind hXind hYm hXlo hXhi (fun y hy x hx => (hall x hx y hy).symm) hZne'
      omega
  -- Case split on p(G) ∈ {1, 2, 3}
  have hp_cases : G.pathCoverNumber = 1 ∨ G.pathCoverNumber = 2 ∨ G.pathCoverNumber = 3 := by omega
  rcases hp_cases with hp_eq1 | hp_eq2 | hp_eq3
  · omega
  · -- Case p(G) = 2
    have htight2 : G.largestInducedBipartiteSubgraphSize + 2 = 2 * G.largestInducedForestSize := by
      omega
    have hnocl : ∀ S : Finset V, (∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) →
        (G.induce (S : Set V)ᶜ).Connected := by
      obtain ⟨B, hBbip, hBcard⟩ := nb0_exists_bip G
      obtain ⟨X, Y, hXY, hXYB, hXind, hYind⟩ := exists_bipartition_of_isBipartite G B hBbip
      have hXYsum : X.card + Y.card = G.largestInducedBipartiteSubgraphSize := by
        rw [← card_union_of_disjoint hXY, hXYB, hBcard]
      have hXle := hind_le X hXind
      have hYle := hind_le Y hYind
      have hXsize : G.largestInducedBipartiteSubgraphSize ≤ 2 * X.card := by omega
      have hYsize : G.largestInducedBipartiteSubgraphSize ≤ 2 * Y.card := by omega
      intro S hS
      exact connected_compl_of_clique G hn hconn h2conn (by omega) hpair X Y hXY
        hXind hYind hXsize hYsize S hS
    have hle1 := hlow2 V G hn hconn h2conn hnb (by omega)
      (fun S => by have := hscat S; omega) htight2 hind_le
      (fun B hBbip hBcard =>
        ⟨by have := hbp B hBbip hBcard; omega,
         hcp B hBbip hBcard,
         hnoncomp (by omega) (by omega) B hBbip hBcard⟩)
      hnocl htight_obs
    omega
  · -- Case p(G) = 3
    have hle2 := hlow3 V G hn hconn h2conn hnb (by omega)
      (fun S => by have := hscat S; omega) hbf (by omega) hind_le
      (fun B hBbip hBcard =>
        ⟨by have := hbp B hBbip hBcard; omega,
         hcp B hBbip hBcard,
         hnoncomp (by omega) (by omega) B hBbip hBcard⟩)
      htight_obs
    omega

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H2_R1_H2_R1_H1_R1
