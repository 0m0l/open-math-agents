import OMAReductions.R_wp_overfull_conjecture_R3_H2_R1

/-!
The Overfull Conjecture at the base level `Δ = ⌊n/3⌋ + 1` (step `R3.H2.R1.H2`) reduced to four
statements about critical and regular graphs (Theorem 1 of the tight-case analysis:
OC ⇔ TC-crit ∧ CT1 ∧ RBL ∧ RBL₃). Throughout, a graph `K` is `D`-critical if its line graph is
not `D`-colourable but that of every `K - uv` is, and odd sets are counted by ordered adjacent
pairs: `2 e(S) = #{(a, b) ∈ S × S | a ~ b}`.

* `H1` (TC-crit): a `D`-critical graph with `Δ(K) ≤ D`, no isolated vertex, `n < 3D` and
  `2 e(S) ≤ D (|S| - 1)` for every odd `S` (no overfull subgraph) is tight from below: `n` is odd
  and `2 e ≥ D (n - 1)`.
* `H2` (CT1): such a graph that is tight (`n` odd, `2 e = D (n - 1)`) has every deficiency
  `D - d(v) ≤ 1`.
* `H3` (RBL): a `D`-regular graph of even order `N < 3D` with every odd cut of size `≥ D` is
  `D`-edge-colourable (1-factorable).
* `H4` (RBL₃): the same at order `N = 3D`.

All four are restricted to the range of the parent step: `n < 2^99` in `H1`, `H2`, and `N ≤ 2^99` in
`H3`, `H4` (the regular graph built in `main` is `K` plus one vertex).

Each is a consequence of the Overfull Conjecture (with Vizing's theorem): under OC the hypotheses
of `H1` and `H2` are never met (a `D`-critical graph with `Δ(K) ≤ D` has `Δ(K) = D` by Vizing, is
class 2 with `D > n/3`, hence has an overfull subgraph of maximum degree `D`, i.e. an odd set with
`2 e(S) > D (|S| - 1)`); `H3` is OC for a regular graph (an overfull subgraph of maximum degree `D`
would be an odd set with cut `< D`); for `H4`, OC colours `R - z` (tight, `D > (3D - 1)/3`), each
colour then misses exactly one vertex, the `D` neighbours of `z` pairwise, and `z` is coloured.

`main` (no Vizing): if `G` has no overfull subgraph `S` with `Δ(S) = Δ(G) = D`, every odd set has
`2 e(S) ≤ D (|S| - 1)` (`overfull_of_pairs`: else the subgraph induced on `S` is overfull with
`Δ(S) = D`). Take `K ≤ G` not `D`-edge-colourable with fewest edges; it is `D`-critical (by
minimality; `K`'s own maximum degree is only `≤ D`, which is all the holes assume). Restrict `K`
to its non-isolated vertices (`restrict_false`), so `n_K ≤ n < 3D`. `H1` and the odd-set bound at
`V(K)` make `K` tight, `H2` bounds the deficiencies by one, and `K + z` (`z` joined to the `D`
deficient vertices) is a simple `D`-regular graph of even order `n_K + 1 ≤ 3D` whose odd cuts are
`≥ D` (an odd set avoiding `z` has cut `D|S| - 2 e(S) ≥ D`; one containing `z` has an odd
complement avoiding `z`). `H3`/`H4` colour `K + z`, and the colouring restricts to `K`
(`ext_false`), a contradiction. Edge colourings are handled as colour functions on ordered
adjacent pairs (`lc_iff`).
-/

namespace OMA.R_wp_overfull_conjecture_R3_H2_R1_H2_R1

open Finset

/-- **TC-crit** (open): a `D`-critical graph `K` (its line graph is not `D`-colourable, but that of
every `K - uv` is) with `Δ(K) ≤ D`, no isolated vertex, `n < 3D` (and `n < 2^99`), and no
overfull odd set (`2 e(S) ≤ D (|S| - 1)` for every odd `S`, counting ordered adjacent pairs) has
odd order and `2 e ≥ D (n - 1)`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj] (D : ℕ),
    Fintype.card V < 2 ^ 99 → Fintype.card V < 3 * D → K.maxDegree ≤ D →
    (∀ v, ∃ w, K.Adj v w) → ¬ K.lineGraph.Colorable D →
    (∀ u v, K.Adj u v → (K.deleteEdges {s(u, v)}).lineGraph.Colorable D) →
    (∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => K.Adj p.1 p.2).card ≤ D * (S.card - 1)) →
    Odd (Fintype.card V) ∧ D * (Fintype.card V - 1) ≤ ∑ v, K.degree v

/-- **CT1** (open): a graph as in `H1` that is moreover tight (`n` odd, `2 e = D (n - 1)`) has
every vertex of degree `≥ D - 1`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (K : SimpleGraph V) [DecidableRel K.Adj] (D : ℕ),
    Fintype.card V < 2 ^ 99 → Fintype.card V < 3 * D → K.maxDegree ≤ D →
    (∀ v, ∃ w, K.Adj v w) → ¬ K.lineGraph.Colorable D →
    (∀ u v, K.Adj u v → (K.deleteEdges {s(u, v)}).lineGraph.Colorable D) →
    (∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => K.Adj p.1 p.2).card ≤ D * (S.card - 1)) →
    Odd (Fintype.card V) → ∑ v, K.degree v = D * (Fintype.card V - 1) →
    ∀ v, D ≤ K.degree v + 1

/-- **RBL** (open): a `D`-regular graph of even order `N < 3D` (`N ≤ 2^99`) in which every odd
vertex set has at least `D` edges leaving it is `D`-edge-colourable. -/
def H3 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (R : SimpleGraph W) [DecidableRel R.Adj] (D : ℕ),
    Fintype.card W ≤ 2 ^ 99 → Even (Fintype.card W) → Fintype.card W < 3 * D →
    (∀ v, R.degree v = D) →
    (∀ S : Finset W, Odd S.card → D ≤ ((S ×ˢ Sᶜ).filter fun p => R.Adj p.1 p.2).card) →
    R.lineGraph.Colorable D

/-- **RBL₃** (open): the same as `H3` at order `N = 3D`. -/
def H4 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (R : SimpleGraph W) [DecidableRel R.Adj] (D : ℕ),
    Fintype.card W ≤ 2 ^ 99 → Even (Fintype.card W) → Fintype.card W = 3 * D →
    (∀ v, R.degree v = D) →
    (∀ S : Finset W, Odd S.card → D ≤ ((S ×ˢ Sᶜ).filter fun p => R.Adj p.1 p.2).card) →
    R.lineGraph.Colorable D

/-- Colourings of the line graph with `k` colours, as colour functions on ordered adjacent pairs. -/
theorem lc_iff {X : Type} (H : SimpleGraph X) (k : ℕ) :
    H.lineGraph.Colorable k ↔ ∃ f : X → X → ℕ, (∀ u v, H.Adj u v → f u v = f v u ∧ f u v < k) ∧
      ∀ u v w, H.Adj u v → H.Adj u w → v ≠ w → f u v ≠ f u w := by
  classical
  constructor
  · rintro ⟨c⟩
    refine ⟨fun u v => if h : H.Adj u v then ((c ⟨s(u, v), h⟩ : Fin k) : ℕ) else 0, ?_, ?_⟩
    · intro u v h
      have h' : H.Adj v u := h.symm
      simp only [dif_pos h, dif_pos h']
      refine ⟨?_, (c _).2⟩
      have : (⟨s(u, v), h⟩ : H.edgeSet) = ⟨s(v, u), h'⟩ := Subtype.ext Sym2.eq_swap
      rw [this]
    · intro u v w h1 h2 hvw
      simp only [dif_pos h1, dif_pos h2]
      intro heq
      have hne : (⟨s(u, v), h1⟩ : H.edgeSet) ≠ ⟨s(u, w), h2⟩ := by
        intro h
        exact hvw (Sym2.congr_right.1 (congrArg Subtype.val h))
      have hadj : H.lineGraph.Adj ⟨s(u, v), h1⟩ ⟨s(u, w), h2⟩ := by
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        exact ⟨hne, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u w⟩
      exact c.valid hadj (Fin.ext heq)
  · rintro ⟨f, hf, hp⟩
    have key : ∀ e : H.edgeSet, ∃ i : Fin k, ∀ u v, (e : Sym2 X) = s(u, v) → f u v = i := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h a b =>
        refine ⟨⟨f a b, (hf a b he).2⟩, fun u v huv => ?_⟩
        simp only
        rcases Sym2.eq_iff.1 huv.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hf v u he).1.symm
    refine ⟨SimpleGraph.Coloring.mk (fun e => (key e).choose) ?_⟩
    intro e₁ e₂ hadj heq
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne, x, hx1, hx2⟩ := hadj
    obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.1 hx1
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 hx2
    have m1 := (key e₁).choose_spec x a ha
    have m2 := (key e₂).choose_spec x b hb
    have hxa : H.Adj x a := by rw [← SimpleGraph.mem_edgeSet, ← ha]; exact e₁.2
    have hxb : H.Adj x b := by rw [← SimpleGraph.mem_edgeSet, ← hb]; exact e₂.2
    have hab : a ≠ b := by
      rintro rfl
      exact hne (Subtype.ext (ha.trans hb.symm))
    exact hp x a b hxa hxb hab (by rw [m1, m2]; exact congrArg _ heq)

theorem deg_sum {X : Type} [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (v : X) :
    H.degree v = ∑ w, if H.Adj v w then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]

theorem pairs_sum {X : Type} (H : SimpleGraph X) [DecidableRel H.Adj] (S T : Finset X) :
    ((S ×ˢ T).filter fun p => H.Adj p.1 p.2).card =
      ∑ v ∈ S, ∑ w ∈ T, if H.Adj v w then 1 else 0 := by
  rw [card_filter, sum_product]

theorem deg_split {X : Type} [Fintype X] [DecidableEq X] (H : SimpleGraph X) [DecidableRel H.Adj]
    (S : Finset X) :
    ∑ v ∈ S, H.degree v = ((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card +
      ((S ×ˢ Sᶜ).filter fun p => H.Adj p.1 p.2).card := by
  rw [pairs_sum, pairs_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [deg_sum, sum_add_sum_compl]

theorem pairs_swap {X : Type} (H : SimpleGraph X) [DecidableRel H.Adj] (S T : Finset X) :
    ((S ×ˢ T).filter fun p => H.Adj p.1 p.2).card =
      ((T ×ˢ S).filter fun p => H.Adj p.1 p.2).card := by
  rw [pairs_sum, pairs_sum, sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => if_congr (H.adj_comm _ _) rfl rfl

theorem mul_pred_le (c D : ℕ) (h : D ≤ c) : c * (D - 1) ≤ D * (c - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  cases D with
  | zero => simp
  | succ d =>
    have e2 : d + 1 + k - 1 = d + k := by omega
    rw [Nat.add_sub_cancel, e2]
    nlinarith

open Classical in
theorem sub_max_eq {V : Type} [Fintype V] {G : SimpleGraph V} (X : G.Subgraph) :
    OMA.S_wp_overfull_conjecture.subMaxDegree X = X.spanningCoe.maxDegree := by
  unfold OMA.S_wp_overfull_conjecture.subMaxDegree
  have hdeg : ∀ v (hv : v ∈ X.verts), X.coe.degree ⟨v, hv⟩ = X.spanningCoe.degree v := by
    intro v hv
    rw [SimpleGraph.Subgraph.coe_degree, SimpleGraph.Subgraph.degree_spanningCoe]
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    rintro ⟨v, hv⟩
    convert X.spanningCoe.degree_le_maxDegree v using 1
    convert hdeg v hv
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    by_cases hv : v ∈ X.verts
    · convert X.coe.degree_le_maxDegree ⟨v, hv⟩ using 1
      convert (hdeg v hv).symm
    · rw [SimpleGraph.Subgraph.degree_spanningCoe,
        SimpleGraph.Subgraph.degree_of_notMem_verts hv]
      exact Nat.zero_le _

/-- An odd set spanning more than `Δ (|S| - 1)` ordered adjacent pairs gives an overfull subgraph
of maximum degree `Δ` (the subgraph induced on `S`). -/
theorem overfull_of_pairs {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hS : Odd S.card)
    (hlt : G.maxDegree * (S.card - 1) < ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card) :
    ∃ X : G.Subgraph, OMA.S_wp_overfull_conjecture.IsOverfull X ∧
      OMA.S_wp_overfull_conjecture.subMaxDegree X = G.maxDegree := by
  classical
  set X : G.Subgraph := (⊤ : G.Subgraph).induce (S : Set V) with hXdef
  have hadj : ∀ v w, X.spanningCoe.Adj v w ↔ (v ∈ S ∧ w ∈ S ∧ G.Adj v w) := by
    intro v w
    show (v ∈ (S : Set V) ∧ w ∈ (S : Set V) ∧ G.Adj v w) ↔ _
    simp only [mem_coe]
  have sub_max := sub_max_eq X
  have edges_ncard : X.edgeSet.ncard = X.spanningCoe.edgeFinset.card := by
    rw [← SimpleGraph.Subgraph.edgeSet_spanningCoe, ← SimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset]
  set D := G.maxDegree with hD
  set P := ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card with hP
  have hdeg : ∀ v, X.spanningCoe.degree v =
      if v ∈ S then ∑ w ∈ S, (if G.Adj v w then 1 else 0) else 0 := by
    intro v
    rw [deg_sum, ← sum_add_sum_compl S]
    have h0 : ∑ w ∈ Sᶜ, (if X.spanningCoe.Adj v w then 1 else 0) = 0 :=
      sum_eq_zero fun w hw => if_neg fun h => (mem_compl.1 hw) ((hadj v w).1 h).2.1
    rw [h0, add_zero]
    split_ifs with hv
    · exact sum_congr rfl fun w hw => if_congr (by rw [hadj]; simp [hv, hw]) rfl rfl
    · exact sum_eq_zero fun w _ => if_neg fun h => hv ((hadj v w).1 h).1
  have hsum : ∑ v, X.spanningCoe.degree v = P := by
    rw [hP, pairs_sum]
    simp_rw [hdeg]
    rw [sum_ite_mem]
    simp
  have h2E : 2 * X.spanningCoe.edgeFinset.card = P := by
    rw [← hsum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hin : ∀ v ∈ S, ∑ w ∈ S, (if G.Adj v w then 1 else 0) ≤ S.card - 1 := by
    intro v hv
    rw [← card_filter, ← card_erase_of_mem hv]
    apply card_le_card
    intro w hw
    rw [mem_filter] at hw
    exact mem_erase.2 ⟨fun h => G.irrefl (h ▸ hw.2), hw.1⟩
  set m := X.spanningCoe.maxDegree with hm
  have hm_le : m ≤ D := by
    apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    exact (SimpleGraph.degree_le_of_le X.spanningCoe_le).trans (G.degree_le_maxDegree v)
  have hPsum : P = ∑ v ∈ S, ∑ w ∈ S, (if G.Adj v w then 1 else 0) := by rw [hP, pairs_sum]
  have hm_eq : m = D := by
    refine le_antisymm hm_le (not_lt.1 fun hlt' => ?_)
    have hb1 : P ≤ S.card * m := by
      rw [hPsum]
      calc ∑ v ∈ S, ∑ w ∈ S, (if G.Adj v w then 1 else 0) ≤ ∑ v ∈ S, m := by
            refine sum_le_sum fun v hv => ?_
            have h := hdeg v
            rw [if_pos hv] at h
            rw [← h]
            exact X.spanningCoe.degree_le_maxDegree v
        _ = S.card * m := by rw [sum_const, smul_eq_mul]
    have hb2 : P ≤ S.card * (S.card - 1) := by
      rw [hPsum]
      calc ∑ v ∈ S, ∑ w ∈ S, (if G.Adj v w then 1 else 0) ≤ ∑ v ∈ S, (S.card - 1) :=
            sum_le_sum hin
        _ = S.card * (S.card - 1) := by rw [sum_const, smul_eq_mul]
    rcases le_or_gt S.card D with hc | hc
    · have : S.card * (S.card - 1) ≤ D * (S.card - 1) := Nat.mul_le_mul_right _ hc
      omega
    · have h1 : S.card * m ≤ S.card * (D - 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : S.card * (D - 1) ≤ D * (S.card - 1) := mul_pred_le _ _ hc.le
      omega
  refine ⟨X, ?_, by rw [sub_max, hm_eq]⟩
  unfold OMA.S_wp_overfull_conjecture.IsOverfull
  rw [sub_max, hm_eq, edges_ncard]
  have hV : X.verts.ncard = S.card := Set.ncard_coe_finset S
  rw [hV]
  obtain ⟨a, ha⟩ := hS
  rw [ha] at hlt
  have : (2 * a + 1) / 2 = a := by omega
  rw [ha, this]
  have h3 : D * (2 * a + 1 - 1) = 2 * (D * a) := by rw [Nat.add_sub_cancel]; ring
  rw [h3, ← h2E] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- `K + z`: the regular graph obtained by joining a new vertex `z = none` to the deficient
vertices is `Δ`-edge-colourable by `H3`/`H4`, so `K` is. -/
theorem ext_false (h3 : H3) (h4 : H4) {W : Type} [Fintype W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (D : ℕ) (R : SimpleGraph (Option W))
    [DecidableRel R.Adj]
    (hRs : ∀ u v, R.Adj (some u) (some v) ↔ K.Adj u v)
    (hRn : ∀ v, R.Adj none (some v) ↔ K.degree v < D)
    (hRn' : ∀ v, R.Adj (some v) none ↔ K.degree v < D)
    (hRnn : ¬ R.Adj none none)
    (hn : Fintype.card W < 2 ^ 99) (h3D : Fintype.card W < 3 * D) (hOdd : Odd (Fintype.card W))
    (hdef : ∀ v, D ≤ K.degree v + 1) (hdle : ∀ v, K.degree v ≤ D)
    (hcount : ∑ v, (if K.degree v < D then 1 else 0) = D)
    (hodd : ∀ S : Finset W, Odd S.card →
      ((S ×ˢ S).filter fun p => K.Adj p.1 p.2).card ≤ D * (S.card - 1))
    (hc : ¬ K.lineGraph.Colorable D) : False := by
  classical
  have hRdeg : ∀ a, R.degree a = D := by
    intro a
    rw [deg_sum, Fintype.sum_option]
    cases a with
    | none =>
      rw [if_neg hRnn, zero_add, ← hcount]
      exact sum_congr rfl fun v _ => if_congr (hRn v) rfl rfl
    | some u =>
      have h : ∑ v, (if R.Adj (some u) (some v) then 1 else 0) = K.degree u := by
        rw [deg_sum]
        exact sum_congr rfl fun v _ => if_congr (hRs u v) rfl rfl
      rw [h, if_congr (hRn' u) rfl rfl]
      have := hdef u
      have := hdle u
      split_ifs <;> omega
  have hcardR : Fintype.card (Option W) = Fintype.card W + 1 := Fintype.card_option
  have hA : ∀ S : Finset (Option W), none ∉ S → Odd S.card →
      D ≤ ((S ×ˢ Sᶜ).filter fun p => R.Adj p.1 p.2).card := by
    intro S hS hSodd
    set T : Finset W := univ.filter (fun v => some v ∈ S) with hT
    have hST : S = T.map Function.Embedding.some := by
      ext a
      cases a with
      | none => simp [hS]
      | some v => simp [hT]
    have hsplit := deg_split R S
    rw [sum_congr rfl (fun a _ => hRdeg a), sum_const, smul_eq_mul] at hsplit
    have hpp : ((S ×ˢ S).filter fun p => R.Adj p.1 p.2).card =
        ((T ×ˢ T).filter fun p => K.Adj p.1 p.2).card := by
      rw [pairs_sum, pairs_sum, hST, sum_map]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_map]
      exact sum_congr rfl fun v _ => if_congr (hRs u v) rfl rfl
    have hcST : S.card = T.card := by rw [hST, card_map]
    have hTo := hodd T (hcST ▸ hSodd)
    rw [← hcST] at hTo
    have hpos : 1 ≤ S.card := hSodd.pos
    have : D * (S.card - 1) + D = S.card * D := by
      obtain ⟨c, hc'⟩ : ∃ c, S.card = c + 1 := ⟨_, (Nat.sub_add_cancel hpos).symm⟩
      rw [hc', Nat.add_sub_cancel]; ring
    omega
  have hcut : ∀ S : Finset (Option W), Odd S.card →
      D ≤ ((S ×ˢ Sᶜ).filter fun p => R.Adj p.1 p.2).card := by
    intro S hSodd
    by_cases hS : none ∈ S
    · have hc' : none ∉ Sᶜ := fun h => (mem_compl.1 h) hS
      have hoddc : Odd Sᶜ.card := by
        rw [card_compl, hcardR]
        exact Nat.Even.sub_odd (by rw [← hcardR]; exact card_le_univ S)
          (by rw [Nat.even_add_one, Nat.not_even_iff_odd]; exact hOdd) hSodd
      have h := hA Sᶜ hc' hoddc
      rw [compl_compl] at h
      rw [pairs_swap]
      exact h
    · exact hA S hS hSodd
  have hRcol : R.lineGraph.Colorable D := by
    have hev : Even (Fintype.card (Option W)) := by
      rw [hcardR, Nat.even_add_one, Nat.not_even_iff_odd]; exact hOdd
    have hb : Fintype.card (Option W) ≤ 2 ^ 99 := by rw [hcardR]; omega
    rcases Nat.lt_or_ge (Fintype.card (Option W)) (3 * D) with hl | hl
    · exact h3 (Option W) R D hb hev hl hRdeg hcut
    · exact h4 (Option W) R D hb hev (by rw [hcardR] at hl ⊢; omega) hRdeg hcut
  obtain ⟨f, hf, hp⟩ := (lc_iff R D).1 hRcol
  exact hc ((lc_iff K D).2 ⟨fun u v => f (some u) (some v), fun u v h => hf _ _ ((hRs u v).2 h),
    fun u v w h1 h2 hvw => hp _ _ _ ((hRs u v).2 h1) ((hRs u w).2 h2) (by simpa using hvw)⟩)

/-- The tight case (Theorem 1 (a) of DRAFT-TIGHTCASE): a critical graph as in `H1` is impossible,
given `H1`–`H4`: it is tight (`H1`), every deficiency is at most one (`H2`), and adding one vertex
`z` joined to the deficient vertices gives a `Δ`-regular graph of even order at most `3Δ` with all
odd cuts at least `Δ`, which `H3`/`H4` colour; restricting the colouring colours the graph. -/
theorem tight_false (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {W : Type} [Fintype W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (D : ℕ)
    (hn : Fintype.card W < 2 ^ 99) (h3D : Fintype.card W < 3 * D) (hmax : K.maxDegree ≤ D)
    (hiso : ∀ v, ∃ w, K.Adj v w) (hc : ¬ K.lineGraph.Colorable D)
    (hcrit : ∀ u v, K.Adj u v → (K.deleteEdges {s(u, v)}).lineGraph.Colorable D)
    (hodd : ∀ S : Finset W, Odd S.card →
      ((S ×ˢ S).filter fun p => K.Adj p.1 p.2).card ≤ D * (S.card - 1)) : False := by
  classical
  obtain ⟨hOdd, hge⟩ := h1 W K D hn h3D hmax hiso hc hcrit hodd
  have hle : ∑ v, K.degree v ≤ D * (Fintype.card W - 1) := by
    have h := hodd univ (by rwa [card_univ])
    rw [card_univ, pairs_sum] at h
    calc ∑ v, K.degree v = ∑ v, ∑ w, (if K.Adj v w then 1 else 0) :=
          sum_congr rfl fun v _ => deg_sum K v
      _ ≤ _ := h
  have heq : ∑ v, K.degree v = D * (Fintype.card W - 1) := le_antisymm hle hge
  have hdef := h2 W K D hn h3D hmax hiso hc hcrit hodd hOdd heq
  have hdle : ∀ v, K.degree v ≤ D := fun v => (K.degree_le_maxDegree v).trans hmax
  -- the number of deficient vertices is `Δ`
  have hcount : ∑ v, (if K.degree v < D then 1 else 0) = D := by
    have h : ∑ v, (K.degree v + if K.degree v < D then 1 else 0) = ∑ _v : W, D := by
      refine sum_congr rfl fun v _ => ?_
      have := hdef v
      have := hdle v
      split_ifs <;> omega
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, heq] at h
    have h1' : 1 ≤ Fintype.card W := hOdd.pos
    have : D * (Fintype.card W - 1) + D = Fintype.card W * D := by
      obtain ⟨c, hc'⟩ : ∃ c, Fintype.card W = c + 1 := ⟨_, (Nat.sub_add_cancel h1').symm⟩
      rw [hc', Nat.add_sub_cancel]; ring
    omega
  -- the regular graph `K + z`
  let R : SimpleGraph (Option W) :=
    { Adj := fun a b => match a, b with
        | some u, some v => K.Adj u v
        | none, some v => K.degree v < D
        | some u, none => K.degree u < D
        | none, none => False
      symm := ⟨fun a b h => by
        cases a <;> cases b
        · exact h
        · exact h
        · exact h
        · exact K.adj_symm h⟩
      loopless := by
        constructor
        intro a h
        cases a
        · exact h
        · exact K.irrefl h }
  exact ext_false h3 h4 K D R (fun _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun h => h) hn h3D hOdd hdef hdle hcount hodd hc

/-- Restricting a critical subgraph `K ≤ G` to its non-isolated vertices and applying
`tight_false`. -/
theorem restrict_false (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) {V : Type} [Fintype V]
    (G K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj] (D : ℕ)
    (hn : Fintype.card V < 2 ^ 99) (h3D : Fintype.card V < 3 * D) (hKG : K ≤ G)
    (hGdeg : ∀ v, G.degree v ≤ D)
    (hG : ∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card ≤ D * (S.card - 1))
    (hc : ¬ K.lineGraph.Colorable D)
    (hcrit : ∀ u v, K.Adj u v → (K.deleteEdges {s(u, v)}).lineGraph.Colorable D) : False := by
  classical
  set s : Set V := {v | ∃ w, K.Adj v w} with hs
  have mem_s : ∀ u v, K.Adj u v → u ∈ s ∧ v ∈ s := fun u v h => ⟨⟨v, h⟩, ⟨u, h.symm⟩⟩
  have hcardle : Fintype.card s ≤ Fintype.card V := Fintype.card_subtype_le _
  refine tight_false h1 h2 h3 h4 (K.induce s) D (hcardle.trans_lt hn) (hcardle.trans_lt h3D)
    ?_ ?_ ?_ ?_ ?_
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    calc (K.induce s).degree v
        = ∑ w ∈ (univ : Finset s).map (Function.Embedding.subtype _),
            (if K.Adj (v : V) w then 1 else 0) := by
          rw [deg_sum, sum_map]
          exact sum_congr rfl fun w _ => if_congr Iff.rfl rfl rfl
      _ ≤ ∑ w, (if K.Adj (v : V) w then 1 else 0) :=
          sum_le_sum_of_subset (subset_univ _)
      _ = K.degree v := (deg_sum K v).symm
      _ ≤ G.degree v := SimpleGraph.degree_le_of_le hKG
      _ ≤ D := hGdeg v
  · intro v
    obtain ⟨w, hw⟩ := v.2
    exact ⟨⟨w, (mem_s _ _ hw).2⟩, hw⟩
  · intro hcol
    obtain ⟨f, hf, hp⟩ := (lc_iff _ D).1 hcol
    apply hc
    refine (lc_iff K D).2 ⟨fun u v => if h : u ∈ s ∧ v ∈ s then f ⟨u, h.1⟩ ⟨v, h.2⟩ else 0,
      fun u v h => ?_, fun u v w h1 h2 hvw => ?_⟩
    · simp only [dif_pos (mem_s u v h), dif_pos (mem_s v u h.symm)]
      exact hf _ _ h
    · simp only [dif_pos (mem_s u v h1), dif_pos (mem_s u w h2)]
      exact hp _ _ _ h1 h2 fun h => hvw (congrArg Subtype.val h)
  · intro u v huv
    obtain ⟨f, hf, hp⟩ := (lc_iff _ D).1 (hcrit u v huv)
    have key : ∀ a b, ((K.induce s).deleteEdges {s(u, v)}).Adj a b →
        (K.deleteEdges {s((u : V), (v : V))}).Adj a b := by
      intro a b h
      rw [SimpleGraph.deleteEdges_adj] at h ⊢
      refine ⟨h.1, fun hm => h.2 ?_⟩
      rw [Set.mem_singleton_iff] at hm ⊢
      rcases Sym2.eq_iff.1 hm with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [Subtype.ext e1, Subtype.ext e2]
      · rw [Subtype.ext e1, Subtype.ext e2, Sym2.eq_swap]
    refine (lc_iff _ D).2 ⟨fun a b => f a b, fun a b h => hf _ _ (key a b h),
      fun a b c h1 h2 hbc => hp _ _ _ (key a b h1) (key a c h2) fun h => hbc (Subtype.ext h)⟩
  · intro T hT
    rw [pairs_sum]
    calc ∑ a ∈ T, ∑ b ∈ T, (if (K.induce s).Adj a b then 1 else 0)
        = ∑ x ∈ T.map (Function.Embedding.subtype _), ∑ y ∈ T.map (Function.Embedding.subtype _),
            (if K.Adj x y then 1 else 0) := by
          rw [sum_map]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_map]
          exact sum_congr rfl fun b _ => if_congr Iff.rfl rfl rfl
      _ ≤ ∑ x ∈ T.map (Function.Embedding.subtype _), ∑ y ∈ T.map (Function.Embedding.subtype _),
            (if G.Adj x y then 1 else 0) := by
          refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
          by_cases h : K.Adj x y
          · rw [if_pos h, if_pos (hKG h)]
          · rw [if_neg h]; exact Nat.zero_le _
      _ = (((T.map (Function.Embedding.subtype _)) ×ˢ (T.map (Function.Embedding.subtype _))).filter
            fun p => G.Adj p.1 p.2).card := (pairs_sum G _ _).symm
      _ ≤ D * ((T.map (Function.Embedding.subtype _)).card - 1) := hG _ (by rwa [card_map])
      _ = D * (T.card - 1) := by rw [card_map]

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_overfull_conjecture_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 V _ G _ hn hΔ hnc
  classical
  by_contra hno
  have hG : ∀ S : Finset V, Odd S.card →
      ((S ×ˢ S).filter fun p => G.Adj p.1 p.2).card ≤ G.maxDegree * (S.card - 1) :=
    fun S hS => not_lt.1 fun h => hno (overfull_of_pairs G S hS h)
  have h3D : Fintype.card V < 3 * G.maxDegree := by omega
  have ind : ∀ m, ∀ K : SimpleGraph V, K ≤ G →
      (univ.filter fun p : V × V => K.Adj p.1 p.2).card = m →
      ¬ K.lineGraph.Colorable G.maxDegree → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro K hK hm hcK
      by_cases hcrit : ∀ u v, K.Adj u v →
          (K.deleteEdges {s(u, v)}).lineGraph.Colorable G.maxDegree
      · exact restrict_false h1 h2 h3 h4 G K _ hn h3D hK G.degree_le_maxDegree hG hcK hcrit
      · push Not at hcrit
        obtain ⟨u, v, huv, hcu⟩ := hcrit
        refine ih _ ?_ (K.deleteEdges {s(u, v)}) ((SimpleGraph.deleteEdges_le _).trans hK)
          rfl hcu
        rw [← hm]
        apply card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨(u, v), by simp [huv], by simp⟩
        · intro p hp
          simp only [mem_filter, mem_univ, true_and, SimpleGraph.deleteEdges_adj] at hp ⊢
          exact hp.1
  exact ind _ G le_rfl rfl hnc

end OMA.R_wp_overfull_conjecture_R3_H2_R1_H2_R1
