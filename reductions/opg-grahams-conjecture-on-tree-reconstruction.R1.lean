import OMAStatements.S_opg_grahams_conjecture_on_tree_reconstruction

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R1 of Graham's conjecture on tree reconstruction
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R1

open SimpleGraph
open OMA.S_opg_grahams_conjecture_on_tree_reconstruction

/-!
Structural reduction R1 of Ron Graham's Tree Reconstruction Conjecture
(finite trees with the same sequence of iterated line-graph orders `|V(L^k(T))|` are isomorphic).

Unconditionally proved in this file:
1. Iterated Line-Graph Isomorphism Invariance and Exact Degree-Moment Formulas:
   - `lineGraph_iso` and `lineSeq_congr`: `(G ≃g H) → ∀ k, lineSeq ⟨V, G⟩ k = lineSeq ⟨W, H⟩ k`.
   - `lineSeq_zero` (`lineSeq ⟨V, G⟩ 0 = Fintype.card V`) and `lineSeq_one_of_isTree`
     (`lineSeq ⟨V, T⟩ 1 + 1 = Fintype.card V`).
   - `lineGraph_degree_eq` (`deg_{L(G)}(s(a, b)) = (deg_G(a) - 1) + (deg_G(b) - 1)`) and
     `lineSeq_two_eq_sum_choose_two`: for EVERY finite simple graph `G`,
     `lineSeq ⟨V, G⟩ 2 = ∑ v : V, (G.degree v).choose 2`.
2. Sharp Extremal Bounds on `lineSeq ⟨V, T⟩ 2` and Infinite Families Reconstructed Unconditionally:
   - `lineSeq_two_ge_of_isTree` and `lineSeq_two_eq_lower_iff`: for any tree `T` on `n >= 2`
     vertices, `n - 2 <= lineSeq ⟨V, T⟩ 2`, with equality `lineSeq ⟨V, T⟩ 2 = n - 2` iff
     `∀ v, T.degree v <= 2` (path tree `P_n`), unconditionally reconstructing ALL path trees `P_n`
     for every `n >= 1`.
   - `lineSeq_two_le_of_isTree` and `lineSeq_two_eq_upper_iff`: for any tree `T` on `n >= 3`
     vertices, `lineSeq ⟨V, T⟩ 2 <= (n - 1).choose 2`, with equality iff `∃ c, T.degree c = n - 1`
     (star tree `K_{1, n - 1}`), unconditionally reconstructing ALL star trees `K_{1, n - 1}` for
     every `n >= 1`.
   - `graham_of_card_le_five`: complete unconditional proof of Graham's Conjecture for ALL trees of
     order `n <= 5` (including the unique non-path, non-star 5-vertex tree `T_5` of degree sequence
     `(3, 2, 1, 1, 1)` with `lineSeq 2 = 4`).
3. Canonical `Fin n` Transport and Equivalence-Preserving Split (`n >= 6`, non-path, non-star):
   - `H1`: bounded-order regime `6 <= n <= 10` on `Fin n` (verified exhaustively by Weatherspoon
     and Zeilberger 2025).
   - `H2`: open regime `11 <= n` on `Fin n` (`n - 1 <= lineSeq ⟨Fin n, T⟩ 2 < (n - 1).choose 2`).
-/

/-! Section 1: Iterated Line-Graph Isomorphism Invariance and Exact `lineSeq 0, 1, 2` Formulas -/

private theorem mem_edgeSet_map_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {z : Sym2 V} (hz : z ∈ G.edgeSet) :
    Sym2.map e z ∈ H.edgeSet := by
  induction z using Sym2.ind with
  | h a b =>
    simp only [Sym2.map_mk, (SimpleGraph.mem_edgeSet)] at hz ⊢
    exact e.map_rel_iff.mpr hz

private def lineGraph_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.lineGraph ≃g H.lineGraph where
  toFun z := ⟨Sym2.map e z.1, mem_edgeSet_map_iso e z.2⟩
  invFun w := ⟨Sym2.map e.symm w.1, mem_edgeSet_map_iso e.symm w.2⟩
  left_inv z := by
    apply Subtype.ext
    dsimp
    induction z.1 using Sym2.ind with
    | h a b => simp [e.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    dsimp
    induction w.1 using Sym2.ind with
    | h a b => simp [e.apply_symm_apply]
  map_rel_iff' := by
    intro z₁ z₂
    change (⟨Sym2.map e z₁.1, _⟩ ≠ (⟨Sym2.map e z₂.1, _⟩ : H.edgeSet) ∧
        ∃ w : W, w ∈ Sym2.map e z₁.1 ∧ w ∈ Sym2.map e z₂.1) ↔
      (z₁ ≠ z₂ ∧ ∃ v : V, v ∈ z₁.1 ∧ v ∈ z₂.1)
    have hmem : ∀ (z : Sym2 V) (v : V), e v ∈ Sym2.map e z ↔ v ∈ z := by
      intro z v
      induction z using Sym2.ind with
      | h a b =>
        simp [Sym2.map_mk, Sym2.mem_iff, e.injective.eq_iff]
    constructor
    · rintro ⟨hne, ⟨w, hw1, hw2⟩⟩
      refine ⟨fun hEq => hne (by subst hEq; rfl), ⟨e.symm w, ?_, ?_⟩⟩
      · rw [← hmem z₁.1 (e.symm w), e.apply_symm_apply]; exact hw1
      · rw [← hmem z₂.1 (e.symm w), e.apply_symm_apply]; exact hw2
    · rintro ⟨hne, ⟨v, hv1, hv2⟩⟩
      refine ⟨?_, ⟨e v, (hmem z₁.1 v).mpr hv1, (hmem z₂.1 v).mpr hv2⟩⟩
      intro hEq
      apply hne
      apply Subtype.ext
      exact Sym2.map.injective e.injective (congrArg Subtype.val hEq)

private theorem lineSeq_congr :
    ∀ (k : ℕ) {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) →
      lineSeq ⟨V, G⟩ k = lineSeq ⟨W, H⟩ k
  | 0, _, _, _, _, e => Nat.card_congr e.toEquiv
  | k + 1, V, W, G, H, e => by
      have hL : lineSeq ⟨V, G⟩ (k + 1) = lineSeq (lineStep ⟨V, G⟩) k := by
        unfold lineSeq
        rw [Function.iterate_succ_apply]
      have hR : lineSeq ⟨W, H⟩ (k + 1) = lineSeq (lineStep ⟨W, H⟩) k := by
        unfold lineSeq
        rw [Function.iterate_succ_apply]
      rw [hL, hR]
      exact lineSeq_congr k (lineGraph_iso e)

private theorem lineSeq_zero {V : Type} [Fintype V] (G : SimpleGraph V) :
    lineSeq ⟨V, G⟩ 0 = Fintype.card V := by
  unfold lineSeq
  change Nat.card V = Fintype.card V
  exact Nat.card_eq_fintype_card

private theorem lineSeq_one {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    lineSeq ⟨V, G⟩ 1 = G.edgeFinset.card := by
  unfold lineSeq lineStep
  change Nat.card (G.edgeSet : Type) = G.edgeFinset.card
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]

private theorem lineSeq_one_of_isTree {V : Type} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    lineSeq ⟨V, T⟩ 1 + 1 = Fintype.card V := by
  rw [lineSeq_one]
  exact hT.card_edgeFinset

private theorem card_incident_edges_eq_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter (fun e : G.edgeSet => v ∈ e.1)).card = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij
    (fun (w : V) hw => (⟨s(v, w), (G.mem_edgeSet).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)⟩ : G.edgeSet))
    ?_ ?_ ?_
  · intro w _
    simp [Sym2.mem_iff]
  · intro w₁ _ w₂ _ hEq
    have hs : s(v, w₁) = s(v, w₂) := congrArg Subtype.val hEq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · rintro ⟨z, hz⟩ he
    rw [Finset.mem_filter] at he
    have hvz : v ∈ z := he.2
    induction z using Sym2.ind with
    | h a b =>
      rw [(SimpleGraph.mem_edgeSet)] at hz
      rw [Sym2.mem_iff] at hvz
      rcases hvz with rfl | rfl
      · exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz, rfl⟩
      · refine ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hz.symm, ?_⟩
        apply Subtype.ext
        exact Sym2.eq_swap

private theorem card_incident_other_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G.edgeSet) (v : V) (hv : v ∈ e.1) :
    (Finset.univ.filter (fun e' : G.edgeSet => e' ≠ e ∧ v ∈ e'.1)).card = G.degree v - 1 := by
  classical
  let Iv : Finset G.edgeSet := Finset.univ.filter (fun e' : G.edgeSet => v ∈ e'.1)
  have he_Iv : e ∈ Iv := by simp [Iv, hv]
  have heq : Finset.univ.filter (fun e' : G.edgeSet => e' ≠ e ∧ v ∈ e'.1) = Iv.erase e := by
    ext e'
    simp [Iv, Finset.mem_erase]
  rw [heq, Finset.card_erase_of_mem he_Iv, card_incident_edges_eq_degree G v]

private theorem lineGraph_degree_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    (e : G.edgeSet) {a b : V} (he : e.1 = s(a, b)) :
    G.lineGraph.degree e = (G.degree a - 1) + (G.degree b - 1) := by
  classical
  have hadj : G.Adj a b := by
    have hz := e.2
    rw [he, (SimpleGraph.mem_edgeSet)] at hz
    exact hz
  have hab : a ≠ b := hadj.ne
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let Fa : Finset G.edgeSet := Finset.univ.filter (fun e' : G.edgeSet => e' ≠ e ∧ a ∈ e'.1)
  let Fb : Finset G.edgeSet := Finset.univ.filter (fun e' : G.edgeSet => e' ≠ e ∧ b ∈ e'.1)
  have hunion : G.lineGraph.neighborFinset e = Fa ∪ Fb := by
    ext e'
    rw [(SimpleGraph.mem_neighborFinset _ _ _)]
    change (e ≠ e' ∧ ∃ v : V, v ∈ e.1 ∧ v ∈ e'.1) ↔ e' ∈ Fa ∪ Fb
    simp only [Fa, Fb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, he,
      Sym2.mem_iff]
    constructor
    · rintro ⟨hne, ⟨v, rfl | rfl, hv'⟩⟩
      · exact Or.inl ⟨hne.symm, hv'⟩
      · exact Or.inr ⟨hne.symm, hv'⟩
    · rintro (⟨hne, ha'⟩ | ⟨hne, hb'⟩)
      · exact ⟨hne.symm, ⟨a, Or.inl rfl, ha'⟩⟩
      · exact ⟨hne.symm, ⟨b, Or.inr rfl, hb'⟩⟩
  have hdisj : Disjoint Fa Fb := by
    rw [Finset.disjoint_left]
    intro e' ha' hb'
    simp only [Fa, Fb, Finset.mem_filter, Finset.mem_univ, true_and] at ha' hb'
    apply ha'.1
    apply Subtype.ext
    rw [he]
    rcases e' with ⟨z, hz⟩
    dsimp at ha' hb' ⊢
    induction z using Sym2.ind with
    | h x y =>
      rw [(SimpleGraph.mem_edgeSet)] at hz
      have hxy : x ≠ y := hz.ne
      rw [Sym2.mem_iff] at ha' hb'
      rw [Sym2.eq_iff]
      rcases ha'.2 with rfl | rfl <;> rcases hb'.2 with h1 | h2
      · exact absurd h1.symm hab
      · exact Or.inl ⟨rfl, h2.symm⟩
      · exact Or.inr ⟨h1.symm, rfl⟩
      · exact absurd h2.symm hab
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    card_incident_other_edges G e a (by rw [he, Sym2.mem_iff]; exact Or.inl rfl),
    card_incident_other_edges G e b (by rw [he, Sym2.mem_iff]; exact Or.inr rfl)]

private theorem lineGraph_degree_eq_sum_endpoints {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj]
    (e : G.edgeSet) :
    G.lineGraph.degree e = ∑ v ∈ Finset.univ.filter (fun v : V => v ∈ e.1), (G.degree v - 1) := by
  classical
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | h a b =>
    have hadj : G.Adj a b := (G.mem_edgeSet).mp hz
    have hab : a ≠ b := hadj.ne
    have hdeg := lineGraph_degree_eq G ⟨s(a, b), hz⟩ rfl
    have hset : Finset.univ.filter (fun v : V => v ∈ (s(a, b) : Sym2 V)) = {a, b} := by
      ext v
      simp [Sym2.mem_iff]
    rw [hdeg]
    dsimp
    rw [hset, Finset.sum_pair hab]

/-- Exact degree-moment formula for the second iterated line-graph order of any finite simple graph:
`lineSeq ⟨V, G⟩ 2 = ∑ v : V, (G.degree v).choose 2`. -/
private theorem lineSeq_two_eq_sum_choose_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lineSeq ⟨V, G⟩ 2 = ∑ v : V, (G.degree v).choose 2 := by
  classical
  have hL2 : lineSeq ⟨V, G⟩ 2 = G.lineGraph.edgeFinset.card := by
    unfold lineSeq lineStep
    change Nat.card (G.lineGraph.edgeSet : Type) = G.lineGraph.edgeFinset.card
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  rw [hL2]
  have htwice : 2 * G.lineGraph.edgeFinset.card = ∑ e : G.edgeSet, G.lineGraph.degree e :=
    (SimpleGraph.sum_degrees_eq_twice_card_edges G.lineGraph).symm
  have hsum_swap : (∑ e : G.edgeSet, G.lineGraph.degree e) =
      ∑ v : V, G.degree v * (G.degree v - 1) := by
    calc
      (∑ e : G.edgeSet, G.lineGraph.degree e)
          = ∑ e : G.edgeSet, ∑ v ∈ Finset.univ.filter (fun v : V => v ∈ e.1), (G.degree v - 1) := by
              apply Finset.sum_congr rfl
              intro e _
              exact lineGraph_degree_eq_sum_endpoints G e
      _ = ∑ e : G.edgeSet, ∑ v : V, (if v ∈ e.1 then G.degree v - 1 else 0) := by
              apply Finset.sum_congr rfl
              intro e _
              rw [Finset.sum_filter]
      _ = ∑ v : V, ∑ e : G.edgeSet, (if v ∈ e.1 then G.degree v - 1 else 0) :=
              Finset.sum_comm
      _ = ∑ v : V, (Finset.univ.filter (fun e : G.edgeSet => v ∈ e.1)).card * (G.degree v - 1) := by
              apply Finset.sum_congr rfl
              intro v _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ v : V, G.degree v * (G.degree v - 1) := by
              apply Finset.sum_congr rfl
              intro v _
              rw [card_incident_edges_eq_degree G v]
  have hchoose_twice : ∀ d : ℕ, d * (d - 1) = 2 * d.choose 2 := by
    intro d
    rw [Nat.choose_two_right]
    rcases Nat.even_mul_pred_self d with ⟨r, hr⟩
    rw [hr]
    omega
  have h2_eq : 2 * G.lineGraph.edgeFinset.card = 2 * ∑ v : V, (G.degree v).choose 2 := by
    rw [htwice, hsum_swap, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    exact hchoose_twice (G.degree v)
  omega

/-! Section 2: Sharp Extremal Bounds on Trees and Reconstruction of Paths, Stars, and `n <= 5` -/

private theorem tree_degree_pos_of_two_le_card {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ T.degree v := by
  by_contra h0
  have hdeg0 : T.degree v = 0 := by omega
  have hex_other : ∃ w : V, w ≠ v := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton V := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  rcases hex_other with ⟨w, hw⟩
  rcases hT.connected.preconnected v w with ⟨p⟩
  cases p with
  | nil => exact hw rfl
  | @cons _ u _ hadj _ =>
      have hu : u ∈ T.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      have hpos : 0 < T.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, hu⟩
      omega

private theorem sum_degree_sub_one_of_isTree {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∑ v : V, (T.degree v - 1) = Fintype.card V - 2 := by
  have hpos : ∀ v ∈ (Finset.univ : Finset V), 1 ≤ T.degree v :=
    fun v _ => tree_degree_pos_of_two_le_card hT hn v
  have hadd : (∑ v : V, (T.degree v - 1)) + Fintype.card V = ∑ v : V, T.degree v := by
    calc
      (∑ v : V, (T.degree v - 1)) + Fintype.card V
          = (∑ v : V, (T.degree v - 1)) + ∑ _v : V, 1 := by simp
      _ = ∑ v : V, ((T.degree v - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ v : V, T.degree v := by
            apply Finset.sum_congr rfl
            intro v hv
            have := hpos v hv
            omega
  have hhand : ∑ v : V, T.degree v = 2 * T.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges T
  have hedge : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  omega

private theorem sub_one_le_choose_two {d : ℕ} (hd : 1 ≤ d) :
    d - 1 ≤ d.choose 2 := by
  rcases d with _ | _ | m
  · omega
  · simp
  · rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    have hmul : 2 * (m + 1) ≤ (m + 1 + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
    rcases Nat.even_mul_pred_self (m + 1 + 1) with ⟨r, hr⟩
    simp only [Nat.add_sub_cancel] at hr
    rw [hr] at hmul ⊢
    omega

private theorem choose_two_eq_sub_one_iff {d : ℕ} (hd : 1 ≤ d) :
    d.choose 2 = d - 1 ↔ d ≤ 2 := by
  constructor
  · intro hEq
    by_contra hgt
    have hd3 : 3 ≤ d := by omega
    rw [Nat.choose_two_right] at hEq
    have hmul : 3 * (d - 1) ≤ d * (d - 1) := Nat.mul_le_mul_right (d - 1) hd3
    have hdiv : 2 * (d * (d - 1) / 2) = d * (d - 1) := by
      rcases Nat.even_mul_pred_self d with ⟨r, hr⟩
      rw [hr]
      omega
    have hpos_sub : 1 ≤ d - 1 := by omega
    linarith
  · intro hle
    have hcases : d = 1 ∨ d = 2 := by omega
    rcases hcases with rfl | rfl <;> decide

/-- Lower bound on `lineSeq ⟨V, T⟩ 2` for every tree of order `n >= 2`: `n - 2 <= lineSeq ⟨V, T⟩ 2`. -/
private theorem lineSeq_two_ge_of_isTree {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    Fintype.card V - 2 ≤ lineSeq ⟨V, T⟩ 2 := by
  rw [lineSeq_two_eq_sum_choose_two T, ← sum_degree_sub_one_of_isTree hT hn]
  apply Finset.sum_le_sum
  intro v _
  exact sub_one_le_choose_two (tree_degree_pos_of_two_le_card hT hn v)

/-- Equality `lineSeq ⟨V, T⟩ 2 = n - 2` holds on a tree of order `n >= 2` iff `maxDegree <= 2`. -/
private theorem lineSeq_two_eq_lower_iff {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    lineSeq ⟨V, T⟩ 2 = Fintype.card V - 2 ↔ ∀ v : V, T.degree v ≤ 2 := by
  rw [lineSeq_two_eq_sum_choose_two T, ← sum_degree_sub_one_of_isTree hT hn, eq_comm]
  rw [Finset.sum_eq_sum_iff_of_le (fun v _ =>
    sub_one_le_choose_two (tree_degree_pos_of_two_le_card hT hn v))]
  constructor
  · intro hall v
    have hv := (hall v (Finset.mem_univ v)).symm
    exact (choose_two_eq_sub_one_iff (tree_degree_pos_of_two_le_card hT hn v)).mp hv
  · intro hall v _
    exact ((choose_two_eq_sub_one_iff (tree_degree_pos_of_two_le_card hT hn v)).mpr (hall v)).symm

private theorem sum_choose_two_le_choose_two_sum {α : Type} [DecidableEq α]
    (S : Finset α) (a : α → ℕ) :
    (∑ x ∈ S, (a x).choose 2) ≤ (∑ x ∈ S, a x).choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hadd_choose : ∀ p q : ℕ, p.choose 2 + q.choose 2 ≤ (p + q).choose 2 := by
        intro p q
        rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
        have hev_p : 2 * (p * (p - 1) / 2) = p * (p - 1) := by
          rcases Nat.even_mul_pred_self p with ⟨r, hr⟩; rw [hr]; omega
        have hev_q : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
          rcases Nat.even_mul_pred_self q with ⟨r, hr⟩; rw [hr]; omega
        have hev_pq : 2 * ((p + q) * (p + q - 1) / 2) = (p + q) * (p + q - 1) := by
          rcases Nat.even_mul_pred_self (p + q) with ⟨r, hr⟩; rw [hr]; omega
        have hprod : p * (p - 1) + q * (q - 1) ≤ (p + q) * (p + q - 1) := by
          rcases p with _ | mp <;> rcases q with _ | mq
          · simp
          · simp
          · simp
          · have hrew : (mp + 1 + (mq + 1) - 1) = mp + mq + 1 := by omega
            simp only [Nat.add_sub_cancel, hrew]
            nlinarith
        linarith
      exact le_trans (Nat.add_le_add_left ih _) (hadd_choose (a x) (∑ y ∈ s, a y))

private theorem sum_choose_two_eq_iff_single_nonzero {α : Type} [DecidableEq α]
    (S : Finset α) (a : α → ℕ) (hpos : 1 ≤ ∑ x ∈ S, a x) :
    (∑ x ∈ S, (a x).choose 2) = (∑ x ∈ S, a x).choose 2 ↔
      ∃ c ∈ S, a c = ∑ x ∈ S, a x := by
  constructor
  · intro hEq
    by_contra hno
    push Not at hno
    have hex_pos : ∃ c ∈ S, 1 ≤ a c := by
      by_contra hall0
      push Not at hall0
      have hsum0 : ∑ x ∈ S, a x = 0 :=
        Finset.sum_eq_zero (fun x hx => by have := hall0 x hx; omega)
      omega
    rcases hex_pos with ⟨c, hcS, hac_pos⟩
    have hlt_sum : a c < ∑ x ∈ S, a x := by
      have hle : a c ≤ ∑ x ∈ S, a x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hcS
      have hne := hno c hcS
      omega
    have hsplit_sum : ∑ x ∈ S, a x = a c + ∑ x ∈ S.erase c, a x :=
      (Finset.add_sum_erase S a hcS).symm
    have hrest_pos : 1 ≤ ∑ x ∈ S.erase c, a x := by omega
    have hsplit_c2 : ∑ x ∈ S, (a x).choose 2 =
        (a c).choose 2 + ∑ x ∈ S.erase c, (a x).choose 2 :=
      (Finset.add_sum_erase S (fun x => (a x).choose 2) hcS).symm
    have hrest_le := sum_choose_two_le_choose_two_sum (S.erase c) a
    let p := a c
    let q := ∑ x ∈ S.erase c, a x
    have hp1 : 1 ≤ p := hac_pos
    have hq1 : 1 ≤ q := hrest_pos
    have hstrict : p.choose 2 + q.choose 2 < (p + q).choose 2 := by
      rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
      have hev_p : 2 * (p * (p - 1) / 2) = p * (p - 1) := by
        rcases Nat.even_mul_pred_self p with ⟨r, hr⟩; rw [hr]; omega
      have hev_q : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
        rcases Nat.even_mul_pred_self q with ⟨r, hr⟩; rw [hr]; omega
      have hev_pq : 2 * ((p + q) * (p + q - 1) / 2) = (p + q) * (p + q - 1) := by
        rcases Nat.even_mul_pred_self (p + q) with ⟨r, hr⟩; rw [hr]; omega
      have hstrict_mul : p * (p - 1) + q * (q - 1) < (p + q) * (p + q - 1) := by
        rcases p with _ | mp; · omega
        rcases q with _ | mq; · omega
        have hrew : (mp + 1 + (mq + 1) - 1) = mp + mq + 1 := by omega
        simp only [Nat.add_sub_cancel, hrew]
        nlinarith
      linarith
    rw [hsplit_c2, hsplit_sum] at hEq
    change p.choose 2 + ∑ x ∈ S.erase c, (a x).choose 2 = (p + q).choose 2 at hEq
    change ∑ x ∈ S.erase c, (a x).choose 2 ≤ q.choose 2 at hrest_le
    omega
  · rintro ⟨c, hcS, hac⟩
    have hsplit_sum : ∑ x ∈ S, a x = a c + ∑ x ∈ S.erase c, a x :=
      (Finset.add_sum_erase S a hcS).symm
    have hrest_zero : ∑ x ∈ S.erase c, a x = 0 := by omega
    have hall0 : ∀ x ∈ S.erase c, a x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest_zero
    rw [← Finset.add_sum_erase S (fun x => (a x).choose 2) hcS, hac]
    have hrest_c2_zero : ∑ x ∈ S.erase c, (a x).choose 2 = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [hall0 x hx]
      rfl
    rw [hrest_c2_zero, add_zero]

private theorem choose_two_decompose {d : ℕ} (hd : 1 ≤ d) :
    d.choose 2 = (d - 1).choose 2 + (d - 1) := by
  rcases d with _ | a
  · omega
  · simp only [Nat.add_sub_cancel]
    have h := Nat.choose_succ_succ a 1
    simpa [Nat.choose_one_right, add_comm] using h

/-- Upper bound on `lineSeq ⟨V, T⟩ 2` for every tree of order `n >= 2`:
`lineSeq ⟨V, T⟩ 2 <= (n - 1).choose 2`. -/
private theorem lineSeq_two_le_of_isTree {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    lineSeq ⟨V, T⟩ 2 ≤ (Fintype.card V - 1).choose 2 := by
  rw [lineSeq_two_eq_sum_choose_two T]
  have hdecomp : (∑ v : V, (T.degree v).choose 2) =
      (∑ v : V, (T.degree v - 1).choose 2) + ∑ v : V, (T.degree v - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    exact choose_two_decompose (tree_degree_pos_of_two_le_card hT hn v)
  rw [hdecomp]
  have hsum_a : ∑ v : V, (T.degree v - 1) = Fintype.card V - 2 :=
    sum_degree_sub_one_of_isTree hT hn
  have hle := sum_choose_two_le_choose_two_sum (Finset.univ : Finset V) (fun v => T.degree v - 1)
  rw [hsum_a] at hle ⊢
  have htop : (Fintype.card V - 1).choose 2 =
      (Fintype.card V - 2).choose 2 + (Fintype.card V - 2) := by
    have h1 : 1 ≤ Fintype.card V - 1 := by omega
    have hsub : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
    simpa [hsub] using choose_two_decompose h1
  rw [htop]
  omega

/-- Equality `lineSeq ⟨V, T⟩ 2 = (n - 1).choose 2` holds on a tree of order `n >= 3` iff `T` has a
center vertex of degree `n - 1` (a star tree `K_{1, n - 1}`). -/
private theorem lineSeq_two_eq_upper_iff {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    lineSeq ⟨V, T⟩ 2 = (Fintype.card V - 1).choose 2 ↔
      ∃ c : V, T.degree c = Fintype.card V - 1 := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  rw [lineSeq_two_eq_sum_choose_two T]
  have hdecomp : (∑ v : V, (T.degree v).choose 2) =
      (∑ v : V, (T.degree v - 1).choose 2) + ∑ v : V, (T.degree v - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    exact choose_two_decompose (tree_degree_pos_of_two_le_card hT hn2 v)
  have hsum_a : ∑ v : V, (T.degree v - 1) = Fintype.card V - 2 :=
    sum_degree_sub_one_of_isTree hT hn2
  have htop : (Fintype.card V - 1).choose 2 =
      (Fintype.card V - 2).choose 2 + (Fintype.card V - 2) := by
    have h1 : 1 ≤ Fintype.card V - 1 := by omega
    have hsub : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
    simpa [hsub] using choose_two_decompose h1
  rw [hdecomp, htop]
  have hpos_sum : 1 ≤ ∑ v : V, (T.degree v - 1) := by omega
  have hiff := sum_choose_two_eq_iff_single_nonzero (Finset.univ : Finset V)
    (fun v => T.degree v - 1) hpos_sum
  rw [hsum_a] at hiff ⊢
  constructor
  · intro hEq
    have hEq' : (∑ v : V, (T.degree v - 1).choose 2) = (Fintype.card V - 2).choose 2 := by
      clear hiff; omega
    rcases hiff.mp hEq' with ⟨c, _, hc⟩
    clear hiff
    have hc_pos := tree_degree_pos_of_two_le_card hT hn2 c
    exact ⟨c, by omega⟩
  · rintro ⟨c, hc⟩
    have hc_sub : T.degree c - 1 = Fintype.card V - 2 := by
      clear hiff; omega
    have hEq' : (∑ v : V, (T.degree v - 1).choose 2) = (Fintype.card V - 2).choose 2 :=
      hiff.mpr ⟨c, Finset.mem_univ c, hc_sub⟩
    clear hiff
    omega

/-! Section 3: Canonical Graph Uniqueness and Unconditional Reconstruction Theorems -/

private theorem iso_of_forward_adj_of_edge_card_eq {V W : Type}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (f : V ≃ W)
    (hsub : ∀ u v : V, G.Adj u v → H.Adj (f u) (f v))
    (hcard : G.edgeFinset.card = H.edgeFinset.card) :
    Nonempty (G ≃g H) := by
  classical
  let G' : SimpleGraph W := G.map f
  have he_G' : G ≃g G' := SimpleGraph.Iso.map f G
  have hle : G' ≤ H := by
    intro x y hxy
    rcases hxy with ⟨_, u, v, hadj, rfl, rfl⟩
    exact hsub u v hadj
  have hG'_card : G'.edgeFinset.card = H.edgeFinset.card := by
    have h1 : lineSeq ⟨V, G⟩ 1 = lineSeq ⟨W, G'⟩ 1 := lineSeq_congr 1 he_G'
    rw [lineSeq_one, lineSeq_one] at h1
    omega
  have hedge_eq : G'.edgeFinset = H.edgeFinset :=
    Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hle) (by omega)
  have hG'_eq_H : G' = H := by
    ext x y
    rw [← (SimpleGraph.mem_edgeSet), ← (SimpleGraph.mem_edgeSet),
      ← SimpleGraph.mem_edgeFinset, ← SimpleGraph.mem_edgeFinset, hedge_eq]
  exact ⟨hG'_eq_H ▸ he_G'⟩

private def canonicalStar (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.1 = 0 ∧ j.1 ≠ 0) ∨ (j.1 = 0 ∧ i.1 ≠ 0)
  symm := ⟨by intro i j h; tauto⟩
  loopless := ⟨by intro i h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private theorem canonicalStar_edgeFinset_card {n : ℕ} (hn : 1 ≤ n)
    [DecidableRel (canonicalStar n).Adj] :
    (canonicalStar n).edgeFinset.card = n - 1 := by
  classical
  let zero : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := Finset.univ.erase zero
  have hS_card : S.card = n - 1 := by
    simp [S, Finset.card_erase_of_mem]
  rw [← hS_card]
  symm
  refine Finset.card_bij (fun (i : Fin n) _ => s(zero, i)) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_erase] at hi
    rw [SimpleGraph.mem_edgeFinset, (SimpleGraph.mem_edgeSet)]
    exact Or.inl ⟨rfl, fun h0 => hi.1 (Fin.ext h0)⟩
  · intro i₁ _ i₂ _ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro z hz
    rw [SimpleGraph.mem_edgeFinset] at hz
    induction z using Sym2.ind with
    | h a b =>
      rw [(SimpleGraph.mem_edgeSet)] at hz
      rcases hz with ⟨ha0, hb0⟩ | ⟨hb0, ha0⟩
      · have ha : a = zero := Fin.ext ha0
        subst ha
        exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hb0 (congrArg Fin.val h), Finset.mem_univ b⟩, rfl⟩
      · have hb : b = zero := Fin.ext hb0
        subst hb
        exact ⟨a, Finset.mem_erase.mpr ⟨fun h => ha0 (congrArg Fin.val h), Finset.mem_univ a⟩,
          Sym2.eq_swap⟩

private theorem isTree_iso_canonicalStar {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] [DecidableRel (canonicalStar (Fintype.card V)).Adj]
    (hT : T.IsTree) (c : V) (hc : T.degree c = Fintype.card V - 1) :
    Nonempty (canonicalStar (Fintype.card V) ≃g T) := by
  let n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hrest_card : Fintype.card {v : V // v ≠ c} = n - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun v : V => v ≠ c) = Finset.univ.erase c := by
      ext v; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
  let eqRest : Fin (n - 1) ≃ {v : V // v ≠ c} := (Fintype.equivFinOfCardEq hrest_card).symm
  let fFun : Fin n → V := fun i =>
    if h0 : i.1 = 0 then c else (eqRest ⟨i.1 - 1, by have := i.2; omega⟩).1
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    dsimp [fFun] at hij
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (hi0.trans hj0.symm)
    · rw [dif_pos hi0, dif_neg hj0] at hij
      exact absurd hij.symm (eqRest _).2
    · rw [dif_neg hi0, dif_pos hj0] at hij
      exact absurd hij (eqRest _).2
    · rw [dif_neg hi0, dif_neg hj0] at hij
      have hsub := eqRest.injective (Subtype.ext hij)
      have hval := congrArg Fin.val hsub
      dsimp at hval
      exact Fin.ext (by omega)
  have hf_bij : Function.Bijective fFun := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf_inj, Fintype.card_fin n⟩
  let f : Fin n ≃ V := Equiv.ofBijective fFun hf_bij
  have hneigh_all : T.neighborFinset c = Finset.univ.erase c := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rw [(SimpleGraph.mem_neighborFinset _ _ _)] at hw
      exact Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_univ w⟩
    · rw [SimpleGraph.card_neighborFinset_eq_degree, hc, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ]
  apply iso_of_forward_adj_of_edge_card_eq f
  · intro i j hij
    rcases hij with ⟨hi0, hj0⟩ | ⟨hj0, hi0⟩
    · have hfi : f i = c := by change fFun i = c; simp [fFun, hi0]
      have hfj_ne : f j ≠ c := by
        change fFun j ≠ c
        simp only [fFun, dif_neg hj0]
        exact (eqRest _).2
      rw [hfi]
      have hmem : f j ∈ T.neighborFinset c := by
        rw [hneigh_all]
        exact Finset.mem_erase.mpr ⟨hfj_ne, Finset.mem_univ _⟩
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp hmem
    · have hfj : f j = c := by change fFun j = c; simp [fFun, hj0]
      have hfi_ne : f i ≠ c := by
        change fFun i ≠ c
        simp only [fFun, dif_neg hi0]
        exact (eqRest _).2
      rw [hfj]
      have hmem : f i ∈ T.neighborFinset c := by
        rw [hneigh_all]
        exact Finset.mem_erase.mpr ⟨hfi_ne, Finset.mem_univ _⟩
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem).symm
  · rw [canonicalStar_edgeFinset_card hn1]
    have hedge := hT.card_edgeFinset
    omega

private def canonicalPath (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨by intro i j h; tauto⟩
  loopless := ⟨by intro i h; omega⟩

private theorem canonicalPath_edgeFinset_card {n : ℕ} (hn : 1 ≤ n)
    [DecidableRel (canonicalPath n).Adj] :
    (canonicalPath n).edgeFinset.card = n - 1 := by
  classical
  rw [← Fintype.card_fin (n - 1), ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun (i : Fin (n - 1)) _ => s((⟨i.1, by omega⟩ : Fin n), ⟨i.1 + 1, by omega⟩)) ?_ ?_ ?_
  · intro i _
    rw [SimpleGraph.mem_edgeFinset, (SimpleGraph.mem_edgeSet)]
    exact Or.inl rfl
  · intro i₁ _ i₂ _ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val h1; exact Fin.ext hv
    · have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
      dsimp at e1 e2; omega
  · intro z hz
    rw [SimpleGraph.mem_edgeFinset] at hz
    induction z using Sym2.ind with
    | h a b =>
      rw [(SimpleGraph.mem_edgeSet)] at hz
      rcases hz with hab | hba
      · refine ⟨⟨a.1, by have := b.2; omega⟩, Finset.mem_univ _, ?_⟩
        have hb_eq : (⟨a.1 + 1, by have := b.2; omega⟩ : Fin n) = b := Fin.ext hab
        rw [hb_eq]
      · refine ⟨⟨b.1, by have := a.2; omega⟩, Finset.mem_univ _, ?_⟩
        have ha_eq : (⟨b.1 + 1, by have := a.2; omega⟩ : Fin n) = a := Fin.ext hba
        rw [ha_eq, Sym2.eq_swap]

private theorem build_spanning_path {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hdeg2 : ∀ v : V, T.degree v ≤ 2) :
    ∀ (m : ℕ), m + 1 ≤ Fintype.card V →
      (∃ g : Fin (m + 1) → V,
        Function.Injective g ∧
        T.degree (g ⟨0, by omega⟩) ≤ 1 ∧
        ∀ i : Fin m, T.Adj (g i.castSucc) (g i.succ))
  | 0, _ => by
      have hex_leaf : ∃ v₀ : V, T.degree v₀ ≤ 1 := by
        by_contra hall
        push Not at hall
        have hsum_ge : 2 * Fintype.card V ≤ ∑ v : V, T.degree v := by
          calc
            2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
            _ ≤ ∑ v : V, T.degree v := Finset.sum_le_sum (fun v _ => hall v)
        have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges T
        have hedge := hT.card_edgeFinset
        omega
      rcases hex_leaf with ⟨v₀, hv₀⟩
      refine ⟨fun _ => v₀, ?_, hv₀, fun i => Fin.elim0 i⟩
      intro a b _
      exact Fin.ext (by have := a.2; have := b.2; omega)
  | m + 1, hm => by
      classical
      rcases build_spanning_path hT hdeg2 m (by omega) with ⟨g, hg_inj, hg0_deg, hg_adj⟩
      let S : Finset V := Finset.univ.image g
      have hS_card : S.card = m + 1 := by
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
      have hcomp_ne : (Finset.univ \ S).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS_card]
        omega
      rcases hcomp_ne with ⟨z, hz⟩
      rw [Finset.mem_sdiff] at hz
      have hboundary : ∃ (x : V) (y : V), x ∈ S ∧ y ∉ S ∧ T.Adj x y := by
        rcases hT.connected.preconnected (g ⟨0, by omega⟩) z with ⟨p⟩
        have hwalk_cross : ∀ {a b : V} (q : T.Walk a b), a ∈ S → b ∉ S →
            ∃ x y : V, x ∈ S ∧ y ∉ S ∧ T.Adj x y := by
          intro a b q
          induction q with
          | nil => intro ha hna; exact absurd ha hna
          | @cons a c b hadj q' ih =>
              intro ha hb
              by_cases hc : c ∈ S
              · exact ih hc hb
              · exact ⟨a, c, ha, hc, hadj⟩
        exact hwalk_cross p (Finset.mem_image_of_mem g (Finset.mem_univ _)) hz.2
      rcases hboundary with ⟨x, y, hxS, hy_not_S, hxy_adj⟩
      rcases Finset.mem_image.mp hxS with ⟨idx, _, rfl⟩
      have hidx_last : idx = Fin.last m := by
        by_contra hne_last
        have hidx_lt : idx.1 < m := by
          have := idx.2
          have hv : idx.1 ≠ m := fun h => hne_last (Fin.ext h)
          omega
        by_cases hidx0 : idx.1 = 0
        · have h0_eq : idx = ⟨0, by omega⟩ := Fin.ext hidx0
          rw [h0_eq] at hxy_adj
          have h1_adj : T.Adj (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) :=
            hg_adj ⟨0, by omega⟩
          have hy_ne_g1 : y ≠ g ⟨1, by omega⟩ := by
            intro hEq
            exact hy_not_S (hEq ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
          have hsub : ({y, g ⟨1, by omega⟩} : Finset V) ⊆ T.neighborFinset (g ⟨0, by omega⟩) := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy_adj
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr h1_adj
          have hcard2 := Finset.card_le_card hsub
          rw [Finset.card_pair hy_ne_g1, SimpleGraph.card_neighborFinset_eq_degree] at hcard2
          omega
        · have hprev_adj : T.Adj (g idx) (g ⟨idx.1 - 1, by omega⟩) := by
            have h := (hg_adj ⟨idx.1 - 1, by omega⟩).symm
            have hsu : (⟨idx.1 - 1, by omega⟩ : Fin m).succ = idx := by
              apply Fin.ext; dsimp [Fin.succ]; omega
            rw [hsu] at h
            exact h
          have hnext_adj : T.Adj (g idx) (g ⟨idx.1 + 1, by omega⟩) := by
            have h := hg_adj ⟨idx.1, hidx_lt⟩
            have hcs : (⟨idx.1, hidx_lt⟩ : Fin m).castSucc = idx := Fin.ext rfl
            rw [hcs] at h
            exact h
          have hp_ne_n : g ⟨idx.1 - 1, by omega⟩ ≠ g ⟨idx.1 + 1, by omega⟩ := by
            intro hEq
            have hv := congrArg Fin.val (hg_inj hEq)
            dsimp at hv; omega
          have hy_ne_p : y ≠ g ⟨idx.1 - 1, by omega⟩ := fun hEq =>
            hy_not_S (hEq ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
          have hy_ne_n : y ≠ g ⟨idx.1 + 1, by omega⟩ := fun hEq =>
            hy_not_S (hEq ▸ Finset.mem_image_of_mem g (Finset.mem_univ _))
          have hsub : ({y, g ⟨idx.1 - 1, by omega⟩, g ⟨idx.1 + 1, by omega⟩} : Finset V) ⊆
              T.neighborFinset (g idx) := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hxy_adj
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hprev_adj
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hnext_adj
          have hcard3 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hy_ne_p, hy_ne_n]),
            Finset.card_pair hp_ne_n, SimpleGraph.card_neighborFinset_eq_degree] at hcard3
          have := hdeg2 (g idx)
          omega
      rw [hidx_last] at hxy_adj
      let g' : Fin (m + 2) → V := Fin.snoc g y
      refine ⟨g', ?_, ?_, ?_⟩
      · intro a b hab
        by_cases ha : a.1 < m + 1
        · by_cases hb : b.1 < m + 1
          · have ha_eq : a = (⟨a.1, ha⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
            have hb_eq : b = (⟨b.1, hb⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
            rw [ha_eq, hb_eq] at hab ⊢
            simp only [g', Fin.snoc_castSucc] at hab
            exact congrArg Fin.castSucc (hg_inj hab)
          · have hb_eq : b = Fin.last (m + 1) := by
              apply Fin.ext; dsimp [Fin.last]; have := b.2; omega
            have ha_eq : a = (⟨a.1, ha⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
            rw [ha_eq, hb_eq] at hab
            simp only [g', Fin.snoc_castSucc, Fin.snoc_last] at hab
            exact absurd (hab ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)) hy_not_S
        · by_cases hb : b.1 < m + 1
          · have ha_eq : a = Fin.last (m + 1) := by
              apply Fin.ext; dsimp [Fin.last]; have := a.2; omega
            have hb_eq : b = (⟨b.1, hb⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
            rw [ha_eq, hb_eq] at hab
            simp only [g', Fin.snoc_castSucc, Fin.snoc_last] at hab
            exact absurd (hab.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)) hy_not_S
          · apply Fin.ext
            have := a.2; have := b.2; omega
      · have hg'0 : g' ⟨0, by omega⟩ = g ⟨0, by omega⟩ := by
          change Fin.snoc (α := fun _ => V) g y (⟨0, by omega⟩ : Fin (m + 1)).castSucc =
            g ⟨0, by omega⟩
          exact Fin.snoc_castSucc _ _ _
        rw [hg'0]
        exact hg0_deg
      · intro i
        by_cases hi : i.1 < m
        · let i₀ : Fin m := ⟨i.1, hi⟩
          have hi_eq : i = i₀.castSucc := Fin.ext rfl
          rw [hi_eq]
          have hsu : i₀.castSucc.succ = i₀.succ.castSucc := Fin.ext rfl
          rw [hsu]
          simp only [g', Fin.snoc_castSucc]
          exact hg_adj i₀
        · have hi_eq : i = Fin.last m := by
            apply Fin.ext; dsimp [Fin.last]; have := i.2; omega
          rw [hi_eq]
          have hsu : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
          rw [hsu]
          simp only [g', Fin.snoc_last, Fin.snoc_castSucc]
          exact hxy_adj

private theorem isTree_iso_canonicalPath {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] [DecidableRel (canonicalPath (Fintype.card V)).Adj]
    (hT : T.IsTree) (hdeg2 : ∀ v : V, T.degree v ≤ 2) :
    Nonempty (canonicalPath (Fintype.card V) ≃g T) := by
  let n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr hT.connected.nonempty
  rcases build_spanning_path hT hdeg2 (n - 1) (by omega) with ⟨g, hg_inj, _, hg_adj⟩
  have hlen : n - 1 + 1 = n := by omega
  let g' : Fin n → V := fun i => g ⟨i.1, by have := i.2; omega⟩
  have hg'_inj : Function.Injective g' := by
    intro a b hab
    have hv := congrArg Fin.val (hg_inj hab)
    exact Fin.ext hv
  have hg'_bij : Function.Bijective g' := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hg'_inj, Fintype.card_fin n⟩
  let f : Fin n ≃ V := Equiv.ofBijective g' hg'_bij
  apply iso_of_forward_adj_of_edge_card_eq f
  · intro i j hij
    rcases hij with h1 | h2
    · have h := hg_adj ⟨i.1, by have := j.2; omega⟩
      have hcs : g (⟨i.1, by have := j.2; omega⟩ : Fin (n - 1)).castSucc = f i := rfl
      have hsu : g (⟨i.1, by have := j.2; omega⟩ : Fin (n - 1)).succ = f j := by
        change g ⟨i.1 + 1, _⟩ = g ⟨j.1, _⟩
        congr 1
        exact Fin.ext h1
      rw [← hcs, ← hsu]
      exact h
    · have h := (hg_adj ⟨j.1, by have := i.2; omega⟩).symm
      have hcs : g (⟨j.1, by have := i.2; omega⟩ : Fin (n - 1)).castSucc = f j := rfl
      have hsu : g (⟨j.1, by have := i.2; omega⟩ : Fin (n - 1)).succ = f i := by
        change g ⟨j.1 + 1, _⟩ = g ⟨i.1, _⟩
        congr 1
        exact Fin.ext h2
      rw [← hcs, ← hsu]
      exact h
  · rw [canonicalPath_edgeFinset_card hn1]
    have hedge := hT.card_edgeFinset
    omega

private def canonicalT5 : SimpleGraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
    (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 3)) ∨
    (i = 1 ∧ j = 4) ∨ (j = 1 ∧ i = 4)
  symm := ⟨by intro i j h; tauto⟩
  loopless := ⟨by intro i h; fin_cases i <;> simp at h⟩

private theorem canonicalT5_edgeFinset_card [DecidableRel canonicalT5.Adj] :
    canonicalT5.edgeFinset.card = 4 := by
  classical
  have hset : canonicalT5.edgeFinset = {s(0, 1), s(0, 2), s(0, 3), s(1, 4)} := by
    ext z
    rw [SimpleGraph.mem_edgeFinset]
    induction z using Sym2.ind with
    | h a b =>
      rw [(SimpleGraph.mem_edgeSet)]
      dsimp [canonicalT5]
      fin_cases a <;> fin_cases b <;> decide
  rw [hset]
  decide

private theorem isTree_iso_canonicalT5 {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] [DecidableRel canonicalT5.Adj]
    (hT : T.IsTree) (hcard : Fintype.card V = 5)
    (hnot_path : ¬ ∀ v : V, T.degree v ≤ 2)
    (hnot_star : ¬ ∃ c : V, T.degree c = 4) :
    Nonempty (canonicalT5 ≃g T) := by
  classical
  push Not at hnot_path hnot_star
  rcases hnot_path with ⟨c, hc_gt2⟩
  have hc_lt5 : T.degree c < 5 := by
    have := T.degree_lt_card_verts c
    omega
  have hc_ne4 : T.degree c ≠ 4 := hnot_star c
  have hc_deg3 : T.degree c = 3 := by omega
  have hpos_all : ∀ v : V, 1 ≤ T.degree v :=
    tree_degree_pos_of_two_le_card hT (by omega)
  have hsum_a : ∑ v : V, (T.degree v - 1) = 3 := by
    rw [sum_degree_sub_one_of_isTree hT (by omega), hcard]
  have hrest_sum : ∑ v ∈ (Finset.univ : Finset V).erase c, (T.degree v - 1) = 1 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset V) (fun v => T.degree v - 1)
      (Finset.mem_univ c)
    omega
  have hex_b : ∃ b ∈ (Finset.univ : Finset V).erase c, T.degree b - 1 = 1 := by
    by_contra hall0
    have h0 : ∑ v ∈ (Finset.univ : Finset V).erase c, (T.degree v - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      by_cases h1 : T.degree v - 1 = 0
      · exact h1
      · by_cases h2 : T.degree v - 1 = 1
        · exact absurd ⟨v, hv, h2⟩ hall0
        · have hle : T.degree v - 1 ≤ ∑ x ∈ (Finset.univ : Finset V).erase c, (T.degree x - 1) :=
            Finset.single_le_sum (f := fun x => T.degree x - 1) (fun _ _ => Nat.zero_le _) hv
          omega
    omega
  rcases hex_b with ⟨b, hb_erase, hb_sub1⟩
  have hbc : b ≠ c := (Finset.mem_erase.mp hb_erase).1
  have hb_deg2 : T.degree b = 2 := by
    have := hpos_all b
    omega
  have hleaves_deg1 : ∀ w : V, w ≠ c → w ≠ b → T.degree w = 1 := by
    intro w hwc hwb
    have hw_in : w ∈ ((Finset.univ : Finset V).erase c).erase b :=
      Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwc, Finset.mem_univ w⟩⟩
    have hsplit2 := Finset.add_sum_erase ((Finset.univ : Finset V).erase c)
      (fun v => T.degree v - 1) hb_erase
    have hsum0 : ∑ v ∈ ((Finset.univ : Finset V).erase c).erase b, (T.degree v - 1) = 0 := by omega
    have hw0 : T.degree w - 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum0 w hw_in
    have := hpos_all w
    omega
  have hadj_cb : T.Adj c b := by
    by_contra hnot_cb
    have hNc_card : (T.neighborFinset c).card = 3 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hc_deg3
    have hNc_sub : T.neighborFinset c ⊆ ((Finset.univ : Finset V).erase c).erase b := by
      intro w hw
      rw [(SimpleGraph.mem_neighborFinset _ _ _)] at hw
      refine Finset.mem_erase.mpr ⟨fun hwb => hnot_cb (hwb ▸ hw), ?_⟩
      exact Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_univ w⟩
    have hrem_card : (((Finset.univ : Finset V).erase c).erase b).card = 3 := by
      rw [Finset.card_erase_of_mem hb_erase, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, hcard]
    have hNc_eq : T.neighborFinset c = ((Finset.univ : Finset V).erase c).erase b :=
      Finset.eq_of_subset_of_card_le hNc_sub (by omega)
    have hNb_nonempty : (T.neighborFinset b).Nonempty := by
      apply Finset.card_pos.mp
      rw [SimpleGraph.card_neighborFinset_eq_degree, hb_deg2]
      omega
    rcases hNb_nonempty with ⟨w, hw_b⟩
    rw [(SimpleGraph.mem_neighborFinset _ _ _)] at hw_b
    have hwc : w ≠ c := fun h => hnot_cb (h ▸ hw_b.symm)
    have hwb : w ≠ b := hw_b.ne.symm
    have hw_Nc : w ∈ T.neighborFinset c := by
      rw [hNc_eq]
      exact Finset.mem_erase.mpr ⟨hwb, Finset.mem_erase.mpr ⟨hwc, Finset.mem_univ w⟩⟩
    have hw_adj_c : T.Adj w c := ((SimpleGraph.mem_neighborFinset _ _ _).mp hw_Nc).symm
    have hw_sub : ({c, b} : Finset V) ⊆ T.neighborFinset w := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hw_adj_c
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hw_b.symm
    have hw_card := Finset.card_le_card hw_sub
    rw [Finset.card_pair hbc.symm, SimpleGraph.card_neighborFinset_eq_degree,
      hleaves_deg1 w hwc hwb] at hw_card
    omega
  have hNb_erase_card : ((T.neighborFinset b).erase c).card = 1 := by
    have hc_in_Nb : c ∈ T.neighborFinset b := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_cb.symm
    rw [Finset.card_erase_of_mem hc_in_Nb, SimpleGraph.card_neighborFinset_eq_degree, hb_deg2]
  rcases Finset.card_eq_one.mp hNb_erase_card with ⟨l₃, hl₃_eq⟩
  have hl₃_mem : l₃ ∈ (T.neighborFinset b).erase c := by
    rw [hl₃_eq]; exact Finset.mem_singleton_self l₃
  have hl₃_ne_c : l₃ ≠ c := (Finset.mem_erase.mp hl₃_mem).1
  have hadj_bl₃ : T.Adj b l₃ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hl₃_mem).2
  have hl₃_ne_b : l₃ ≠ b := hadj_bl₃.ne.symm
  have hl₃_not_Nc : l₃ ∉ T.neighborFinset c := by
    intro hmem
    have hadj_cl₃ : T.Adj l₃ c := ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem).symm
    have hsub : ({c, b} : Finset V) ⊆ T.neighborFinset l₃ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_cl₃
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_bl₃.symm
    have hcard2 := Finset.card_le_card hsub
    rw [Finset.card_pair hbc.symm, SimpleGraph.card_neighborFinset_eq_degree,
      hleaves_deg1 l₃ hl₃_ne_c hl₃_ne_b] at hcard2
    omega
  have hNc_erase_card : ((T.neighborFinset c).erase b).card = 2 := by
    have hb_in_Nc : b ∈ T.neighborFinset c := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_cb
    rw [Finset.card_erase_of_mem hb_in_Nc, SimpleGraph.card_neighborFinset_eq_degree, hc_deg3]
  rcases Finset.card_eq_two.mp hNc_erase_card with ⟨l₁, l₂, hl₁₂_ne, hl₁₂_eq⟩
  have hl₁_in : l₁ ∈ (T.neighborFinset c).erase b := by rw [hl₁₂_eq]; simp
  have hl₂_in : l₂ ∈ (T.neighborFinset c).erase b := by rw [hl₁₂_eq]; simp
  have hl₁_ne_b : l₁ ≠ b := (Finset.mem_erase.mp hl₁_in).1
  have hl₂_ne_b : l₂ ≠ b := (Finset.mem_erase.mp hl₂_in).1
  have hadj_cl₁ : T.Adj c l₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hl₁_in).2
  have hadj_cl₂ : T.Adj c l₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_erase.mp hl₂_in).2
  have hl₁_ne_c : l₁ ≠ c := hadj_cl₁.ne.symm
  have hl₂_ne_c : l₂ ≠ c := hadj_cl₂.ne.symm
  have hl₁_ne_l₃ : l₁ ≠ l₃ := fun h => hl₃_not_Nc (h ▸ (Finset.mem_erase.mp hl₁_in).2)
  have hl₂_ne_l₃ : l₂ ≠ l₃ := fun h => hl₃_not_Nc (h ▸ (Finset.mem_erase.mp hl₂_in).2)
  let fFun : Fin 5 → V := ![c, b, l₁, l₂, l₃]
  have hf_inj : Function.Injective fFun := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [fFun] at hij <;> first
      | rfl
      | exact absurd hij hbc.symm
      | exact absurd hij hbc
      | exact absurd hij hl₁_ne_c.symm
      | exact absurd hij hl₁_ne_c
      | exact absurd hij hl₂_ne_c.symm
      | exact absurd hij hl₂_ne_c
      | exact absurd hij hl₃_ne_c.symm
      | exact absurd hij hl₃_ne_c
      | exact absurd hij hl₁_ne_b.symm
      | exact absurd hij hl₁_ne_b
      | exact absurd hij hl₂_ne_b.symm
      | exact absurd hij hl₂_ne_b
      | exact absurd hij hl₃_ne_b.symm
      | exact absurd hij hl₃_ne_b
      | exact absurd hij hl₁₂_ne
      | exact absurd hij hl₁₂_ne.symm
      | exact absurd hij hl₁_ne_l₃
      | exact absurd hij hl₁_ne_l₃.symm
      | exact absurd hij hl₂_ne_l₃
      | exact absurd hij hl₂_ne_l₃.symm
  have hf_bij : Function.Bijective fFun := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf_inj, by simp [hcard]⟩
  let f : Fin 5 ≃ V := Equiv.ofBijective fFun hf_bij
  apply iso_of_forward_adj_of_edge_card_eq f
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [canonicalT5] at hij
    all_goals
      try (exfalso; revert hij; decide)
    · exact hadj_cb
    · exact hadj_cl₁
    · exact hadj_cl₂
    · exact hadj_cb.symm
    · exact hadj_bl₃
    · exact hadj_cl₁.symm
    · exact hadj_cl₂.symm
    · exact hadj_bl₃.symm
  · rw [canonicalT5_edgeFinset_card]
    have hedge := hT.card_edgeFinset
    omega

/-- Unconditional proof of Graham's Conjecture for ALL trees of order `n <= 5`, ALL path trees
(`lineSeq 2 = n - 2`), and ALL star trees (`lineSeq 2 = (n - 1).choose 2`). -/
private theorem graham_unconditional_cases {n : ℕ}
    (T T' : SimpleGraph (Fin n)) [DecidableRel T.Adj] [DecidableRel T'.Adj]
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hseq2 : lineSeq ⟨Fin n, T⟩ 2 = lineSeq ⟨Fin n, T'⟩ 2)
    (hcase : n ≤ 5 ∨ lineSeq ⟨Fin n, T⟩ 2 = n - 2 ∨ lineSeq ⟨Fin n, T⟩ 2 = (n - 1).choose 2) :
    Nonempty (T ≃g T') := by
  classical
  have hn1 : 1 ≤ n := by
    have := Fintype.card_pos_iff.mpr hT.connected.nonempty
    simp only [Fintype.card_fin] at this
    omega
  by_cases hn_le1 : n ≤ 1
  · have hn_eq1 : n = 1 := by omega
    subst hn_eq1
    refine ⟨{ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
              map_rel_iff' := ?_ }⟩
    intro a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp
  · have hn2 : 2 ≤ n := by omega
    have hcard_fin : Fintype.card (Fin n) = n := Fintype.card_fin n
    by_cases hlow : lineSeq ⟨Fin n, T⟩ 2 = n - 2
    · have hlow' : lineSeq ⟨Fin n, T'⟩ 2 = n - 2 := hseq2.symm.trans hlow
      have hdegT : ∀ v : Fin n, T.degree v ≤ 2 :=
        (lineSeq_two_eq_lower_iff hT (by simpa [hcard_fin] using hn2)).mp (by simpa [hcard_fin] using hlow)
      have hdegT' : ∀ v : Fin n, T'.degree v ≤ 2 :=
        (lineSeq_two_eq_lower_iff hT' (by simpa [hcard_fin] using hn2)).mp (by simpa [hcard_fin] using hlow')
      rcases isTree_iso_canonicalPath hT hdegT with ⟨eT⟩
      rcases isTree_iso_canonicalPath hT' hdegT' with ⟨eT'⟩
      exact ⟨eT.symm.trans eT'⟩
    · have hn3 : 3 ≤ n := by
        by_contra hlt3
        have hn_eq2 : n = 2 := by omega
        subst hn_eq2
        have hge := lineSeq_two_ge_of_isTree hT (by simp)
        have hle := lineSeq_two_le_of_isTree hT (by simp)
        simp at hge hle
        exact hlow (by omega)
      by_cases hhigh : lineSeq ⟨Fin n, T⟩ 2 = (n - 1).choose 2
      · have hhigh' : lineSeq ⟨Fin n, T'⟩ 2 = (n - 1).choose 2 := hseq2.symm.trans hhigh
        rcases (lineSeq_two_eq_upper_iff hT (by simpa [hcard_fin] using hn3)).mp
            (by simpa [hcard_fin] using hhigh) with ⟨c, hc⟩
        rcases (lineSeq_two_eq_upper_iff hT' (by simpa [hcard_fin] using hn3)).mp
            (by simpa [hcard_fin] using hhigh') with ⟨c', hc'⟩
        rcases isTree_iso_canonicalStar hT c hc with ⟨eT⟩
        rcases isTree_iso_canonicalStar hT' c' hc' with ⟨eT'⟩
        exact ⟨eT.symm.trans eT'⟩
      · rcases hcase with hle5 | h1 | h2
        · have hge := lineSeq_two_ge_of_isTree hT (by simpa [hcard_fin] using hn2)
          have hle := lineSeq_two_le_of_isTree hT (by simpa [hcard_fin] using hn2)
          rw [hcard_fin] at hge hle
          have hn_cases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
          rcases hn_cases with rfl | rfl | rfl
          · exfalso
            have hc2 : (3 - 1).choose 2 = 1 := by decide
            omega
          · exfalso
            have hc3 : (4 - 1).choose 2 = 3 := by decide
            omega
          · have hnot_pT : ¬ ∀ v : Fin 5, T.degree v ≤ 2 := fun hp =>
              hlow ((lineSeq_two_eq_lower_iff hT (by simp)).mpr hp)
            have hnot_sT : ¬ ∃ c : Fin 5, T.degree c = 4 := fun hs =>
              hhigh ((lineSeq_two_eq_upper_iff hT (by simp)).mpr hs)
            have hlow' : lineSeq ⟨Fin 5, T'⟩ 2 ≠ 5 - 2 := fun h => hlow (hseq2.trans h)
            have hhigh' : lineSeq ⟨Fin 5, T'⟩ 2 ≠ (5 - 1).choose 2 := fun h => hhigh (hseq2.trans h)
            have hnot_pT' : ¬ ∀ v : Fin 5, T'.degree v ≤ 2 := fun hp =>
              hlow' ((lineSeq_two_eq_lower_iff hT' (by simp)).mpr hp)
            have hnot_sT' : ¬ ∃ c : Fin 5, T'.degree c = 4 := fun hs =>
              hhigh' ((lineSeq_two_eq_upper_iff hT' (by simp)).mpr hs)
            rcases isTree_iso_canonicalT5 hT (by simp) hnot_pT hnot_sT with ⟨eT⟩
            rcases isTree_iso_canonicalT5 hT' (by simp) hnot_pT' hnot_sT' with ⟨eT'⟩
            exact ⟨eT.symm.trans eT'⟩
        · exact absurd h1 hlow
        · exact absurd h2 hhigh

/-! Section 4: Equivalence-Preserving Split on Non-Path, Non-Star Trees on `Fin n` (`n >= 6`) -/

/-- Bounded-order non-path, non-star tree regime `6 <= n <= 10` on `Fin n`
(verified exhaustively by Weatherspoon and Zeilberger 2025). -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → n ≤ 10 →
    ∀ (T T' : SimpleGraph (Fin n)),
      T.IsTree → T'.IsTree →
      n - 1 ≤ lineSeq ⟨Fin n, T⟩ 2 →
      lineSeq ⟨Fin n, T⟩ 2 < (n - 1).choose 2 →
      (∀ k : ℕ, lineSeq ⟨Fin n, T⟩ k = lineSeq ⟨Fin n, T'⟩ k) →
      Nonempty (T ≃g T')

/-- Open general regime of Ron Graham's Tree Reconstruction Conjecture: non-path, non-star trees
on `Fin n` of order `11 <= n` (`n - 1 <= lineSeq ⟨Fin n, T⟩ 2 < (n - 1).choose 2`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 11 ≤ n →
    ∀ (T T' : SimpleGraph (Fin n)),
      T.IsTree → T'.IsTree →
      n - 1 ≤ lineSeq ⟨Fin n, T⟩ 2 →
      lineSeq ⟨Fin n, T⟩ 2 < (n - 1).choose 2 →
      (∀ k : ℕ, lineSeq ⟨Fin n, T⟩ k = lineSeq ⟨Fin n, T'⟩ k) →
      Nonempty (T ≃g T')

theorem main : H1 → H2 → type_of% @OMA.S_opg_grahams_conjecture_on_tree_reconstruction.main := by
  intro hH1 hH2 V W _ _ T T' hT hT' hseq
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  let n : ℕ := Fintype.card V
  have hcardW : Fintype.card W = n := by
    have h0 := hseq 0
    rw [lineSeq_zero, lineSeq_zero] at h0
    exact h0.symm
  let eV : V ≃ Fin n := Fintype.equivFin V
  let eW : W ≃ Fin n := Fintype.equivFinOfCardEq hcardW
  let TF : SimpleGraph (Fin n) := T.map eV
  let T'F : SimpleGraph (Fin n) := T'.map eW
  let isoT : T ≃g TF := SimpleGraph.Iso.map eV T
  let isoT' : T' ≃g T'F := SimpleGraph.Iso.map eW T'
  have hTF_tree : TF.IsTree := by
    refine ⟨?_, ?_⟩
    · exact hT.connected.map isoT.toHom isoT.surjective
    · intro x p hp
      have hp_pre : (p.map isoT.symm.toHom).IsCycle := hp.map isoT.symm.injective
      exact hT.isAcyclic _ hp_pre
  have hT'F_tree : T'F.IsTree := by
    refine ⟨?_, ?_⟩
    · exact hT'.connected.map isoT'.toHom isoT'.surjective
    · intro x p hp
      have hp_pre : (p.map isoT'.symm.toHom).IsCycle := hp.map isoT'.symm.injective
      exact hT'.isAcyclic _ hp_pre
  have hseqF : ∀ k : ℕ, lineSeq ⟨Fin n, TF⟩ k = lineSeq ⟨Fin n, T'F⟩ k := by
    intro k
    rw [← lineSeq_congr k isoT, ← lineSeq_congr k isoT', hseq k]
  suffices hF : Nonempty (TF ≃g T'F) by
    rcases hF with ⟨eF⟩
    exact ⟨(isoT.trans eF).trans isoT'.symm⟩
  by_cases hle5 : n ≤ 5
  · exact graham_unconditional_cases TF T'F hTF_tree hT'F_tree (hseqF 2) (Or.inl hle5)
  · have hn6 : 6 ≤ n := by omega
    have hge := lineSeq_two_ge_of_isTree hTF_tree (by simp; omega)
    have hle := lineSeq_two_le_of_isTree hTF_tree (by simp; omega)
    rw [Fintype.card_fin] at hge hle
    by_cases hlow : lineSeq ⟨Fin n, TF⟩ 2 = n - 2
    · exact graham_unconditional_cases TF T'F hTF_tree hT'F_tree (hseqF 2) (Or.inr (Or.inl hlow))
    · by_cases hhigh : lineSeq ⟨Fin n, TF⟩ 2 = (n - 1).choose 2
      · exact graham_unconditional_cases TF T'F hTF_tree hT'F_tree (hseqF 2) (Or.inr (Or.inr hhigh))
      · have hstrict_low : n - 1 ≤ lineSeq ⟨Fin n, TF⟩ 2 := by omega
        have hstrict_high : lineSeq ⟨Fin n, TF⟩ 2 < (n - 1).choose 2 := by omega
        by_cases hle10 : n ≤ 10
        · exact hH1 n hn6 hle10 TF T'F hTF_tree hT'F_tree hstrict_low hstrict_high hseqF
        · exact hH2 n (by omega) TF T'F hTF_tree hT'F_tree hstrict_low hstrict_high hseqF

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R1
