import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1
import Mathlib

/-!
# Structural obstructions in the single-extra-color branch of edge-critical list coloring

For a `Δ`-edge-critical graph `G` with `3 ≤ Δ` and a `Δ`-list assignment `L` whose
union palette `P` has size `Δ + 1`, we prove three structural theorems:

1. **Vizing edge-degree-sum bound**: Every edge `u ~ v` satisfies
   `Δ + 2 ≤ G.degree u + G.degree v`.
2. **Non-regularity**: `G` cannot be `Δ`-regular on its non-isolated vertices;
   some edge `u ~ v` has `G.degree u < Δ`.
3. **Matching-plus-shift coloring theorem**: For every color `a ∈ P`, let `B_a` be
   the set of edges whose list contains `a`. If `B_a` contains a nonempty matching
   `M` with `(B_a \ M).card < Δ`, then coloring `G - e₀` (`e₀ ∈ M`) with `Δ` colors
   in `P \ {a}`, choosing a cyclic shift avoiding the unique forbidden color of
   each edge in `B_a \ M`, and assigning `a` to `M` yields a proper `L`-edge-coloring.

Consequently, any counterexample satisfies all three structural invariants, and
the remaining `3 ≤ Δ` problem splits into `Δ = 3` (`H1`) and `4 ≤ Δ` (`H2`).
-/

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1_H2_R1

open OMA.S_opg_list_colorings_of_edge_critical_graphs Finset

section Obstructions

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma adj_deleteEdges_singleton {G : SimpleGraph V} {u v a b : V}
    (huv : G.Adj u v) (hne : s(u, v) ≠ s(a, b)) :
    (G.deleteEdges {s(a, b)}).Adj u v := by
  rw [SimpleGraph.deleteEdges_adj]
  exact ⟨huv, by simpa using hne⟩

/-- In any `Δ`-edge-critical graph, every edge `u ~ v` satisfies `Δ + 2 ≤ deg(u) + deg(v)`. -/
private lemma critical_deg_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnot : ¬ EdgeColorable G G.maxDegree)
    (hcrit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    {u v : V} (huv : G.Adj u v) :
    G.maxDegree + 2 ≤ G.degree u + G.degree v := by
  by_contra hlt
  have hle : G.degree u + G.degree v ≤ G.maxDegree + 1 := by omega
  obtain ⟨c, hc⟩ := hcrit s(u, v) huv
  let usedU : Finset (Fin G.maxDegree) :=
    ((G.neighborFinset u).erase v).image (fun w => c s(u, w))
  let usedV : Finset (Fin G.maxDegree) :=
    ((G.neighborFinset v).erase u).image (fun w => c s(v, w))
  have hvU : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have huV : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
  have hcardU : usedU.card ≤ G.degree u - 1 := by
    calc usedU.card ≤ ((G.neighborFinset u).erase v).card := card_image_le
      _ = (G.neighborFinset u).card - 1 := card_erase_of_mem hvU
      _ = G.degree u - 1 := by rw [G.card_neighborFinset_eq_degree]
  have hcardV : usedV.card ≤ G.degree v - 1 := by
    calc usedV.card ≤ ((G.neighborFinset v).erase u).card := card_image_le
      _ = (G.neighborFinset v).card - 1 := card_erase_of_mem huV
      _ = G.degree v - 1 := by rw [G.card_neighborFinset_eq_degree]
  have hdu : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨v, hvU⟩
  have hdv : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨u, huV⟩
  have hunion : (usedU ∪ usedV).card < (Finset.univ : Finset (Fin G.maxDegree)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_union_le usedU usedV
    omega
  obtain ⟨col, -, hcol_not⟩ := exists_mem_notMem_of_card_lt_card hunion
  have hnotU : col ∉ usedU := fun h => hcol_not (mem_union_left usedV h)
  have hnotV : col ∉ usedV := fun h => hcol_not (mem_union_right usedU h)
  let c' : Sym2 V → Fin G.maxDegree := fun e => if e = s(u, v) then col else c e
  refine hnot ⟨c', ?_⟩
  intro a b d hab had hbd
  by_cases h1 : s(a, b) = s(u, v)
  · have h2 : s(a, d) ≠ s(u, v) := by
      intro h
      have heq : s(a, b) = s(a, d) := h1.trans h.symm
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hbd h'
      · exact hab.ne h'.symm
    simp only [c', h1, h2, ↓reduceIte]
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro heq
      exact hnotU (mem_image.mpr ⟨d, mem_erase.mpr ⟨hbd.symm, (G.mem_neighborFinset a d).mpr had⟩, heq.symm⟩)
    · intro heq
      exact hnotV (mem_image.mpr ⟨d, mem_erase.mpr ⟨hbd.symm, (G.mem_neighborFinset a d).mpr had⟩, heq.symm⟩)
  · by_cases h2 : s(a, d) = s(u, v)
    · simp only [c', h1, h2, ↓reduceIte]
      rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · intro heq
        exact hnotU (mem_image.mpr ⟨b, mem_erase.mpr ⟨hbd, (G.mem_neighborFinset a b).mpr hab⟩, heq⟩)
      · intro heq
        exact hnotV (mem_image.mpr ⟨b, mem_erase.mpr ⟨hbd, (G.mem_neighborFinset a b).mpr hab⟩, heq⟩)
    · simp only [c', h1, h2, ↓reduceIte]
      exact hc a b d (adj_deleteEdges_singleton hab h1) (adj_deleteEdges_singleton had h2) hbd

/-- No `Δ`-edge-critical graph with `3 ≤ Δ` is `Δ`-regular on its active vertices. -/
private lemma critical_has_low_deg_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ3 : 3 ≤ G.maxDegree)
    (hnot : ¬ EdgeColorable G G.maxDegree)
    (hcrit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) :
    ∃ u v : V, G.Adj u v ∧ G.degree u < G.maxDegree := by
  by_contra hreg
  push Not at hreg
  -- Every vertex incident to an edge has degree exactly Δ
  have hact_deg : ∀ x y : V, G.Adj x y → G.degree x = G.maxDegree := fun x y hxy =>
    le_antisymm (G.degree_le_maxDegree x) (hreg x y hxy)
  -- Since ¬ EdgeColorable G Δ, G must have at least one edge!
  have hedge_ne : G.edgeFinset.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    refine hnot ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro u v _ huv _ _
    have hmem : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huv
    rw [hempty] at hmem
    exact False.elim (notMem_empty _ hmem)
  obtain ⟨e₀, he₀⟩ := hedge_ne
  induction e₀ using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he₀
    obtain ⟨c, hc⟩ := hcrit s(u, v) huv
    let H : SimpleGraph V := G.deleteEdges {s(u, v)}
    let A : Finset V := Finset.univ.filter (fun x => 0 < G.degree x)
    have hA_deg : ∀ x ∈ A, G.degree x = G.maxDegree := by
      intro x hx
      have hpos : 0 < (G.neighborFinset x).card := by
        rw [G.card_neighborFinset_eq_degree]
        exact (mem_filter.mp hx).2
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      exact hact_deg x y ((G.mem_neighborFinset x y).mp hy)
    -- For each color a, the set of vertices incident to a color-a edge in H has even cardinality
    have hcolor_even : ∀ a : Fin G.maxDegree,
        Even (A.filter (fun x => ∃ y, H.Adj x y ∧ c s(x, y) = a)).card := by
      intro a
      let S : Finset V := A.filter (fun x => ∃ y, H.Adj x y ∧ c s(x, y) = a)
      let Ma : Finset (Sym2 V) := G.edgeFinset.filter (fun e => e ≠ s(u, v) ∧ c e = a)
      -- Double count pairs (x, e) with x ∈ e and e ∈ Ma: each e ∈ Ma has 2 endpoints in S,
      -- and each x ∈ S belongs to exactly 1 edge in Ma!
      have hdouble : S.card = 2 * Ma.card := by
        let pairs := S.biUnion (fun x => Ma.filter (fun e => x ∈ e) |>.image (fun e => (x, e)))
        have h1 : pairs.card = S.card := by
          rw [card_biUnion]
          · have hsum : ∑ x ∈ S, ((Ma.filter (fun e => x ∈ e)).image (fun e => (x, e))).card =
                ∑ _x ∈ S, 1 := by
              refine sum_congr rfl fun x hx => ?_
              rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
              obtain ⟨y, hxy, hca⟩ := (mem_filter.mp hx).2
              have heq : Ma.filter (fun e => x ∈ e) = {s(x, y)} := by
                ext e
                simp only [Ma, mem_filter, mem_singleton]
                constructor
                · rintro ⟨⟨heG, hene, heca⟩, hxe⟩
                  induction e using Sym2.ind with
                  | _ p q =>
                    have hpq : G.Adj p q := G.mem_edgeFinset.mp heG
                    have hpqH : H.Adj p q := adj_deleteEdges_singleton hpq hene
                    simp only [Sym2.mem_iff] at hxe
                    rcases hxe with rfl | rfl
                    · by_contra hqy
                      have hne : q ≠ y := fun h => hqy (by rw [h])
                      exact hc x q y hpqH hxy hne (heca.trans hca.symm)
                    · by_contra hpy
                      have hne : p ≠ y := fun h => hpy (by rw [h, Sym2.eq_swap])
                      exact hc x p y hpqH.symm hxy hne (by rw [Sym2.eq_swap]; exact heca.trans hca.symm)
                · rintro rfl
                  have hxyG : G.Adj x y := (SimpleGraph.deleteEdges_adj.mp hxy).1
                  have hne : s(x, y) ≠ s(u, v) := by
                    have hnot := (SimpleGraph.deleteEdges_adj.mp hxy).2
                    simpa using hnot
                  exact ⟨⟨G.mem_edgeFinset.mpr hxyG, hne, hca⟩, by simp⟩
              rw [heq, card_singleton]
            rw [hsum, sum_const, smul_eq_mul, mul_one]
          · intro x hx y hy hxy
            change Disjoint _ _
            rw [disjoint_left]
            intro p hp1 hp2
            rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
            rcases mem_image.mp hp2 with ⟨_, _, heq⟩
            exact hxy (Prod.mk.inj heq).1.symm
        let pairs' := Ma.biUnion (fun e => S.filter (fun x => x ∈ e) |>.image (fun x => (x, e)))
        have hpeq : pairs = pairs' := by
          ext ⟨x, e⟩
          simp only [pairs, pairs', mem_biUnion, mem_image, mem_filter]
          constructor
          · rintro ⟨x', hx', e', ⟨he'M, hx'e'⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨e', he'M, x', ⟨hx', hx'e'⟩, rfl⟩
          · rintro ⟨e', he'M, x', ⟨hx', hx'e'⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨x', hx', e', ⟨he'M, hx'e'⟩, rfl⟩
        have h2 : pairs'.card = 2 * Ma.card := by
          rw [card_biUnion]
          · have hsum : ∑ e ∈ Ma, ((S.filter (fun x => x ∈ e)).image (fun x => (x, e))).card =
                ∑ _e ∈ Ma, 2 := by
              refine sum_congr rfl fun e he => ?_
              rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
              obtain ⟨heG, hene, heca⟩ := mem_filter.mp he
              induction e using Sym2.ind with
              | _ p q =>
                have hpq : G.Adj p q := G.mem_edgeFinset.mp heG
                have hpqH : H.Adj p q := adj_deleteEdges_singleton hpq hene
                have hpA : p ∈ A := mem_filter.mpr ⟨mem_univ _, by
                  rw [← G.card_neighborFinset_eq_degree]
                  exact card_pos.mpr ⟨q, (G.mem_neighborFinset p q).mpr hpq⟩⟩
                have hqA : q ∈ A := mem_filter.mpr ⟨mem_univ _, by
                  rw [← G.card_neighborFinset_eq_degree]
                  exact card_pos.mpr ⟨p, (G.mem_neighborFinset q p).mpr hpq.symm⟩⟩
                have heq : S.filter (fun x => x ∈ s(p, q)) = {p, q} := by
                  ext x
                  simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
                  constructor
                  · rintro ⟨_, h | h⟩ <;> [exact Or.inl h; exact Or.inr h]
                  · rintro (rfl | rfl)
                    · exact ⟨mem_filter.mpr ⟨hpA, q, hpqH, heca⟩, Or.inl rfl⟩
                    · exact ⟨mem_filter.mpr ⟨hqA, p, hpqH.symm, by rw [Sym2.eq_swap]; exact heca⟩, Or.inr rfl⟩
                rw [heq, card_pair hpq.ne]
            rw [hsum, sum_const, smul_eq_mul, mul_comm]
          · intro e₁ _ e₂ _ hne
            change Disjoint _ _
            rw [disjoint_left]
            intro p hp1 hp2
            rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
            rcases mem_image.mp hp2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).2.symm
        rw [hpeq] at h1
        omega
      change Even S.card
      exact ⟨Ma.card, by omega⟩
    by_cases hAeven : Even A.card
    · -- Even case: pick a color missing at u in H; parity forces it to also miss v!
      let usedU : Finset (Fin G.maxDegree) :=
        ((G.neighborFinset u).erase v).image (fun w => c s(u, w))
      have hvU : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      have hcardU : usedU.card < (Finset.univ : Finset (Fin G.maxDegree)).card := by
        rw [card_univ, Fintype.card_fin]
        have h1 : usedU.card ≤ ((G.neighborFinset u).erase v).card := card_image_le
        have h2 : ((G.neighborFinset u).erase v).card = G.degree u - 1 := by
          rw [card_erase_of_mem hvU, G.card_neighborFinset_eq_degree]
        have h3 : G.degree u = G.maxDegree := hact_deg u v huv
        omega
      obtain ⟨col, -, hcol_not⟩ := exists_mem_notMem_of_card_lt_card hcardU
      let S : Finset V := A.filter (fun x => ∃ y, H.Adj x y ∧ c s(x, y) = col)
      let Mset : Finset V := A \ S
      have hM_even : Even Mset.card := by
        have hSsub : S ⊆ A := filter_subset _ _
        have h1 : Mset.card = A.card - S.card := card_sdiff_of_subset hSsub
        have h2 : S.card ≤ A.card := card_le_card hSsub
        obtain ⟨k, hk⟩ := hAeven
        obtain ⟨m, hm⟩ := hcolor_even col
        change S.card = m + m at hm
        exact ⟨k - m, by omega⟩
      have huM : u ∈ Mset := by
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by
          rw [← G.card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨v, hvU⟩⟩, ?_⟩
        intro huS
        obtain ⟨w, huwH, hc_eq⟩ := (mem_filter.mp huS).2
        have huwG : G.Adj u w := (SimpleGraph.deleteEdges_adj.mp huwH).1
        have hwv : w ≠ v := by
          rintro rfl
          exact (SimpleGraph.deleteEdges_adj.mp huwH).2 (by simp)
        exact hcol_not (mem_image.mpr ⟨w, mem_erase.mpr ⟨hwv, (G.mem_neighborFinset u w).mpr huwG⟩, hc_eq⟩)
      -- Every x ∈ A \ {u, v} has Δ distinct colors at its Δ neighbors in H, hence belongs to S!
      have hMsub : Mset ⊆ {u, v} := by
        intro x hx
        by_contra hnotuv
        simp only [mem_insert, mem_singleton, not_or] at hnotuv
        have hxA : x ∈ A := (mem_sdiff.mp hx).1
        have hxNotS : x ∉ S := (mem_sdiff.mp hx).2
        let f : V → Fin G.maxDegree := fun y => c s(x, y)
        have hf_inj : Set.InjOn f (G.neighborFinset x : Set V) := by
          intro y hy z hz hyz
          by_contra hne
          have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hz
          have hxy_ne : s(x, y) ≠ s(u, v) := by
            intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hnotuv.1 rfl
            · exact hnotuv.2 rfl
          have hxz_ne : s(x, z) ≠ s(u, v) := by
            intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hnotuv.1 rfl
            · exact hnotuv.2 rfl
          exact hc x y z (adj_deleteEdges_singleton hxy hxy_ne)
            (adj_deleteEdges_singleton hxz hxz_ne) hne hyz
        have himg_card : ((G.neighborFinset x).image f).card = G.maxDegree := by
          rw [card_image_of_injOn hf_inj, G.card_neighborFinset_eq_degree, hA_deg x hxA]
        have himg_eq : (G.neighborFinset x).image f = Finset.univ :=
          eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin, himg_card])
        have hcol_mem : col ∈ (G.neighborFinset x).image f := himg_eq ▸ mem_univ col
        rcases mem_image.mp hcol_mem with ⟨y, hy, hfy⟩
        have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
        have hxy_ne : s(x, y) ≠ s(u, v) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hnotuv.1 rfl
          · exact hnotuv.2 rfl
        exact hxNotS (mem_filter.mpr ⟨hxA, y, adj_deleteEdges_singleton hxy hxy_ne, hfy⟩)
      have hvM : v ∈ Mset := by
        by_contra hnv
        have hM1 : Mset = {u} := by
          ext x
          simp only [mem_singleton]
          constructor
          · intro hx
            have hmem := hMsub hx
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · rfl
            · exact absurd hx hnv
          · rintro rfl; exact huM
        rw [hM1, card_singleton] at hM_even
        obtain ⟨k, hk⟩ := hM_even
        omega
      have hnotV : ∀ w, H.Adj v w → c s(v, w) ≠ col := by
        intro w hvwH heq
        exact (mem_sdiff.mp hvM).2 (mem_filter.mpr ⟨(mem_sdiff.mp hvM).1, w, hvwH, heq⟩)
      have hnotU : ∀ w, H.Adj u w → c s(u, w) ≠ col := by
        intro w huwH heq
        exact (mem_sdiff.mp huM).2 (mem_filter.mpr ⟨(mem_sdiff.mp huM).1, w, huwH, heq⟩)
      let c' : Sym2 V → Fin G.maxDegree := fun e => if e = s(u, v) then col else c e
      refine hnot ⟨c', ?_⟩
      intro a b d hab had hbd
      by_cases h1 : s(a, b) = s(u, v)
      · have h2 : s(a, d) ≠ s(u, v) := by
          intro h
          have heq := h1.trans h.symm
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h'⟩ | ⟨_, h'⟩
          · exact hbd h'
          · exact hab.ne h'.symm
        simp only [c', h1, h2, ↓reduceIte]
        have hadH : H.Adj a d := adj_deleteEdges_singleton had h2
        rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hnotU d hadH).symm
        · exact (hnotV d hadH).symm
      · by_cases h2 : s(a, d) = s(u, v)
        · simp only [c', h1, h2, ↓reduceIte]
          have habH : H.Adj a b := adj_deleteEdges_singleton hab h1
          rw [Sym2.eq_iff] at h2
          rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnotU b habH
          · exact hnotV b habH
        · simp only [c', h1, h2, ↓reduceIte]
          exact hc a b d (adj_deleteEdges_singleton hab h1) (adj_deleteEdges_singleton had h2) hbd
    · -- Odd case: 2|E(G)| = Δ|A|, while each of Δ color classes in H covers ≤ |A| - 1 vertices,
      -- so 2(|E(G)| - 1) ≤ Δ(|A| - 1), forcing Δ ≤ 2, contradicting 3 ≤ Δ!
      have hAodd : Odd A.card := Nat.not_even_iff_odd.mp hAeven
      -- Sum of degrees over A equals 2 * G.edgeFinset.card
      have hhand : 2 * G.edgeFinset.card = G.maxDegree * A.card := by
        have hsum_all : ∑ x : V, G.degree x = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
        have hsum_A : ∑ x : V, G.degree x = ∑ x ∈ A, G.degree x := by
          symm
          refine sum_subset (subset_univ A) fun x _ hxA => ?_
          simp only [A, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hxA
          exact hxA
        have hsum_const : ∑ x ∈ A, G.degree x = G.maxDegree * A.card := by
          rw [sum_congr rfl (fun x hx => hA_deg x hx), sum_const, smul_eq_mul, mul_comm]
        omega
      -- Every color class in H = G - e₀ has ≤ (A.card - 1) / 2 edges (i.e. 2 * card ≤ A.card - 1)
      let E' : Finset (Sym2 V) := G.edgeFinset.erase s(u, v)
      have hE'card : E'.card = G.edgeFinset.card - 1 := card_erase_of_mem he₀
      have hE'pos : 1 ≤ G.edgeFinset.card := card_pos.mpr ⟨s(u, v), he₀⟩
      have hpart : E'.card = ∑ a : Fin G.maxDegree, (E'.filter (fun e => c e = a)).card := by
        rw [← card_biUnion]
        · congr 1
          ext e
          simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨fun he => ⟨c e, he, rfl⟩, fun ⟨_, he, _⟩ => he⟩
        · intro a _ b _ hab
          change Disjoint _ _
          rw [disjoint_left]
          intro e he1 he2
          exact hab ((mem_filter.mp he1).2.symm.trans (mem_filter.mp he2).2)
      have hbound_each : ∀ a : Fin G.maxDegree, 2 * (E'.filter (fun e => c e = a)).card ≤ A.card - 1 := by
        intro a
        let Ma := E'.filter (fun e => c e = a)
        let S : Finset V := A.filter (fun x => ∃ y, H.Adj x y ∧ c s(x, y) = a)
        have hSsub : S ⊆ A := filter_subset _ _
        have hScard_le : S.card ≤ A.card := card_le_card hSsub
        have hSeven : Even S.card := hcolor_even a
        have hSlt : S.card ≤ A.card - 1 := by
          obtain ⟨k, hk⟩ := hAodd
          obtain ⟨m, hm⟩ := hSeven
          omega
        -- Show 2 * Ma.card ≤ S.card via exact matching count (same biUnion argument)
        have h2Ma : 2 * Ma.card ≤ S.card := by
          let B := Ma.biUnion (fun e => S.filter (fun x => x ∈ e))
          have hBsub : B ⊆ S := biUnion_subset.mpr fun _ _ => filter_subset _ _
          have hBcard : B.card = 2 * Ma.card := by
            rw [card_biUnion]
            · have hsum : ∑ e ∈ Ma, (S.filter (fun x => x ∈ e)).card = ∑ _e ∈ Ma, 2 := by
                refine sum_congr rfl fun e he => ?_
                have heE' := (mem_filter.mp he).1
                have heca := (mem_filter.mp he).2
                have hene : e ≠ s(u, v) := (mem_erase.mp heE').1
                have heG : e ∈ G.edgeFinset := (mem_erase.mp heE').2
                induction e using Sym2.ind with
                | _ p q =>
                  have hpq : G.Adj p q := G.mem_edgeFinset.mp heG
                  have hpqH : H.Adj p q := adj_deleteEdges_singleton hpq hene
                  have hpA : p ∈ A := mem_filter.mpr ⟨mem_univ _, by
                    rw [← G.card_neighborFinset_eq_degree]
                    exact card_pos.mpr ⟨q, (G.mem_neighborFinset p q).mpr hpq⟩⟩
                  have hqA : q ∈ A := mem_filter.mpr ⟨mem_univ _, by
                    rw [← G.card_neighborFinset_eq_degree]
                    exact card_pos.mpr ⟨p, (G.mem_neighborFinset q p).mpr hpq.symm⟩⟩
                  have heq : S.filter (fun x => x ∈ s(p, q)) = {p, q} := by
                    ext x
                    simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
                    constructor
                    · rintro ⟨_, h | h⟩ <;> [exact Or.inl h; exact Or.inr h]
                    · rintro (rfl | rfl)
                      · exact ⟨mem_filter.mpr ⟨hpA, q, hpqH, heca⟩, Or.inl rfl⟩
                      · exact ⟨mem_filter.mpr ⟨hqA, p, hpqH.symm, by rw [Sym2.eq_swap]; exact heca⟩, Or.inr rfl⟩
                  rw [heq, card_pair hpq.ne]
              rw [hsum, sum_const, smul_eq_mul, mul_comm]
            · intro e₁ he₁ e₂ he₂ hne
              change Disjoint _ _
              rw [disjoint_left]
              intro x hx1 hx2
              have hxe1 := (mem_filter.mp hx1).2
              have hxe2 := (mem_filter.mp hx2).2
              have he1E' := (mem_filter.mp he₁).1
              have he2E' := (mem_filter.mp he₂).1
              have hc1 := (mem_filter.mp he₁).2
              have hc2 := (mem_filter.mp he₂).2
              induction e₁ using Sym2.ind with
              | _ p₁ q₁ =>
                induction e₂ using Sym2.ind with
                | _ p₂ q₂ =>
                  have hpq1 : H.Adj p₁ q₁ := adj_deleteEdges_singleton
                    (G.mem_edgeFinset.mp (mem_erase.mp he1E').2) (mem_erase.mp he1E').1
                  have hpq2 : H.Adj p₂ q₂ := adj_deleteEdges_singleton
                    (G.mem_edgeFinset.mp (mem_erase.mp he2E').2) (mem_erase.mp he2E').1
                  simp only [Sym2.mem_iff] at hxe1 hxe2
                  rcases hxe1 with rfl | rfl <;> rcases hxe2 with h | h
                  · subst h
                    have hq : q₁ ≠ q₂ := fun heq => hne (by rw [heq])
                    exact hc x q₁ q₂ hpq1 hpq2 hq (hc1.trans hc2.symm)
                  · subst h
                    have hq : q₁ ≠ p₂ := fun heq => hne (by rw [heq, Sym2.eq_swap])
                    exact hc x q₁ p₂ hpq1 hpq2.symm hq
                      (by rw [Sym2.eq_swap (a := x) (b := p₂)]; exact hc1.trans hc2.symm)
                  · subst h
                    have hq : p₁ ≠ q₂ := fun heq => hne (by rw [heq, Sym2.eq_swap])
                    exact hc x p₁ q₂ hpq1.symm hpq2 hq
                      (by rw [Sym2.eq_swap (a := x) (b := p₁)]; exact hc1.trans hc2.symm)
                  · subst h
                    have hq : p₁ ≠ p₂ := fun heq => hne (by rw [heq])
                    exact hc x p₁ p₂ hpq1.symm hpq2.symm hq
                      (by rw [Sym2.eq_swap (a := x) (b := p₁), Sym2.eq_swap (a := x) (b := p₂)]; exact hc1.trans hc2.symm)
          exact hBcard ▸ card_le_card hBsub
        change 2 * Ma.card ≤ A.card - 1
        omega
      have htot : 2 * E'.card ≤ G.maxDegree * (A.card - 1) := by
        calc 2 * E'.card
            = ∑ a : Fin G.maxDegree, 2 * (E'.filter (fun e => c e = a)).card := by
                rw [hpart, mul_sum]
          _ ≤ ∑ _a : Fin G.maxDegree, (A.card - 1) := sum_le_sum (fun a _ => hbound_each a)
          _ = G.maxDegree * (A.card - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have hApos : 1 ≤ A.card := by
        obtain ⟨k, hk⟩ := hAodd; omega
      have hmul : G.maxDegree * A.card = G.maxDegree * (A.card - 1) + G.maxDegree := by
        cases hAc : A.card with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      omega

/-- **Matching-plus-cyclic-shift theorem**: if for some palette color `a` the edges
allowing `a` contain a nonempty matching `M` leaving fewer than `Δ` remaining
`a`-allowing edges, then `G` admits a proper `L`-edge-coloring. -/
private lemma list_colorable_of_matching_plus_shift (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔpos : 0 < G.maxDegree)
    (hcrit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (L : Sym2 V → Finset ℕ) (hsize : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree)
    (hcard : (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card = G.maxDegree + 1)
    {a : ℕ} (haP : a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val))
    (M : Finset (Sym2 V)) (hMne : M.Nonempty)
    (hMB : M ⊆ G.edgeFinset.filter (fun e => a ∈ L e))
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂))
    (hrem : ((G.edgeFinset.filter (fun e => a ∈ L e)) \ M).card < G.maxDegree) :
    ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e := by
  let P : Finset ℕ := Finset.univ.biUnion (fun e : G.edgeSet => L e.val)
  have hLsubP : ∀ e ∈ G.edgeSet, L e ⊆ P := fun e he x hx =>
    mem_biUnion.mpr ⟨⟨e, he⟩, mem_univ _, hx⟩
  let Pa : Finset ℕ := P.erase a
  have hPa_card : Pa.card = G.maxDegree := by
    dsimp only [Pa]
    rw [card_erase_of_mem haP, hcard]
    omega
  obtain ⟨e₀, he₀M⟩ := hMne
  have he₀G : e₀ ∈ G.edgeSet := G.mem_edgeFinset.mp (mem_filter.mp (hMB he₀M)).1
  obtain ⟨φ, hφ⟩ := hcrit e₀ he₀G
  let eFin : Fin G.maxDegree ≃ {x : ℕ // x ∈ Pa} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPa_card])).symm
  let Ba : Finset (Sym2 V) := G.edgeFinset.filter (fun e => a ∈ L e)
  let R : Finset (Sym2 V) := Ba \ M
  -- For each edge e ∈ R, L e omits a unique color f(e) ∈ Pa
  have homit : ∀ e ∈ R, ∃ b ∈ Pa, b ∉ L e ∧ ∀ x ∈ Pa, x ≠ b → x ∈ L e := by
    intro e heR
    have heBa : e ∈ Ba := (mem_sdiff.mp heR).1
    have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (mem_filter.mp heBa).1
    have haL : a ∈ L e := (mem_filter.mp heBa).2
    have hdiff_card : (P \ L e).card = 1 := by
      rw [card_sdiff_of_subset (hLsubP e heG), hcard, hsize e heG]
      omega
    obtain ⟨b, hb_eq⟩ := card_eq_one.mp hdiff_card
    have hb_mem : b ∈ P \ L e := hb_eq ▸ mem_singleton_self b
    have hbP : b ∈ P := (mem_sdiff.mp hb_mem).1
    have hbL : b ∉ L e := (mem_sdiff.mp hb_mem).2
    have hba : b ≠ a := fun h => hbL (h ▸ haL)
    refine ⟨b, mem_erase.mpr ⟨hba, hbP⟩, hbL, ?_⟩
    intro x hxPa hxb
    by_contra hxL
    have hx_mem : x ∈ P \ L e := mem_sdiff.mpr ⟨mem_of_mem_erase hxPa, hxL⟩
    rw [hb_eq, mem_singleton] at hx_mem
    exact hxb hx_mem
  -- For each e ∈ R, define the unique bad shift k ∈ Fin Δ
  let badShift (e : Sym2 V) : Fin G.maxDegree :=
    if heR : e ∈ R then
      let b : {x : ℕ // x ∈ Pa} := ⟨(homit e heR).choose, (homit e heR).choose_spec.1⟩
      let y : Fin G.maxDegree := eFin.symm b
      let x : Fin G.maxDegree := φ e
      ⟨(y.val + G.maxDegree - x.val) % G.maxDegree, Nat.mod_lt _ hΔpos⟩
    else ⟨0, hΔpos⟩
  let bads : Finset (Fin G.maxDegree) := R.image badShift
  have hbads_lt : bads.card < (Finset.univ : Finset (Fin G.maxDegree)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le hrem
  obtain ⟨k, -, hk_not⟩ := exists_mem_notMem_of_card_lt_card hbads_lt
  let shift (x : Fin G.maxDegree) : Fin G.maxDegree :=
    ⟨(x.val + k.val) % G.maxDegree, Nat.mod_lt _ hΔpos⟩
  have hshift_inj : Function.Injective shift := by
    intro x y hxy
    have hval : (x.val + k.val) % G.maxDegree = (y.val + k.val) % G.maxDegree :=
      congrArg Fin.val hxy
    have hxlt := x.isLt
    have hylt := y.isLt
    have hklt := k.isLt
    have hxmod : (x.val + k.val) % G.maxDegree =
        if x.val + k.val < G.maxDegree then x.val + k.val else x.val + k.val - G.maxDegree := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hymod : (y.val + k.val) % G.maxDegree =
        if y.val + k.val < G.maxDegree then y.val + k.val else y.val + k.val - G.maxDegree := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hxmod, hymod] at hval
    ext
    split_ifs at hval <;> omega
  let c : Sym2 V → ℕ := fun e => if e ∈ M then a else (eFin (shift (φ e))).1
  refine ⟨c, ?_, ?_⟩
  · -- Proper edge coloring of G
    intro u v w huv huw hvw
    have he1_ne : s(u, v) ≠ s(u, w) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact hvw h'
      · exact huv.ne h'.symm
    by_cases h1 : s(u, v) ∈ M <;> by_cases h2 : s(u, w) ∈ M
    · exact False.elim (hMmatch s(u, v) h1 s(u, w) h2 he1_ne u ⟨by simp, by simp⟩)
    · simp only [c, h1, h2, ↓reduceIte]
      intro h
      exact (mem_erase.mp (eFin (shift (φ s(u, w)))).2).1 h.symm
    · simp only [c, h1, h2, ↓reduceIte]
      intro h
      exact (mem_erase.mp (eFin (shift (φ s(u, v)))).2).1 h
    · simp only [c, h1, h2, ↓reduceIte]
      have h1e0 : s(u, v) ≠ e₀ := fun h => h1 (h ▸ he₀M)
      have h2e0 : s(u, w) ≠ e₀ := fun h => h2 (h ▸ he₀M)
      have h1H : (G.deleteEdges {e₀}).Adj u v := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, by simpa using h1e0⟩
      have h2H : (G.deleteEdges {e₀}).Adj u w := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨huw, by simpa using h2e0⟩
      have hφne : φ s(u, v) ≠ φ s(u, w) := hφ u v w h1H h2H hvw
      intro h
      exact hφne (hshift_inj (eFin.injective (Subtype.ext h)))
  · -- Every edge gets a color from its list
    intro e heG
    by_cases heM : e ∈ M
    · simp only [c, heM, ↓reduceIte]
      exact (mem_filter.mp (hMB heM)).2
    · simp only [c, heM, ↓reduceIte]
      by_cases haL : a ∈ L e
      · have heR : e ∈ R := mem_sdiff.mpr ⟨mem_filter.mpr ⟨G.mem_edgeFinset.mpr heG, haL⟩, heM⟩
        have hspec := (homit e heR).choose_spec
        apply hspec.2.2 _ (eFin (shift (φ e))).2
        intro hbad
        apply hk_not
        refine mem_image.mpr ⟨e, heR, ?_⟩
        dsimp only [badShift]
        rw [dif_pos heR]
        have hsub : eFin (shift (φ e)) = ⟨(homit e heR).choose, hspec.1⟩ := Subtype.ext hbad
        have hsh : shift (φ e) = eFin.symm ⟨(homit e heR).choose, hspec.1⟩ := by
          rw [← hsub, Equiv.symm_apply_apply]
        have hval : ((φ e).val + k.val) % G.maxDegree =
            (eFin.symm ⟨(homit e heR).choose, hspec.1⟩).val := congrArg Fin.val hsh
        have hxlt := (φ e).isLt
        have hylt := (eFin.symm ⟨(homit e heR).choose, hspec.1⟩).isLt
        have hklt := k.isLt
        have h1mod : ((φ e).val + k.val) % G.maxDegree =
            if (φ e).val + k.val < G.maxDegree then (φ e).val + k.val
            else (φ e).val + k.val - G.maxDegree := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        set yv := (eFin.symm ⟨(homit e heR).choose, hspec.1⟩).val
        have h2mod : (yv + G.maxDegree - (φ e).val) % G.maxDegree =
            if yv + G.maxDegree - (φ e).val < G.maxDegree then yv + G.maxDegree - (φ e).val
            else yv + G.maxDegree - (φ e).val - G.maxDegree := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1mod] at hval
        ext
        dsimp only
        rw [h2mod]
        split_ifs at hval ⊢ <;> omega
      · -- a ∉ L e => L e = Pa!
        have hsub : L e ⊆ Pa := fun x hx =>
          mem_erase.mpr ⟨fun h => haL (h ▸ hx), hLsubP e heG hx⟩
        have heq : L e = Pa := eq_of_subset_of_card_le hsub (by rw [hsize e heG, hPa_card])
        rw [heq]
        exact (eFin (shift (φ e))).2

end Obstructions

/-- The cubic (`Δ = 3`) single-extra-color branch of Mohar's conjecture, equipped
with the edge-degree-sum bound, non-regularity, and matching-plus-shift obstruction. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 3 →
    ¬ EdgeColorable G 3 →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) 3) →
    (∀ u v : V, G.Adj u v → 5 ≤ G.degree u + G.degree v) →
    (∃ u v : V, G.Adj u v ∧ G.degree u < 3) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = 3) →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card < G.edgeFinset.card →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card = 4 →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ a ∈ L s(u, v) ∧ a ∈ L s(u, w)) →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∀ M : Finset (Sym2 V), M.Nonempty → M ⊆ G.edgeFinset.filter (fun e => a ∈ L e) →
          (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) →
          3 ≤ ((G.edgeFinset.filter (fun e => a ∈ L e)) \ M).card) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

/-- The higher-degree (`4 ≤ Δ`) single-extra-color branch of Mohar's conjecture,
equipped with the edge-degree-sum bound, non-regularity, and matching-plus-shift obstruction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ G.maxDegree →
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    (∀ u v : V, G.Adj u v → G.maxDegree + 2 ≤ G.degree u + G.degree v) →
    (∃ u v : V, G.Adj u v ∧ G.degree u < G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card < G.edgeFinset.card →
      (Finset.univ.biUnion (fun e : G.edgeSet => L e.val)).card = G.maxDegree + 1 →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ a ∈ L s(u, v) ∧ a ∈ L s(u, w)) →
      (∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∀ M : Finset (Sym2 V), M.Nonempty → M ⊆ G.edgeFinset.filter (fun e => a ∈ L e) →
          (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) →
          G.maxDegree ≤ ((G.edgeFinset.filter (fun e => a ∈ L e)) \ M).card) →
      ∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e

theorem main : H1 → H2 →
    OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1.H2 := by
  intro h3 h4 V _ _ G _ hΔ3 hnot hcrit L hsize hlt hcard hocc
  have hsum : ∀ u v : V, G.Adj u v → G.maxDegree + 2 ≤ G.degree u + G.degree v :=
    fun _ _ huv => critical_deg_sum G hnot hcrit huv
  have hlow : ∃ u v : V, G.Adj u v ∧ G.degree u < G.maxDegree :=
    critical_has_low_deg_edge G hΔ3 hnot hcrit
  by_cases hshift : ∃ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
      ∃ M : Finset (Sym2 V), M.Nonempty ∧ M ⊆ G.edgeFinset.filter (fun e => a ∈ L e) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) ∧
        ((G.edgeFinset.filter (fun e => a ∈ L e)) \ M).card < G.maxDegree
  · obtain ⟨a, haP, M, hMne, hMB, hMmatch, hrem⟩ := hshift
    exact list_colorable_of_matching_plus_shift G (by omega) hcrit L hsize hcard haP M hMne hMB
      hMmatch hrem
  · push Not at hshift
    have hshift' : ∀ a ∈ Finset.univ.biUnion (fun e : G.edgeSet => L e.val),
        ∀ M : Finset (Sym2 V), M.Nonempty → M ⊆ G.edgeFinset.filter (fun e => a ∈ L e) →
          (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x : V, ¬ (x ∈ e₁ ∧ x ∈ e₂)) →
          G.maxDegree ≤ ((G.edgeFinset.filter (fun e => a ∈ L e)) \ M).card :=
      fun a ha M hMne hMB hMm =>
        hshift a ha M hMne hMB (fun e₁ h1 e₂ h2 hne x hx1 hx2 => hMm e₁ h1 e₂ h2 hne x ⟨hx1, hx2⟩)
    rcases eq_or_lt_of_le hΔ3 with hΔeq | hΔgt
    · have hΔeq' : G.maxDegree = 3 := hΔeq.symm
      rw [hΔeq'] at hnot hcrit hsum hlow hsize hcard hshift'
      exact h3 V G hΔeq' hnot hcrit hsum hlow L hsize hlt hcard hocc hshift'
    · exact h4 V G (by omega) hnot hcrit hsum hlow L hsize hlt hcard hocc hshift'

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R1_H2_R1
