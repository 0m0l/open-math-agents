import OMAReductions.R_arxiv_2504_19201_R1_H2_R1

/-!
# Conjecture 8 of arXiv:2504.19201 for graphs with a Petersen colouring

Source: G. Mazzuoccolo and V. Mkrtchyan, *Expanding vertices to triangles in cubic graphs*,
arXiv:2504.19201, Remark 1, Theorem 6 and Corollary 2.

This file proves step `H1` of the reduction `arxiv-2504.19201.R1.H2.R1`: a cubic multigraph
with a Petersen colouring has four parity subgraphs that cover every edge once or twice, with
at most `|V(G)| / 10` vertices of degree three in one of them. The same theorem is step `H1`
of the reduction `arxiv-2504.19201.R2`, which has a proof by @bigdegenenergy. The proof here
was written separately.

The Petersen graph is the Kneser graph `KG(5, 2)`. Its vertices are the 2-element subsets of
`Fin 5` and its edges are the pairs `s(u, w)` of disjoint vertices.

1. `cover` is a list of four edge sets of `KG(5, 2)`. The first is the three edges at the
   vertex `{0, 1}` and a perfect matching of the other six vertices that are not adjacent to
   `{0, 1}`. The other three are perfect matchings. Every vertex has odd degree in each set,
   only `{0, 1}` has degree three, and every edge is in one or two of the sets. Lean checks
   these three facts by `decide`.
2. A Petersen colouring `φ` gives each vertex `v` of `G` a vertex `ψ v` of `KG(5, 2)`. One of
   the ten vertices `u₀` of `KG(5, 2)` has at most `|V(G)| / 10` vertices of `G` above it.
3. A permutation `σ` of `Fin 5` sends `u₀` to `{0, 1}`. It acts on `KG(5, 2)` and sends the
   edges at `u` bijectively to the edges at `σ u`. So `σ ∘ φ` is a Petersen colouring with
   vertex map `σ ∘ ψ`.
4. The four sets `J i` are the edges of `G` whose colour under `σ ∘ φ` is in `cover i`. The
   degree of `v` in `J i` is the degree of `σ (ψ v)` in `cover i`.
-/

namespace OMA.P_arxiv_2504_19201_R1_H2_R1_H1

/-- The edges of `KG(5, 2)` at the vertex `u`. -/
def star (u : Finset (Fin 5)) : Finset (Sym2 (Finset (Fin 5))) :=
  ((Finset.univ : Finset (Finset (Fin 5))).filter (fun w => w.card = 2 ∧ Disjoint u w)).image
    (fun w => s(u, w))

/-- Four parity subgraphs of `KG(5, 2)` that cover every edge once or twice. Only the vertex
`{0, 1}` has degree three in one of them. -/
def cover : Fin 4 → Finset (Sym2 (Finset (Fin 5))) :=
  ![{s({0, 1}, {2, 3}), s({0, 1}, {2, 4}), s({0, 1}, {3, 4}), s({0, 2}, {1, 3}),
      s({0, 3}, {1, 4}), s({0, 4}, {1, 2})},
    {s({0, 1}, {2, 3}), s({0, 2}, {1, 4}), s({0, 3}, {2, 4}), s({0, 4}, {1, 3}),
      s({1, 2}, {3, 4})},
    {s({0, 1}, {2, 4}), s({0, 2}, {3, 4}), s({0, 3}, {1, 2}), s({0, 4}, {1, 3}),
      s({1, 4}, {2, 3})},
    {s({0, 1}, {3, 4}), s({0, 2}, {1, 4}), s({0, 3}, {1, 2}), s({0, 4}, {2, 3}),
      s({1, 3}, {2, 4})}]

/-- Every vertex of `KG(5, 2)` has odd degree in each of the four sets. -/
theorem cover_odd : ∀ u : Finset (Fin 5), u.card = 2 → ∀ i : Fin 4,
    (star u ∩ cover i).card % 2 = 1 := by
  decide

/-- Only the vertex `{0, 1}` has degree three in one of the four sets. -/
theorem cover_three : ∀ u : Finset (Fin 5), u.card = 2 → ∀ i : Fin 4,
    (star u ∩ cover i).card = 3 → u = {0, 1} := by
  decide

/-- Every edge of `KG(5, 2)` is in one or two of the four sets. -/
theorem cover_count : ∀ u w : Finset (Fin 5), u.card = 2 → w.card = 2 → Disjoint u w →
    (∃ i : Fin 4, s(u, w) ∈ cover i) ∧
      (Finset.univ.filter (fun i : Fin 4 => s(u, w) ∈ cover i)).card ≤ 2 := by
  decide

/-- The edges at `u`, as a set. -/
theorem star_coe (u : Finset (Fin 5)) :
    (↑(star u) : Set (Sym2 (Finset (Fin 5)))) =
      {c | ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)} := by
  ext c
  simp only [star, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨w, ⟨hw, hd⟩, rfl⟩
    exact ⟨w, hw, hd, rfl⟩
  · rintro ⟨w, hw, hd, rfl⟩
    exact ⟨w, ⟨hw, hd⟩, rfl⟩

/-- A permutation of `Fin 5` sends the edges at `u` bijectively to the edges at its image. -/
theorem bijOn_star_map (σ : Equiv.Perm (Fin 5)) (u : Finset (Fin 5)) :
    Set.BijOn (Sym2.map (Finset.map σ.toEmbedding))
      {c | ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}
      {c | ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint (u.map σ.toEmbedding) w ∧
        c = s(u.map σ.toEmbedding, w)} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro c ⟨w, hw, hd, rfl⟩
    exact ⟨w.map σ.toEmbedding, by rw [Finset.card_map]; exact hw,
      (Finset.disjoint_map _).mpr hd, by rw [Sym2.map_mk]⟩
  · exact (Sym2.map.injective (Finset.map_injective _)).injOn
  · rintro c ⟨w, hw, hd, rfl⟩
    have hback : (w.map σ.symm.toEmbedding).map σ.toEmbedding = w := by
      ext x
      simp
    refine ⟨s(u, w.map σ.symm.toEmbedding),
      ⟨w.map σ.symm.toEmbedding, by rw [Finset.card_map]; exact hw, ?_, rfl⟩, ?_⟩
    · rw [Finset.disjoint_left] at hd ⊢
      intro x hx hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx'
      exact hd (Finset.mem_map_equiv.mpr hx) hy
    · rw [Sym2.map_mk, hback]

/-- Step `H1` of the reduction `arxiv-2504.19201.R1.H2.R1`. -/
theorem petersen_case : OMA.R_arxiv_2504_19201_R1_H2_R1.H1 := by
  intro n m G _ _ _ _ _ _ hφ
  classical
  obtain ⟨φ, hφ⟩ := hφ
  -- the vertex of `KG(5, 2)` below each vertex of `G`
  have hex : ∀ v : Fin n, ∃ u : Finset (Fin 5), v ∈ G.vertexSet →
      (u.card = 2 ∧ Set.BijOn φ (G.incidenceSet v)
        {c | ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint u w ∧ c = s(u, w)}) := by
    intro v
    by_cases hv : v ∈ G.vertexSet
    · obtain ⟨u, hu⟩ := hφ v hv
      exact ⟨u, fun _ => hu⟩
    · exact ⟨∅, fun h => absurd h hv⟩
  choose ψ hψ using hex
  obtain ⟨VG, hVG⟩ : ∃ VG : Finset (Fin n), ∀ v, v ∈ VG ↔ v ∈ G.vertexSet :=
    ⟨Finset.univ.filter (· ∈ G.vertexSet), fun v => by simp⟩
  -- a vertex of `KG(5, 2)` with few vertices of `G` above it
  have hTcard : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 5))).card = 10 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rfl
  have hsum : ∑ u ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)),
      (VG.filter (fun v => ψ v = u)).card = VG.card := by
    refine (Finset.card_eq_sum_card_fiberwise (f := ψ) (s := VG) ?_).symm
    intro v hv
    have hv' : v ∈ VG := hv
    exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (hψ v ((hVG v).mp hv')).1⟩)
  obtain ⟨u₀, hu₀T, hu₀⟩ : ∃ u₀ ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)),
      10 * (VG.filter (fun v => ψ v = u₀)).card ≤ VG.card := by
    have hne : (Finset.powersetCard 2 (Finset.univ : Finset (Fin 5))).Nonempty :=
      Finset.card_pos.mp (by omega)
    have heq : ∑ u ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)),
        10 * (VG.filter (fun v => ψ v = u)).card =
        ∑ _u ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 5)), VG.card := by
      rw [← Finset.mul_sum, hsum, Finset.sum_const, hTcard, smul_eq_mul]
    exact Finset.exists_le_of_sum_le hne (le_of_eq heq)
  -- a permutation that sends this vertex to `{0, 1}`
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hu₀T).2
  obtain ⟨σ, hσa, hσb⟩ : ∃ σ : Equiv.Perm (Fin 5), σ a = 0 ∧ σ b = 1 := by
    have hb' : Equiv.swap a 0 b ≠ 0 := by
      intro h
      have h2 : Equiv.swap a 0 b = Equiv.swap a 0 a := by rw [h, Equiv.swap_apply_left]
      exact hab ((Equiv.swap a 0).injective h2).symm
    refine ⟨Equiv.swap (Equiv.swap a 0 b) 1 * Equiv.swap a 0, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hb'.symm (by decide)]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hg : Function.Injective (Finset.map σ.toEmbedding) := Finset.map_injective _
  have hgu₀ : ({a, b} : Finset (Fin 5)).map σ.toEmbedding = {0, 1} := by
    rw [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
      Equiv.toEmbedding_apply, hσa, hσb]
  -- the colouring moved by the permutation
  have hψ' : ∀ v ∈ G.vertexSet,
      Set.BijOn (fun e => Sym2.map (Finset.map σ.toEmbedding) (φ e)) (G.incidenceSet v)
        ↑(star ((ψ v).map σ.toEmbedding)) := by
    intro v hv
    rw [star_coe]
    exact (bijOn_star_map σ (ψ v)).comp (hψ v hv).2
  obtain ⟨J, hJ⟩ : ∃ J : Fin 4 → Set (Fin m), ∀ i e, e ∈ J i ↔
      (e ∈ G.edgeSet ∧ Sym2.map (Finset.map σ.toEmbedding) (φ e) ∈ cover i) :=
    ⟨fun i => {e | e ∈ G.edgeSet ∧ Sym2.map (Finset.map σ.toEmbedding) (φ e) ∈ cover i},
      fun i e => Iff.rfl⟩
  have hdeg : ∀ i, ∀ v ∈ G.vertexSet, OMA.S_arxiv_2504_19201.degreeIn G (J i) v =
      (star ((ψ v).map σ.toEmbedding) ∩ cover i).card := by
    intro i v hv
    have hb := hψ' v hv
    have hset : G.incidenceSet v ∩ J i = G.incidenceSet v ∩
        (fun e => Sym2.map (Finset.map σ.toEmbedding) (φ e)) ⁻¹' ↑(cover i) := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, hJ]
      constructor
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, G.incidenceSet_subset_edgeSet v h1, h2⟩
    unfold OMA.S_arxiv_2504_19201.degreeIn
    rw [hset, ← Set.InjOn.ncard_image (hb.injOn.mono Set.inter_subset_left),
      Set.image_inter_preimage, hb.image_eq, ← Finset.coe_inter, Set.ncard_coe_finset]
  refine ⟨J, fun i e he => ((hJ i e).mp he).1, ?_, ?_, ?_⟩
  · intro i v hv
    rw [hdeg i v hv, Nat.odd_iff]
    exact cover_odd _ (by rw [Finset.card_map]; exact (hψ v hv).1) i
  · intro e he
    obtain ⟨x, y, hl⟩ := Graph.exists_isLink_of_mem_edgeSet he
    have hx : x ∈ G.vertexSet := hl.left_mem
    have hmem : Sym2.map (Finset.map σ.toEmbedding) (φ e) ∈
        {c | ∃ w : Finset (Fin 5), w.card = 2 ∧ Disjoint ((ψ x).map σ.toEmbedding) w ∧
          c = s((ψ x).map σ.toEmbedding, w)} := by
      have h := (hψ' x hx).mapsTo ((G.mem_incidenceSet x e).mpr hl.inc_left)
      rwa [star_coe] at h
    obtain ⟨w, hw, hd, hc⟩ := hmem
    have hcov := cover_count _ w (by rw [Finset.card_map]; exact (hψ x hx).1) hw hd
    rw [← hc] at hcov
    obtain ⟨⟨i, hi⟩, hle⟩ := hcov
    refine ⟨⟨i, (hJ i e).mpr ⟨he, hi⟩⟩, ?_⟩
    have hset : {i : Fin 4 | e ∈ J i} = ↑(Finset.univ.filter
        (fun i : Fin 4 => Sym2.map (Finset.map σ.toEmbedding) (φ e) ∈ cover i)) := by
      ext i
      simp [hJ, he]
    rw [hset, Set.ncard_coe_finset]
    exact hle
  · have hsub : {v : Fin n | ∃ i, OMA.S_arxiv_2504_19201.degreeIn G (J i) v = 3} ⊆
        ↑(VG.filter (fun v => ψ v = {a, b})) := by
      rintro v ⟨i, hi⟩
      have hv : v ∈ G.vertexSet := by
        by_contra hv
        rw [OMA.R_arxiv_2504_19201_R1.degreeIn_eq_zero G v hv] at hi
        omega
      rw [hdeg i v hv] at hi
      have h01 := cover_three _ (by rw [Finset.card_map]; exact (hψ v hv).1) i hi
      rw [← hgu₀] at h01
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(hVG v).mpr hv, hg h01⟩)
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at hle
    have hVc : G.vertexSet.ncard = VG.card := by
      have hco : (↑VG : Set (Fin n)) = G.vertexSet := by
        ext v
        simp [hVG]
      rw [← hco, Set.ncard_coe_finset]
    omega

end OMA.P_arxiv_2504_19201_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_19201_R1_H2_R1.H1 :=
  OMA.P_arxiv_2504_19201_R1_H2_R1_H1.petersen_case
