import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1

/-!
The edge bound yields the densities needed for the sharp Erdős–Gallai cycle theorem
and Brandt's theorem. Erdős–Gallai supplies a cycle longer than the parameter
`a`. Brandt's theorem then gives every length from three up to that cycle.

The proof of Brandt's theorem uses its Hamiltonian case, a low-degree vertex
outside a nonspanning longest cycle, and the case where deleting that vertex
leaves a bipartite graph. Otherwise it deletes the vertex and uses induction
on the number of vertices.
-/

namespace OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2

open SimpleGraph Finset

-- The Brandt lemmas and induction come from .oma/scratch/E65BrandtRed.lean.
private theorem retain_density (n e d : ℕ) (hn : 2 ≤ n) (hd : 2 * d < n)
    (hde : d ≤ e) (he : (n - 1) ^ 2 + 4 < 4 * e) :
    (n - 2) ^ 2 + 4 < 4 * (e - d) := by
  by_cases h : 2 * d + 2 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega] at he
    rw [show k + 2 - 2 = k by omega]
    zify [hde] at *
    nlinarith
  · have hn' : n = 2 * d + 1 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [hn', show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega] at he
    rw [show (2 * (k + 1)) ^ 2 = 4 * ((k + 1) ^ 2) by ring] at he
    have he' : (k + 1) ^ 2 + 2 ≤ e := by omega
    rw [hn', show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega]
    zify [hde] at he' ⊢
    nlinarith

private theorem induced_card {V : Type} [Fintype V] (x : V)
    [Fintype ↑({x}ᶜ : Set V)] :
    Fintype.card ↑({x}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  have h : Fintype.card ↑({x} : Set V) = 1 := by simp
  have hc := @Fintype.card_subtype_compl V _ (· ∈ ({x} : Set V)) _
    ‹Fintype ↑({x}ᶜ : Set V)›
  exact hc.trans (by rw [h])

private theorem induced_edges {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (x : V) :
    (G.induce ({x}ᶜ : Set V)).edgeSet.ncard = G.edgeSet.ncard - G.degree x := by
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card' G.edgeSet]
  exact (G.card_edgeFinset_induce_compl_singleton x).trans
    (G.card_edgeFinset_deleteIncidenceSet x)

private theorem cycle_length_bound {V : Type} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : m ∈ G.cycleLengths) : m ≤ Fintype.card V := by
  obtain ⟨a, w, hw, rfl⟩ := hm
  have h := hw.isPath_tail.length_lt
  rw [w.length_tail] at h
  omega

private theorem longest_cycle {V : Type} [Fintype V] {G : SimpleGraph V}
    {m : ℕ} (hm : m ∈ G.cycleLengths) :
    ∃ c ∈ G.cycleLengths, ∀ k ∈ G.cycleLengths, k ≤ c := by
  have hf : G.cycleLengths.Finite :=
    (Set.finite_le_nat (Fintype.card V)).subset fun _ hk => cycle_length_bound hk
  obtain ⟨c, hc, hmax⟩ := hf.exists_maximal ⟨m, hm⟩
  exact ⟨c, hc, fun k hk => le_of_not_gt fun hlt => (not_le_of_gt hlt) (hmax hk hlt.le)⟩

private theorem cycle_avoiding_vertex {V : Type} {G : SimpleGraph V} {a x : V}
    {w : G.Walk a a} (hw : w.IsCycle) (hx : x ∉ w.support) :
    w.length ∈ (G.induce ({x}ᶜ : Set V)).cycleLengths := by
  let s : Set V := {x}ᶜ
  have hs : ∀ v ∈ w.support, v ∈ s := by
    intro v hv
    simp only [s, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact fun h => hx (h ▸ hv)
  let z := w.induce s hs
  have hmap : z.map (SimpleGraph.Embedding.induce s).toHom = w := w.map_induce hs
  have hz : z.IsCycle := Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce s).toHom)
    (hmap.symm ▸ hw)
  have hl := (Walk.length_map (SimpleGraph.Embedding.induce s).toHom z).symm.trans
    (congrArg (fun t : G.Walk a a => t.length) hmap)
  exact ⟨_, z, hz, hl⟩

private theorem cycle_of_induced {V : Type} {G : SimpleGraph V} {s : Set V} {j : ℕ}
    (hj : j ∈ (G.induce s).cycleLengths) : j ∈ G.cycleLengths := by
  obtain ⟨a, w, hw, hj⟩ := hj
  let f : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  exact ⟨f.toHom a, w.map f.toHom, hw.map f.injective, (Walk.length_map f.toHom w).trans hj⟩

/-- Count edges using the independent neighborhood of a maximum-degree vertex.
Non-bipartiteness supplies an edge outside that neighborhood. Each neighbor
of the maximum-degree vertex can see at most one endpoint of this edge. -/
private theorem triangleFree_edge_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (hfree : G.CliqueFree 3) :
    4 * G.edgeSet.ncard ≤ (Fintype.card V - 1) ^ 2 + 4 := by
  classical
  have outside_edge (s : Set V) (hs : G.IsIndepSet s) :
      ∃ x y, x ∉ s ∧ y ∉ s ∧ G.Adj x y := by
    by_contra! h
    apply hnb
    refine isBipartite_iff_exists_isBipartiteWith.mpr
      ⟨s, sᶜ, ⟨disjoint_compl_right, ?_⟩⟩
    intro x y hxy
    by_cases hx : x ∈ s
    · exact Or.inl ⟨hx, fun hy => hs hx hy hxy.ne hxy⟩
    · exact Or.inr ⟨hx, by by_contra hy; exact h x y hx hy hxy⟩
  obtain ⟨a, _, _⟩ := outside_edge ∅ (by simp [SimpleGraph.IsIndepSet])
  let _ : Nonempty V := ⟨a⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let A := G.neighborFinset v
  have hA (z : V) : z ∈ A ↔ G.Adj v z := G.mem_neighborFinset v z
  have hi := G.isIndepSet_neighborSet_of_triangleFree hfree v
  obtain ⟨x, y, hx, hy, hxy⟩ := outside_edge _ hi
  have hxA : x ∈ Aᶜ := by simpa [hA] using hx
  have hyA : y ∈ Aᶜ := by simpa [hA] using hy
  let S := (Aᶜ.erase x).erase y
  have hSy : y ∈ Aᶜ.erase x := mem_erase.mpr ⟨hxy.ne.symm, hyA⟩
  have hS (z : V) : z ∈ S ↔ z ≠ y ∧ z ≠ x ∧ z ∉ A := by simp [S]
  have remaining (z : V) (hz : z ∉ A) (hzS : z ∉ S) : z = y ∨ z = x := by
    by_cases h : z = y
    · exact Or.inl h
    · exact Or.inr (by simpa [hS, h, hz] using hzS)
  have hcard : S.card + A.card + 2 = Fintype.card V := by
    calc
      S.card + A.card + 2 = A.card + ((S.card + 1) + 1) := by omega
      _ = A.card + (Aᶜ).card := by
        rw [show S.card + 1 = (Aᶜ.erase x).card from Finset.card_erase_add_one hSy,
          Finset.card_erase_add_one hxA]
      _ = Fintype.card V := Finset.card_add_card_compl A
  have indep (z t : V) (hz : z ∈ A) (ht : t ∈ A) : ¬G.Adj z t :=
    fun h => hi ((hA z).mp hz) ((hA t).mp ht) h.ne h
  let f (z : V) := if G.Adj x z then s(x, z) else s(y, z)
  let I := S.biUnion (fun z => G.incidenceFinset z)
  have incident (z t : V) (hz : z ∈ S) (h : G.Adj z t) : s(z, t) ∈ I :=
    mem_biUnion.mpr ⟨z, hz, (G.mem_incidenceFinset z _).mpr ((G.mem_incidenceSet z t).mpr h)⟩
  have side (z t : V) (hz : z ∉ A) (hzS : z ∉ S) (ht : t ∈ A) (h : G.Adj z t) :
      s(z, t) ∈ A.image f := by
    refine mem_image.mpr ⟨t, ht, ?_⟩
    have hzt := remaining z hz hzS
    rcases hzt with rfl | rfl
    · have hnot : ¬ G.Adj x t := fun hxt =>
        G.isIndepSet_neighborSet_of_triangleFree hfree t hxt.symm h.symm hxy.ne hxy
      simp [f, hnot]
    · simp [f, h]
  have covered : G.edgeFinset ⊆ I ∪ (insert s(x, y) (A.image f)) := by
    intro e
    refine Sym2.inductionOn e ?_
    intro z t he
    have hzt : G.Adj z t := (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)
    by_cases hzS : z ∈ S
    · exact mem_union_left _ (incident z t hzS hzt)
    by_cases htS : t ∈ S
    · exact mem_union_left _ (by simpa only [Sym2.eq_swap] using incident t z htS hzt.symm)
    apply mem_union_right
    by_cases hz : z ∈ A
    · have ht : t ∉ A := fun ht => indep z t hz ht hzt
      exact mem_insert_of_mem (by simpa only [Sym2.eq_swap] using side t z ht htS hz hzt.symm)
    by_cases ht : t ∈ A
    · exact mem_insert_of_mem (side z t hz hzS ht hzt)
    have hz' := remaining z hz hzS
    have ht' := remaining t ht htS
    rcases hz' with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact (G.irrefl hzt).elim
    · rw [Sym2.eq_swap]
      exact mem_insert_self _ _
    · exact mem_insert_self _ _
    · exact (G.irrefl hzt).elim
  have hI : I.card ≤ S.card * A.card := by
    calc
      I.card ≤ ∑ z ∈ S, (G.incidenceFinset z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ S, A.card := by
        apply sum_le_sum
        intro z _
        rw [G.card_incidenceFinset_eq_degree]
        exact (G.degree_le_maxDegree z).trans_eq hv
      _ = S.card * A.card := by simp
  have he : G.edgeSet.ncard ≤ (S.card + 1) * A.card + 1 := by
    rw [Set.ncard_eq_toFinset_card']
    change G.edgeFinset.card ≤ _
    have hcover := card_le_card covered
    have hsum := card_union_le I (insert s(x, y) (A.image f))
    have hins := card_insert_le s(x, y) (A.image f)
    have himage : (A.image f).card ≤ A.card := card_image_le
    rw [Nat.add_mul, one_mul]
    omega
  have hn : Fintype.card V - 1 = S.card + 1 + A.card := by omega
  rw [hn]
  have hsquare := sq_nonneg ((S.card : ℤ) + 1 - A.card)
  zify at he ⊢
  nlinarith

private theorem triangle_of_dense {V : Type} [Fintype V] (G : SimpleGraph V)
    (hnb : ¬ G.IsBipartite) (he : (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard) :
    3 ∈ G.cycleLengths := by
  classical
  by_contra h
  exact (not_le_of_gt he) (triangleFree_edge_bound G hnb (by
    intro s hs
    exact h (SimpleGraph.is3Clique_iff_exists_cycle_length_three.mp ⟨s, hs⟩)))


-- Edge arithmetic from @eltociear's reduction Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R1.
private theorem edge_arith (n a e : ℕ) (ha : 2 ≤ a) (h2a : 2 * a ≤ n) (he : a * (n - a) ≤ e)
    (hband : (n - 2 * a) ^ 2 + 5 < 2 * n) :
    a * (n - 1) < 2 * e ∧ (n - 1) ^ 2 + 4 < 4 * e := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 2 * a + d := ⟨n - 2 * a, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have h1 : 2 * (b + 2) + d - 2 * (b + 2) = d := by omega
  have h2 : 2 * (b + 2) + d - (b + 2) = b + 2 + d := by omega
  have h3 : 2 * (b + 2) + d - 1 = 2 * b + d + 3 := by omega
  rw [h1] at hband
  rw [h2] at he
  rw [h3]
  constructor <;> nlinarith

/-- Erdős–Gallai (1959), cycle version. For `k ≥ 2`, more than `k(n-1)/2` edges force a
cycle longer than `k`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    k * (Fintype.card V - 1) < 2 * G.edgeSet.ncard → ∃ m ∈ G.cycleLengths, k < m

/-- Häggkvist, Faudree and Schelp's Hamiltonian case, for proper cycle lengths above three. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    3 ∈ G.cycleLengths → Fintype.card V ∈ G.cycleLengths →
    ∀ j, 4 ≤ j → j < Fintype.card V → j ∈ G.cycleLengths

/-- A nonspanning longest cycle in a graph above the density threshold omits a
vertex whose degree is strictly less than half the order.

The Erdős–Gallai cycle bound gives a longest cycle of length at least half the
order. Consider a longest path on its complement with `p` vertices. If both
endpoints have degree at least half the order, each must meet the cycle.
Fix a cycle neighbor of the last endpoint. Each distinct cycle neighbor of the
first endpoint must be separated from it by at least `p + 1` edges in both
directions, since a shorter arc could be replaced by the outside path. The
neighbors of the first endpoint are nonconsecutive, so this bounds its degree
by half the cycle length. If it has only the fixed neighbor, its degree is at
most `p`. A degree of at least half the order then forces `p` to equal the
cycle length, but the path closes through the fixed neighbor to give a cycle
with `p + 1` vertices. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) (w : G.Walk a a),
    (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    w.IsCycle → (∀ k ∈ G.cycleLengths, k ≤ w.length) → w.length < Fintype.card V →
    ∃ x ∉ w.support, 2 * G.degree x < Fintype.card V

/-- When a vertex of degree less than half the order meets every odd cycle, the
dense graph has all intermediate lengths below any cycle avoiding that vertex. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V),
    (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
    3 ∈ G.cycleLengths → 2 * G.degree x < Fintype.card V →
    (G.induce ({x}ᶜ : Set V)).IsBipartite →
    ∀ c ∈ (G.induce ({x}ᶜ : Set V)).cycleLengths,
      ∀ j, 4 ≤ j → j < c → j ∈ G.cycleLengths

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1.H2 := by
  classical
  intro hEG hHamilton hLow hBipartite
  have aux (n : ℕ) : ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), ¬ G.IsBipartite →
      (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →
      ∀ m ∈ G.cycleLengths, ∀ j, 3 ≤ j → j ≤ m → j ∈ G.cycleLengths := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V inst hn G hnb he m hm j hj hjm
      have htri := triangle_of_dense G hnb he
      by_cases hj3 : j = 3
      · exact hj3 ▸ htri
      obtain ⟨c, hc, hmax⟩ := longest_cycle hm
      have hjc : j ≤ c := hjm.trans (hmax _ hm)
      by_cases hjeq : j = c
      · exact hjeq ▸ hc
      have hjlt : j < c := lt_of_le_of_ne hjc hjeq
      have hcn := cycle_length_bound hc
      by_cases hspan : c = Fintype.card V
      · apply hHamilton V G he htri (hspan ▸ hc) j (by omega)
        exact hspan ▸ hjlt
      obtain ⟨a, w, hw, rfl⟩ := hc
      obtain ⟨x, hx, hd⟩ := hLow V G a w he hw hmax (lt_of_le_of_ne hcn hspan)
      have hc' := cycle_avoiding_vertex hw hx
      let s : Set V := {x}ᶜ
      let G' := G.induce s
      by_cases hb' : G'.IsBipartite
      · exact hBipartite V G x he htri hd hb' w.length hc' j (by omega) hjlt
      have hn' : Fintype.card s = Fintype.card V - 1 := induced_card x
      have hde : G.degree x ≤ G.edgeSet.ncard := by
        rw [Set.ncard_eq_toFinset_card']
        exact G.degree_le_card_edgeFinset x
      have he' : (Fintype.card s - 1) ^ 2 + 4 < 4 * G'.edgeSet.ncard := by
        rw [hn', Nat.sub_sub, induced_edges G x]
        exact retain_density _ _ _ (by omega) hd hde he
      have hlt : Fintype.card s < n := by omega
      exact cycle_of_induced
        (ih (Fintype.card s) hlt s rfl G' hb' he' w.length hc' j hj hjc)
  intro n a V _ G hn ha h2a he hband hnb j hj
  obtain ⟨hj2, hja⟩ := Finset.mem_Icc.mp hj
  subst hn
  obtain ⟨hEGDensity, hBrandtDensity⟩ := edge_arith _ a _ ha h2a he hband
  obtain ⟨m, hm, ham⟩ := hEG V G a ha hEGDensity
  exact aux (Fintype.card V) V rfl G hnb hBrandtDensity m hm (j + 1) (by omega) (by omega)

end OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2
