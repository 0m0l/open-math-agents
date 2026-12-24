import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
For a connected `d`-regular graph with `d ≥ 2`, a longest path spans whenever
the order is at most `2 * d + 2`. The standard longest-path crossing argument
first forces a nonspanning longest path to have precisely `2 * d` edges. Its two
endpoint-neighborhood index sets partition those edge positions, and there is a
unique omitted vertex `z`.

A rotation at an edge from the terminal vertex makes the following vertex on the
path an endpoint. Maximality forbids adjacency from `z` to any such endpoint. As
the index sets partition all positions, each neighbor of `z` therefore belongs
to the start's neighborhood. Regularity makes the two neighborhoods equal.
Apply this to the reversals of the rotated paths. The `d` distinct new starts
and `z` itself would each be adjacent to every neighbor of `z`, contradicting
degree `d`.

The crossing argument is the classical Dirac--Ore argument. It reuses the
walk-splicing method of `hippchen-longest-paths-conjecture.R1` (LTS #231618).
Cranston and O, *Hamiltonicity in connected regular graphs*, Theorem 2.1,
prove a Hamiltonian cycle at this order bound via Jackson's theorem, and their
Theorem 2.3 gives Hamiltonian paths up to order `3 * d + 3`.
https://arxiv.org/abs/1204.6457
-/

open SimpleGraph

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R1_H2_R1

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a b : V}

private def Longest (p : G.Walk a b) : Prop :=
  p.IsPath ∧ ∀ x y, ∀ q : G.Walk x y, q.IsPath → q.length ≤ p.length

private theorem start_not_mem_tail {x y : V} {p : G.Walk x y} (hp : p.IsPath) :
    x ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

private theorem path_append {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ t, t ∈ p.support → t ∈ q.support → t = y) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, List.disjoint_left.mpr ?_⟩
  intro t ht hs
  have he := h t ht (List.mem_of_mem_tail hs)
  exact start_not_mem_tail hq (he ▸ hs)

private theorem start_neighbor_mem {p : G.Walk a b} (hp : Longest p)
    {v : V} (ha : G.Adj a v) : v ∈ p.support := by
  by_contra hnot
  have hl := hp.2 v b (p.cons ha.symm) (hp.1.cons hnot)
  simp only [Walk.length_cons] at hl
  omega

private theorem end_neighbor_mem {p : G.Walk a b} (hp : Longest p)
    {v : V} (ha : G.Adj b v) : v ∈ p.support := by
  by_contra hnot
  have hl := hp.2 a v (p.concat ha) (hp.1.concat hnot ha)
  rw [Walk.length_concat] at hl
  omega

private theorem rotate_terminal {p : G.Walk a b} (hp : p.IsPath) {i : ℕ}
    (hi : i < p.length) (hb : G.Adj b (p.getVert i)) :
    ∃ q : G.Walk a (p.getVert (i + 1)), q.IsPath ∧ q.length = p.length ∧
      ∀ z, z ∈ q.support ↔ z ∈ p.support := by
  let l := p.take i
  let r := p.drop (i + 1)
  have hSplit : l.support ++ r.support = p.support := by
    have hle : (i + 1) ⊓ p.length = i + 1 := inf_eq_left.mpr (by omega)
    rw [show l.support = p.support.take (i + 1) from p.support_take i,
      show r.support = p.support.drop ((i + 1) ⊓ p.length) from p.drop_support_eq_support_drop_min _,
      hle, List.take_append_drop]
  have hDis : l.support.Disjoint r.support :=
    List.disjoint_of_nodup_append (hSplit.symm ▸ hp.support_nodup)
  have hNot : b ∉ l.support := fun h => hDis h r.end_mem_support
  let q := (l.concat hb.symm).append r.reverse
  refine ⟨q, ?_, ?_, ?_⟩
  · refine path_append ((hp.take i).concat hNot hb.symm) (hp.drop (i + 1)).reverse ?_
    intro z hzl hzr
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hzl
    rw [Walk.support_reverse] at hzr
    exact hzl.resolve_left (fun ht => hDis ht (List.mem_reverse.mp hzr))
  · simp only [q, l, r, Walk.length_append, Walk.length_concat, Walk.length_reverse,
      Walk.take_length, Walk.drop_length, inf_eq_left.mpr hi.le]
    omega
  · intro z
    rw [← hSplit]
    simp only [q, Walk.mem_support_append_iff, Walk.support_concat, List.mem_append,
      List.mem_singleton, Walk.support_reverse, List.mem_reverse]
    constructor
    · rintro ((hz | rfl) | hz)
      · exact Or.inl hz
      · exact Or.inr r.end_mem_support
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact Or.inl (Or.inl hz)
      · exact Or.inr hz

private theorem spans_of_crossing (hc : G.Connected) {p : G.Walk a b} (hp : Longest p)
    (hLong : 1 < p.length) {i : ℕ} (hi : i < p.length)
    (ha : G.Adj a (p.getVert (i + 1))) (hb : G.Adj b (p.getVert i)) :
    ∀ z, z ∈ p.support := by
  obtain ⟨q, hq, hqLen, hqSupport⟩ := rotate_terminal hp.1 hi hb
  let C := q.append ha.symm.toWalk
  have hDisTail : q.support.tail.Disjoint ha.symm.toWalk.support.tail := by
    rw [ha.symm.support_toWalk]
    apply List.disjoint_left.mpr
    intro z hz hza
    have he : z = a := by simpa using hza
    exact start_not_mem_tail hq (he ▸ hz)
  have hC : C.IsCycle := hq.isCycle_append ha.symm.isPath_toWalk hDisTail (Or.inl (hqLen.symm ▸ hLong))
  have hCLen : C.length = p.length + 1 := by
    simp only [C, Walk.length_append, Adj.length_toWalk, hqLen]
  have hCSupport (z) : z ∈ C.support ↔ z ∈ p.support := by
    simp only [C, Walk.mem_support_append_iff, hqSupport, Adj.support_toWalk, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (hz | rfl | rfl)
      · exact hz
      · exact p.getVert_mem_support _
      · exact p.start_mem_support
    · exact Or.inl
  intro z
  by_contra hz
  obtain ⟨r⟩ := hc.preconnected a z
  obtain ⟨⟨⟨x, y⟩, hxy⟩, _, hx, hy⟩ :=
    r.exists_boundary_dart {w | w ∈ p.support} p.start_mem_support hz
  change x ∈ p.support at hx
  change y ∉ p.support at hy
  let c := C.rotate x ((hCSupport x).mpr hx)
  have hC' : c.IsCycle := hC.rotate _
  have hNot : y ∉ c.dropLast.support := by
    intro hyq
    have hyc : y ∈ c.support := by
      rw [← Walk.support_dropLast_concat hC'.not_nil]
      exact List.mem_append.mpr (Or.inl hyq)
    exact hy ((hCSupport y).mp ((Walk.mem_support_rotate_iff C x _).mp hyc))
  have hl := hp.2 y _ (c.dropLast.cons hxy.symm) (hC'.isPath_dropLast.cons hNot)
  have hcLen : c.length = C.length := Walk.length_rotate _ _ _
  rw [Walk.length_cons, Walk.length_dropLast, hcLen, hCLen] at hl
  omega

variable [DecidableRel G.Adj]

private def leftIndices (p : G.Walk a b) : Finset ℕ :=
  (Finset.range p.length).filter (fun i => G.Adj a (p.getVert (i + 1)))

private def rightIndices (p : G.Walk a b) : Finset ℕ :=
  (Finset.range p.length).filter (fun i => G.Adj b (p.getVert i))

private theorem left_degree_le {p : G.Walk a b} (hp : Longest p) :
    G.degree a ≤ (leftIndices p).card := by
  classical
  change (G.neighborFinset a).card ≤ (leftIndices p).card
  have hSub : G.neighborFinset a ⊆ (leftIndices p).image (fun i => p.getVert (i + 1)) := by
    intro w hw
    have ha := (G.mem_neighborFinset a w).mp hw
    obtain ⟨j, he, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (start_neighbor_mem hp ha)
    cases j with
    | zero => exact (ha.ne (p.getVert_zero.symm.trans he)).elim
    | succ i =>
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, he⟩
      rwa [he]
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

private theorem right_degree_le {p : G.Walk a b} (hp : Longest p) :
    G.degree b ≤ (rightIndices p).card := by
  classical
  change (G.neighborFinset b).card ≤ (rightIndices p).card
  have hSub : G.neighborFinset b ⊆ (rightIndices p).image p.getVert := by
    intro w hw
    have hb := (G.mem_neighborFinset b w).mp hw
    obtain ⟨j, he, hj⟩ := Walk.mem_support_iff_exists_getVert.mp (end_neighbor_mem hp hb)
    have hne : j ≠ p.length := by
      intro e
      apply hb.ne
      simpa only [e, Walk.getVert_length] using he
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, he⟩
    rwa [he]
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

private theorem omitted_of_dense {p : G.Walk a b} (hp : Longest p) (hc : G.Connected)
    {d : ℕ} (hd : 2 ≤ d) (hreg : G.IsRegularOfDegree d) (hord : Fintype.card V ≤ 2 * d + 2)
    {z : V} (hz : z ∉ p.support) :
    G.neighborFinset z = G.neighborFinset a ∧ (rightIndices p).card = d := by
  classical
  have hLs : leftIndices p ⊆ Finset.range p.length := fun _ h => (Finset.mem_filter.mp h).1
  have hRs : rightIndices p ⊆ Finset.range p.length := fun _ h => (Finset.mem_filter.mp h).1
  have hL : d ≤ (leftIndices p).card := by simpa only [hreg a] using left_degree_le hp
  have hR : d ≤ (rightIndices p).card := by simpa only [hreg b] using right_degree_le hp
  have hLong : 1 < p.length := by
    have hl := Finset.card_le_card hLs
    rw [Finset.card_range] at hl
    omega
  have hDis : Disjoint (leftIndices p) (rightIndices p) := by
    refine Finset.disjoint_left.mpr (fun i hi hj => ?_)
    exact hz (spans_of_crossing hc hp hLong (Finset.mem_range.mp (hLs hi))
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 z)
  have hUnionSub := Finset.union_subset hLs hRs
  have hUnion := Finset.card_le_card hUnionSub
  rw [Finset.card_union_of_disjoint hDis, Finset.card_range] at hUnion
  have hzFin : z ∉ p.support.toFinset := fun h => hz (List.mem_toFinset.mp h)
  have hSupportCard : (insert z p.support.toFinset).card = p.length + 2 := by
    rw [Finset.card_insert_of_notMem hzFin, List.toFinset_card_of_nodup hp.1.support_nodup,
      Walk.length_support]
  have hSupport := Finset.card_le_univ (insert z p.support.toFinset)
  rw [hSupportCard] at hSupport
  have hAll : insert z p.support.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hSupportCard]
    omega
  have hPartition : leftIndices p ∪ rightIndices p = Finset.range p.length := by
    apply Finset.eq_of_subset_of_card_le hUnionSub
    rw [Finset.card_union_of_disjoint hDis, Finset.card_range]
    omega
  refine ⟨?_, by omega⟩
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    have hzw := (G.mem_neighborFinset z w).mp hw
    have hmember : w ∈ insert z p.support.toFinset := by rw [hAll]; exact Finset.mem_univ _
    have hwP : w ∈ p.support := List.mem_toFinset.mp
      ((Finset.mem_insert.mp hmember).resolve_left hzw.ne.symm)
    obtain ⟨j, he, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
    have hj0 : j ≠ 0 := by
      intro hzero
      exact hz (start_neighbor_mem hp (by simpa only [← he, hzero, Walk.getVert_zero] using hzw.symm))
    let i := j - 1
    have hij : i + 1 = j := by dsimp [i]; omega
    have hi : i < p.length := by omega
    have hiNotR : i ∉ rightIndices p := by
      intro hir
      obtain ⟨q, hq, hqLen, hs⟩ := rotate_terminal hp.1 hi (Finset.mem_filter.mp hir).2
      have hqMax : Longest q := ⟨hq, fun x y r hr => by rw [hqLen]; exact hp.2 x y r hr⟩
      have hqAdj : G.Adj (p.getVert (i + 1)) z := by simpa only [hij, he] using hzw.symm
      exact hz ((hs z).mp (end_neighbor_mem hqMax hqAdj))
    have hiL : i ∈ leftIndices p := by
      have hmem : i ∈ leftIndices p ∪ rightIndices p := by rw [hPartition]; exact Finset.mem_range.mpr hi
      exact (Finset.mem_union.mp hmem).resolve_right hiNotR
    exact (G.mem_neighborFinset a w).mpr (by simpa only [hij, he] using (Finset.mem_filter.mp hiL).2)
  · rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hreg a, hreg z]

private theorem hamiltonian_of_dense (hc : G.Connected) {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hord : Fintype.card V ≤ 2 * d + 2) :
    LovaszConjecture.HasHamiltonianPath G := by
  classical
  let _ : Nonempty V := hc.nonempty
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨a, b, p, hp.isHamiltonian_of_mem ?_⟩
  intro z
  by_contra hz
  have hpMax : Longest p := ⟨hp, hmax⟩
  have hright := (omitted_of_dense hpMax hc hd hreg hord hz).2
  let R := (rightIndices p).image (fun i => p.getVert (i + 1))
  have hInj : Set.InjOn (fun i => p.getVert (i + 1)) (rightIndices p : Set ℕ) := by
    intro i hi j hj hij
    have hiP := Finset.mem_range.mp (Finset.mem_filter.mp (show i ∈ rightIndices p from hi)).1
    have hjP := Finset.mem_range.mp (Finset.mem_filter.mp (show j ∈ rightIndices p from hj)).1
    have he := hp.getVert_injOn (by change i + 1 ≤ p.length; omega)
      (by change j + 1 ≤ p.length; omega) hij
    omega
  have hRCard : R.card = d := by
    unfold R
    rw [Finset.card_image_of_injOn hInj, hright]
  have hzR : z ∉ R := by
    intro hzR
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hzR
    exact hz (he ▸ p.getVert_mem_support (i + 1))
  have hn : (G.neighborFinset z).Nonempty := Finset.card_pos.mp (by
    rw [G.card_neighborFinset_eq_degree, hreg z]
    omega)
  obtain ⟨w, hw⟩ := hn
  have hSub : insert z R ⊆ G.neighborFinset w := by
    intro y hy
    rcases Finset.mem_insert.mp hy with hyz | hy
    · rw [hyz]
      exact (G.mem_neighborFinset w z).mpr ((G.mem_neighborFinset z w).mp hw).symm
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hi' := Finset.mem_filter.mp hi
      obtain ⟨q, hq, hqLen, hs⟩ := rotate_terminal hp (Finset.mem_range.mp hi'.1) hi'.2
      have hRevLen : q.reverse.length = p.length := (Walk.length_reverse q).trans hqLen
      have hRevMax : Longest q.reverse := ⟨hq.reverse, fun u v r hr => by rw [hRevLen]; exact hmax u v r hr⟩
      have hNot : z ∉ q.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        exact fun h => hz ((hs z).mp h)
      have hEq := (omitted_of_dense hRevMax hc hd hreg hord hNot).1
      have hAdj : G.Adj (p.getVert (i + 1)) w := (G.mem_neighborFinset _ w).mp (hEq ▸ hw)
      exact (G.mem_neighborFinset w _).mpr hAdj.symm
  have hTooMany := Finset.card_le_card hSub
  rw [Finset.card_insert_of_notMem hzR, hRCard, G.card_neighborFinset_eq_degree, hreg w] at hTooMany
  omega

/-- Sparse bipartite graphs in the higher-degree step. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ p q r m : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 0 < m ∧ Fintype.card V = p * q * r * m) →
    G.Connected → LovaszConjecture.IsVertexTransitive G → (∀ v, 4 ≤ G.degree v) →
    (∀ v, 2 * G.degree v + 3 ≤ Fintype.card V) → G.IsBipartite →
    LovaszConjecture.HasHamiltonianPath G

/-- Sparse nonbipartite graphs in the higher-degree step. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∃ p q r m : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ 0 < m ∧ Fintype.card V = p * q * r * m) →
    G.Connected → LovaszConjecture.IsVertexTransitive G → (∀ v, 4 ≤ G.degree v) →
    (∀ v, 2 * G.degree v + 3 ≤ Fintype.card V) → ¬ G.IsBipartite →
    LovaszConjecture.HasHamiltonianPath G

theorem main : H1 → H2 → OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R1.H2 := by
  intro bip nonbip V _ _ G _ horder hc ht hdeg
  obtain ⟨v₀⟩ := hc.nonempty
  have hreg (v : V) : G.degree v = G.degree v₀ := by
    obtain ⟨e, he⟩ := ht v v₀
    simpa only [card_neighborSet_eq_degree, he] using Fintype.card_congr (e.mapNeighborSet v)
  by_cases hdense : Fintype.card V ≤ 2 * G.degree v₀ + 2
  · exact hamiltonian_of_dense hc (by have := hdeg v₀; omega) hreg hdense
  have hsparse (v : V) : 2 * G.degree v + 3 ≤ Fintype.card V := by
    rw [hreg v]
    omega
  by_cases hb : G.IsBipartite
  · exact bip G horder hc ht hdeg hsparse hb
  · exact nonbip G horder hc ht hdeg hsparse hb

end OMA.R_LovaszConjecture_lovasz_conjecture_R1_H2_R1_H2_R1
