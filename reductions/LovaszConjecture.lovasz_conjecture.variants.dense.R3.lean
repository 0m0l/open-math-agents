import FormalConjectures.Wikipedia.LovaszConjecture

/-!
A longest path that misses a vertex has many interchangeable endpoints.
For every positive split of the minimum degree plus one, two sets of the
prescribed sizes can be paired arbitrarily as endpoints on the same support.
They have no edges between them, and neither set sees the omitted vertices.
-/

namespace OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R3
open SimpleGraph LovaszConjecture

/-- Two rotations of a path whose endpoints have no neighbours off the path. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (a b : V), l.Nodup → l.IsChain G.Adj →
    l.head? = some a → l.getLast? = some b → ¬ G.Adj a b →
    (∀ v, G.Adj a v → v ∈ l) → (∀ v, G.Adj b v → v ∈ l) →
    ∀ s t : ℕ, 0 < s → 0 < t → s + t = G.minDegree + 1 →
    ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
      ∀ x ∈ A, ∀ y ∈ B, ∃ p : List V, p.Perm l ∧ p.IsChain G.Adj ∧
        p.head? = some x ∧ p.getLast? = some y

/-- Grow past a proper support admitting all these families of paths.
The larger path may use a different vertex set. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
    G.Connected → IsVertexTransitive G → ε * Fintype.card V ≤ G.minDegree →
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    (∀ s t : ℕ, 0 < s → 0 < t → s + t = G.minDegree + 1 →
      ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
        ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y ∧ (∀ z ∉ S, ¬ G.Adj x z ∧ ¬ G.Adj y z) ∧
          ∃ p : List V, p.Nodup ∧ p.toFinset = S ∧ p.IsChain G.Adj ∧
            p.head? = some x ∧ p.getLast? = some y) →
    ∃ q : List V, q.Nodup ∧ q.IsChain G.Adj ∧ S.card < q.length

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- Neither end of a longest path can leave its support. In a connected
graph a closing edge would let us start at any boundary vertex. -/
lemma trapped (hc : G.Connected) {l : List V} {a b : V}
    (nd : l.Nodup) (ch : l.IsChain G.Adj) (ha : l.head? = some a)
    (hb : l.getLast? = some b) (miss : ∃ v, v ∉ l)
    (best : ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ l.length) :
    ¬ G.Adj a b ∧ (∀ v, G.Adj a v → v ∈ l) ∧ (∀ v, G.Adj b v → v ∈ l) := by
  have stay (p : List V) (perm : p.Perm l) (chain : p.IsChain G.Adj)
      (x : V) (hx : p.head? = some x) (v : V) (edge : G.Adj x v) : v ∈ l := by
    by_contra hv
    have hnd := List.nodup_cons.mpr ⟨mt perm.mem_iff.mp hv, perm.nodup_iff.mpr nd⟩
    have ext : (v :: p).IsChain G.Adj := by
      apply List.isChain_cons.mpr
      exact ⟨by simpa [hx] using edge.symm, chain⟩
    have := best _ hnd ext
    simp [perm.length_eq] at this
  refine ⟨?_, stay l (.refl _) ch a ha, stay l.reverse (List.reverse_perm _) ?_ b
    (by rw [List.head?_reverse, hb])⟩
  · intro close
    obtain ⟨w, hw⟩ := miss
    obtain ⟨walk⟩ := hc.preconnected a w
    obtain ⟨d, -, hin, hout⟩ := walk.exists_boundary_dart {x | x ∈ l}
      (List.mem_of_mem_head? ha) hw
    obtain ⟨u, v, eq⟩ := List.append_of_mem (show d.fst ∈ l from hin)
    have rotated : ((d.fst :: v) ++ u).IsChain G.Adj := by
      rw [eq, List.isChain_append] at ch
      apply ch.2.1.append ch.1
      intro x hx y hy
      have ex : some x = some b := by
        rw [eq, List.getLast?_append, show (d.fst :: v).getLast? = some x from hx] at hb
        exact hb
      have ey : some y = some a := by
        rw [eq, List.head?_append, show u.head? = some y from hy] at ha
        exact ha
      rw [Option.some.inj ex, Option.some.inj ey]
      exact close.symm
    exact hout (stay _ (by rw [eq]; exact List.perm_append_comm) rotated d.fst
      (by simp) d.snd d.adj)
  · exact List.isChain_reverse.mpr (ch.imp fun _ _ e => e.symm)

/-- A single support witnesses all the obstructions, with its cardinality
bounding the order of every path in the graph. -/
theorem obstruction [Fintype V] (rotate : H1) [DecidableRel G.Adj] (hc : G.Connected)
    (no : ¬ HasHamiltonianPath G) :
    ∃ S : Finset V, S.Nonempty ∧ S ≠ Finset.univ ∧
      (∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ S.card) ∧
      ∀ s t : ℕ, 0 < s → 0 < t → s + t = G.minDegree + 1 →
      ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
        ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y ∧ (∀ z ∉ S, ¬ G.Adj x z ∧ ¬ G.Adj y z) ∧
          ∃ p : List V, p.Nodup ∧ p.toFinset = S ∧ p.IsChain G.Adj ∧
            p.head? = some x ∧ p.getLast? = some y := by
  classical
  obtain ⟨v⟩ := hc.nonempty
  let P (m : ℕ) := ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = m
  have one : P 1 := ⟨[v], by simp, List.isChain_singleton _, rfl⟩
  have pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  obtain ⟨l, nd, ch, len⟩ := Nat.findGreatest_spec pos one
  have best (q : List V) (nq : q.Nodup) (cq : q.IsChain G.Adj) : q.length ≤ l.length := by
    rw [len]
    exact Nat.le_findGreatest nq.length_le_card ⟨q, nq, cq, rfl⟩
  have ne : l ≠ [] := by
    have h := best [v] (by simp) (List.isChain_singleton _)
    rintro rfl
    simp at h
  have miss : ∃ w, w ∉ l := by
    by_contra! all
    let p := Walk.ofSupport l ne ch
    have hs : p.support = l := Walk.support_ofSupport ne ch
    have path : p.IsPath := (Walk.isPath_def _).mpr (hs.symm ▸ nd)
    exact no ⟨_, _, p, path.isHamiltonian_of_mem (by rw [hs]; exact all)⟩
  have ha := List.head?_eq_some_head ne
  have hb := List.getLast?_eq_some_getLast ne
  obtain ⟨nab, left, right⟩ := trapped hc nd ch ha hb miss best
  refine ⟨l.toFinset, ⟨_, List.mem_toFinset.mpr (List.head_mem ne)⟩, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := miss
    intro eq
    exact hw (List.mem_toFinset.mp (eq.symm ▸ Finset.mem_univ w))
  · rw [List.toFinset_card_of_nodup nd]
    exact best
  intro s t hs ht sum
  obtain ⟨A, B, ca, cb, dis, paths⟩ := rotate G l _ _ nd ch ha hb nab left right s t hs ht sum
  refine ⟨A, B, ca, cb, dis, ?_⟩
  intro x hx y hy
  obtain ⟨p, perm, cp, px, py⟩ := paths x hx y hy
  have np := perm.nodup_iff.mpr nd
  have same : p.toFinset = l.toFinset := by ext z; simp [perm.mem_iff]
  obtain ⟨nxy, xl, yl⟩ := trapped hc np cp px py
    (by simpa only [perm.mem_iff] using miss) (by rw [perm.length_eq]; exact best)
  refine ⟨nxy, ?_, p, np, same, cp, px, py⟩
  intro z hz
  have out : z ∉ p := fun h => hz (List.mem_toFinset.mpr (perm.mem_iff.mp h))
  exact ⟨mt (xl z) out, mt (yl z) out⟩

theorem main : H1 → H2 → type_of% @LovaszConjecture.lovasz_conjecture.variants.dense := by
  intro rotate grow ε hε
  obtain ⟨n, step⟩ := grow ε hε
  refine ⟨n, ?_⟩
  intro V _ _ G _ hn hc hv hd
  by_contra no
  obtain ⟨S, ne, proper, best, holes⟩ := obstruction rotate hc no
  obtain ⟨q, nd, ch, longer⟩ := step G hn hc hv hd S ne proper holes
  exact (best q nd ch).not_gt longer

end OMA.R_LovaszConjecture_lovasz_conjecture_variants_dense_R3
