import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

/-!
# From path-and-cycle partitions to the odd-root replication bound

Lovász's mixed decomposition supplies an initial family. The remaining exchange
question concerns a graph with a hub and blocks of fixed size. An exchange may
alter the entire family as long as it stays within the half-order budget and
strictly decreases the number of cycles. The exchange is needed only above a
constant depending on the block size. Splitting the surviving cycles into two
paths costs at most that constant, which enough copies absorb.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2

/-- The connected, slightly relaxed form of Lovász's path-and-cycle theorem. -/
def H1 : Prop :=
  ∀ (X : Type) [Fintype X] (J : SimpleGraph X), J.Connected →
    ∃ (P : List (Σ u v, J.Path u v)) (C : List (Σ u, {w : J.Walk u u // w.IsCycle})),
      2 * (P.length + C.length) ≤ Fintype.card X + 1 ∧
      ((P.flatMap (fun p => p.2.2.val.edges) ++ C.flatMap (fun c => c.2.val.edges) : List _) :
        Multiset _) = J.edgeSet.toFinite.toFinset.val

/-- After the hub is deleted, no edge crosses between blocks of size `card V`.
At fixed block size, only a uniformly bounded number of cycles can resist an
exchange within the half-order piece budget. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V], ∃ bound : ℕ, ∀ (t : ℕ)
    (J : SimpleGraph (Option (Fin t × V))), J.Connected →
    (∀ i j a b, J.Adj (some (i, a)) (some (j, b)) → i = j) →
    let good (P : List (Σ u v, J.Path u v)) (C : List (Σ u, {w : J.Walk u u // w.IsCycle})) :=
      2 * (P.length + C.length) ≤ Fintype.card (Option (Fin t × V)) + 1 ∧
      ((P.flatMap (fun p => p.2.2.val.edges) ++ C.flatMap (fun c => c.2.val.edges) : List _) :
        Multiset _) = J.edgeSet.toFinite.toFinset.val
    ∀ P C, good P C → bound < C.length → ∃ P' C', good P' C' ∧ C'.length < C.length

section

private theorem split_cycles {X : Type} (J : SimpleGraph X)
    (C : List (Σ u, {w : J.Walk u u // w.IsCycle})) :
    ∃ L : List (Σ u v, J.Path u v), L.length = 2 * C.length ∧
      L.flatMap (fun p => p.2.2.val.edges) = C.flatMap (fun c => c.2.val.edges) := by
  induction C with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨L, hl, he⟩ := ih
    let w := c.2.val
    have hc : w.IsCycle := c.2.property
    let a := w.adj_snd hc.not_nil
    let first : Σ u v, J.Path u v := ⟨c.1, w.snd, a.toWalk, a.isPath_toWalk⟩
    let rest : Σ u v, J.Path u v := ⟨w.snd, c.1, w.tail, hc.isPath_tail⟩
    have hw : s(c.1, w.snd) :: w.tail.edges = w.edges :=
      congrArg (fun q : J.Walk c.1 c.1 => q.edges) (w.cons_tail_eq hc.not_nil)
    refine ⟨first :: rest :: L, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · change (s(c.1, w.snd) :: w.tail.edges) ++ L.flatMap _ = w.edges ++ cs.flatMap _
      rw [hw, he]

private theorem decompose_list {X : Type} [Fintype X] (J : SimpleGraph X)
    (P : List (Σ u v, J.Path u v))
    (h : ((P.flatMap (fun p => p.2.2.val.edges) : List _) : Multiset _) =
      J.edgeSet.toFinite.toFinset.val) : HasPathDecomposition J P.length := by
  let edges (p : Σ u v, J.Path u v) := p.2.2.val.edges
  have hn : (Multiset.ofList (P.flatMap edges)).Nodup := by
    change (Multiset.ofList (P.flatMap (fun p => p.2.2.val.edges))).Nodup
    rw [h]
    exact J.edgeSet.toFinite.toFinset.nodup
  have hpair := (List.nodup_flatMap.mp (Multiset.coe_nodup.mp hn)).2
  refine ⟨fun i => ⟨(P.get i).1, (P.get i).2.1, (P.get i).2.2.val⟩,
    fun i => (P.get i).2.2.property, ?_⟩
  intro e he
  have hm : e ∈ P.flatMap edges := by
    change e ∈ ((P.flatMap edges : List _) : Multiset _)
    rw [h]
    exact (Set.Finite.mem_toFinset _).mpr he
  obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp hm
  obtain ⟨i, hi⟩ := List.get_of_mem hp
  have hmem : e ∈ edges (P.get i) := hi ▸ hep
  refine ⟨i, hmem, ?_⟩
  intro j hj
  rcases lt_trichotomy j i with hji | hji | hij
  · exact False.elim (List.disjoint_left.mp ((List.pairwise_iff_get.mp hpair) j i hji) hj hmem)
  · exact hji
  · exact False.elim (List.disjoint_left.mp ((List.pairwise_iff_get.mp hpair) i j hij) hmem hj)

private theorem minimize_cycles {A B : Type} (good : A → List B → Prop) (bound : ℕ)
    (start : ∃ P C, good P C)
    (descend : ∀ P C, good P C → bound < C.length → ∃ P' C', good P' C' ∧ C'.length < C.length) :
    ∃ P C, good P C ∧ C.length ≤ bound := by
  classical
  let feasible (k : ℕ) := ∃ P C, good P C ∧ C.length = k
  obtain ⟨P₀, C₀, hg₀⟩ := start
  have hex : ∃ k, feasible k := ⟨C₀.length, P₀, C₀, hg₀, rfl⟩
  obtain ⟨P, C, hg, hk⟩ := Nat.find_spec hex
  refine ⟨P, C, hg, ?_⟩
  by_contra! hlarge
  obtain ⟨P', C', hgood, hlt⟩ := descend P C hg hlarge
  have hmin := Nat.find_min' hex (show feasible C'.length from ⟨P', C', hgood, rfl⟩)
  omega

private theorem hub_connected {V : Type} {t : ℕ} (G : SimpleGraph V) (r : V)
    (J : SimpleGraph (Option (Fin t × V))) (hg : G.Connected)
    (spoke : ∀ i, J.Adj none (some (i, r)))
    (inside : ∀ (i : Fin t) a b, G.Adj a b → J.Adj (some (i, a)) (some (i, b))) : J.Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨none, ?_⟩
  rintro (_ | ⟨i, a⟩)
  · exact .rfl
  · let f : G →g J := ⟨fun v => some (i, v), fun {a b} h => inside i a b h⟩
    obtain ⟨w⟩ := hg r a
    exact ⟨.cons (spoke i) (w.map f)⟩

end

theorem main : H1 → H2 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.H2 := by
  intro hinit hexchange V _ G hg hr
  obtain ⟨r, hr⟩ := hr
  obtain ⟨bound, exchange⟩ := hexchange V
  let t := 4 * bound + 5
  have hgraph (J : SimpleGraph (Option (Fin t × V))) (hc : J.Connected)
      (blocks : ∀ i j a b, J.Adj (some (i, a)) (some (j, b)) → i = j) :
      ∃ m, 4 * m ≤ 2 * (t * Fintype.card V) + t + 4 ∧ HasPathDecomposition J m := by
    let good (P : List (Σ u v, J.Path u v)) (C : List (Σ u, {w : J.Walk u u // w.IsCycle})) :=
      2 * (P.length + C.length) ≤ Fintype.card (Option (Fin t × V)) + 1 ∧
      ((P.flatMap (fun p => p.2.2.val.edges) ++ C.flatMap (fun c => c.2.val.edges) : List _) :
        Multiset _) = J.edgeSet.toFinite.toFinset.val
    obtain ⟨P, C, ⟨hp, hedge⟩, hsmall⟩ :=
      minimize_cycles good bound (hinit _ J hc) (exchange t J hc blocks)
    obtain ⟨L, hl, he⟩ := split_cycles J C
    refine ⟨(P ++ L).length, ?_, decompose_list J (P ++ L) ?_⟩
    · rw [List.length_append]
      simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at hp
      have ht : 4 * bound ≤ t := by dsimp [t]; omega
      omega
    · simpa only [List.flatMap_append, he] using hedge
  refine ⟨r, hr, t, by dsimp [t]; omega, ?_⟩
  apply hgraph
  · apply hub_connected G r _ hg
    · exact fun _ => rfl
    · exact fun _ _ _ ha => ⟨rfl, ha⟩
  · exact fun _ _ _ _ ha => ha.1

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1
