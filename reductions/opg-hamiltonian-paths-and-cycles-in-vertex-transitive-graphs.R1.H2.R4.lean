import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

/-!
# Orbit cuts in minimal transitive spanning graphs

Choose an inclusion-minimal connected vertex-transitive spanning graph. Removing
any one undirected edge orbit disconnects it. In fact the deleted edges are
exactly the edges between the resulting components, by transitivity on the
orbit. Each new orbit therefore doubles the number of vertices accessible
using the previous orbits and the new one. This gives a logarithmic bound on
the number of edge orbits in the remaining non-edge-transitive case.
-/

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R4

open SimpleGraph
open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

/-- The minimal edge-transitive case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G →
    (∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K) →
    (∀ x y u v, G.Adj x y → G.Adj u v →
      ∃ f : G ≃g G, (f x = u ∧ f y = v) ∨ (f x = v ∧ f y = u)) →
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

/-- Multiple orbits, each separated by its own invariant component partition.
At a fixed vertex any set of representatives has logarithmic size. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G →
    (∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K) →
    let orbit (x y u v : V) := ∃ f : G ≃g G, (f x = u ∧ f y = v) ∨ (f x = v ∧ f y = u)
    (∃ x y u v, G.Adj x y ∧ G.Adj u v ∧ ¬ orbit x y u v) →
    (∀ x y, G.Adj x y → ∃ K : SimpleGraph V,
      (∀ u v, K.Adj u v ↔ G.Adj u v ∧ ¬ orbit x y u v) ∧
      (∀ f : G ≃g G, ∀ u v, K.Adj (f u) (f v) ↔ K.Adj u v) ∧
      (∀ u v, G.Adj u v → (¬ K.Reachable u v ↔ orbit x y u v))) →
    (∀ (o : V) (S : Finset V), (∀ v ∈ S, G.Adj o v) →
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬ orbit o v o w) →
      2 ^ S.card ≤ Fintype.card V) →
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

variable {V : Type} {G K : SimpleGraph V}

private theorem transport (inv : ∀ f : G ≃g G, ∀ u v, K.Adj (f u) (f v) ↔ K.Adj u v)
    (f : G ≃g G) {u v : V} (h : K.Reachable u v) : K.Reachable (f u) (f v) := by
  let g : K →g K := ⟨f, fun {a b} hab => (inv f a b).mpr hab⟩
  exact h.map g

private theorem orbit_cut (hc : G.Connected) (ht : IsVertexTransitive G)
    (hm : ∀ L : SimpleGraph V, L ≤ G → L.Connected → IsVertexTransitive L → G ≤ L)
    (x y : V) (hxy : G.Adj x y) :
    let O (u v : V) := ∃ f : G ≃g G, (f x = u ∧ f y = v) ∨ (f x = v ∧ f y = u)
    ∃ L : SimpleGraph V,
      (∀ u v, L.Adj u v ↔ G.Adj u v ∧ ¬ O u v) ∧
      (∀ f : G ≃g G, ∀ u v, L.Adj (f u) (f v) ↔ L.Adj u v) ∧
      (∀ u v, G.Adj u v → (¬ L.Reachable u v ↔ O u v)) := by
  intro O
  have pushO (f : G ≃g G) {u v} (h : O u v) : O (f u) (f v) := by
    obtain ⟨g, h⟩ := h
    exact ⟨RelIso.trans g f, h.imp
      (fun h => ⟨congrArg f h.1, congrArg f h.2⟩)
      (fun h => ⟨congrArg f h.1, congrArg f h.2⟩)⟩
  have invO (f : G ≃g G) (u v) : O (f u) (f v) ↔ O u v := by
    refine ⟨fun h => ?_, pushO f⟩
    simpa only [RelIso.symm_apply_apply] using pushO f.symm h
  let L : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ ¬ O u v
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨f, hf⟩ => h.2 ⟨f, hf.symm⟩⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have inv (f : G ≃g G) (u v) : L.Adj (f u) (f v) ↔ L.Adj u v :=
    and_congr f.map_adj_iff (not_congr (invO f u v))
  have htL : IsVertexTransitive L := by
    intro a b
    obtain ⟨f, hf⟩ := ht a b
    exact ⟨⟨f.toEquiv, fun {u v} => inv f u v⟩, hf⟩
  have sep : ¬ L.Reachable x y := by
    intro hr
    have step (a b : V) (hab : G.Adj a b) : L.Reachable a b := by
      by_cases ho : O a b
      · obtain ⟨f, h | h⟩ := ho
        · rw [← h.1, ← h.2]
          exact transport inv f hr
        · rw [← h.1, ← h.2]
          exact (transport inv f hr).symm
      · exact (show L.Adj a b from ⟨hab, ho⟩).reachable
    have hcL : L.Connected := by
      let _ := hc.nonempty
      constructor
      intro a b
      have h := (G.reachable_iff_reflTransGen a b).mp (hc a b)
      induction h with
      | refl => exact .refl _
      | tail _ he ih => exact ih.trans (step _ _ he)
    have hle := hm L (fun _ _ h => h.1) hcL htL
    exact (show L.Adj x y from hle hxy).2 ⟨Iso.refl, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨L, fun _ _ => Iff.rfl, inv, ?_⟩
  intro u v huv
  refine ⟨fun h => by
    by_contra hn
    exact h (show L.Adj u v from ⟨huv, hn⟩).reachable, ?_⟩
  rintro ⟨f, h | h⟩ hr
  · rw [← h.1, ← h.2] at hr
    apply sep
    simpa only [RelIso.symm_apply_apply] using transport inv f.symm hr
  · rw [← h.1, ← h.2] at hr
    apply sep
    simpa only [RelIso.symm_apply_apply] using transport inv f.symm hr.symm

/-- The vertices constructed at each stage stay in the root component of
every invariant graph containing the chosen edges. In particular they stay
on one side of the cut for the next orbit. -/
private theorem doubling [DecidableEq V] (ht : IsVertexTransitive G)
    (o : V) (S : Finset V)
    (cuts : ∀ v ∈ S, ∃ L : SimpleGraph V,
      (∀ f : G ≃g G, ∀ a b, L.Adj (f a) (f b) ↔ L.Adj a b) ∧
      ¬ L.Reachable o v ∧ (∀ w ∈ S, v ≠ w → L.Adj o w)) :
    ∃ T : Finset V, T.card = 2 ^ S.card ∧
      ∀ L : SimpleGraph V, (∀ f : G ≃g G, ∀ a b, L.Adj (f a) (f b) ↔ L.Adj a b) →
        (∀ w ∈ S, L.Adj o w) → ∀ a ∈ T, L.Reachable o a := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{o}, by simp, ?_⟩
    intro L _ _ a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact .refl _
  | @insert v S hv ih =>
    obtain ⟨T, size, inside⟩ := ih (by
      intro w hw
      obtain ⟨L, inv, sep, edges⟩ := cuts w (Finset.mem_insert_of_mem hw)
      exact ⟨L, inv, sep, fun u hu => edges u (Finset.mem_insert_of_mem hu)⟩)
    obtain ⟨K, inv, sep, edges⟩ := cuts v (Finset.mem_insert_self _ _)
    obtain ⟨f, hf⟩ := ht o v
    have side := inside K inv (fun w hw =>
      edges w (Finset.mem_insert_of_mem hw) (fun h => hv (h ▸ hw)))
    have hd : Disjoint T (T.image f) := by
      rw [Finset.disjoint_left]
      intro a ha ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha'
      have h := transport inv f (side b hb)
      rw [hf] at h
      exact sep ((side _ ha).trans h.symm)
    refine ⟨T ∪ T.image f, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ f.injective,
        size, Finset.card_insert_of_notMem hv, pow_succ, Nat.mul_two]
    · intro L hL hE a ha
      have base := inside L hL (fun w hw => hE w (Finset.mem_insert_of_mem hw))
      rcases Finset.mem_union.mp ha with h | h
      · exact base _ h
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
        have h := transport hL f (base b hb)
        rw [hf] at h
        exact (hE v (Finset.mem_insert_self _ _)).reachable.trans h

theorem main : H1 → H2 →
    OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1.H2 := by
  intro single many V _ _ G hn hp hc ht
  let C : Set (SimpleGraph V) := {K | K ≤ G ∧ K.Connected ∧ IsVertexTransitive K}
  obtain ⟨M, hM, hmin⟩ := (Set.toFinite C).exists_minimal ⟨G, le_rfl, hc, ht⟩
  obtain ⟨hle, hconn, htrans⟩ := hM
  have minimal (K : SimpleGraph V) (hK : K ≤ M) (hk : K.Connected) (htk : IsVertexTransitive K) :
      M ≤ K := hmin ⟨hK.trans hle, hk, htk⟩ hK
  suffices ∃ (a b : V) (p : M.Walk a b), p.IsHamiltonian by
    obtain ⟨a, b, p, h⟩ := this
    exact ⟨a, b, p.map (Hom.ofLE hle), h.map _ Function.bijective_id⟩
  let O (x y u v : V) := ∃ f : M ≃g M, (f x = u ∧ f y = v) ∨ (f x = v ∧ f y = u)
  by_cases he : ∀ x y u v, M.Adj x y → M.Adj u v → O x y u v
  · exact single V M hn hp hconn htrans minimal he
  · have diff : ∃ x y u v, M.Adj x y ∧ M.Adj u v ∧ ¬ O x y u v := by
      by_contra h
      exact he fun x y u v hxy huv => by
        by_contra hn'
        exact h ⟨x, y, u, v, hxy, huv, hn'⟩
    have cut := orbit_cut hconn htrans minimal
    apply many V M hn hp hconn htrans minimal diff cut
    intro o S adj distinct
    obtain ⟨T, hT, _⟩ := doubling htrans o S (by
      intro v hv
      obtain ⟨K, edges, inv, sep⟩ := cut o v (adj v hv)
      refine ⟨K, inv, (sep o v (adj v hv)).mpr ⟨Iso.refl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      intro w hw hne
      exact (edges o w).mpr ⟨adj w hw, distinct v hv w hw hne⟩)
    exact hT ▸ Finset.card_le_univ T

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R4
