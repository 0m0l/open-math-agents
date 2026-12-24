import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Finset.Option

/-! WOWII 199, the case independence number = connectivity + 2, by coning.

Add one new vertex joined to every vertex of `G`.  The cone has connectivity at least one more
than `G` (when `G` has at least two vertices) and independence number at most that of `G` (when
`G` is nonempty), and the component bound `c(G - U) ≤ |U| + 1` of `G` makes it 1-tough.  Satz 3
of Bigalke and Jung (Monatsh. Math. 88 (1979) 195-210: a 1-tough graph with connectivity at least
three and independence number at most connectivity plus one is Hamiltonian or the Petersen graph,
whose connectivity is three) then gives a Hamiltonian cycle of the cone, and deleting the new
vertex from it leaves a Hamiltonian path of `G`.

That theorem is not formalized here: it enters as the hypothesis `H1`, restricted to connectivity
at least four.  So the case independence number = connectivity + 2 is settled only modulo `H1`,
and what stays open besides is `H2`, independence number at least connectivity plus three.

The cone is never named: the cone lemmas are stated for an arbitrary graph `G'` on `Option V`
with `G'.Adj (some x) (some y) ↔ G.Adj x y` and `G'.Adj none (some x)`, and `main` builds one. -/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1

/-- A cone stays connected as long as its apex is not removed. -/
theorem cone_induce_connected {V : Type} {G' : SimpleGraph (Option V)}
    (hnone : ∀ x, G'.Adj none (some x)) (U : Finset (Option V)) (hU : none ∉ U) :
    (G'.induce ((U : Set (Option V))ᶜ)).Connected := by
  let z : ↥((U : Set (Option V))ᶜ) := ⟨none, by simpa using hU⟩
  have hz : ∀ w : ↥((U : Set (Option V))ᶜ),
      (G'.induce ((U : Set (Option V))ᶜ)).Reachable z w := by
    rintro ⟨w, hw⟩
    cases w with
    | none => exact Reachable.refl _
    | some x =>
      have h : (G'.induce ((U : Set (Option V))ᶜ)).Adj z ⟨some x, hw⟩ := hnone x
      exact h.reachable
  exact { preconnected := fun a b => (hz a).symm.trans (hz b), nonempty := ⟨z⟩ }

/-- Removing from a cone a vertex set that contains the apex leaves a copy of the base graph
minus the rest of the set. -/
theorem cone_induce_iso {V : Type} {G : SimpleGraph V} {G' : SimpleGraph (Option V)}
    (hadj : ∀ x y, G'.Adj (some x) (some y) ↔ G.Adj x y)
    (U : Finset (Option V)) (hU : none ∈ U) :
    Nonempty (G.induce (((eraseNone U : Finset V) : Set V)ᶜ) ≃g
      G'.induce ((U : Set (Option V))ᶜ)) := by
  let f : ↥(((eraseNone U : Finset V) : Set V)ᶜ) → ↥((U : Set (Option V))ᶜ) :=
    fun x => ⟨some x.val, fun h => x.property (mem_eraseNone.mpr h)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (Option.some.inj (congrArg Subtype.val hab))
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    cases w with
    | none => exact (hw hU).elim
    | some x => exact ⟨⟨x, fun h => hw (mem_eraseNone.mp h)⟩, rfl⟩
  exact ⟨⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun {a b} => hadj a.val b.val⟩⟩

/-- Coning raises the vertex connectivity by at least one. -/
theorem cone_vertexConnectivity {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} {G' : SimpleGraph (Option V)}
    (hadj : ∀ x y, G'.Adj (some x) (some y) ↔ G.Adj x y)
    (hnone : ∀ x, G'.Adj none (some x)) :
    vertexConnectivity G + 1 ≤ vertexConnectivity G' := by
  have hV : 1 < Fintype.card V := Fintype.one_lt_card
  have hV' : ¬ Fintype.card (Option V) ≤ 1 := by
    rw [Fintype.card_option]
    omega
  have hGle : vertexConnectivity G ≤ Fintype.card V - 1 := by
    unfold vertexConnectivity
    rw [if_neg (by omega)]
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact csInf_le' ⟨univ.erase v, by simp, Or.inr (by simp)⟩
  let A' : Set ℕ := {k | ∃ S : Finset (Option V), S.card = k ∧
    (¬ (G'.induce ((S : Set (Option V))ᶜ)).Connected ∨ S.card = Fintype.card (Option V) - 1)}
  have he : vertexConnectivity G' = sInf A' := by
    unfold vertexConnectivity
    rw [if_neg hV']
  have hA : A'.Nonempty :=
    ⟨Fintype.card (Option V) - 1, univ.erase none, by simp, Or.inr (by simp)⟩
  obtain ⟨S, hS, hcut | hcard⟩ := Nat.sInf_mem hA
  · have hmem : none ∈ S := by
      by_contra h
      exact hcut (cone_induce_connected hnone S h)
    obtain ⟨e⟩ := cone_induce_iso hadj S hmem
    have hnc : ¬ (G.induce (((eraseNone S : Finset V) : Set V)ᶜ)).Connected :=
      fun h => hcut (e.connected_iff.mp h)
    have hle : vertexConnectivity G ≤ (eraseNone S).card := by
      by_contra hlt
      exact hnc (connected_of_card_lt_vertexConnectivity _ (by omega))
    have h3 := card_eraseNone_of_mem hmem
    have h4 : 0 < S.card := card_pos.mpr ⟨none, hmem⟩
    rw [he, ← hS]
    omega
  · rw [he, ← hS, hcard, Fintype.card_option]
    omega

/-- Coning a nonempty graph does not raise the independence number. -/
theorem cone_indepNum {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {G' : SimpleGraph (Option V)}
    (hadj : ∀ x y, G'.Adj (some x) (some y) ↔ G.Adj x y)
    (hnone : ∀ x, G'.Adj none (some x)) :
    G'.indepNum ≤ G.indepNum := by
  obtain ⟨s, hs⟩ := G'.exists_isNIndepSet_indepNum
  by_cases hmem : none ∈ s
  · have hsub : s ⊆ {none} := by
      intro w hw
      cases w with
      | none => simp
      | some x => exact (hs.isIndepSet hmem hw (by simp) (hnone x)).elim
    have h1 : s.card ≤ 1 := by simpa using card_le_card hsub
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have h2 : ({v} : Finset V).card ≤ G.indepNum :=
      IsIndepSet.card_le_indepNum (by simp)
    rw [card_singleton] at h2
    rw [← hs.card_eq]
    omega
  · have hind : G.IsIndepSet ((eraseNone s : Finset V) : Set V) := by
      intro x hx y hy hxy hxy'
      exact hs.isIndepSet (mem_eraseNone.mp hx) (mem_eraseNone.mp hy)
        (fun e => hxy (Option.some.inj e)) ((hadj x y).mpr hxy')
    have h := hind.card_le_indepNum
    rw [card_eraseNone_of_not_mem hmem, hs.card_eq] at h
    exact h

/-- If every vertex set `U` of `G` leaves at most `|U| + 1` components, the cone is 1-tough. -/
theorem cone_tough {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {G' : SimpleGraph (Option V)}
    (hadj : ∀ x y, G'.Adj (some x) (some y) ↔ G.Adj x y)
    (hnone : ∀ x, G'.Adj none (some x))
    (hscatter : ∀ U : Finset V,
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) :
    ∀ U : Finset (Option V),
      2 ≤ Nat.card (G'.induce ((U : Set (Option V))ᶜ)).ConnectedComponent →
      Nat.card (G'.induce ((U : Set (Option V))ᶜ)).ConnectedComponent ≤ U.card := by
  intro U h2
  by_cases hU : none ∈ U
  · obtain ⟨e⟩ := cone_induce_iso hadj U hU
    have hc : Nat.card (G'.induce ((U : Set (Option V))ᶜ)).ConnectedComponent =
        Nat.card (G.induce (((eraseNone U : Finset V) : Set V)ᶜ)).ConnectedComponent :=
      Nat.card_congr e.connectedComponentEquiv.symm
    have h1 := hscatter (eraseNone U)
    have h3 := card_eraseNone_of_mem hU
    have h4 : 0 < U.card := card_pos.mpr ⟨none, hU⟩
    omega
  · have hconn := cone_induce_connected hnone U hU
    have hsub : Subsingleton (G'.induce ((U : Set (Option V))ᶜ)).ConnectedComponent :=
      hconn.preconnected.subsingleton_connectedComponent
    have h1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega

/-- A Hamiltonian cycle can be read as a list of all vertices, without repetition, in which
consecutive vertices are adjacent, starting at any prescribed vertex. -/
theorem hamiltonian_cycle_list {α : Type} [DecidableEq α] {H : SimpleGraph α} (z : α)
    (h : ∃ a : α, ∃ p : H.Walk a a, p.IsHamiltonianCycle) :
    ∃ M : List α, (z :: M).Nodup ∧ (z :: M).IsChain H.Adj ∧ ∀ v : α, v ∈ z :: M := by
  obtain ⟨a, p, hp⟩ := h
  have hz : z ∈ p.support := hp.mem_support z
  have hq := hp.rotate hz
  have hham := hq.isHamiltonian_tail
  have hsupp := Walk.cons_tail_support (p.rotate z hz).tail.reverse
  refine ⟨(p.rotate z hz).tail.reverse.support.tail, ?_, ?_, ?_⟩
  · rw [hsupp, Walk.support_reverse, List.nodup_reverse]
    exact hham.isPath.support_nodup
  · rw [hsupp]
    exact Walk.isChain_adj_support _
  · intro v
    rw [hsupp, Walk.support_reverse, List.mem_reverse]
    exact hham.mem_support v

/-- A spanning path of the cone that starts at the apex gives a Hamiltonian path of the
base graph. -/
theorem hamiltonian_path_of_cone_list {V : Type} [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {G' : SimpleGraph (Option V)}
    (hadj : ∀ x y, G'.Adj (some x) (some y) ↔ G.Adj x y)
    (M : List (Option V)) (hnd : (none :: M).Nodup) (hch : (none :: M).IsChain G'.Adj)
    (hall : ∀ v : Option V, v ∈ none :: M) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hlift : ∀ N : List (Option V), none ∉ N → ∃ L : List V, N = L.map some := by
    intro N
    induction N with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons w N ih =>
      intro hN
      obtain ⟨L, hL⟩ := ih (fun h => hN (List.mem_cons_of_mem _ h))
      cases w with
      | none => exact (hN List.mem_cons_self).elim
      | some x => exact ⟨x :: L, by rw [hL, List.map_cons]⟩
  obtain ⟨L, rfl⟩ := hlift M (List.nodup_cons.mp hnd).1
  have hLnd : L.Nodup := (List.nodup_cons.mp hnd).2.of_map some
  have hLch : L.IsChain G.Adj := by
    have h1 : (L.map some).IsChain G'.Adj := hch.tail
    rw [List.isChain_map] at h1
    exact h1.imp (fun a b hab => (hadj a b).mp hab)
  have hLall : ∀ x : V, x ∈ L := by
    intro x
    have h1 := hall (some x)
    simpa using h1
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have hL : L ≠ [] := List.ne_nil_of_mem (hLall v)
  have hp := Walk.support_ofSupport hL hLch
  have hpath : (Walk.ofSupport L hL hLch).IsPath := Walk.IsPath.mk' (hp.symm ▸ hLnd)
  exact ⟨_, _, Walk.ofSupport L hL hLch, hpath.isHamiltonian_of_mem (fun x => hp.symm ▸ hLall x)⟩

/-- Bigalke and Jung (1979), Satz 3, restricted to connectivity at least four: a 1-tough graph
with independence number at most connectivity plus one has a Hamiltonian cycle.  A published
theorem, assumed here and not formalized. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    4 ≤ vertexConnectivity G → G.indepNum ≤ vertexConnectivity G + 1 →
    (∀ U : Finset V, 2 ≤ Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ∃ a : V, ∃ p : G.Walk a a, p.IsHamiltonianCycle

/-- The remaining case of the step: independence number at least connectivity plus three. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 3 ≤ vertexConnectivity G →
    vertexConnectivity G + 3 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1.H2 := by
  intro hBJ hrest V _ _ G hG hGc hk halpha ht hscatter
  by_cases h3 : vertexConnectivity G + 3 ≤ G.indepNum
  · exact hrest G hG hGc hk h3 ht hscatter
  have hn : Nontrivial V := by
    rcases subsingleton_or_nontrivial V with hs | hn
    · let _ := hs
      simp at hk
    · exact hn
  have hne : Nonempty V := hG.nonempty
  let G' : SimpleGraph (Option V) :=
    SimpleGraph.fromRel (fun a b => ∀ x y, a = some x → b = some y → G.Adj x y)
  have hadj : ∀ x y, G'.Adj (some x) (some y) ↔ G.Adj x y := by
    intro x y
    simp only [G', SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h x y rfl rfl
      · exact (h y x rfl rfl).symm
    · intro h
      refine ⟨fun e => h.ne (Option.some.inj e), Or.inl ?_⟩
      intro a b ha hb
      cases ha
      cases hb
      exact h
  have hnone : ∀ x, G'.Adj none (some x) := by
    intro x
    simp only [G', SimpleGraph.fromRel_adj]
    refine ⟨(Option.some_ne_none x).symm, Or.inl ?_⟩
    intro a b ha _
    cases ha
  have hcone := cone_vertexConnectivity hadj hnone
  have hk' : 4 ≤ vertexConnectivity G' := by omega
  have hα' : G'.indepNum ≤ vertexConnectivity G' + 1 := by
    have h1 := cone_indepNum hadj hnone
    omega
  obtain ⟨M, hnd, hch, hall⟩ :=
    hamiltonian_cycle_list (none : Option V) (hBJ G' hk' hα' (cone_tough hadj hnone hscatter))
  exact hamiltonian_path_of_cone_list hadj M hnd hch hall

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R2
