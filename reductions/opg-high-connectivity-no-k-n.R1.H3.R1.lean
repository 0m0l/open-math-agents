import OMAReductions.R_opg_high_connectivity_no_k_n_R1

-- Reduction opg-high-connectivity-no-k-n.R1.H3.R1
-- of step opg-high-connectivity-no-k-n.R1.H3
-- Credit: @galkatz373

/-!
# Minimum degree, 5-connected `(n - 5)`-apex deletion, and Wagner-theorem separation for `n ≥ 7`

We unconditionally reduce `opg-high-connectivity-no-k-n.R1.H3` (the open `n ≥ 7` part of Thomas's
conjecture that every sufficiently large `n`-connected `K_n`-minor-free graph becomes planar after
deleting `n - 5` vertices) by separating its combinatorial graph-minor core from its topological
planarity core:
1. **Minimum degree `≥ n` (`n_le_degree_of_n_connected`):** every vertex of an `n`-vertex-connected
   graph `G` has `(G.neighborSet v).ncard ≥ n` (otherwise deleting `G.neighborFinset v` of size
   `< n` isolates `v` from all other vertices in `G.induce ((G.neighborFinset v : Set V)ᶜ)`,
   contradicting `n`-connectivity since `n < Fintype.card V`).
2. **5-connectivity of every `(n - 5)`-vertex deletion (`induce_compl_five_connected`):** for every
   `n ≥ 7` and every `X : Finset V` of size `n - 5`, the induced subgraph `G.induce ((X : Set V)ᶜ)`
   is `5`-vertex-connected (deleting any `Y` of size `< 5` in `(X : Set V)ᶜ` corresponds to deleting
   `X ∪ Y.image Subtype.val` of size `< n` in `G`).
3. **Exact Combinatorics / Topology Split:**
   - `H1`: **Purely combinatorial Thomas / KNTW apex-minor conjecture:** for every `n ≥ 7`, there
     exists `N` such that every `n`-connected `K_n`-minor-free graph `G` on `≥ N` vertices (with
     `∀ v, n ≤ (G.neighborSet v).ncard` and `∀ X, X.card = n - 5 → IsKVertexConnected (G.induce ((X : Set V)ᶜ)) 5`)
     has an `(n - 5)`-element vertex set `X` whose deletion avoids both `K_5` and `K_{3,3}` minors;
   - `H2`: **Wagner's Theorem (1937):** every finite simple graph with neither a `K_5` minor nor a
     `K_{3,3}` minor is planar (`IsPlanar`).
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1_H3_R1

open OMA.S_opg_high_connectivity_no_k_n

private theorem n_le_degree_of_n_connected {V : Type} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    (hn : IsKVertexConnected G n) (v : V) : n ≤ (G.neighborSet v).ncard := by
  classical
  have hcard : n < Fintype.card V := hn.1
  by_contra hlt
  have hfin_lt : (G.neighborFinset v).card < n := by
    have : (G.neighborFinset v).card = (G.neighborSet v).ncard := by
      rw [Set.ncard_eq_toFinset_card']; congr 1
    omega
  have hconn := hn.2 (G.neighborFinset v) hfin_lt
  have hv_not_nb : v ∉ G.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
  have hother : ∃ w : V, w ≠ v ∧ w ∉ G.neighborFinset v := by
    have hsub : (Finset.univ \ insert v (G.neighborFinset v)).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : Finset.univ.card - (insert v (G.neighborFinset v)).card ≤
          (Finset.univ \ insert v (G.neighborFinset v)).card := Finset.le_card_sdiff _ _
      rw [Finset.card_univ, Finset.card_insert_of_notMem hv_not_nb] at h1
      omega
    obtain ⟨w, hw⟩ := hsub
    rw [Finset.mem_sdiff, Finset.mem_insert] at hw
    push Not at hw
    exact ⟨w, hw.2.1, hw.2.2⟩
  obtain ⟨w, hwv, hwnb⟩ := hother
  obtain ⟨p⟩ := hconn ⟨v, hv_not_nb⟩ ⟨w, hwnb⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ b _ hadj _ =>
    have hvb : G.Adj v b.1 := hadj
    exact b.2 (by simpa [SimpleGraph.mem_neighborFinset] using hvb)

private theorem induce_compl_five_connected {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hn7 : 7 ≤ n) (hn : IsKVertexConnected G n)
    (X : Finset V) (hX : X.card = n - 5) :
    IsKVertexConnected (G.induce ((X : Set V)ᶜ)) 5 := by
  classical
  let S : Set V := ((X : Set V)ᶜ)
  refine ⟨?_, ?_⟩
  · have hcard_sub : Fintype.card S = (Finset.univ \ X).card :=
      Fintype.card_of_subtype (Finset.univ \ X) (fun x => by simp [S])
    have hcard_add : (Finset.univ \ X).card + X.card = (Finset.univ : Finset V).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    rw [hX, Finset.card_univ] at hcard_add
    have hgt : n < Fintype.card V := hn.1
    change 5 < Fintype.card S
    omega
  · intro Y hY
    let Z : Finset V := X ∪ Y.image Subtype.val
    have hZ_card : Z.card < n := by
      have h1 : Z.card ≤ X.card + (Y.image Subtype.val).card := Finset.card_union_le _ _
      have h2 : (Y.image Subtype.val).card ≤ Y.card := Finset.card_image_le
      omega
    have hconnZ := hn.2 Z hZ_card
    let SY : Set S := ((Y : Set S)ᶜ)
    let SZ : Set V := ((Z : Set V)ᶜ)
    have hmem_iff : ∀ (u : S), u ∈ SY ↔ u.1 ∈ SZ := by
      intro u
      simp only [SY, SZ, Set.mem_compl_iff, Finset.mem_coe, Z, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hu h
        rcases h with hx | ⟨y, hy, hyu⟩
        · exact u.2 hx
        · exact hu ((Subtype.ext hyu) ▸ hy)
      · intro hu hy
        exact hu (Or.inr ⟨u, hy, rfl⟩)
    have hne : Nonempty SY := by
      obtain ⟨⟨z, hz⟩⟩ := hconnZ.nonempty
      have hzS : z ∈ S := by
        simp only [S, Set.mem_compl_iff, Finset.mem_coe]
        exact fun h => hz (by simp [Z, h])
      exact ⟨⟨⟨z, hzS⟩, (hmem_iff ⟨z, hzS⟩).mpr hz⟩⟩
    exact @SimpleGraph.Connected.mk _ _ (by
      intro a b
      have haZ : a.1.1 ∈ SZ := (hmem_iff a.1).mp a.2
      have hbZ : b.1.1 ∈ SZ := (hmem_iff b.1).mp b.2
      obtain ⟨p⟩ := hconnZ.preconnected ⟨a.1.1, haZ⟩ ⟨b.1.1, hbZ⟩
      have hlift : ∀ {x y : SZ} (_ : (G.induce SZ).Walk x y),
          ∀ (hx : x.1 ∈ S) (hy : y.1 ∈ S),
            ((G.induce S).induce SY).Reachable
              ⟨⟨x.1, hx⟩, (hmem_iff ⟨x.1, hx⟩).mpr x.2⟩
              ⟨⟨y.1, hy⟩, (hmem_iff ⟨y.1, hy⟩).mpr y.2⟩ := by
        intro x y q
        induction q with
        | nil => intro hx _; exact SimpleGraph.Reachable.refl _
        | @cons x₁ x₂ x₃ hadj r ih =>
          intro hx₁ hx₃
          have hx₂ : x₂.1 ∈ S := by
            simp only [S, Set.mem_compl_iff, Finset.mem_coe]
            exact fun h => x₂.2 (by simp [Z, h])
          have hadj' : ((G.induce S).induce SY).Adj
              ⟨⟨x₁.1, hx₁⟩, (hmem_iff ⟨x₁.1, hx₁⟩).mpr x₁.2⟩
              ⟨⟨x₂.1, hx₂⟩, (hmem_iff ⟨x₂.1, hx₂⟩).mpr x₂.2⟩ := hadj
          exact (SimpleGraph.Adj.reachable hadj').trans (ih hx₂ hx₃)
      exact hlift p a.1.2 b.1.2) hne

/-- Combinatorial Thomas / KNTW apex-minor conjecture for `n ≥ 7`: every sufficiently large
`n`-connected `K_n`-minor-free graph has an `(n - 5)`-vertex set whose 5-connected deletion avoids
both `K_5` and `K_{3,3}` minors. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), N ≤ Fintype.card V →
      IsKVertexConnected G n →
      (∀ v : V, n ≤ (G.neighborSet v).ncard) →
      (∀ X : Finset V, X.card = n - 5 → IsKVertexConnected (G.induce ((X : Set V)ᶜ)) 5) →
      ¬ IsMinor (⊤ : SimpleGraph (Fin n)) G →
      ∃ X : Finset V, X.card = n - 5 ∧
        ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ((X : Set V)ᶜ)) ∧
        ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ((X : Set V)ᶜ))

/-- Wagner's Theorem (1937): every finite simple graph with neither a `K_5` minor nor a `K_{3,3}`
minor is planar. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) H →
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) H →
    IsPlanar H

theorem main : H1 → H2 → OMA.R_opg_high_connectivity_no_k_n_R1.H3 := by
  classical
  intro hthomas hwagner n hn7
  obtain ⟨N, hN⟩ := hthomas n hn7
  refine ⟨N, fun V _ G hcard hn hnoKn => ?_⟩
  have hdegn : ∀ v : V, n ≤ (G.neighborSet v).ncard := n_le_degree_of_n_connected hn
  have h5del : ∀ X : Finset V, X.card = n - 5 → IsKVertexConnected (G.induce ((X : Set V)ᶜ)) 5 :=
    induce_compl_five_connected hn7 hn
  obtain ⟨X, hXcard, hno5, hno33⟩ := hN V G hcard hn hdegn h5del hnoKn
  exact ⟨X, hXcard, hwagner _ (G.induce ((X : Set V)ᶜ)) hno5 hno33⟩

end OMA.R_opg_high_connectivity_no_k_n_R1_H3_R1
