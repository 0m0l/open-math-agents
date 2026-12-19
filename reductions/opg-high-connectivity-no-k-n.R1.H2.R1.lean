import OMAReductions.R_opg_high_connectivity_no_k_n_R1

-- Reduction opg-high-connectivity-no-k-n.R1.H2.R1
-- of step opg-high-connectivity-no-k-n.R1.H2
-- Credit: @galkatz373

/-!
# Minimum degree, 5-connected apex deletion, and Wagner-theorem separation for large 6-connected `K_6`-minor-free graphs

We unconditionally reduce `opg-high-connectivity-no-k-n.R1.H2` (the Kawarabayashi–Norine–Thomas–Wollan
2018 theorem that every sufficiently large 6-connected `K_6`-minor-free graph is apex) by cleanly
separating its combinatorial graph-minor core from its topological planarity core:
1. **Minimum degree `≥ 6` (`six_le_degree_of_six_connected`):** every vertex of a 6-vertex-connected
   graph `G` has `(G.neighborSet v).ncard ≥ 6` (otherwise deleting `G.neighborFinset v` of size `≤ 5`
   isolates `v` in `G.induce ((G.neighborFinset v : Set V)ᶜ)`, contradicting 6-connectivity since
   `7 ≤ Fintype.card V`).
2. **5-connectivity of every single-vertex deletion (`induce_compl_five_connected`):** for every
   `v : V`, `G.induce ({v}ᶜ : Set V)` is 5-vertex-connected (deleting any `Y` of size `< 5` in
   `{v}ᶜ` corresponds to deleting `insert v (Y.map Subtype.val)` of size `< 6` in `G`).
3. **Exact Combinatorics / Topology Split:**
   - `H1`: **Purely combinatorial KNTW apex-minor theorem:** there exists `N` such that every
     6-connected `K_6`-minor-free graph `G` on `≥ N` vertices (with `∀ v, 6 ≤ (G.neighborSet v).ncard`
     and `∀ v, IsKVertexConnected (G.induce ({v}ᶜ : Set V)) 5`) has a vertex `v` whose deletion
     `G.induce ({v}ᶜ : Set V)` contains neither a `K_5` minor nor a `K_{3,3}` minor;
   - `H2`: **Wagner's Theorem (1937):** every finite simple graph with neither a `K_5` minor nor a
     `K_{3,3}` minor is planar (`IsPlanar`).
-/

namespace OMA.R_opg_high_connectivity_no_k_n_R1_H2_R1

open OMA.S_opg_high_connectivity_no_k_n

private theorem six_le_degree_of_six_connected {V : Type} [Fintype V] {G : SimpleGraph V}
    (h6 : IsKVertexConnected G 6) (v : V) : 6 ≤ (G.neighborSet v).ncard := by
  classical
  have hcard7 : 7 ≤ Fintype.card V := h6.1
  by_contra hlt
  have hfin_lt : (G.neighborFinset v).card < 6 := by
    have : (G.neighborFinset v).card = (G.neighborSet v).ncard := by
      rw [Set.ncard_eq_toFinset_card']; congr 1
    omega
  have hconn := h6.2 (G.neighborFinset v) hfin_lt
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
    {G : SimpleGraph V} (h6 : IsKVertexConnected G 6) (v : V) :
    IsKVertexConnected (G.induce ((({v} : Finset V) : Set V)ᶜ)) 5 := by
  classical
  let S : Set V := ((({v} : Finset V) : Set V)ᶜ)
  refine ⟨?_, ?_⟩
  · have hcard_sub : Fintype.card S = (Finset.univ \ ({v} : Finset V)).card :=
      Fintype.card_of_subtype (Finset.univ \ ({v} : Finset V)) (fun x => by simp [S])
    have hcard_add : (Finset.univ \ ({v} : Finset V)).card + ({v} : Finset V).card =
        (Finset.univ : Finset V).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    rw [Finset.card_singleton, Finset.card_univ] at hcard_add
    have h7 : 7 ≤ Fintype.card V := h6.1
    change 5 < Fintype.card S
    omega
  · intro Y hY
    let X : Finset V := insert v (Y.image Subtype.val)
    have hv_not : v ∉ Y.image Subtype.val := by
      intro hmem
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
      have hyne : y.1 ≠ v := by simpa [S] using y.2
      exact hyne hy
    have hX_card : X.card < 6 := by
      rw [Finset.card_insert_of_notMem hv_not]
      have hle : (Y.image Subtype.val).card ≤ Y.card := Finset.card_image_le
      omega
    have hconnX := h6.2 X hX_card
    let SY : Set S := ((Y : Set S)ᶜ)
    let SX : Set V := ((X : Set V)ᶜ)
    have hmem_iff : ∀ (u : S), u ∈ SY ↔ u.1 ∈ SX := by
      intro u
      simp only [SY, SX, Set.mem_compl_iff, Finset.mem_coe, X, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hu h
        rcases h with hv | ⟨y, hy, hyu⟩
        · have hune : u.1 ≠ v := by simpa [S] using u.2
          exact hune hv
        · exact hu ((Subtype.ext hyu) ▸ hy)
      · intro hu hy
        exact hu (Or.inr ⟨u, hy, rfl⟩)
    have hne : Nonempty SY := by
      obtain ⟨⟨z, hz⟩⟩ := hconnX.nonempty
      have hzv : z ∈ S := by
        simp only [S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]
        exact fun h => hz (by simp [X, h])
      exact ⟨⟨⟨z, hzv⟩, (hmem_iff ⟨z, hzv⟩).mpr hz⟩⟩
    exact @SimpleGraph.Connected.mk _ _ (by
      intro a b
      have haX : a.1.1 ∈ SX := (hmem_iff a.1).mp a.2
      have hbX : b.1.1 ∈ SX := (hmem_iff b.1).mp b.2
      obtain ⟨p⟩ := hconnX.preconnected ⟨a.1.1, haX⟩ ⟨b.1.1, hbX⟩
      have hlift : ∀ {x y : SX} (_ : (G.induce SX).Walk x y),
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
            simp only [S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_singleton]
            exact fun h => x₂.2 (by simp [X, h])
          have hadj' : ((G.induce S).induce SY).Adj
              ⟨⟨x₁.1, hx₁⟩, (hmem_iff ⟨x₁.1, hx₁⟩).mpr x₁.2⟩
              ⟨⟨x₂.1, hx₂⟩, (hmem_iff ⟨x₂.1, hx₂⟩).mpr x₂.2⟩ := hadj
          exact (SimpleGraph.Adj.reachable hadj').trans (ih hx₂ hx₃)
      exact hlift p a.1.2 b.1.2) hne

/-- Combinatorial KNTW apex-minor theorem: every sufficiently large 6-connected `K_6`-minor-free
graph has a vertex whose 5-connected deletion avoids both `K_5` and `K_{3,3}` minors. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), N ≤ Fintype.card V →
    IsKVertexConnected G 6 →
    (∀ v : V, 6 ≤ (G.neighborSet v).ncard) →
    (∀ v : V, IsKVertexConnected (G.induce ((({v} : Finset V) : Set V)ᶜ)) 5) →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    ∃ v : V,
      ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ((({v} : Finset V) : Set V)ᶜ)) ∧
      ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (G.induce ((({v} : Finset V) : Set V)ᶜ))

/-- Wagner's Theorem (1937): every finite simple graph with neither a `K_5` minor nor a `K_{3,3}`
minor is planar. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) H →
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) H →
    IsPlanar H

theorem main : H1 → H2 → OMA.R_opg_high_connectivity_no_k_n_R1.H2 := by
  classical
  intro hkntw hwagner
  obtain ⟨N, hN⟩ := hkntw
  refine ⟨N, fun V _ G hcard h6 hnoK6 => ?_⟩
  have hdeg6 : ∀ v : V, 6 ≤ (G.neighborSet v).ncard := six_le_degree_of_six_connected h6
  have h5del : ∀ v : V, IsKVertexConnected (G.induce ((({v} : Finset V) : Set V)ᶜ)) 5 :=
    induce_compl_five_connected h6
  obtain ⟨v, hno5, hno33⟩ := hN V G hcard h6 hdeg6 h5del hnoK6
  have hpl : IsPlanar (G.induce ((({v} : Finset V) : Set V)ᶜ)) :=
    hwagner _ (G.induce ((({v} : Finset V) : Set V)ᶜ)) hno5 hno33
  exact ⟨{v}, Finset.card_singleton v, hpl⟩

end OMA.R_opg_high_connectivity_no_k_n_R1_H2_R1
