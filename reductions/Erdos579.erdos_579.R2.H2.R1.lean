import OMAReductions.R_Erdos579_erdos_579_R2

namespace OMA.R_Erdos579_erdos_579_R2_H2_R1

open Filter SimpleGraph
open scoped Classical

/-- Dense cut extraction in an arbitrary graph. Start with a dense bipartition.
On one side retain the common neighbors of two distinct vertices on the other
side, chosen to preserve many edges by averaging (the weights are cubes of
degrees up to the diagonal correction). Repeat on the opposite side. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ r : ℕ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), n ^ 2 ≤ m * G.edgeFinset.card →
      ∃ A B : Finset (Fin n), Disjoint A B ∧
        (∃ x y : Fin n, x ≠ y ∧ ↑A ⊆ G.commonNeighbors x y) ∧
        (∃ x y : Fin n, x ≠ y ∧ ↑B ⊆ G.commonNeighbors x y) ∧
        n ^ 2 ≤ r * ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card

/-- In the link of a pair, two distinct vertices have at most one common
neighbor inside the link. Two such neighbors would supply the last part
of an octahedron, with disjointness across parts forced by adjacency. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Erdos579.octahedron.Free G →
    ∀ x y : Fin n, x ≠ y →
      ∀ u ∈ G.commonNeighbors x y, ∀ v ∈ G.commonNeighbors x y, u ≠ v →
        (G.commonNeighbors x y ∩ G.commonNeighbors u v).Subsingleton

/-- Two-sided problem. Both internal graphs are C4-free. Only links of
mixed pairs need to be checked, and only within the cut's vertex set. -/
def H3 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)), Disjoint A B →
      n ^ 2 ≤ r * ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ((A : Set (Fin n)) ∩ G.commonNeighbors u v).Subsingleton) →
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → ((B : Set (Fin n)) ∩ G.commonNeighbors u v).Subsingleton) →
      (∀ x ∈ A, ∀ y ∈ B, ∀ S : Set (Fin n), S ⊆ ↑(A ∪ B) →
        S ⊆ G.commonNeighbors x y →
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (S ∩ G.commonNeighbors u v).Subsingleton) →
      n ≤ k * G.indepNum

theorem main : H1 → H2 → H3 → OMA.R_Erdos579_erdos_579_R2.H2 := by
  intro extract link cut m hm
  obtain ⟨r, hr, he⟩ := extract m hm
  obtain ⟨k, hk, hc⟩ := cut r hr
  refine ⟨k, hk, ?_⟩
  filter_upwards [he, hc] with n hn hcut
  intro G hf hd
  obtain ⟨A, B, hab, ⟨a, b, hab', ha⟩, ⟨c, d, hcd, hb⟩, hden⟩ := hn G hd
  have localize (x y : Fin n) (hne : x ≠ y) (S : Set (Fin n))
      (hs : S ⊆ G.commonNeighbors x y) (u : Fin n) (hu : u ∈ S)
      (v : Fin n) (hv : v ∈ S) (huv : u ≠ v) :
      (S ∩ G.commonNeighbors u v).Subsingleton :=
    by
      intro z hz w hw
      exact @link n G hf x y hne u (hs hu) v (hs hv) huv
        z ⟨hs hz.1, hz.2⟩ w ⟨hs hw.1, hw.2⟩
  refine hcut G A B hab hden (localize a b hab' A ha) (localize c d hcd B hb) ?_
  intro x hx y hy S _ hs
  exact localize x y (fun h => Finset.disjoint_left.mp hab hx (h.symm ▸ hy)) S hs

end OMA.R_Erdos579_erdos_579_R2_H2_R1
