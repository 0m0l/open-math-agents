import FormalConjectures.Wikipedia.LovaszConjecture

-- Credit: @KOTATOYADA
/- Separate the penultimate length problem from the hypotraceable
obstruction. Both need only be considered on spanning-minimal graphs.
The lists may be empty, so no small-order exceptions are implicit. -/
open SimpleGraph LovaszConjecture

namespace OMA.R_LovaszConjecture_lovasz_conjecture_R3

/-- A path missing precisely one vertex, with no endpoint constraints. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G →
    (∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K) →
    ∃ (x : V) (l : List V), l.Nodup ∧ l.IsChain G.Adj ∧ ∀ z, z ∈ l ↔ z ≠ x

/-- Given traceability of EVERY vertex deletion, some deletion path has
a gap flanked by neighbours of the missing vertex. An end gap needs
only the neighbour on the nonempty side. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G →
    (∀ K : SimpleGraph V, K ≤ G → K.Connected → IsVertexTransitive K → G ≤ K) →
    (∀ x : V, ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ ∀ z, z ∈ l ↔ z ≠ x) →
    ∃ (x : V) (a b : List V), (a ++ b).Nodup ∧ (a ++ b).IsChain G.Adj ∧
      (∀ z, z ∈ a ++ b ↔ z ≠ x) ∧ (∀ u ∈ a.getLast?, G.Adj u x) ∧
      (∀ v ∈ b.head?, G.Adj x v)

theorem main : H1 → H2 → type_of% @LovaszConjecture.lovasz_conjecture := by
  intro near gap V _ _ G _ gc gt
  classical
  obtain ⟨K,sub,⟨kc,kt⟩,km⟩ := exists_minimal_le_of_wellFoundedLT
    (fun J : SimpleGraph V => J.Connected ∧ IsVertexTransitive J) G ⟨gc,gt⟩
  have mini : ∀ J : SimpleGraph V, J ≤ K → J.Connected → IsVertexTransitive J → K ≤ J :=
    fun _ le c t => km ⟨c,t⟩ le
  obtain ⟨x,l,nd,ch,mem⟩ := near K kc kt mini
  have del : ∀ y : V, ∃ s : List V, s.Nodup ∧ s.IsChain K.Adj ∧ ∀ z, z ∈ s ↔ z ≠ y := by
    intro y
    obtain ⟨e,he⟩ := kt x y
    refine ⟨l.map e,nd.map e.injective, (List.isChain_map _).2 ?_, ?_⟩
    · exact ch.imp (fun _ _ h => e.map_rel_iff.mpr h)
    intro z
    obtain ⟨w,rfl⟩ := e.surjective z
    rw [← he,List.mem_map_of_injective e.injective,mem,Ne,Ne,e.injective.eq_iff]
  obtain ⟨y,a,b,n,c,m,left,right⟩ := gap K kc kt mini del
  have chain : (a ++ y :: b).IsChain K.Adj := by
    apply List.isChain_split.mpr
    constructor
    · exact c.left_of_append.append (List.IsChain.singleton _) (by simpa using left)
    · exact List.isChain_cons.mpr ⟨right,c.right_of_append⟩
  have perm : (y :: (a ++ b)).Perm (a ++ y :: b) := List.perm_middle.symm
  have simple := perm.nodup_iff.mp (List.nodup_cons.mpr ⟨by simp [m],n⟩)
  have all : ∀ z, z ∈ a ++ y :: b := by
    intro z
    apply perm.mem_iff.mp
    by_cases hz : z = y
    · exact List.mem_cons.mpr (.inl hz)
    exact List.mem_cons.mpr (.inr ((m z).mpr hz))
  have ne : a ++ y :: b ≠ [] := by simp
  have cg : (a ++ y :: b).IsChain G.Adj := chain.imp (fun _ _ h => sub h)
  refine ⟨_,_,Walk.ofSupport _ ne cg,?_⟩
  have hp : (Walk.ofSupport _ ne cg).IsPath := by
    rw [Walk.isPath_def,Walk.support_ofSupport]
    exact simple
  rw [hp.isHamiltonian_iff,Walk.support_ofSupport]
  exact all

end OMA.R_LovaszConjecture_lovasz_conjecture_R3
