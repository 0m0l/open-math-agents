import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1

/-! The classification input concerns only marked sets missed by the
neighbourhood test. In this case it suffices to find five neighbours with
three available common non-neighbours. Triangle-freeness supplies a pair
among the three. -/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2
open Finset SimpleGraph
open scoped Classical

/-- A finite catalogue criterion involving only adjacencies and cardinalities. -/
def H1 : Prop := ∀ (G : SimpleGraph (Fin 27)), G.CliqueFree 3 → Gᶜ.CliqueFree 8 →
  ∀ T : Finset (Fin 27), Gᶜ.IsClique T → 5 ≤ T.card → T.card ≤ 7 →
  (∀ v, (G.neighborFinset v \ T).card < 7) →
  ∃ (v : Fin 27) (A : Finset (Fin 27)), A ⊆ G.neighborFinset v \ T ∧ A.card = 5 ∧
    3 ≤ (univ.filter (fun x => x ∉ T ∧ x ∉ A ∧ ∀ a ∈ A, ¬G.Adj x a)).card

/-- An independent k-set with three available common non-neighbours extends by two. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
  G.CliqueFree 3 → ∀ T A : Finset V, Gᶜ.IsClique A → Disjoint A T →
  3 ≤ (univ.filter (fun x => x ∉ T ∧ x ∉ A ∧ ∀ a ∈ A, ¬G.Adj x a)).card →
  ∃ S : Finset V, Gᶜ.IsNClique (A.card+2) S ∧ Disjoint S T

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R1.H2 := by
  classical
  intro counts extend G tri noEight T independent lo hi
  have neigh (v) : Gᶜ.IsClique (G.neighborFinset v) := by
    rw [G.coe_neighborFinset,G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree tri v
  by_cases hard : ∀ v, (G.neighborFinset v \ T).card < 7
  · obtain ⟨v,A,sub,five,three⟩ := counts G tri noEight T independent lo hi hard
    have ia : Gᶜ.IsClique A := fun _ hx _ hy hxy =>
      neigh v (mem_sdiff.mp (sub hx)).1 (mem_sdiff.mp (sub hy)).1 hxy
    have dis : Disjoint A T := Finset.disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (sub hx)).2)
    obtain ⟨S,hs,hd⟩ := extend (Fin 27) G tri T A ia dis (by
      convert three using 1 <;> congr 1 <;> ext x <;> simp)
    rw [five] at hs
    exact ⟨S,hs,hd⟩
  · push Not at hard
    obtain ⟨v,hv⟩ := hard
    obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq hv
    exact ⟨S,⟨fun _ hx _ hy hxy => neigh v (mem_sdiff.mp (sub hx)).1 (mem_sdiff.mp (sub hy)).1 hxy,card⟩,
      Finset.disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (sub hx)).2)⟩
end OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2
