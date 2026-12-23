import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Algebra.Group.Fin.Basic

/-! A lower/upper bound reduction for the off-diagonal Ramsey number R(4,5). -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R3

open SimpleGraph

-- Credit: @bigdegenenergy.
/-- The circulant with jumps 1, 2, 4, 8, 9 witnesses the lower bound. -/
def H1 : Prop :=
  let G := circulantGraph (↑({1, 2, 4, 8, 9} : Finset (Fin 24)) : Set (Fin 24))
  G.CliqueFree 4 ∧ (Gᶜ).CliqueFree 5

/-- Translate a chosen clique vertex to zero, then delete it. The remaining clique
lies in the neighborhood of zero, so only subsets of that neighborhood need testing. -/
theorem cliqueFree_of_neighborhood_test
    {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj] {k : ℕ}
    (htrans : ∀ x y d, G.Adj (x + d) (y + d) ↔ G.Adj x y)
    (htest : (((Finset.univ.filter (G.Adj 0)).powersetCard k).filter
      (fun s : Finset (Fin 24) => G.IsClique (s : Set (Fin 24)))) = ∅) : G.CliqueFree (k + 1) := by
  intro s hs
  obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
  let f : Fin 24 ↪ Fin 24 := ⟨fun x => x + -a, fun _ _ h => add_right_cancel h⟩
  let t := s.map f
  have hzero : (0 : Fin 24) ∈ t := by
    exact Finset.mem_map.mpr ⟨a, ha, add_neg_cancel a⟩
  have ht : G.IsClique (t : Set (Fin 24)) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact (htrans u v (-a)).2 (hs.isClique hu hv (ne_of_apply_ne f hxy))
  let r := t.erase 0
  have hcard : r.card = k := by
    have h := Finset.card_erase_add_one hzero
    change r.card + 1 = (s.map f).card at h
    rwa [Finset.card_map, hs.card_eq, Nat.add_right_cancel_iff] at h
  have hsub : r ⊆ Finset.univ.filter (G.Adj 0) := by
    intro x hx
    obtain ⟨hx0, hxt⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht hzero hxt (Ne.symm hx0)⟩
  have hr : G.IsClique (r : Set (Fin 24)) := ht.subset (Finset.erase_subset _ _)
  have hm : r ∈ ((Finset.univ.filter (G.Adj 0)).powersetCard k).filter
      (fun s : Finset (Fin 24) => G.IsClique (s : Set (Fin 24))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hr⟩
  rw [htest] at hm
  exact Finset.notMem_empty _ hm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- The two concrete neighborhood checks use kernel-verified finite enumeration. -/
theorem lower_witness : H1 := by
  unfold H1
  constructor
  · apply cliqueFree_of_neighborhood_test (k := 3)
    · intro x y d
      exact circulantGraph_adj_translate
    · decide
  · apply cliqueFree_of_neighborhood_test (k := 4)
    · intro x y d
      have hne : x + d ≠ y + d ↔ x ≠ y :=
        ⟨fun h e => h (congrArg (· + d) e), fun h e => h (add_right_cancel e)⟩
      simp only [compl_adj, circulantGraph_adj_translate, hne]
    · decide

/-- The remaining upper-bound assertion, at order 25. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 25), ¬ (G.CliqueFree 4 ∧ (Gᶜ).CliqueFree 5)

/-- The Ramsey property persists as vertices are added, so the order-24
counterexample rules out every smaller order, and order 25 attains the minimum. -/
theorem main : H1 → H2 → type_of% @RamseyNumbers.ramsey_number_four_five := by
  intro hl hu
  rw [RamseyNumbers.classicalRamsey_eq_sInf]
  change RamseyNumbers.IsGraphRamsey 25 4 5 at hu
  have h25 : 25 ∈ {n : ℕ | RamseyNumbers.IsGraphRamsey n 4 5} := hu
  have hm := Nat.sInf_mem (Set.nonempty_of_mem h25)
  have h24 : ¬ RamseyNumbers.IsGraphRamsey 24 4 5 := by
    intro h
    exact h (circulantGraph (↑({1, 2, 4, 8, 9} : Finset (Fin 24)) : Set (Fin 24))) hl
  apply le_antisymm (Nat.sInf_le h25)
  by_contra! h
  have hmono : Monotone (fun n => RamseyNumbers.IsGraphRamsey n 4 5) :=
    monotone_nat_of_le_succ (fun n => RamseyNumbers.IsGraphRamsey.succ n 4 5)
  exact h24 (hmono (Nat.le_of_lt_succ h) hm)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R3
