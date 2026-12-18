import OMAStatements.S_arxiv_2003_13166

/-! For Potechin and Tsang's Conjecture 1, use the order-18 dihedral
counterexample from the earlier proof. Its ten selected vertices each
have at most one neighbour in the induced graph. -/

open DihedralGroup

namespace CayleyWitness

abbrev D := DihedralGroup 9

def S : Finset D := {sr 0, sr 1, sr 3}

def U : Finset D := {r 0, r 1, r 3, r 4, r 7, sr 0, sr 2, sr 5, sr 6, sr 8}

def neighbors (u : D) := U.filter fun v => u ≠ v ∧
    ((∃ s ∈ S, v = s * u) ∨ ∃ s ∈ S, u = s * v)

lemma generates : Subgroup.closure (S : Set D) = ⊤ := by
  let H := Subgroup.closure (S : Set D)
  have hs (i : ZMod 9) (hi : sr i ∈ S) : sr i ∈ H := Subgroup.subset_closure hi
  have h0 := hs 0 (by decide)
  have h1 : r 1 ∈ H := by simpa using H.mul_mem h0 (hs 1 (by decide))
  have rot (i : ZMod 9) : r i ∈ H := by
    simpa [r_one_pow] using H.pow_mem h1 i.val
  rw [Subgroup.eq_top_iff']
  rintro (i | i)
  · exact rot i
  · simpa using H.mul_mem h0 (rot i)

end CayleyWitness

open CayleyWitness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_13166.main) := by
  intro h
  obtain ⟨u, hu, hle⟩ := h D (S : Set D) (by decide)
    (by simp only [Finset.mem_coe]; decide) generates (U : Set D)
    (by rw [Set.ncard_coe_finset, Nat.card_eq_fintype_card]; decide)
  have adj : {v | v ∈ (U : Set D) ∧ (OMA.S_arxiv_2003_13166.cayley (S : Set D)).Adj u v}
      = (neighbors u : Set D) := by
    ext v
    simp [neighbors, OMA.S_arxiv_2003_13166.cayley, SimpleGraph.fromRel_adj]
  rw [adj, Set.ncard_coe_finset, Set.ncard_coe_finset, show S.card = 3 by decide] at hle
  have degree : ∀ v ∈ U, (neighbors v).card ≤ 1 := by decide
  have hd : ((neighbors u).card : ℝ) ≤ 1 := by exact_mod_cast degree u hu
  exact (not_le_of_gt (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) |>.2 (by norm_num))) (hle.trans hd)
