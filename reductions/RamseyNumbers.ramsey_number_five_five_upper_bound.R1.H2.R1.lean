import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
Split the edge ceilings of Angeltveit–McKay, arXiv:2409.15709, §3,
by the maximum degree of a hypothetical counterexample.
The upper-bound proof for R(3,5) is adapted from the accepted
proofs/RamseyNumbers.ramsey_number_three_five.lean (PR #62403).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1

open Finset SimpleGraph RamseyNumbers
open OMA.Ramsey55

private theorem triangleFree_degree_lt {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) (hI : Gᶜ.CliqueFree k) (v : Fin n) :
    G.degree v < k := by
  by_contra! h
  exact hI.mono h (G.neighborFinset v) ⟨by
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree hG v, rfl⟩

private theorem triangleFree_antidegree_lt {n k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hK : G.CliqueFree 3) (hI : Gᶜ.CliqueFree (k + 1)) (v : Fin n) :
    n - 1 - G.degree v < m := by
  let S := Gᶜ.neighborSet v
  have h1 : (Gᶜ.induce S).CliqueFree k := neighbor_cliqueFree Gᶜ v hI
  have h2 : (Gᶜ.induce S)ᶜ.CliqueFree 3 :=
    neighbor_compl_cliqueFree Gᶜ v (by simpa using hK)
  have h := card_lt_of_ramsey ((IsGraphRamsey.symm m 3 k).mp hr) _ h1 h2
  rw [card_neighborSet_eq_degree, G.degree_compl, Fintype.card_fin] at h
  exact h

private theorem ramsey33 : IsGraphRamsey 6 3 3 := fun G ⟨hK, hI⟩ => by
  classical
  have h1 := triangleFree_degree_lt G hK hI 0
  have h2 := triangleFree_degree_lt Gᶜ hI (by simpa using hK) 0
  rw [G.degree_compl, Fintype.card_fin] at h2
  omega

private theorem ramsey34 : IsGraphRamsey 9 3 4 := fun G ⟨hK, hI⟩ => by
  classical
  have h (v : Fin 9) : G.degree v = 3 := by
    have h1 := triangleFree_degree_lt G hK hI v
    have h2 := triangleFree_antidegree_lt ramsey33 G hK hI v
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [h] at hsum
  omega

private theorem ramsey35 : IsGraphRamsey 14 3 5 := fun G ⟨hK, hI⟩ => by
  classical
  have h1 := triangleFree_degree_lt G hK hI 0
  have h2 := triangleFree_antidegree_lt ramsey34 G hK hI 0
  omega

private theorem degree_le_thirteen {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hK : G.CliqueFree 4) (hI : Gᶜ.CliqueFree 5) (v : Fin n) :
    G.degree v ≤ 13 := by
  have h := card_lt_of_ramsey ramsey35 _ (neighbor_cliqueFree G v hK)
    (neighbor_compl_cliqueFree G v hI)
  rw [card_neighborSet_eq_degree] at h
  omega

/-- The case of a maximum-degree vertex with eleven neighbors. -/
def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 23 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v ≤ 11) → (∃ v, G.degree v = 11) →
    G.edgeFinset.card ≤ if n = 21 then 107 else if n = 22 then 114 else 122

/-- The case of a maximum-degree vertex with twelve neighbors. -/
def H2 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 24 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v ≤ 12) → (∃ v, G.degree v = 12) →
    G.edgeFinset.card ≤ if n = 21 then 107 else if n = 22 then 114
      else if n = 23 then 122 else 132

/-- The case of a maximum-degree vertex with thirteen neighbors. -/
def H3 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 24 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v ≤ 13) → (∃ v, G.degree v = 13) →
    G.edgeFinset.card ≤ if n = 21 then 107 else if n = 22 then 114
      else if n = 23 then 122 else 132

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1.H2 := by
  intro h11 h12 h13 n hlo hhi G _ hK hI
  have hn : 0 < n := by omega
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun w => G.degree w)
    ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩
  have hMax (w : Fin n) := hv w (Finset.mem_univ _)
  have hMax13 := degree_le_thirteen G hK hI v
  have hsum : 2 * G.edgeFinset.card ≤ n * G.degree v := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _ : Fin n, G.degree v := Finset.sum_le_sum (fun w _ => hMax w)
      _ = _ := by simp
  have hSmall (hd : G.degree v ≤ 10) :
      G.edgeFinset.card ≤ if n = 21 then 107 else if n = 22 then 114
        else if n = 23 then 122 else 132 := by
    have h := hsum.trans (Nat.mul_le_mul_left n hd)
    interval_cases n <;> simp at h ⊢ <;> omega
  by_cases hd : G.degree v ≤ 10
  · exact hSmall hd
  have hc : G.degree v = 11 ∨ G.degree v = 12 ∨ G.degree v = 13 := by omega
  rcases hc with hd' | hd' | hd'
  · by_cases hn24 : n = 24
    · simp [hn24, hd'] at hsum ⊢
      omega
    · have hn23 : n ≤ 23 := by omega
      have h := h11 n hlo hn23 G hK hI (fun w => hd' ▸ hMax w) ⟨v, hd'⟩
      have hnCases : n = 21 ∨ n = 22 ∨ n = 23 := by omega
      rcases hnCases with rfl | rfl | rfl <;> simpa using h
  · exact h12 n hlo hhi G hK hI (fun w => hd' ▸ hMax w) ⟨v, hd'⟩
  · exact h13 n hlo hhi G hK hI (fun w => hd' ▸ hMax w) ⟨v, hd'⟩

end OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R1_H2_R1
