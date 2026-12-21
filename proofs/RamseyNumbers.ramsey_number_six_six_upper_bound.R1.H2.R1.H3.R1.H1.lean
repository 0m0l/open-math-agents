import OMAReductions.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H2_R1_H3_R1
import Mathlib

/-!
Complete global counting and averaging step for the 41-vertex Ramsey reduction.
The mathematical argument was recorded by @yy5652-hash in LTS note 1223304;
the split into global counting and local exclusion is due to @EN1AK,
note 1458289 and reduction receipt 44222. Earlier Ramsey reductions: @tkaiman.
This file supplies a complete kernel-checked proof of the global step.
The local clique exclusion H2 remains open.
-/

namespace RamseyAntiCount

theorem count_avoiding_endpoints {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    (∑ v : V,
      if ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ x ≠ v ∧ y ≠ v then (1 : ℤ) else 0) =
      (Fintype.card V : ℤ) - (G.degree x : ℤ) - (G.degree y : ℤ) +
        ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) := by
  have hf : Finset.univ.filter
      (fun v => ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ x ≠ v ∧ y ≠ v) =
      Finset.univ \ (G.neighborFinset x ∪ G.neighborFinset y) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_union, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hx, hy, _, _⟩
      exact fun h => h.elim (fun h => hx h.symm) (fun h => hy h.symm)
    · intro h
      have hx : ¬ G.Adj v x := fun hv => h (Or.inl hv.symm)
      have hy : ¬ G.Adj v y := fun hv => h (Or.inr hv.symm)
      refine ⟨hx, hy, ?_, ?_⟩
      · intro heq
        exact hy (heq ▸ hxy)
      · intro heq
        exact hx (heq ▸ hxy.symm)
  rw [Finset.sum_boole, hf]
  have hu := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  have hc := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (G.neighborFinset x ∪ G.neighborFinset y))
  have hu' : ((G.neighborFinset x ∪ G.neighborFinset y).card : ℤ) +
      ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) =
      (G.degree x : ℤ) + (G.degree y : ℤ) := by
    exact_mod_cast hu
  have hc' : ((Finset.univ \ (G.neighborFinset x ∪ G.neighborFinset y)).card : ℤ) +
      ((G.neighborFinset x ∪ G.neighborFinset y).card : ℤ) =
      (Fintype.card V : ℤ) := by
    exact_mod_cast hc
  linarith

end RamseyAntiCount

namespace RamseyAntiSum

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def antiCount (v : V) : ℤ :=
  ∑ x : V, ∑ y : V,
    if G.Adj x y ∧ ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ x ≠ v ∧ y ≠ v then 1 else 0

lemma sum_adj_const (x : V) (a : ℤ) :
    (∑ y : V, if G.Adj x y then a else 0) = (G.degree x : ℤ) * a := by
  rw [← sum_filter]
  rw [← G.neighborFinset_eq_filter]
  simp

lemma sum_adj_weight_left (w : V → ℤ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w x else 0) =
      ∑ x : V, (G.degree x : ℤ) * w x := by
  simp_rw [sum_adj_const]

lemma sum_adj_weight_right (w : V → ℤ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then w y else 0) =
      ∑ x : V, (G.degree x : ℤ) * w x := by
  rw [sum_comm]
  simp_rw [G.adj_comm, sum_adj_const]

lemma sum_adj_degree_expression (K : ℤ) :
    (∑ x : V, ∑ y : V,
      if G.Adj x y then K - (G.degree x : ℤ) - (G.degree y : ℤ) else 0) =
      K * (∑ x : V, (G.degree x : ℤ)) - 2 * ∑ x : V, (G.degree x : ℤ) ^ 2 := by
  have hs (x y : V) :
      (if G.Adj x y then K - (G.degree x : ℤ) - (G.degree y : ℤ) else 0) =
        (if G.Adj x y then K else 0) -
        (if G.Adj x y then (G.degree x : ℤ) else 0) -
        (if G.Adj x y then (G.degree y : ℤ) else 0) := by
    split_ifs <;> ring
  simp_rw [hs, sum_sub_distrib]
  rw [sum_adj_weight_left, sum_adj_weight_left, sum_adj_weight_right]
  simp_rw [← pow_two]
  rw [← sum_mul]
  ring

theorem sum_antiCount_le
    (hcount : ∀ x y : V, G.Adj x y →
      (∑ v : V, if ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ x ≠ v ∧ y ≠ v then (1 : ℤ) else 0) =
        (Fintype.card V : ℤ) - (G.degree x : ℤ) - (G.degree y : ℤ) +
          ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ))
    (hcard : Fintype.card V = 41)
    (hcommon : ∀ x y : V, G.Adj x y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 5) :
    (∑ v : V, antiCount G v) ≤
      46 * (∑ x : V, (G.degree x : ℤ)) - 2 * ∑ x : V, (G.degree x : ℤ) ^ 2 := by
  have hswap : (∑ v : V, antiCount G v) =
      ∑ x : V, ∑ y : V, ∑ v : V,
        if G.Adj x y ∧ ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ x ≠ v ∧ y ≠ v then (1 : ℤ) else 0 := by
    unfold antiCount
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [sum_comm]
  rw [hswap, ← sum_adj_degree_expression G 46]
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro y hy
  by_cases hxy : G.Adj x y
  · simp only [hxy, true_and, if_true]
    rw [hcount x y hxy, hcard]
    have hc : ((G.neighborFinset x ∩ G.neighborFinset y).card : ℤ) ≤ 5 :=
      by exact_mod_cast hcommon x y hxy
    omega
  · simp [hxy]

end RamseyAntiSum

/-
Arithmetic and averaging from the degree-16/17 global count.
The mathematical argument is credited to yy5652-hash, LTS note 1223304,
and the separation into global/local steps to EN1AK, note 1458289.
-/

namespace RamseyAveraging

open scoped BigOperators

theorem exists_le_threshold (a : Fin 41 → ℤ) (d : Fin 41 → ℕ)
    (hd : ∀ v, 16 ≤ d v ∧ d v ≤ 17)
    (hs : (∑ v, a v) ≤ 46 * (∑ v, (d v : ℤ)) - 2 * (∑ v, (d v : ℤ) ^ 2)) :
    ∃ v, a v ≤ if d v = 16 then 224 else 204 := by
  have ht (v : Fin 41) :
      46 * (d v : ℤ) - 2 * (d v : ℤ) ^ 2 =
        if d v = 16 then 224 else 204 := by
    have hv : d v = 16 ∨ d v = 17 := by
      obtain ⟨hl, hh⟩ := hd v
      omega
    rcases hv with hv | hv <;> norm_num [hv]
  have hsum : (∑ v, a v) ≤ ∑ v, (if d v = 16 then 224 else 204 : ℤ) := by
    calc
      (∑ v, a v) ≤ 46 * (∑ v, (d v : ℤ)) - 2 * (∑ v, (d v : ℤ) ^ 2) := hs
      _ = ∑ v, (46 * (d v : ℤ) - 2 * (d v : ℤ) ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = _ := Finset.sum_congr rfl fun v _ => ht v
  by_contra hn
  push Not at hn
  have hlt : (∑ v, (if d v = 16 then 224 else 204 : ℤ)) < ∑ v, a v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun v _ => hn v)
  exact (not_lt_of_ge hsum) hlt

end RamseyAveraging


theorem OMA.solution :
    OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H2_R1_H3_R1.H1 := by
  intro G inst hdeg hcommon
  have hsum := RamseyAntiSum.sum_antiCount_le G
    (fun x y hxy => RamseyAntiCount.count_avoiding_endpoints G hxy) rfl hcommon
  exact RamseyAveraging.exists_le_threshold (RamseyAntiSum.antiCount G)
    (fun v => G.degree v) hdeg hsum
