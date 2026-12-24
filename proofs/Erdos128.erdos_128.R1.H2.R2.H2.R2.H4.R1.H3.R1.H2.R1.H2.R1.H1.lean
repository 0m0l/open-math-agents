import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1

/-! Count common nonneighbors and evaluate the contribution of equal vertices. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro hpair A B hnoEdge
  let n := Fintype.card V
  let k := n / 2 + 1
  let d (x : V) := (G.neighborSet x).ncard
  let m (x z : V) : ℕ := if ¬ G.Adj x z then 1 else 0
  let common (x y : V) := ∑ z, m x z * m y z
  change A.card * B.card * k + (∑ x ∈ A ∩ B, (n - d x)) ≤
    (∑ z, (A.filter fun x => ¬ G.Adj x z).card *
        (B.filter fun y => ¬ G.Adj y z).card) + (A ∩ B).card * k

  -- A pair contributes once for each vertex outside both neighborhoods.
  have hcommon (x y : V) :
      common x y = n - (G.neighborSet x ∪ G.neighborSet y).ncard := by
    let S := G.neighborSet x ∪ G.neighborSet y
    classical
    calc
      common x y = ∑ z : V, if z ∈ Sᶜ then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;>
          simp [m, S, SimpleGraph.mem_neighborSet, hx, hy]
      _ = (Sᶜ).ncard := by
        rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
        congr 1
        ext z
        simp
      _ = _ := by rw [Set.ncard_compl, Nat.card_eq_fintype_card]

  have hdiagonal (f : V → ℕ) :
      (∑ x ∈ A, ∑ y ∈ B, if y = x then f x else 0) = ∑ x ∈ A ∩ B, f x := by
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp

  have hcount :
      (∑ x ∈ A, ∑ y ∈ B, common x y) =
        ∑ z, (A.filter fun x => ¬ G.Adj x z).card *
        (B.filter fun y => ¬ G.Adj y z).card := by
    calc
      _ = ∑ x ∈ A, ∑ z, ∑ y ∈ B, m x z * m y z := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ z, ∑ x ∈ A, ∑ y ∈ B, m x z * m y z := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp only [Finset.card_filter, ← Finset.mul_sum, ← Finset.sum_mul, m]

  have hbound : (∑ x ∈ A, ∑ y ∈ B, (k + (if y = x then n - d x else 0))) ≤
      ∑ x ∈ A, ∑ y ∈ B, (common x y + (if y = x then k else 0)) := by
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    rw [hcommon]
    by_cases heq : y = x
    · subst y
      simpa only [if_pos, Set.union_self, d] using (Nat.add_comm k (n - d x)).le
    · have hxy := hpair x y (hnoEdge x hx y hy)
      change 2 * (G.neighborSet x ∪ G.neighborSet y).ncard < n at hxy
      simp only [if_neg heq, add_zero]
      dsimp only [k]
      omega
  simpa only [Finset.sum_add_distrib, hdiagonal, hcount, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id, Nat.mul_assoc] using hbound
