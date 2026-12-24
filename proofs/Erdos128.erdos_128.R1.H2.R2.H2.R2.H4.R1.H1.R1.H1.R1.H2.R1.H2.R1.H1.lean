import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! Count common neighbors of pairs in the independent set. -/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G m hcap S hI
  let T := fun x : V => S.filter (G.Adj x)
  let B := ∑ x ∈ S, (G.neighborSet x).ncard
  let f := fun u v : V => (G.neighborSet u ∩ G.neighborSet v).ncard
  have hd (x : V) :
      (∑ y : V, if G.Adj x y then 1 else 0 : ℕ) = (G.neighborSet x).ncard := by
    rw [ncard_neighborSet_eq_card_filter, Finset.card_filter]
  have hsw (s : Finset V) (x : V) :
      (∑ u ∈ s, if G.Adj u x then 1 else 0 : ℕ) =
        #(s.filter (G.Adj x)) := by
    simp_rw [Finset.card_filter, G.adj_comm x]
  have hzero (x : V) (hx : x ∈ S) : #(T x) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro y hy hxy
    by_cases h : x = y
    · subst y
      exact hxy.ne rfl
    · exact hI hx hy h hxy
  have hB : (∑ x ∈ Sᶜ, #(T x)) = B := by
    have hc : (∑ x ∈ S, #(T x)) = 0 := Finset.sum_eq_zero hzero
    calc
      _ = (∑ x : V, #(T x)) := by rw [← Finset.sum_add_sum_compl S, hc, zero_add]
      _ = B := by
        simp only [T, ← hsw]
        rw [Finset.sum_comm]
        simp only [hd, B]
  have hform (u v : V) : f u v =
      ∑ x : V, (if G.Adj u x then 1 else 0) * (if G.Adj v x then 1 else 0) := by
    have hs : G.neighborSet u ∩ G.neighborSet v =
        (↑((Finset.univ : Finset V).filter fun x => G.Adj u x ∧ G.Adj v x) : Set V) := by
      ext x
      simp [SimpleGraph.mem_neighborSet]
    change (G.neighborSet u ∩ G.neighborSet v).ncard = _
    rw [hs, Set.ncard_coe_finset, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hu : G.Adj u x <;> by_cases hv : G.Adj v x <;> simp [hu, hv]
  have hsq : (∑ x : V, #(T x)^2) = ∑ u ∈ S, ∑ v ∈ S, f u v := by
    simp only [hform]
    simp_rw [Finset.sum_comm (s := S) (t := Finset.univ)]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [← Finset.mul_sum, hsw, ← Finset.sum_mul, hsw]
    rw [pow_two]
  have hrow (u : V) (hu : u ∈ S) :
      ∑ v ∈ S, f u v ≤ (G.neighborSet u).ncard + m * (S.card - 1) := by
    rw [← Finset.sum_erase_add S (f u) hu]
    have hdiag : f u u = (G.neighborSet u).ncard := by simp [f]
    rw [hdiag]
    rw [add_comm (G.neighborSet u).ncard]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _v ∈ S.erase u, m := by
        apply Finset.sum_le_sum
        intro v hv
        exact hcap u v (Ne.symm (Finset.ne_of_mem_erase hv))
          (hI hu (Finset.mem_of_mem_erase hv) (Ne.symm (Finset.ne_of_mem_erase hv)))
      _ = _ := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_erase_of_mem hu, mul_comm]
  have hbound : ∑ x : V, #(T x)^2 ≤ B + m * S.card * (S.card - 1) := by
    rw [hsq]
    calc
      _ ≤ ∑ u ∈ S, ((G.neighborSet u).ncard + m * (S.card - 1)) := Finset.sum_le_sum hrow
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
        simp only [B, mul_left_comm S.card m, ← mul_assoc]
  have hsqCompl : ∑ x ∈ Sᶜ, #(T x)^2 ≤ ∑ x : V, #(T x)^2 :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sᶜ (fun _ => (1 : ℕ)) (fun x => #(T x))
  have hone : (∑ _x ∈ Sᶜ, (1 : ℕ)) = Fintype.card V - S.card := by rw [Finset.sum_const_nat (fun _ _ => rfl), mul_one, Finset.card_compl]
  simp only [one_mul, one_pow, hone, hB] at hcs
  exact hcs.trans (Nat.mul_le_mul_left _ (hsqCompl.trans hbound))
