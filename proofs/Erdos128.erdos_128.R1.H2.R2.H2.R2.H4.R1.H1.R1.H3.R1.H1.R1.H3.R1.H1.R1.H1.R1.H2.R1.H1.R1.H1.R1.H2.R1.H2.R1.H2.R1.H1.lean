import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Expand the weighted adjacency sum over the fibers of a partition. -/

open Finset
open scoped BigOperators Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ n cut D partition M
  classical
  let label (x : V) : Fin 4 := (partition x).exists.choose
  have hlabel (x : V) (i : Fin 4) : x ∈ D i ↔ label x = i := by
    obtain ⟨j, hj, huniq⟩ := partition x
    have hx : x ∈ D (label x) := (partition x).exists.choose_spec
    exact ⟨fun h => (huniq _ hx).trans (huniq _ h).symm,
      fun h => h ▸ hx⟩
  let indicator (i : Fin 4) (r : ℚ) (x : V) := if x ∈ D i then r else 0
  have pull (i : Fin 4) (f : V → ℚ) :
      (∑ x : V, if x ∈ D i then f x else 0) = ∑ x ∈ (D i).toFinset, f x := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp
  have weight (i j : Fin 4) (a b : ℚ) :
      (∑ x : V, ∑ y : V, if G.Adj x y then indicator i a x * indicator j b y else 0) =
        M i j * a * b := by
    have split (x y : V) :
        (if G.Adj x y then indicator i a x * indicator j b y else 0) =
          (if x ∈ D i then if y ∈ D j then if G.Adj x y then a*b else 0 else 0 else 0) := by
      unfold indicator
      split_ifs <;> simp_all
    simp_rw [split]
    calc
      _ = ∑ x : V, if x ∈ D i then ∑ y ∈ (D j).toFinset,
            if G.Adj x y then a*b else 0 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ D i
        · simp only [hx, if_true, pull]
        · simp [hx]
      _ = ∑ x ∈ (D i).toFinset, ∑ y ∈ (D j).toFinset,
            if G.Adj x y then a*b else 0 := pull _ _
      _ = M i j * a * b := by
        simp only [M, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have one_weight (a : Fin 4 → ℚ) (x : V) :
      (∑ i, indicator i (a i) x) = a (label x) := by
    simp only [indicator, hlabel]
    rw [Finset.sum_eq_single (label x)]
    · simp
    · exact fun j _ hj => if_neg (Ne.symm hj)
    · simp
  have ite_sum (p : Prop) [Decidable p] (f : Fin 4 → ℚ) :
      (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
    by_cases hp : p <;> simp [hp]
  have expand (a : Fin 4 → ℚ) :
      (∑ x : V, ∑ y : V, if G.Adj x y then a (label x)*a (label y) else 0) =
        ∑ i, ∑ j, M i j*a i*a j := by
    simp_rw [← one_weight a, Finset.sum_mul, Finset.mul_sum, ite_sum,
      Finset.sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Fin 4))), weight]
  have neighbor (x : V) :
      (∑ y : V, if G.Adj x y then (1 : ℚ) else 0) = (G.neighborSet x).ncard := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp
  have total : (∑ x : V, ((G.neighborSet x).ncard : ℚ)) = 2*(G.edgeSet.ncard : ℚ) := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [← Set.ncard_coe_finset, G.coe_edgeFinset] at h
    have hd (x : V) : G.degree x = (G.neighborSet x).ncard := by
      rw [← G.card_neighborFinset_eq_degree, Set.ncard_eq_toFinset_card']
      congr 1
    simp_rw [hd] at h
    exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩
  · have h := expand (fun _ => 1)
    simp only [mul_one, neighbor] at h
    exact h.symm.trans total
  · intro i L hL
    have h (x : V) : ∑ j, indicator j 1 x = 1 := one_weight (fun _ => 1) x
    have hr :
        (∑ x : V, ∑ y : V, if G.Adj x y then indicator i 1 x * 1 else 0) =
          ∑ j, M i j := by
      calc
        _ = ∑ x : V, ∑ y : V, if G.Adj x y then
                indicator i 1 x * (∑ j, indicator j 1 y) else 0 := by simp only [h]
        _ = _ := by
          simp_rw [Finset.mul_sum, ite_sum,
            Finset.sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Fin 4))), weight,
            mul_one]
    rw [← hr]
    calc
      _ = ∑ x ∈ (D i).toFinset, ((G.neighborSet x).ncard : ℚ) := by
        rw [← pull]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ D i <;> simp [indicator, hx, neighbor]
      _ ≤ ∑ _x ∈ (D i).toFinset, L :=
        Finset.sum_le_sum fun x hx => hL x (Set.mem_toFinset.mp hx)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card']
  · intro a ha hmass
    have hm : (∑ x : V, a (label x)) = ∑ i, a i*(D i).ncard := by
      simp_rw [← one_weight a,
        Finset.sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Fin 4))),
        indicator, pull, Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card']
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hf : ((n/2 : ℕ) : ℚ) ≤ (n : ℚ)/2 := by
      have h : (2 : ℚ)*((n/2 : ℕ) : ℚ) ≤ n := by
        exact_mod_cast (show 2*(n/2) ≤ n by omega)
      linarith only [h]
    have h := cut (fun x => a (label x)) (fun x => ha (label x))
      (by rw [hm]; exact hf.trans hmass)
    simpa only [expand] using h
