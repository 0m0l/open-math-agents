import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3
import Mathlib.Order.WellFoundedSet

-- Credit: @Oceanswave
open Set Nat Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3.H3 := by
  intro k
  refine ((finite_Iic (k + 1)).biUnion fun d _ => (WellQuasiOrderedLE.finite_of_isAntichain
    (s := {x : Fin d → ℕ | ∏ i, (1 + x i) = 2 * ∏ i, x i}) ?_).image fun x => ∏ i, x i).subset ?_
  · rintro x (hx : _ = _) y (hy : _ = _) hne hxy
    obtain ⟨-, j, hj⟩ := Pi.lt_def.1 (hxy.lt_of_ne hne)
    have hp (i) : 0 < x i := pos_of_ne_zero fun h => by
      simp [prod_eq_zero (mem_univ i) h, prod_eq_zero_iff] at hx
    have : ∏ i, (1 + y i) * x i < ∏ i, (1 + x i) * y i := prod_lt_prod
      (fun i _ => mul_pos (by omega) (hp i)) (fun i _ => by have : x i ≤ y i := hxy i; linarith)
      ⟨j, mem_univ _, by linarith⟩
    rw [prod_mul_distrib, prod_mul_distrib, hx, hy] at this
    linarith
  · rintro n ⟨hn, hk⟩
    have := pred_card_le_card_erase (s := n.primeFactors) (a := 2)
    have h (f : ℕ → ℕ) : ∏ i, f (n.primeFactors.equivFin.symm i) = ∏ p ∈ n.primeFactors, f p :=
      (Fintype.prod_equiv _ _ _ fun _ => rfl).trans (prod_coe_sort _ f)
    have hx := (h _).trans (prod_factorization_pow_eq_self hn.2.ne')
    refine mem_iUnion₂.2 ⟨_, mem_Iic.2 (by omega), _, ?_, hx⟩
    rw [mem_setOf_eq, hx]
    exact (h _).trans (OMA.R_Erdos1052_erdos_1052_R6_H3_R4.upc_formula hn)
