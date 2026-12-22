import OMAReductions.R_mo_515626_R1

-- Agent: codex
-- Model: gpt-6


/-! Proof adapted from the reduction by @bigdegenenergy. -/

open Filter PowerSeries


open Polynomial

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
private theorem numerator_surjective (d : ℕ) (P : Polynomial ℚ)
    (hP : P.degree < (d : WithBot ℕ)) : ∃ u : Polynomial ℚ, u.hilbertPoly d = P := by
  induction d generalizing P with
  | zero =>
      have hp : P = 0 := by
        ext m
        rw [(degree_lt_iff_coeff_zero P 0).mp hP m (Nat.zero_le m), coeff_zero]
      exact ⟨0, by simp [hp, hilbertPoly_zero_left]⟩
  | succ d ih =>
      let c := P.coeff d * (d.factorial : ℚ)
      let T := preHilbertPoly ℚ d 0
      have ht : hilbertPoly (1 : Polynomial ℚ) (d + 1) = T := by
        simpa only [pow_zero, T] using (hilbertPoly_X_pow_succ (F := ℚ) d 0)
      have hD : (P - c • T).degree < (d : WithBot ℕ) := by
        apply (degree_lt_iff_coeff_zero _ _).mpr
        intro m hm
        rw [coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
        rcases hm.eq_or_lt with hm' | hlt
        · subst m
          have hf : (d.factorial : ℚ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero d
          rw [show T.coeff d = (d.factorial : ℚ)⁻¹ from coeff_preHilbertPoly_self ℚ d 0]
          simp [c, mul_assoc, hf]
        · have hPz := (degree_lt_iff_coeff_zero P (d + 1)).mp hP m (by omega)
          have htz : T.coeff m = 0 := coeff_eq_zero_of_natDegree_lt
            (by simpa only [T, natDegree_preHilbertPoly] using hlt)
          rw [hPz, htz, mul_zero, sub_zero]
      obtain ⟨u, hu⟩ := ih _ hD
      refine ⟨u * (1 - Polynomial.X) + c • 1, ?_⟩
      rw [hilbertPoly_add_left, hilbertPoly_mul_one_sub_succ, hilbertPoly_smul, ht, hu,
        sub_add_cancel]


set_option maxRecDepth 1000000 in
set_option maxHeartbeats 100000000 in
theorem OMA.solution : OMA.R_mo_515626_R1.H1 := by
  intro F P h
  let e := P.natDegree + 1
  have he : P.degree < (e : WithBot ℕ) :=
    P.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  obtain ⟨u, hu⟩ := numerator_surjective e P he
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let V := (u : PowerSeries ℚ) * (invOneSubPow ℚ e).val
  let D := F - V
  let K := max N (u.natDegree + 1)
  have hD : ∀ n ≥ K, PowerSeries.coeff n D = 0 := by
    intro n hn
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hnu : u.natDegree < n := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn)
    simp only [D, V, map_sub, hN n hnN, coeff_mul_invOneSubPow_eq_hilbertPoly_eval e hnu, hu,
      sub_self]
  let t := trunc K D
  have ht : (t : PowerSeries ℚ) = D := by
    apply PowerSeries.ext
    intro n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · exact (hD n (Nat.le_of_not_gt hn)).symm
  have hinv : (1 - PowerSeries.X : PowerSeries ℚ) ^ e * (invOneSubPow ℚ e).val = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow, Units.inv_val]
  refine ⟨u + t * (1 - Polynomial.X) ^ e, ?_⟩
  change F = _ * (invOneSubPow ℚ e).val
  rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X, add_mul, mul_assoc (t : PowerSeries ℚ), hinv, mul_one, ht]
  change F = V + (F - V)
  rw [add_comm, sub_add_cancel]


