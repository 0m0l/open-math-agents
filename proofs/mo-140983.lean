import OMAStatements.S_mo_140983

open OMA.S_mo_140983
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_140983.main := by
  classical
  intro p hp m hm
  have hdep : ¬ LinearIndependent ℂ (fun j : Fin 4 => fun i : Fin 3 => p i j) := by
    intro h
    have hc := h.fintype_card_le_finrank
    norm_num [Module.finrank_fin_fun] at hc
  obtain ⟨a, ha, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hz (i : Fin 3) : ∑ k : Fin 4, a k * p i k = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun ha i
  let L : MvPolynomial (Fin 4) ℂ := ∑ k : Fin 4, C (a k) * X k
  have hL : L ≠ 0 := by
    intro h
    have hc := congrArg (coeff (Finsupp.single j 1)) h
    apply hj
    simpa [L, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero] using hc
  have hh : L.IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro k hk
    exact isHomogeneous_C_mul_X _ _
  have hpow : (L ^ m).IsHomogeneous m := by simpa using hh.pow m
  refine ⟨m, L ^ m, pow_ne_zero _ hL, hpow, ?_, ?_⟩
  · intro i s hs
    have htrans : aeval (fun k => X k + C (p i k)) L = L := by
      simp only [L, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, mul_add,
        Finset.sum_add_distrib]
      simp_rw [← map_mul]
      rw [← map_sum, hz, map_zero, add_zero]
    rw [map_pow, htrans]
    exact hpow.coeff_eq_zero (ne_of_lt hs)
  · have hle : m ^ 2 ≤ m ^ 3 := by
      calc
        m ^ 2 = m ^ 2 * 1 := by ring
        _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ hm
        _ = m ^ 3 := by ring
    have hpos : 0 < m ^ 3 := by positivity
    simp
    omega
