import OMAStatements.S_mo_457170

namespace OMA.P_mo_457170

open OMA.S_mo_457170

lemma key {p : ℕ} [hp : Fact p.Prime] (a b : ℚ_[p]) (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a‖ ^ 2 ≠ ‖(p : ℚ_[p])‖ * ‖b‖ ^ 2 := by
  intro h
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb,
    Padic.norm_p, ← zpow_neg_one, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero)] at h
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have := zpow_right_injective₀ (by linarith) h1.ne' h
  omega

end OMA.P_mo_457170

open OMA.S_mo_457170 OMA.P_mo_457170 in
theorem OMA.solution : type_of% @OMA.S_mo_457170.main := by
  intro p _
  refine ⟨inferInstance, inferInstance, fun x y hxy => ?_⟩
  refine ⟨(Polynomial.X - Polynomial.C x) ^ 2,
    Polynomial.C (p : ℚ_[p]) * (Polynomial.X - Polynomial.C y) ^ 2, ?_, ?_, ?_, ?_, ?_⟩
  · refine IsCoprime.mul_right ?_ ?_
    · exact ⟨0, Polynomial.C (p : ℚ_[p])⁻¹, by
        rw [zero_mul, zero_add, ← Polynomial.C_mul,
          inv_mul_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero), Polynomial.C_1]⟩
    · exact ((Polynomial.irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (by
        rw [Polynomial.dvd_iff_isRoot]; simpa [sub_eq_zero] using hxy)).pow
  · ext z; simp [rationalTrace, le_total]
  · rw [Set.disjoint_left]
    intro z h1 h2
    simp only [rationalTrace, Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_pow, norm_mul] at h1 h2
    have he := le_antisymm h1 h2
    by_cases hx : z - x = 0
    · by_cases hy : z - y = 0
      · exact hxy (by rw [sub_eq_zero] at hx hy; rw [← hx, ← hy])
      · rw [hx] at he
        simp [hy, (Fact.out : p.Prime).ne_zero] at he
    · by_cases hy : z - y = 0
      · rw [hy] at he; simp [hx] at he
      · exact key _ _ hx hy he
  · simp [rationalTrace]; positivity
  · simp [rationalTrace]
