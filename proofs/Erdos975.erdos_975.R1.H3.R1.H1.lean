import OMAReductions.R_Erdos975_erdos_975_R1_H3_R1

/-!
The cleared-denominator Cauchy criterion from @Oceanswave's reduction implies
convergence of the normalized large-factor count. The polynomial arithmetic
estimate H2 and the original Erdős problem 975 remain separate obligations.
Source of the original question: https://www.erdosproblems.com/975 .
This proof uses the completeness of the real numbers already in Mathlib.
-/

namespace Erdos975CauchyBridge

open Filter Set
open scoped Topology

/-- A Cauchy criterion with positive denominators and integer precision. -/
theorem tendsto_of_cleared_cauchy (A D : ℕ → ℝ)
    (hD : ∀ n : ℕ, 2 ≤ n → 0 < D n)
    (hC : ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧
      ∀ j k : ℕ, K ≤ j → j ≤ k →
        (m : ℝ) * |A j * D k - A k * D j| ≤ D j * D k) :
    ∃ b : ℝ, Tendsto (fun n : ℕ => A n / D n) atTop (𝓝 b) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨K,hK,hbound⟩ := hC (m+1) (by omega)
  refine ⟨K,fun n hn => ?_⟩
  have hKpos := hD K hK
  have hnpos := hD n (hK.trans hn)
  rw [dist_comm,Real.dist_eq]
  have hb : |A K / D K - A n / D n| ≤ 1 / ((m+1:ℕ):ℝ) := by
    rw [div_sub_div _ _ hKpos.ne' hnpos.ne',abs_div,
      abs_of_pos (mul_pos hKpos hnpos)]
    apply (div_le_div_iff₀ (mul_pos hKpos hnpos) (by positivity)).mpr
    simpa only [one_mul,mul_one,mul_comm] using hbound K n le_rfl hn
  exact hb.trans_lt (by simpa only [Nat.cast_add,Nat.cast_one] using hm)

end Erdos975CauchyBridge

theorem OMA.solution : OMA.R_Erdos975_erdos_975_R1_H3_R1.H1 := by
  intro h f hdeg hirr hpos
  apply Erdos975CauchyBridge.tendsto_of_cleared_cauchy
  · intro n hn
    apply mul_pos
    · exact_mod_cast (show 0 < n by omega)
    · exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  · exact h f hdeg hirr (Filter.eventually_atTop.mp hpos)
