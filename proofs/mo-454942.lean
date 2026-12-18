import OMAStatements.S_mo_454942
open Polynomial

-- The coefficient series of p sums to aeval w p; the zero condition becomes aeval w p = 0
-- via Summable.hasSum_iff and HasSum.tsum_eq, then one simp with Finset.prod_eq_zero_iff.
lemma L (p : ℤ[X]) (w : ℂ) : HasSum (fun n => (p.coeff n : ℂ) * w ^ n) (aeval w p) := by
  rw [aeval_def, eval₂_eq_sum_range]
  exact hasSum_sum_of_ne_finset_zero fun n hn => by simp [coeff_eq_zero_of_natDegree_lt (by simpa using hn)]

theorem OMA.solution : type_of% @OMA.S_mo_454942.main := by
  refine fun r _ _ S => ⟨fun ⟨a, _, hz⟩ z h => ?_, fun hf ha hc => ⟨(∏ z ∈ hf.toFinset, minpoly ℤ z).coeff, fun w _ => (L _ w).summable, fun w => ?_⟩⟩
  · simp_all
    simpa using Complex.hasSum_conj'.2 h.2
  · rw [(L _ w).summable.hasSum_iff, (L _ w).tsum_eq]
    simp [Finset.prod_eq_zero_iff]
    exact ⟨fun h => ⟨(ha w h).1, w, h, by simp⟩, fun ⟨h, z, hz, e⟩ => hc z hz w h e⟩
