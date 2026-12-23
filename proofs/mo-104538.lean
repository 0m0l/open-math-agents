import OMAStatements.S_mo_104538
import Mathlib

/-- Direct cone algebra: D - (1/h)E = (1 - k/h)D + (1/h)A is nef plus ample; the equivalence rescales by 1/k resp. 1/ε; pullback is linear and preserves the three cones. -/
theorem OMA.solution : type_of% @OMA.S_mo_104538.main := by
  intro V W _ _ _ _ NefV AmpleV EffV NefW AmpleW EffW hNs hAs hNA hAWs hEWs pull hpN hpA hpE
  have key : ∀ (D A E : V) (k h : ℚ), D ∈ NefV → A ∈ AmpleV → 0 < k → k < h →
      k • D = A + E → D - (1 / h) • E ∈ AmpleV := by
    intro D A E k h hD hA hk hkh heq
    have hh : 0 < h := hk.trans hkh
    have hE : E = k • D - A := by rw [heq]; abel
    have h3 : D - (1 / h) • E = (1 - k / h) • D + (1 / h) • A := by
      rw [hE, smul_sub, sub_smul, smul_smul, one_smul]
      have h4 : (1 / h) * k = k / h := by ring
      rw [h4]; abel
    rw [h3]
    exact hNA _ _ (hNs _ _ (by rw [sub_nonneg, div_le_one hh]; exact hkh.le) hD)
      (hAs _ _ (by positivity) hA)
  refine ⟨?_, key, ?_⟩
  · intro D hD
    constructor
    · rintro ⟨k, A, E, hk, hA, hE, heq⟩
      refine ⟨1 / k, E, by positivity, hE, ?_⟩
      have h3 : D - (1 / k) • E = (1 / k) • A := by
        have h4 : D = (1 / k) • (k • D) := by
          rw [smul_smul, one_div, inv_mul_cancel₀ hk.ne', one_smul]
        rw [heq, smul_add] at h4
        rw [sub_eq_iff_eq_add]; exact h4
      rw [h3]; exact hAs _ _ (by positivity) hA
    · rintro ⟨ε, E, hε, hE, hA⟩
      refine ⟨1 / ε, (1 / ε) • (D - ε • E), E, by positivity, hAs _ _ (by positivity) hA, hE, ?_⟩
      rw [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hε.ne', one_smul]; abel
  · rintro D hD ⟨k, A, E, hk, hA, hE, heq⟩
    refine ⟨hpN D hD, k, pull A, pull E, hk, hpA A hA, hpE E hE, ?_⟩
    rw [← map_smul, heq, map_add]
