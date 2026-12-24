import OMAStatements.S_mo_104538
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Cone algebra: `D - (1/h) • E = (1 - k/h) • D + (1/h) • A`, and pullbacks are linear. -/

theorem OMA.solution : type_of% @OMA.S_mo_104538.main := by
  intro V W _ _ _ _ NefV AmpleV EffV NefW AmpleW EffW hNs hAs hNA hAWs hEWs pull hpN hpA hpE
  have key : ∀ (D A E : V) (k h : ℚ), D ∈ NefV → A ∈ AmpleV → 0 < k → k < h → k • D = A + E →
      D - (1 / h) • E ∈ AmpleV := by
    intro D A E k h hD hA hk hkh hDE
    have hh : 0 < h := lt_trans hk hkh
    have hE : E = k • D - A := by rw [hDE]; abel
    have eq : D - (1 / h) • E = (1 - k / h) • D + (1 / h) • A := by
      rw [hE]; module
    rw [eq]
    apply hNA
    · exact hNs _ _ (sub_nonneg.mpr (le_of_lt ((div_lt_one hh).mpr hkh))) hD
    · exact hAs _ _ (by positivity) hA
  refine ⟨fun D hD => ⟨fun ⟨k, A, E, hk, hA, hE, hDE⟩ => ⟨1 / (2 * k), E, by positivity, hE,
      key D A E k (2 * k) hD hA hk (by linarith) hDE⟩,
    fun ⟨ε, E, hε, hE, hDE⟩ => ⟨1 / ε, (1 / ε) • (D - ε • E), E, by positivity,
      hAs _ _ (by positivity) hDE, hE, ?_⟩⟩, key,
    fun D hD ⟨k, A, E, hk, hA, hE, hDE⟩ => ⟨hpN D hD, k, pull A, pull E, hk, hpA A hA, hpE E hE, ?_⟩⟩
  · rw [smul_sub, smul_smul, one_div_mul_cancel hε.ne', one_smul, sub_add_cancel]
  · rw [← map_smul, hDE, map_add]
