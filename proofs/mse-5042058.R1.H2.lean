import OMAReductions.R_mse_5042058_R1
import Mathlib

open Real Filter Asymptotics

namespace OMAmse5042058R1H2

lemma ncard_eq (x : ℕ) : ({p : ℕ | p ≤ x ∧ p.Prime}.ncard : ℕ) = Nat.primeCounting x := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [Nat.mem_primesLE]

lemma one_le_pi {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
  have h : Nat.primeCounting n ≠ 0 := by
    intro h0
    have := Nat.primeCounting_eq_zero_iff.mp h0
    omega
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

lemma eventually_log_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log n ≤ c * (n : ℝ) ^ r := by
  have h := ((isLittleO_log_rpow_atTop hr).comp_tendsto tendsto_natCast_atTop_atTop).bound hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N + 2, fun n hn => ?_⟩
  have := hN n (by omega)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : 0 ≤ Real.log n := Real.log_nonneg h1
  have hp : 0 ≤ (n : ℝ) ^ r := Real.rpow_nonneg (by linarith) r
  simp only [Function.comp, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hp] at this
  exact this

lemma large_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ n : ℕ, M ≤ n →
      Real.log 2 / 2 * (n : ℝ) ^ (1 - ε) ≤ (Nat.primeCounting n : ℝ) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N1, hN1⟩ := eventually_log_le (c := Real.log 2 / 4) (r := 1) (by positivity) one_pos
  obtain ⟨N2, hN2⟩ := eventually_log_le (c := 1) (r := ε) one_pos hε
  refine ⟨N1 + N2 + 4, by omega, fun n hn => ?_⟩
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  have a1 := hN1 n (by omega)
  have a2 := hN2 n (by omega)
  rw [Real.rpow_one] at a1
  rw [one_mul] at a2
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  -- log (n+1) ≤ log 2 + log n
  have hlog1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) hnpos.ne']
    exact Real.log_le_log (by linarith) (by linarith)
  have hnum : Real.log 2 / 2 * n ≤ n * Real.log 2 - Real.log (n + 1) := by
    nlinarith
  have hge := Chebyshev.pi_ge n
  have hsub : (n : ℝ) ^ (1 - ε) = n / (n : ℝ) ^ ε := by
    rw [Real.rpow_sub hnpos, Real.rpow_one]
  have hpe : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos hnpos ε
  rw [hsub]
  calc Real.log 2 / 2 * (n / (n : ℝ) ^ ε) = (Real.log 2 / 2 * n) / (n : ℝ) ^ ε := by ring
    _ ≤ (Real.log 2 / 2 * n) / Real.log n := by
        apply div_le_div_of_nonneg_left (by positivity) hlogpos a2
    _ ≤ (n * Real.log 2 - Real.log (n + 1)) / Real.log n := by
        apply div_le_div_of_nonneg_right hnum hlogpos.le
    _ ≤ _ := hge

end OMAmse5042058R1H2

theorem OMA.solution : OMA.R_mse_5042058_R1.H2 := by
  intro ε hε
  obtain ⟨M, hM4, hM⟩ := OMAmse5042058R1H2.large_bound hε
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  refine ⟨min (Real.log 2 / 2) (1 / (M : ℝ)), lt_min (by positivity) (by positivity), ?_⟩
  intro x hx
  rw [OMAmse5042058R1H2.ncard_eq]
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hp : 0 ≤ (x : ℝ) ^ (1 - ε) := Real.rpow_nonneg (by linarith) _
  by_cases hxM : M ≤ x
  · calc min (Real.log 2 / 2) (1 / (M : ℝ)) * (x : ℝ) ^ (1 - ε)
          ≤ Real.log 2 / 2 * (x : ℝ) ^ (1 - ε) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hp
      _ ≤ _ := hM x hxM
  · have hxlt : (x : ℝ) ≤ M := by exact_mod_cast (show x ≤ M by omega)
    have hle : (x : ℝ) ^ (1 - ε) ≤ x := by
      calc (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one _
    calc min (Real.log 2 / 2) (1 / (M : ℝ)) * (x : ℝ) ^ (1 - ε)
          ≤ 1 / (M : ℝ) * (x : ℝ) ^ (1 - ε) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hp
      _ ≤ 1 / (M : ℝ) * M := by
            apply mul_le_mul_of_nonneg_left (hle.trans hxlt) (by positivity)
      _ = 1 := by field_simp
      _ ≤ _ := OMAmse5042058R1H2.one_le_pi hx
