import OMAStatements.S_mo_270682
import Mathlib

namespace OMA.MO270682

open OMA.S_mo_270682

open OMA.S_mo_270682

open Filter Topology

theorem main' : 
    ∀ (K : Type*) [NormedField K] [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist K] (b : K), b ≠ 0 → ‖b‖ < 1 → ¬ ∃ a : ℤ → K, Tendsto a cofinite (𝓝 0) ∧ ∀ n : ℕ, HasSum (fun i => a i * (coeffZ i n : K) * (b^2)^n) (b^n)
    := by
  intro K _ _ _ _ b hb0 hb1
  rintro ⟨a, ha, hsum⟩
  obtain ⟨M, hM⟩ := ha.norm.bddAbove_range_of_cofinite
  have hMi : ∀ i, ‖a i‖ ≤ M := fun i => hM (Set.mem_range_self i)
  have hM0 : 0 ≤ M := (norm_nonneg (a 0)).trans (hMi 0)
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have key : ∀ n : ℕ, 1 ≤ M * ‖b‖ ^ n := by
    intro n
    have h1 : ‖b ^ n‖ ≤ M * ‖b‖ ^ (2 * n) := by
      rw [← (hsum n).tsum_eq]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le (fun i => ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_pow, ← pow_mul]
      have hc : ‖((coeffZ i n : ℤ) : K)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one K _
      have hpow : 0 ≤ ‖b‖ ^ (2 * n) := by positivity
      have h3 : ‖a i‖ * ‖((coeffZ i n : ℤ) : K)‖ ≤ M * 1 :=
        mul_le_mul (hMi i) hc (norm_nonneg _) hM0
      calc ‖a i‖ * ‖((coeffZ i n : ℤ) : K)‖ * ‖b‖ ^ (2 * n)
          ≤ M * 1 * ‖b‖ ^ (2 * n) := mul_le_mul_of_nonneg_right h3 hpow
        _ = M * ‖b‖ ^ (2 * n) := by ring
    rw [norm_pow] at h1
    have hpn : 0 < ‖b‖ ^ n := pow_pos hbpos n
    have h2 : ‖b‖ ^ (2 * n) = ‖b‖ ^ n * ‖b‖ ^ n := by rw [two_mul, pow_add]
    rw [h2] at h1
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) hpn]
  have hlim : Tendsto (fun n : ℕ => M * ‖b‖ ^ n) atTop (𝓝 (M * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg b) hb1).const_mul M
  rw [mul_zero] at hlim
  exact absurd (ge_of_tendsto' hlim key) (by norm_num)

end OMA.MO270682

theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  exact OMA.MO270682.main'
