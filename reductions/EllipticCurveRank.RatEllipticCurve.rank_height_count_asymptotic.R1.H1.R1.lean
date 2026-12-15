import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1

-- Reduction EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R1.H1.R1 of step EllipticCurveRank.RatEllipticCurve.rank_height_count_asymptotic.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R1

open Filter EllipticCurveRank EllipticCurveRank.RatEllipticCurve

-- Cap the rank at the largest threshold in the question. Each parity
-- receives half the budget. Any fixed factor can be absorbed in delta.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
    ∀ S : Finset RatEllipticCurve, (∀ E ∈ S, E ∈ heightLE H) →
      (∑ E ∈ S, if E.rank % 2 = 0 then (H : ℝ) ^ (((min E.rank 20 : ℕ) : ℝ) / 24)
        else 0) ≤
        (H : ℝ) ^ ((21 : ℝ) / 24 + δ) / 2

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
    ∀ S : Finset RatEllipticCurve, (∀ E ∈ S, E ∈ heightLE H) →
      (∑ E ∈ S, if E.rank % 2 = 0 then (0 : ℝ)
        else (H : ℝ) ^ (((min E.rank 20 : ℕ) : ℝ) / 24)) ≤
        (H : ℝ) ^ ((21 : ℝ) / 24 + δ) / 2

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1.H1 := by
  classical
  intro he ho r _ hr ε hε
  filter_upwards [he ε hε, ho ε hε, eventually_ge_atTop 1] with H ev od hH
  have hbase : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0 : ℝ) < H := by linarith
  let T := {E ∈ heightLE H | r ≤ E.rank}
  change (T.ncard : ℝ) ≤ _
  by_cases ht : T.Finite
  · let S := ht.toFinset
    have mem : ∀ E ∈ S, E ∈ T := fun E h => ht.mem_toFinset.mp h
    have sub : ∀ E ∈ S, E ∈ heightLE H := fun E h => (mem E h).1
    have both := add_le_add (ev S sub) (od S sub)
    rw [← Finset.sum_add_distrib, add_halves] at both
    rw [Set.ncard_eq_toFinset_card T ht]
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((r : ℝ) / 24))
    rw [← Real.rpow_add hp, show ((21 : ℝ) - r) / 24 + ε + (r : ℝ) / 24 =
      21 / 24 + ε by ring]
    refine le_trans ?_ both
    change (S.card : ℝ) * _ ≤ _
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun E hE => ?_
    have hmin : r ≤ min E.rank 20 := le_min (mem E hE).2 hr
    have bound := Real.rpow_le_rpow_of_exponent_le hbase
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmin : (r : ℝ) ≤ (min E.rank 20 : ℕ))
        (by norm_num : (0 : ℝ) ≤ 24))
    by_cases h : E.rank % 2 = 0 <;> simpa [h] using bound
  · rw [Set.Infinite.ncard ht, Nat.cast_zero]
    exact Real.rpow_nonneg hp.le _

end OMA.R_EllipticCurveRank_RatEllipticCurve_rank_height_count_asymptotic_R1_H1_R1
