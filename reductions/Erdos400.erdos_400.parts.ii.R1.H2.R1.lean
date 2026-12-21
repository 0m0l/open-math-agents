import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

-- Credit: @samuelmichelich
/-! Separate convergence of the normalized mean from concentration around that mean. -/

namespace Erdos400MomentBridge

open Filter Finset
open scoped Topology Classical

noncomputable section

private theorem concentrates_of_mean_and_variance (g center : ℕ → ℝ) (c : ℝ)
    (hcenter : Tendsto center atTop (𝓝 c))
    (hvariance : Tendsto (fun x : ℕ =>
      (∑ n ∈ Icc 2 x, (g n / Real.log (n : ℝ) - center x) ^ 2) / (x : ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun x : ℕ =>
      (((Icc 1 x).filter (fun n =>
        |g n - c * Real.log (n : ℝ)| ≤ ε * Real.log (n : ℝ))).card : ℝ) / (x : ℝ))
      atTop (𝓝 1) := by
  let d := ε / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdq : 0 < d ^ 2 := by positivity
  let u (n : ℕ) := g n / Real.log (n : ℝ)
  let variance (x : ℕ) := (∑ n ∈ Icc 2 x, (u n - center x) ^ 2) / (x : ℝ)
  have hv : Tendsto variance atTop (𝓝 0) := hvariance
  have hclose : ∀ᶠ x in atTop, |center x - c| < d := by
    filter_upwards [Metric.tendsto_nhds.mp hcenter d hd] with x hx
    rwa [Real.dist_eq] at hx
  have hinv : Tendsto (fun x : ℕ => (x : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlowlim : Tendsto (fun x : ℕ => (1 - (x : ℝ)⁻¹) - variance x / d ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hinv).sub (hv.div_const (d ^ 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowlim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hclose] with x hx hcx
    have hxp : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    let s := Icc 2 x
    let pred (n : ℕ) := |u n - center x| ≤ d
    let good := s.filter pred
    let bad := s.filter (fun n => ¬ pred n)
    let target := (Icc 1 x).filter (fun n =>
      |g n - c * Real.log (n : ℝ)| ≤ ε * Real.log (n : ℝ))
    have hgood : good ⊆ target := by
      intro n hn
      obtain ⟨hns, hpred⟩ := mem_filter.mp hn
      obtain ⟨hn₂, hnx⟩ := mem_Icc.mp hns
      have hnℝ : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnℝ
      have hun : |u n - c| ≤ ε := by
        calc
          |u n - c| = |(u n - center x) + (center x - c)| := by congr 1; ring
          _ ≤ |u n - center x| + |center x - c| := abs_add_le _ _
          _ ≤ ε := by dsimp only [pred] at hpred; dsimp [d] at hcx hpred; linarith
      have heq : u n - c = (g n - c * Real.log (n : ℝ)) / Real.log (n : ℝ) := by
        dsimp [u]
        field_simp
      rw [heq, abs_div, abs_of_pos hlog, div_le_iff₀ hlog] at hun
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hnx⟩, hun⟩
    have hsq : ((bad.card : ℕ) : ℝ) * d ^ 2 ≤ ∑ n ∈ s, (u n - center x) ^ 2 := by
      calc
        _ = ∑ _n ∈ bad, d ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ n ∈ bad, (u n - center x) ^ 2 := by
          apply sum_le_sum
          intro n hn
          have hlt : d < |u n - center x| := lt_of_not_ge (mem_filter.mp hn).2
          have h := pow_le_pow_left₀ hd.le hlt.le 2
          simpa only [sq_abs] using h
        _ ≤ ∑ n ∈ s, (u n - center x) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have hbad : (bad.card : ℝ) / (x : ℝ) ≤ variance x / d ^ 2 := by
      have h := div_le_div_of_nonneg_right ((le_div_iff₀ hdq).mpr hsq) hxp.le
      simpa only [variance, s, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
    have hcards : (good.card : ℝ) + (bad.card : ℝ) = s.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := s) pred
    have hs : (s.card : ℝ) / (x : ℝ) = 1 - (x : ℝ)⁻¹ := by
      change ((Icc 2 x).card : ℝ) / (x : ℝ) = _
      have hcard : (Icc 2 x).card = x - 1 := by rw [Nat.card_Icc]; omega
      rw [hcard, Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self hxp.ne', one_div]
    have htgt : (good.card : ℝ) / (x : ℝ) ≤ (target.card : ℝ) / (x : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hgood) hxp.le
    rw [← hs, ← hcards, add_div]
    exact (sub_le_iff_le_add.mpr (by linarith [hbad, htgt]))
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
    have hxp : 0 < (x : ℝ) := by exact_mod_cast hx
    apply (div_le_iff₀ hxp).mpr
    rw [one_mul]
    exact_mod_cast (card_filter_le (s := Icc 1 x) _).trans (by simp)

end

end Erdos400MomentBridge


namespace OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1

open Filter Finset
open scoped Topology Classical

/-- The empirical mean of the logarithmically normalized excess converges. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k →
  ∃ c : ℝ, Tendsto (fun x : ℕ =>
    (∑ n ∈ Icc 2 x, (Erdos400.g k n : ℝ) / Real.log (n : ℝ)) / (x : ℝ)) atTop (𝓝 c)

/-- The empirical mean-square deviation from the moving empirical mean tends to zero. -/
def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
  let mean (x : ℕ) :=
    (∑ n ∈ Icc 2 x, (Erdos400.g k n : ℝ) / Real.log (n : ℝ)) / (x : ℝ)
  Tendsto (fun x : ℕ =>
    (∑ n ∈ Icc 2 x, ((Erdos400.g k n : ℝ) / Real.log (n : ℝ) - mean x) ^ 2) /
      (x : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos400_erdos_400_parts_ii_R1.H2 := by
  intro hmean hvariance k hk
  obtain ⟨c, hc⟩ := hmean k hk
  refine ⟨c, fun ε hε => ?_⟩
  exact Erdos400MomentBridge.concentrates_of_mean_and_variance
    (fun n => (Erdos400.g k n : ℝ)) _ c hc (hvariance k hk) ε hε

end OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1
