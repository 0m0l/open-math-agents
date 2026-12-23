import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! The exterior energy bound follows from the Parseval identity for the
lemniscate length and the universal length bound in degree nine. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
open Polynomial Complex Metric Set Finset
open scoped ENNReal

/-- Parseval identity for the lemniscate length (Zhang `exterior_length_parseval`). -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 9 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ ≤ 1) →
    ∀ g : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (g t)^k = 1) →
    ∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    Erdos114.lemniscateLength q = ∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * ‖iteratedDeriv k H 0 / ((Nat.factorial k) : ℂ)‖ ^ 2)

/-- Universal length bound in degree nine. -/
def H2 : Prop :=
  ∀ Q : ℂ[X], Q.Monic → Q.natDegree = 9 →
    Erdos114.lemniscateLength Q ≤ ENNReal.ofReal
      (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (9 : ℝ))) /
        Real.Gamma ((1 - 1 / (9 : ℝ)) / 2) ^ 2)

private lemma sq_summable_of_parseval (u : ℕ → ℂ) (L : ℝ≥0∞)
    (hL : L ≠ ⊤)
    (he : L = ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) :
    Summable (fun k => ‖u k‖ ^ 2) ∧
      2 * Real.pi * (∑' k : ℕ, ‖u k‖ ^ 2) = L.toReal := by
  have hsum : (∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) ≠ ⊤ := by
    rw [← he]
    exact hL
  have hreal (k : ℕ) : (ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)).toReal =
      2 * Real.pi * ‖u k‖ ^ 2 := ENNReal.toReal_ofReal (by positivity)
  have hs : Summable (fun k : ℕ => 2 * Real.pi * ‖u k‖ ^ 2) := by
    have H := ENNReal.summable_toReal hsum
    simpa only [hreal] using H
  have hs' : Summable (fun k : ℕ => ‖u k‖ ^ 2) := by
    have H := hs.div_const (2 * Real.pi)
    have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    refine H.congr (fun k => ?_)
    field_simp
  have hr := ENNReal.tsum_toReal_eq (f := fun k : ℕ => ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2))
    (fun _ => ENNReal.ofReal_ne_top)
  rw [← he] at hr
  simp only [hreal] at hr
  rw [tsum_mul_left] at hr
  exact ⟨hs', hr.symm⟩

theorem main : H1 → H2 →
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hpar hU q hq hd hcv g H hg0 hga hg hH0 hH1 hHa hH
  obtain ⟨U, hUd⟩ : ∃ U : ℝ, U = 2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (9 : ℝ))) /
      Real.Gamma ((1 - 1 / (9 : ℝ)) / 2) ^ 2 := ⟨_, rfl⟩
  rw [← hUd]
  let u : ℕ → ℂ := fun j => iteratedDeriv j H 0 / ((Nat.factorial j) : ℂ)
  have hparseval : Erdos114.lemniscateLength q =
      ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2) :=
    hpar q hq hd hcv g hg0 hga hg H hHa hH
  have hL : Erdos114.lemniscateLength q ≤ ENNReal.ofReal U := by
    rw [hUd]; exact hU q hq hd
  have hfin : Erdos114.lemniscateLength q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL
  obtain ⟨hs, he⟩ := sq_summable_of_parseval u _ hfin hparseval
  have hu0 : u 0 = 1 := by simp [u, hH0]
  have hu1 : u 1 = 0 := by simp [u, iteratedDeriv_one, hH1]
  have hsplit := hs.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hu0, hu1, norm_one, norm_zero,
    one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, add_zero] at hsplit
  have htail : Summable (fun j : ℕ => ‖u (j+2)‖^2) := (summable_nat_add_iff 2).mpr hs
  have htail0 : 0 ≤ ∑' j : ℕ, ‖u (j+2)‖^2 := tsum_nonneg (fun j => sq_nonneg _)
  have Hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rw [ENNReal.toReal_ofReal'] at Hbound
  have hpi := Real.two_pi_pos
  have hUpos : 0 ≤ U := by
    by_contra! hneg
    rw [max_eq_right hneg.le] at Hbound
    nlinarith only [he, Hbound, hsplit, htail0, hpi]
  rw [max_eq_left hUpos] at Hbound
  have htotal : (∑' j : ℕ, ‖u j‖ ^ 2) ≤ U / (2 * Real.pi) := by
    rw [le_div_iff₀ hpi]
    nlinarith only [he, Hbound]
  have h8 : ∑ j ∈ Finset.range 8, ‖u (j+2)‖^2 ≤ ∑' j : ℕ, ‖u (j+2)‖^2 :=
    htail.sum_le_tsum (Finset.range 8) (fun j _ => sq_nonneg _)
  change ∑ j ∈ Finset.range 8, ‖u (j+2)‖^2 ≤ U / (2 * Real.pi) - 1
  linarith only [h8, htotal, hsplit]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
