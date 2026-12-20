import OMAStatements.S_mo_132523
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.P_mo_132523
open MeasureTheory

theorem poincare (U V : ℝ → ℝ) (h0 : U 0 = 0) (hd : ∀ x, HasDerivAt U (V x) x)
    (hV : Continuous V) : ∫ x in (0:ℝ)..1, U x ^ 2 ≤ 4 * ∫ x in (0:ℝ)..1, V x ^ 2 := by
  have hU : Continuous U := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  set g : ℝ → ℝ := fun x => U x ^ 2 / 2 + 2 * V x ^ 2 with hg
  have gc : Continuous g := by fun_prop
  have hpt : ∀ x ∈ Set.Icc (0:ℝ) 1, U x ^ 2 ≤ ∫ t in (0:ℝ)..1, g t := by
    intro x hx
    have hfd : ∀ t ∈ Set.uIcc (0:ℝ) x, HasDerivAt (fun t => U t ^ 2) (2 * U t * V t) t := by
      intro t _
      exact (HasDerivAt.fun_pow (hd t) 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hfd
      ((by fun_prop : Continuous fun t => 2 * U t * V t).intervalIntegrable 0 x)
    simp only [h0] at hint
    have h1 : ∫ t in (0:ℝ)..x, 2 * U t * V t ≤ ∫ t in (0:ℝ)..x, g t :=
      intervalIntegral.integral_mono_on hx.1
        ((by fun_prop : Continuous fun t => 2 * U t * V t).intervalIntegrable 0 x)
        (gc.intervalIntegrable 0 x) (fun t _ => by
          simp only [hg]; nlinarith [sq_nonneg (U t - 2 * V t)])
    have h2 : ∫ t in (0:ℝ)..x, g t ≤ ∫ t in (0:ℝ)..1, g t :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun t => by simp only [hg]; positivity)
        (gc.intervalIntegrable 0 1)
    linarith
  have h3 : ∫ x in (0:ℝ)..1, U x ^ 2 ≤ ∫ x in (0:ℝ)..1, (∫ t in (0:ℝ)..1, g t) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t => U t ^ 2).intervalIntegrable 0 1)
      intervalIntegrable_const hpt
  have h4 : ∫ t in (0:ℝ)..1, g t =
      (∫ x in (0:ℝ)..1, U x ^ 2) / 2 + 2 * ∫ x in (0:ℝ)..1, V x ^ 2 := by
    simp only [hg]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul]
    · exact ((by fun_prop : Continuous fun t => U t ^ 2 / 2)).intervalIntegrable 0 1
    · exact ((by fun_prop : Continuous fun t => 2 * V t ^ 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_const, h4] at h3
  simp only [sub_zero, one_smul] at h3
  linarith

end OMA.P_mo_132523

open OMA.S_mo_132523 OMA.P_mo_132523 MeasureTheory in
/-- One-dimensional Poincaré in x (via u² = ∫ 2uv and 2uv ≤ u²/2 + 2v²) gives mass ≤ 4·energy row by row, so every Rayleigh quotient is at least 1/4. -/
theorem OMA.solution : type_of% @OMA.S_mo_132523.main := by
  intro T _ u v w hb hv hw hc hi
  have key : ∀ i, (1/4 : ℝ) ≤ (∫ y in (0:ℝ)..1, energy (v i) (w i) y) /
      (∫ y in (0:ℝ)..1, mass (u i) y) := by
    intro i
    obtain ⟨hm, he, hpos⟩ := hi i
    have hrow : ∀ y ∈ Set.Icc (0:ℝ) 1, mass (u i) y ≤ 4 * energy (v i) (w i) y := by
      intro y _
      have hp := poincare (fun x => u i x y) (fun x => v i x y) (hb i y).1 (fun x => hv i x y)
        (hc i y).1
      have : ∫ x in (0:ℝ)..1, (v i x y) ^ 2 ≤ energy (v i) (w i) y :=
        intervalIntegral.integral_mono_on zero_le_one
          (((hc i y).1.pow 2).intervalIntegrable 0 1)
          ((((hc i y).1.pow 2).add ((hc i y).2.pow 2)).intervalIntegrable 0 1)
          (fun x _ => by nlinarith [sq_nonneg (w i x y)])
      unfold mass
      linarith
    have hM := intervalIntegral.integral_mono_on zero_le_one hm (he.const_mul 4) hrow
    rw [intervalIntegral.integral_const_mul] at hM
    rw [le_div_iff₀ hpos]
    linarith
  have hne : (Set.range (fun i => (∫ y in (0:ℝ)..1, energy (v i) (w i) y) /
      (∫ y in (0:ℝ)..1, mass (u i) y))).Nonempty := Set.range_nonempty _
  have := le_csInf hne (by rintro _ ⟨i, rfl⟩; exact key i)
  linarith
