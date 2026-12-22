import OMAStatements.S_mo_200816
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

open OMA.S_mo_200816
open Metric MvPolynomial
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200816.main) := by
  intro statement
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := ℚ_[2]
  let E := Fin 2 → K
  let u : E →L[K] K := ContinuousLinearMap.proj 0
  let g : E → K := fun _ => 1
  let h : E → K := fun x => 1 - x 0
  let f : E → K := fun x => (h x)⁻¹
  have hu : ‖u‖ ≤ 1 := by
    apply u.opNorm_le_bound zero_le_one
    intro x
    change ‖x 0‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using (norm_le_pi_norm x (0 : Fin 2))
  have hur : (1 : ℝ≥0∞) ≤ 1 / ‖u‖ₑ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inr ENNReal.one_ne_top), one_mul]
    simpa only [← ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hu
  have hs : HasFPowerSeriesOnBall (fun y : K => (1 - y)⁻¹)
      (formalMultilinearSeries_geometric K K) (u (0 : E)) 1 := by
    simpa only [map_zero] using hasFPowerSeriesOnBall_inv_one_sub K K
  have hf : HasFPowerSeriesOnBall f ((formalMultilinearSeries_geometric K K).compContinuousLinearMap u)
      (0 : E) (ENNReal.ofReal 1) := by
    rw [show f = (fun y : K => (1 - y)⁻¹) ∘ u from rfl, ENNReal.ofReal_one]
    exact (hs.compContinuousLinearMap (u := u)).mono zero_lt_one hur
  have hg : HasFPowerSeriesOnBall g (constFormalMultilinearSeries K E (1 : K)) (0 : E) ⊤ :=
    hasFPowerSeriesOnBall_const
  have hh : HasFPowerSeriesOnBall h
      (constFormalMultilinearSeries K E (1 : K) - u.fpowerSeries 0) (0 : E) ⊤ :=
    hg.sub (u.hasFPowerSeriesOnBall 0)
  have hm : ∀ x ∈ ball (0 : E) 1, h x * f x = 1 := by
    intro x hx
    have hx' : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
    have hx0 : ‖x 0‖ < 1 := (norm_le_pi_norm x (0 : Fin 2)).trans_lt hx'
    have hn : h x ≠ 0 := by
      change 1 - x 0 ≠ 0
      intro he
      rw [← sub_eq_zero.mp he, norm_one] at hx0
      exact (lt_irrefl 1) hx0
    exact mul_inv_cancel₀ hn
  let P : MvPolynomial (Option (Fin 2)) K := (1 - X (some 0)) * X none - 1
  have hP : P ≠ 0 := by
    intro he
    have he' := congrArg (eval (fun _ : Option (Fin 2) => (0 : K))) he
    simpa [P] using he'
  have hp : ∀ x ∈ ball (0 : E) 1, eval (fun i => i.elim (f x) x) P = 0 := by
    intro x hx
    simpa [P, h, sub_eq_zero] using hm x hx
  have hfset := statement K 2 (0 : E) 1 zero_lt_one f _ hf ⟨P, hP, hp⟩
  let z (m : ℕ) : E := fun i => if i = 0 then 1 else (m : K)
  have hz0 (m : ℕ) : z m 0 = 1 := by simp [z]
  have hz1 (m : ℕ) : z m 1 = (m : K) := by simp [z]
  have hzinj : Function.Injective z := by
    intro a b hab
    have hab' : (a : K) = (b : K) := by simpa only [hz1] using congrFun hab (1 : Fin 2)
    exact Nat.cast_injective hab'
  have hzdist (m : ℕ) : dist (z m) 0 = 1 := by
    rw [dist_zero_right]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i
      · change ‖z m 0‖ ≤ 1
        simp [hz0]
      · change ‖z m 1‖ ≤ 1
        rw [hz1]
        simpa using (Padic.norm_int_le_one (p := 2) (m : ℤ))
    · simpa only [hz0, norm_one] using (norm_le_pi_norm (z m) (0 : Fin 2))
  have hzsubset : Set.range z ⊆ boundaryPoles f 0 1 := by
    rintro _ ⟨m, rfl⟩
    refine ⟨hzdist m, ⊤, g, h, ENNReal.ofReal_lt_top, ⟨_, hg⟩, ⟨_, hh⟩, ?_, hm, ?_, one_ne_zero⟩
    · exact ⟨0, mem_ball_self zero_lt_one, by simp [h]⟩
    · simp [h, hz0]
  exact ((Set.infinite_range_of_injective hzinj).mono hzsubset) hfset
