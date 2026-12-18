import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Exponential Grönwall Closure Lemma for Periodic 3D Navier–Stokes Enstrophy

Proves `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2`:
for continuous nonnegative `Z, K : ℝ → ℝ` on `[0, T)` with `∫₀ᵗ K ≤ M_K` and
`Z(t) ≤ Z₀ + ∫₀ᵗ K(s) Z(s) ds`, `Z(t)` is uniformly bounded on `[0, T)` by `E₁ = Z₀ * exp(M_K) ≥ 0`.
-/

/-
# Exponential Grönwall Closure Lemma for Continuous Nonnegative Functions on `[0, T)`

Proves the integral form of Grönwall's inequality for continuous nonnegative functions `Z, K` on
`[0, T)` with bounded cumulative stretching rate `∫₀ᵗ K(s) ds ≤ M_K`, yielding the uniform bound
`Z(t) ≤ Z₀ * exp M_K` for all `t ∈ [0, T)`.
-/

namespace NSGronwall

open Set MeasureTheory intervalIntegral Real

/-- Integral Grönwall inequality on `[0, T)`: if `Z, K` are continuous and nonnegative on `[0, T)`,
`∫₀ᵗ K(s) ds ≤ M_K`, and `Z(t) ≤ Z₀ + ∫₀ᵗ K(s) Z(s) ds` for all `t ∈ [0, T)`, then
`Z(t) ≤ Z₀ * exp M_K` for all `t ∈ [0, T)`. -/
theorem gronwall_integral_bound :
    ∀ T > (0 : ℝ), ∀ (Z K : ℝ → ℝ) (Z₀ M_K : ℝ),
      ContinuousOn Z (Ico 0 T) →
      ContinuousOn K (Ico 0 T) →
      (∀ t ∈ Ico 0 T, 0 ≤ Z t) →
      (∀ t ∈ Ico 0 T, 0 ≤ K t) →
      0 ≤ Z₀ →
      0 ≤ M_K →
      (∀ t ∈ Ico 0 T, (∫ s in (0 : ℝ)..t, K s) ≤ M_K) →
      (∀ t ∈ Ico 0 T, Z t ≤ Z₀ + ∫ s in (0 : ℝ)..t, K s * Z s) →
      ∃ E₁ : ℝ, 0 ≤ E₁ ∧ ∀ t ∈ Ico 0 T, Z t ≤ E₁ := by
  intro T hT Z K Z₀ M_K hZ_cont hK_cont _hZ_nn hK_nn hZ₀ _hMK hK_int hZ_ineq
  refine ⟨Z₀ * Real.exp M_K, mul_nonneg hZ₀ (Real.exp_pos M_K).le, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := ht.1
  have htT : t < T := ht.2
  have hsub : Icc 0 t ⊆ Ico 0 T := fun x hx => ⟨hx.1, hx.2.trans_lt htT⟩
  have hK_icc : ContinuousOn K (Icc 0 t) := hK_cont.mono hsub
  have hKZ_icc : ContinuousOn (fun s => K s * Z s) (Icc 0 t) := (hK_cont.mul hZ_cont).mono hsub
  let U : ℝ → ℝ := fun x => Z₀ + ∫ s in (0 : ℝ)..x, K s * Z s
  let Φ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, K s
  let g : ℝ → ℝ := fun x => U x * Real.exp (-Φ x)
  have hΦ_cont : ContinuousOn Φ (Icc 0 t) := by
    rw [← uIcc_of_le ht0]
    exact intervalIntegral.continuousOn_primitive_interval'
      (hK_icc.intervalIntegrable_of_Icc ht0) left_mem_uIcc
  have hU_cont : ContinuousOn U (Icc 0 t) := by
    refine continuousOn_const.add ?_
    rw [← uIcc_of_le ht0]
    exact intervalIntegral.continuousOn_primitive_interval'
      (hKZ_icc.intervalIntegrable_of_Icc ht0) left_mem_uIcc
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hU_cont.mul (Real.continuous_exp.comp_continuousOn hΦ_cont.neg)
  have hg_deriv : ∀ x ∈ Ioo 0 t, HasDerivAt g (K x * (Z x - U x) * Real.exp (-Φ x)) x := by
    intro x hx
    have hx_nhds : Icc 0 t ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have hK_at : ContinuousAt K x := hK_icc.continuousAt hx_nhds
    have hKZ_at : ContinuousAt (fun s => K s * Z s) x := hKZ_icc.continuousAt hx_nhds
    have hK_int_x : IntervalIntegrable K volume 0 x :=
      (hK_icc.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hKZ_int_x : IntervalIntegrable (fun s => K s * Z s) volume 0 x :=
      (hKZ_icc.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
    have hK_sm : StronglyMeasurableAtFilter K (nhds x) volume :=
      (hK_icc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hKZ_sm : StronglyMeasurableAtFilter (fun s => K s * Z s) (nhds x) volume :=
      (hKZ_icc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hΦ_d : HasDerivAt Φ (K x) x :=
      intervalIntegral.integral_hasDerivAt_right hK_int_x hK_sm hK_at
    have hU_d : HasDerivAt U (K x * Z x) x :=
      (intervalIntegral.integral_hasDerivAt_right hKZ_int_x hKZ_sm hKZ_at).const_add Z₀
    have hexp_d : HasDerivAt (fun y => Real.exp (-Φ y)) (Real.exp (-Φ x) * (-K x)) x :=
      (hΦ_d.neg).exp
    have hmul := hU_d.mul hexp_d
    have heq : (K x * Z x) * Real.exp (-Φ x) + U x * (Real.exp (-Φ x) * (-K x)) =
        K x * (Z x - U x) * Real.exp (-Φ x) := by ring
    rwa [heq] at hmul
  have hg_anti : AntitoneOn g (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hg_deriv x hx).deriv]
      have hx_ico : x ∈ Ico 0 T := hsub (Ioo_subset_Icc_self hx)
      have hKx : 0 ≤ K x := hK_nn x hx_ico
      have hZU : Z x - U x ≤ 0 := sub_nonpos.mpr (hZ_ineq x hx_ico)
      have hexp : 0 ≤ Real.exp (-Φ x) := (Real.exp_pos _).le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hKx hZU) hexp
  have hgt_le : g t ≤ g 0 := hg_anti (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = Z₀ := by simp [g, U, Φ]
  rw [hg0] at hgt_le
  have hUt_le : U t ≤ Z₀ * Real.exp (Φ t) := by
    have hpos : 0 < Real.exp (Φ t) := Real.exp_pos _
    calc U t = (U t * Real.exp (-Φ t)) * Real.exp (Φ t) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ Z₀ * Real.exp (Φ t) := mul_le_mul_of_nonneg_right hgt_le hpos.le
  calc Z t ≤ U t := hZ_ineq t ht
    _ ≤ Z₀ * Real.exp (Φ t) := hUt_le
    _ ≤ Z₀ * Real.exp M_K :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hK_int t ht)) hZ₀

end NSGronwall

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  NSGronwall.gronwall_integral_bound
