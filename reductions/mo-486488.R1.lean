import OMAStatements.S_mo_486488
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Arithmetic reduction and unconditional mean-square estimate for noncongruence cusp forms

Source: https://mathoverflow.net/questions/486488
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra

The mean-square conclusion follows from Parseval at height 1/N and Mathlib's uniform
Petersson estimate for arithmetic groups. The reduction leaves two pointwise subproblems:
arithmetic descent of the cusp space, and coefficient growth restricted to forms defined
over a number field. The field can depend on the form. The arithmetic basis result in
weights at least two is discussed by Li, Long and Yang, “On Atkin–Swinnerton-Dyer
congruence relations”, section 3. No arithmetic basis result is assumed in the
unconditional mean-square argument.
-/

open UpperHalfPlane Real MeasureTheory Matrix Filter Asymptotics
open scoped MatrixGroups UpperHalfPlane BigOperators Interval Asymptotics

namespace OMA.R_mo_486488_R1

open OMA.S_mo_486488 (fourierCoeffAtInfty)

/-- Forms with number-field coefficients span the cusp space over the complex numbers. -/
def H1 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex], ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ →
    ∀ k : ℤ, Submodule.span ℂ ({g : CuspForm (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) k |
      ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
        ∀ n : ℕ, fourierCoeffAtInfty Γ k g n ∈ K}) = ⊤

/-- The pointwise estimate on cusp forms whose coefficients lie in one number field. -/
def H2 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex], ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ →
    ∀ (k : ℤ) (f : CuspForm (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) k),
      (∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
        ∀ n : ℕ, fourierCoeffAtInfty Γ k f n ∈ K) → ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => ‖fourierCoeffAtInfty Γ k f n‖) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε))

theorem pointwise_of_span (h₁ : H1) (h₂ : H2) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (hΓ : ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ) (k : ℤ)
    (f : CuspForm (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) k) :
    ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => ‖fourierCoeffAtInfty Γ k f n‖) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε)) := by
  let G := (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ))
  let b (ε : ℝ) (n : ℕ) := (n : ℝ) ^ (((k : ℝ) - 1) / 2 + ε)
  have hp : 0 < G.strictWidthInfty := G.strictWidthInfty_pos
  have hm : G.strictWidthInfty ∈ G.strictPeriods := G.strictWidthInfty_mem_strictPeriods
  have hf : f ∈ Submodule.span ℂ ({g : CuspForm (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) k |
      ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
        ∀ n : ℕ, fourierCoeffAtInfty Γ k g n ∈ K}) := by
    rw [h₁ Γ hΓ k]
    exact Submodule.mem_top
  intro ε hε
  apply Asymptotics.IsBigO.norm_left
  refine Submodule.span_induction
    (p := fun x _ => (fun n : ℕ => fourierCoeffAtInfty Γ k x n) =O[atTop] b ε)
    ?_ ?_ ?_ ?_ hf
  · intro x hx
    exact (h₂ Γ hΓ k x hx ε hε).of_norm_left
  · refine (Asymptotics.isBigO_zero (E' := ℂ) (b ε) atTop).congr_left ?_
    intro n
    simp [fourierCoeffAtInfty, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
  · intro x z _ _ hx hz
    refine (hx.add hz).congr_left ?_
    intro n
    change (UpperHalfPlane.qExpansion G.strictWidthInfty x).coeff n +
        (UpperHalfPlane.qExpansion G.strictWidthInfty z).coeff n =
      (UpperHalfPlane.qExpansion G.strictWidthInfty (⇑x + ⇑z)).coeff n
    rw [ModularForm.qExpansion_add hp hm x z, map_add]
  · intro c x _ hx
    refine (hx.const_mul_left c).congr_left ?_
    intro n
    change c * (UpperHalfPlane.qExpansion G.strictWidthInfty x).coeff n =
      (UpperHalfPlane.qExpansion G.strictWidthInfty (c • ⇑x)).coeff n
    rw [ModularForm.qExpansion_smul hp hm c x, PowerSeries.coeff_smul, smul_eq_mul]



@[simp] theorem atHeight_im {y : ℝ} (hy : 0 < y) (x : ℝ) : (⟨(x : ℂ) + y * Complex.I, by simpa using hy⟩ : ℍ).im = y := by
  simp [UpperHalfPlane.im]

private theorem fourierKernel {h : ℝ} (hh : 0 < h) (y x : ℝ) (n : ℕ) :
    fourier (-(n : ℤ)) (x : AddCircle h) =
      (Real.exp (-2 * Real.pi * n * y / h) : ℂ) *
        (1 / Function.Periodic.qParam h ((x : ℂ) + y * Complex.I) ^ n) := by
  rw [fourier_coe_apply, Function.Periodic.qParam, ← Complex.exp_nat_mul, one_div,
    ← Complex.exp_neg, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  have hne : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp [hne]
  ring_nf; simp [Complex.I_sq]

/-- The ordinary Fourier coefficient of a cusp form on a horizontal line. -/
theorem horizontal_fourierCoeff {k : ℤ} {G : Subgroup (GL (Fin 2) ℝ)}
    (f : CuspForm G k) {h y : ℝ} (hh : 0 < h) (hp : h ∈ G.strictPeriods)
    (hy : 0 < y) (n : ℕ) :
    fourierCoeffOn hh (fun x => f (⟨(x : ℂ) + y * Complex.I, by simpa using hy⟩ : ℍ)) (n : ℤ) =
      (Real.exp (-2 * Real.pi * n * y / h) : ℂ) * (qExpansion h f).coeff n := by
  let d : ℂ := Real.exp (-2 * Real.pi * n * y / h)
  let F : ℝ → ℂ := fun x => f (⟨(x : ℂ) + y * Complex.I, by simpa using hy⟩ : ℍ)
  let Q : ℝ → ℂ := fun x => 1 / Function.Periodic.qParam h ((x : ℂ) + y * Complex.I) ^ n
  rw [fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, ModularFormClass.qExpansion_coeff_eq_intervalIntegral f hh hp n hy]
  change (1 / (h : ℂ)) * (∫ x in (0 : ℝ)..h,
      fourier (-(n : ℤ)) (x : AddCircle h) * F x) =
    d * ((1 / (h : ℂ)) * ∫ x in (0 : ℝ)..h, Q x * F x)
  have hker (x : ℝ) : fourier (-(n : ℤ)) (x : AddCircle h) * F x = d * (Q x * F x) := by
    rw [fourierKernel hh y x n]
    change (d * Q x) * F x = d * (Q x * F x)
    ring
  simp_rw [hker, intervalIntegral.integral_const_mul]
  ring

/-- Parseval bounds the exponentially damped sum over every finite selection of q-coefficients. -/
theorem damped_mean_square {k : ℤ} {G : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic]
    (f : CuspForm G k) :
    ∃ C : ℝ, ∀ {h y : ℝ}, 0 < h → h ∈ G.strictPeriods → 0 < y → ∀ S : Finset ℕ,
      (∑ n ∈ S, (Real.exp (-2 * Real.pi * n * y / h) * ‖(qExpansion h f).coeff n‖)^2)
        ≤ C / y ^ k := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left k G f f
  refine ⟨C, ?_⟩
  intro h y hh hp hy S
  let F : ℝ → ℂ := fun x => f (⟨(x : ℂ) + y * Complex.I, by simpa using hy⟩ : ℍ)
  have hc : Continuous F := by
    apply (ModularFormClass.continuous f).comp
    fun_prop
  have hyk : 0 < y ^ k := zpow_pos hy _
  have hbound (x : ℝ) : ‖F x‖ ^ 2 ≤ C / y ^ k := by
    apply (le_div_iff₀ hyk).2
    simpa only [UpperHalfPlane.petersson, norm_mul, Complex.norm_conj, norm_zpow,
      Complex.norm_real, Real.norm_of_nonneg (⟨(x : ℂ) + y * Complex.I, by simpa using hy⟩ : ℍ).im_pos.le, atHeight_im hy x, Real.norm_of_nonneg hy.le, sq, F]
      using hC (⟨(x : ℂ) + y * Complex.I, by simpa using hy⟩ : ℍ)
  have hL2 : MemLp F 2 (volume.restrict (Set.Ioc 0 h)) := by
    apply MemLp.of_bound hc.aestronglyMeasurable (1 + |C / y ^ k|)
    apply Filter.Eventually.of_forall
    intro x
    nlinarith [hbound x, le_abs_self (C / y ^ k), sq_nonneg (‖F x‖ - 1/2)]
  have hsum := sum_le_hasSum (S.map (Nat.castEmbedding (R := ℤ)))
    (fun i _ => sq_nonneg ‖fourierCoeffOn hh F i‖) (hasSum_sq_fourierCoeffOn hh hL2)
  have hnorm (n : ℕ) : ‖fourierCoeffOn hh F (n : ℤ)‖ =
      Real.exp (-2 * Real.pi * n * y / h) * ‖(qExpansion h f).coeff n‖ := by
    rw [show fourierCoeffOn hh F (n : ℤ) = _ from horizontal_fourierCoeff f hh hp hy n,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Finset.sum_map, Nat.castEmbedding_apply, hnorm, sub_zero, smul_eq_mul] at hsum
  apply hsum.trans
  have hi := intervalIntegral.integral_mono (μ := (volume : Measure ℝ)) hh.le
    ((hc.norm.pow 2).intervalIntegrable 0 h)
    (intervalIntegrable_const (c := C / y ^ k)) hbound
  calc
    h⁻¹ * ∫ x in (0 : ℝ)..h, ‖F x‖ ^ 2 ≤ h⁻¹ * ∫ _ in (0 : ℝ)..h, C / y ^ k :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hh.le)
    _ = C / y ^ k := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hh.ne', one_mul]

/-- At height `1/N` the damping of the first `N` positive frequencies is bounded
below by a constant depending only on the cusp width. -/
theorem qExpansion_mean_square {k : ℤ} {G : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic]
    (f : CuspForm G k) {h : ℝ} (hh : 0 < h) (hp : h ∈ G.strictPeriods) :
    ∃ A : ℝ, ∀ N : ℕ, 0 < N →
      (∑ n ∈ Finset.range (N + 1), ‖(qExpansion h f).coeff n‖ ^ 2) ≤ A * (N : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := damped_mean_square f
  let d := Real.exp (-2 * Real.pi / h)
  have hd : 0 < d := Real.exp_pos _
  refine ⟨C / d^2, ?_⟩
  intro N hN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hAt := hC hh hp (inv_pos.mpr hNr) (Finset.range (N + 1))
  rw [_root_.inv_zpow, div_inv_eq_mul] at hAt
  have hw (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
      d ≤ Real.exp (-2 * Real.pi * n * (N : ℝ)⁻¹ / h) := by
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hnNr : (n : ℝ) ≤ N := by exact_mod_cast hnN
    apply Real.exp_le_exp.mpr
    calc
      -2 * Real.pi / h = -2 * Real.pi * (N : ℝ) * (N : ℝ)⁻¹ / h := by
        rw [mul_assoc (-2 * Real.pi), mul_inv_cancel₀ hNr.ne', mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hnNr (show -2 * Real.pi ≤ 0 by linarith [Real.pi_pos]))
          (inv_nonneg.mpr hNr.le)) hh.le
  have hD : d^2 * (∑ n ∈ Finset.range (N + 1), ‖(qExpansion h f).coeff n‖ ^ 2)
      ≤ C * (N : ℝ)^k := by
    apply le_trans _ hAt
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hd.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hw n hn) (norm_nonneg _)) 2
  calc
    _ ≤ (C * (N : ℝ)^k) / d^2 := (le_div_iff₀ (sq_pos_of_pos hd)).2 (by
      rw [mul_comm]
      exact hD)
    _ = _ := by ring

/-- The averaged bound in the statement, expressed in asymptotic notation. -/
theorem mean_square_qExpansion {k : ℤ} {G : Subgroup (GL (Fin 2) ℝ)} [G.IsArithmetic]
    (f : CuspForm G k) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ‖(qExpansion G.strictWidthInfty f).coeff n‖ ^ 2)
      =O[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ (k : ℝ)) := by
  obtain ⟨A, hA⟩ := qExpansion_mean_square f G.strictWidthInfty_pos G.strictWidthInfty_mem_strictPeriods
  refine Asymptotics.IsBigO.of_bound A ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  have hnormN : 0 ≤ (N : ℝ) ^ (k : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _), Real.norm_of_nonneg hnormN,
    Real.rpow_intCast]
  apply le_trans _ (hA N hN)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simpa using Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2
  · intro i _ _
    exact sq_nonneg _


theorem main : H1 → H2 → type_of% @OMA.S_mo_486488.main := by
  intro h₁ h₂ Γ hΓidx hΓ k f
  exact ⟨pointwise_of_span h₁ h₂ Γ hΓ k f, mean_square_qExpansion f⟩

end OMA.R_mo_486488_R1
