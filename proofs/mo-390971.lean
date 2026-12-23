import OMAStatements.S_mo_390971

/-!
# An irrational rotation with arbitrarily large zero-exponent parameters

MathOverflow 390971, https://mathoverflow.net/questions/390971
Credit: @bdilouya

The project notes of 3, 6 and 8 December 2026 record the conjugacy, identify
the critical almost Mathieu gap question and suggest failure of positivity.
See also PR 252593 for the conditional positive reduction. Related mosaic
model calculations appear in arXiv:2004.11155 and arXiv:2208.02762.
We prove the existence of a fixed irrational frequency with zero exponent at
unbounded couplings. We use the joint continuity theorem of Bourgain and
Jitomirskaya through the Atlas formalization credited below.

Read from the end. Negative combines the following arguments.
* Stability, HyperTrap and Slope turn a rational gap into a local line with
  integer slope and intercept. Uniform comparison bounds slopes in a gap.
* Bands, Labels and Partition use continuity of the averaged angular displacement
  and a countable closed partition argument. An exceptional rational switch at
  energy -2 would also occur near 1/4 by cyclotomic conjugacy, which is impossible.
* Thus at a fixed irrational angle there are energies approaching -2 from above
  in the closure of rational bands. In each band all period traces have magnitude
  at most 6, hence exponent at most log(7)/q. Continuity gives zero in the limit.
* Conjugacy recovers the given operator norm and the original parameters.

The Atlas adaptation is under Apache 2.0 as in the repository LICENSE.
-/

-- Continuity
section
/-
This file adapts the proof of Bourgain and Jitomirskaya's joint continuity theorem from
https://github.com/ChironTheCentaur/atlas-lean/tree/0585993b1da1cc6f5c6df7b5bd95e3ea65b1b831
under the Apache License 2.0. See LICENSE alongside this source.
The original files live in MathlibExt/Analysis/InnerProductSpace and start with AlmostMathieu.
They include the base file and the Aubry, CocycleTrace, CocycleSymplectic, Lyapunov,
Avalanche, LDT and LyapunovCont files. This adaptation combines those files,
omits unused sections, proves nonnegativity directly and adjusts the proof for
Lean and Mathlib 4.33.1. The original copyright and license notice follows.
-/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
private theorem atlas_multiset_product_norm (s : Multiset ℂ) : ‖s.prod‖ = (s.map (fun x => ‖x‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]
namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
noncomputable def almostMathieuPotential (α V θ:ℝ) (n:ℤ) : ℝ :=
  2*V * Real.cos (2*Real.pi * (θ + (n:ℝ) * α))
theorem abs_almostMathieuPotential_le (α V θ:ℝ) (n:ℤ) :
    |almostMathieuPotential α V θ n| ≤ 2 * |V| := by
  rw [almostMathieuPotential, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    2 * |V| * |Real.cos (2*Real.pi * (θ + (n:ℝ) * α))|
        ≤ 2 * |V| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ = 2 * |V| := mul_one _
section TransferMatrix
noncomputable def almostMathieuTransferMatrix (α V θ E:ℝ) (n:ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![E - almostMathieuPotential α V θ n, -1], ![1, 0]]
theorem det_almostMathieuTransferMatrix (α V θ E:ℝ) (n:ℤ) :
    (almostMathieuTransferMatrix α V θ E n).det = 1 := by
  simp [almostMathieuTransferMatrix, Matrix.det_fin_two]
end TransferMatrix
end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open Complex MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius
section Cocycle
noncomputable def almostMathieuCocycle (α V θ E:ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => almostMathieuTransferMatrix α V θ E n * almostMathieuCocycle α V θ E n
@[simp]
theorem almostMathieuCocycle_zero (α V θ E:ℝ) :
    almostMathieuCocycle α V θ E 0 = 1 := rfl
theorem almostMathieuCocycle_succ (α V θ E:ℝ) (n:ℕ) :
    almostMathieuCocycle α V θ E (n + 1) =
      almostMathieuTransferMatrix α V θ E n * almostMathieuCocycle α V θ E n := rfl
theorem almostMathieuTransferMatrix_add_int (α V θ E:ℝ) (n k:ℤ) :
    almostMathieuTransferMatrix α V θ E (n + k) =
      almostMathieuTransferMatrix α V (θ + k * α) E n := by
  have h : θ + ((n + k:ℤ):ℝ) * α = θ + k * α + (n:ℝ) * α := by push_cast; ring
  simp only [almostMathieuTransferMatrix, almostMathieuPotential, h]
theorem almostMathieuTransferMatrix_add_one (α V θ E:ℝ) (n:ℤ) :
    almostMathieuTransferMatrix α V (θ + 1) E n =
      almostMathieuTransferMatrix α V θ E n := by
  have h : Real.cos (2*Real.pi * (θ + 1 + (n:ℝ) * α)) =
      Real.cos (2*Real.pi * (θ + (n:ℝ) * α)) := by
    rw [show 2*Real.pi * (θ + 1 + (n:ℝ) * α) = 2*Real.pi * (θ + (n:ℝ) * α) + 2*Real.pi
      by ring, Real.cos_add_two_pi]
  simp only [almostMathieuTransferMatrix, almostMathieuPotential, h]
theorem almostMathieuCocycle_add (α V θ E:ℝ) (m n:ℕ) :
    almostMathieuCocycle α V θ E (m + n) =
      almostMathieuCocycle α V (θ + m * α) E n * almostMathieuCocycle α V θ E m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, almostMathieuCocycle_succ, ih, almostMathieuCocycle_succ, ← mul_assoc]
    congr 2
    have := almostMathieuTransferMatrix_add_int α V θ E (n:ℤ) (m:ℤ)
    push_cast at this ⊢
    rw [add_comm (m:ℤ) (n:ℤ)]
    exact this
theorem det_almostMathieuCocycle (α V θ E:ℝ) (n:ℕ) :
    (almostMathieuCocycle α V θ E n).det = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [almostMathieuCocycle_succ, Matrix.det_mul, ih,
      det_almostMathieuTransferMatrix, one_mul]
theorem almostMathieuCocycle_add_one (α V θ E:ℝ) (n:ℕ) :
    almostMathieuCocycle α V (θ + 1) E n = almostMathieuCocycle α V θ E n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [almostMathieuCocycle_succ, almostMathieuCocycle_succ, ih,
      almostMathieuTransferMatrix_add_one]
theorem continuous_almostMathieuTransferMatrix_apply (α V E:ℝ) (n:ℤ)
    (i j : Fin 2) :
    Continuous fun θ => almostMathieuTransferMatrix α V θ E n i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [almostMathieuTransferMatrix, almostMathieuPotential, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> fun_prop
theorem continuous_almostMathieuCocycle_apply (α V E:ℝ) (n:ℕ) (i j : Fin 2) :
    Continuous fun θ => almostMathieuCocycle α V θ E n i j := by
  induction n generalizing i j with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [almostMathieuCocycle_succ, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((continuous_almostMathieuTransferMatrix_apply α V E n i 0).mul (ih 0 j)).add
      ((continuous_almostMathieuTransferMatrix_apply α V E n i 1).mul (ih 1 j))
theorem continuous_almostMathieuCocycle (α V E:ℝ) (n:ℕ) :
    Continuous fun θ => almostMathieuCocycle α V θ E n :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_almostMathieuCocycle_apply α V E n i j
end Cocycle
section FrobeniusNorm
theorem one_le_norm_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1) : 1 ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def]
  apply Real.one_le_rpow _ (by norm_num)
  rw [Matrix.det_fin_two] at h
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
theorem one_le_norm_almostMathieuCocycle (α V θ E:ℝ) (n:ℕ) :
    1 ≤ ‖almostMathieuCocycle α V θ E n‖ :=
  one_le_norm_of_det_eq_one (det_almostMathieuCocycle α V θ E n)
theorem log_norm_almostMathieuCocycle_nonneg (α V θ E:ℝ) (n:ℕ) :
    0 ≤ Real.log ‖almostMathieuCocycle α V θ E n‖ :=
  Real.log_nonneg (one_le_norm_almostMathieuCocycle α V θ E n)
theorem continuous_log_norm_almostMathieuCocycle (α V E:ℝ) (n:ℕ) :
    Continuous fun θ => Real.log ‖almostMathieuCocycle α V θ E n‖ :=
  ((continuous_almostMathieuCocycle α V E n).norm).log fun θ =>
    (zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle α V θ E n)).ne'
end FrobeniusNorm
section Lyapunov
noncomputable def lyapunovSum (α V E:ℝ) (N:ℕ) : ℝ :=
  ∫ θ in (0:ℝ)..1, Real.log ‖almostMathieuCocycle α V θ E N‖
noncomputable def lyapunovExponent (α V E:ℝ) : ℝ :=
  sInf ((fun N : ℕ => lyapunovSum α V E N / N) '' Set.Ici 1)
theorem lyapunovSum_nonneg (α V E:ℝ) (N:ℕ) : 0 ≤ lyapunovSum α V E N :=
  intervalIntegral.integral_nonneg zero_le_one fun θ _ =>
    log_norm_almostMathieuCocycle_nonneg α V θ E N
theorem intervalIntegrable_log_norm_almostMathieuCocycle (α V E:ℝ) (N:ℕ) (a b:ℝ) :
    IntervalIntegrable (fun θ => Real.log ‖almostMathieuCocycle α V θ E N‖) volume a b :=
  (continuous_log_norm_almostMathieuCocycle α V E N).intervalIntegrable a b
theorem integral_log_norm_almostMathieuCocycle_add (α V E s:ℝ) (N:ℕ) :
    ∫ θ in (0:ℝ)..1, Real.log ‖almostMathieuCocycle α V (θ + s) E N‖ =
      lyapunovSum α V E N := by
  have hper : Function.Periodic
      (fun θ => Real.log ‖almostMathieuCocycle α V θ E N‖) 1 := fun θ => by
    simp only [almostMathieuCocycle_add_one]
  rw [intervalIntegral.integral_comp_add_right (fun θ =>
    Real.log ‖almostMathieuCocycle α V θ E N‖), zero_add, lyapunovSum,
    add_comm 1 s]
  simpa using hper.intervalIntegral_add_eq s 0
theorem subadditive_lyapunovSum (α V E:ℝ) :
    Subadditive (lyapunovSum α V E) := by
  intro m n
  have hle : ∀ θ:ℝ, Real.log ‖almostMathieuCocycle α V θ E (m + n)‖ ≤
      Real.log ‖almostMathieuCocycle α V (θ + m * α) E n‖ +
        Real.log ‖almostMathieuCocycle α V θ E m‖ := by
    intro θ
    have h1 := one_le_norm_almostMathieuCocycle α V (θ + m * α) E n
    have h2 := one_le_norm_almostMathieuCocycle α V θ E m
    rw [almostMathieuCocycle_add, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (zero_lt_one.trans_le (one_le_norm_of_det_eq_one (by
      rw [Matrix.det_mul, det_almostMathieuCocycle, det_almostMathieuCocycle, one_mul])))
      (norm_mul_le _ _)
  have hI1 : IntervalIntegrable
      (fun θ => Real.log ‖almostMathieuCocycle α V (θ + m * α) E n‖) volume 0 1 :=
    ((continuous_log_norm_almostMathieuCocycle α V E n).comp
      (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have hI2 := intervalIntegrable_log_norm_almostMathieuCocycle α V E m 0 1
  have hint : lyapunovSum α V E (m + n) ≤
      ∫ θ in (0:ℝ)..1, (Real.log ‖almostMathieuCocycle α V (θ + m * α) E n‖ +
        Real.log ‖almostMathieuCocycle α V θ E m‖) :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_log_norm_almostMathieuCocycle α V E _ 0 1)
      (hI1.add hI2) fun θ _ => hle θ
  rw [intervalIntegral.integral_add hI1 hI2,
    integral_log_norm_almostMathieuCocycle_add] at hint
  have hm : lyapunovSum α V E m = ∫ θ in (0:ℝ)..1,
      Real.log ‖almostMathieuCocycle α V θ E m‖ := rfl
  linarith
theorem bddBelow_lyapunovSum_div (α V E:ℝ) :
    BddBelow (Set.range fun N : ℕ => lyapunovSum α V E N / N) :=
  ⟨0, by
    rintro _ ⟨N, rfl⟩
    exact div_nonneg (lyapunovSum_nonneg α V E N) (Nat.cast_nonneg N)⟩
theorem tendsto_lyapunovSum_div (α V E:ℝ) :
    Tendsto (fun N : ℕ => lyapunovSum α V E N / N) atTop
      (𝓝 (lyapunovExponent α V E)) := by
  have h := (subadditive_lyapunovSum α V E).tendsto_lim
    (bddBelow_lyapunovSum_div α V E)
  rwa [Subadditive.lim] at h
theorem lyapunovExponent_le_div (α V E:ℝ) {N:ℕ} (hN : N ≠ 0) :
    lyapunovExponent α V E ≤ lyapunovSum α V E N / N := by
  have h := (subadditive_lyapunovSum α V E).lim_le_div
    (bddBelow_lyapunovSum_div α V E) hN
  rwa [Subadditive.lim] at h
end Lyapunov
section Herman
noncomputable def hermanMatrix (α V E:ℝ) (n:ℕ) (z:ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z * E - V * (cexp (2*Real.pi * n * α * I) * z^2 +
      cexp (-(2*Real.pi * n * α * I))), -z; z, 0]
noncomputable def hermanProd (α V E:ℝ) : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n + 1, z => hermanMatrix α V E n z * hermanProd α V E n z
theorem hermanMatrix_exp (α V θ E:ℝ) (n:ℕ) :
    hermanMatrix α V E n (cexp (2*Real.pi * θ * I)) =
      cexp (2*Real.pi * θ * I) •
        Complex.ofRealHom.mapMatrix (almostMathieuTransferMatrix α V θ E n) := by
  set z := cexp (2*Real.pi * θ * I) with hz_def
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hcos : 2*Complex.cos (((2*Real.pi * (θ + (n:ℤ) * α):ℝ)):ℂ) =
      cexp (2*Real.pi * n * α * I) * z + cexp (-(2*Real.pi * n * α * I)) * z⁻¹ := by
    rw [Complex.two_cos, hz_def, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> push_cast <;> ring
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [hermanMatrix, almostMathieuTransferMatrix, almostMathieuPotential]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      ofRealHom_eq_coe, smul_eq_mul]
    push_cast
    push_cast at hcos
    linear_combination (V * z) * hcos + (V * cexp (-(2*Real.pi * n * α * I))) * hzz
  · simp [hermanMatrix, almostMathieuTransferMatrix]
  · simp [hermanMatrix, almostMathieuTransferMatrix]
  · simp [hermanMatrix, almostMathieuTransferMatrix]
theorem hermanProd_exp (α V θ E:ℝ) (N:ℕ) :
    hermanProd α V E N (cexp (2*Real.pi * θ * I)) =
      cexp (2*Real.pi * θ * I)^N •
        Complex.ofRealHom.mapMatrix (almostMathieuCocycle α V θ E N) := by
  induction N with
  | zero => simp [hermanProd]
  | succ N ih =>
    rw [hermanProd, ih, hermanMatrix_exp, almostMathieuCocycle_succ, map_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, mul_comm]
end Herman
end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius
section SLTwo
theorem frobenius_norm_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖^2 = M 0 0^2 + M 0 1^2 + M 1 0^2 + M 1 1^2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  ring
theorem two_le_norm_sq_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) :
    2 ≤ ‖M‖^2 := by
  rw [frobenius_norm_sq_fin_two]
  rw [Matrix.det_fin_two] at h
  nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
theorem cayley_hamilton_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) :
    M^2 = M.trace • M - 1 := by
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> linarith
end SLTwo
section Rational
theorem almostMathieuCocycle_phase_add_int (α V θ E:ℝ) (k:ℤ) (n:ℕ) :
    almostMathieuCocycle α V (θ + k) E n = almostMathieuCocycle α V θ E n := by
  have hper : Function.Periodic (fun θ => almostMathieuCocycle α V θ E n) 1 :=
    fun θ => almostMathieuCocycle_add_one α V θ E n
  simpa using hper.int_mul k θ
theorem almostMathieuCocycle_mul_rat (p:ℤ) {q:ℕ} (hq : 1 ≤ q) (V θ E:ℝ) (m:ℕ) :
    almostMathieuCocycle ((p:ℝ) / q) V θ E (m * q) =
      (almostMathieuCocycle ((p:ℝ) / q) V θ E q)^m := by
  have hq0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, almostMathieuCocycle_add, ih, pow_succ']
    congr 1
    have hθ : θ + ((m * q:ℕ):ℝ) * ((p:ℝ) / q) = θ + ((m * p:ℤ):ℝ) := by
      push_cast
      field_simp
    rw [hθ, almostMathieuCocycle_phase_add_int]
end Rational
end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius
section JointContinuity
theorem continuous_almostMathieuTransferMatrix_joint (n:ℤ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      almostMathieuTransferMatrix p.1 p.2.1 p.2.2.1 p.2.2.2 n := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [almostMathieuTransferMatrix, almostMathieuPotential, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;> fun_prop
theorem continuous_almostMathieuCocycle_joint (n:ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      almostMathieuCocycle p.1 p.2.1 p.2.2.1 p.2.2.2 n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [almostMathieuCocycle_succ]
    exact (continuous_almostMathieuTransferMatrix_joint n).mul ih
theorem continuous_log_norm_almostMathieuCocycle_joint (N:ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      Real.log ‖almostMathieuCocycle p.1 p.2.1 p.2.2.1 p.2.2.2 N‖ :=
  ((continuous_almostMathieuCocycle_joint N).norm).log fun _ =>
    (zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ N)).ne'
theorem continuous_lyapunovSum_joint (N:ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ => lyapunovSum p.1 p.2.1 p.2.2 N := by
  have hg : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.1, q.2, q.1.2.2) := by
    fun_prop
  have hf := (continuous_log_norm_almostMathieuCocycle_joint N).comp hg
  unfold lyapunovSum
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume)
    (f := fun (p : ℝ × ℝ × ℝ) (θ:ℝ) => Real.log ‖almostMathieuCocycle p.1 p.2.1 θ p.2.2 N‖)
    hf 0 1
end JointContinuity
section UpperSemicontinuity
theorem upperSemicontinuous_lyapunovExponent_joint :
    UpperSemicontinuous fun p : ℝ × ℝ × ℝ => lyapunovExponent p.1 p.2.1 p.2.2 := by
  intro p r hr
  obtain ⟨N, hN0, hN⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_lyapunovSum_div p.1 p.2.1 p.2.2).eventually (eventually_lt_nhds hr))).exists
  have hcont : Continuous fun q : ℝ × ℝ × ℝ => lyapunovSum q.1 q.2.1 q.2.2 N / N :=
    (continuous_lyapunovSum_joint N).div_const _
  filter_upwards [hcont.continuousAt.eventually (eventually_lt_nhds hN)] with q hq
  exact (lyapunovExponent_le_div q.1 q.2.1 q.2.2 hN0.ne').trans_lt hq
end UpperSemicontinuity
end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open scoped Matrix.Norms.Frobenius
theorem norm_fin_two_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ = Real.sqrt (A 0 0^2 + A 0 1^2 + A 1 0^2 + A 1 1^2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  ring
theorem norm_almostMathieuTransferMatrix_le (α V θ E:ℝ) (n:ℤ) :
    ‖almostMathieuTransferMatrix α V θ E n‖ ≤
      Real.sqrt ((|E| + 2 * |V|)^2 + 2) := by
  rw [norm_fin_two_eq]
  apply Real.sqrt_le_sqrt
  have hV := abs_almostMathieuPotential_le α V θ n
  have h1 : |E - almostMathieuPotential α V θ n| ≤ |E| + 2 * |V| :=
    (abs_sub _ _).trans (by linarith)
  have h2 : (E - almostMathieuPotential α V θ n)^2 ≤ (|E| + 2 * |V|)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  simp only [almostMathieuTransferMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  nlinarith
theorem lyapunovExponent_nonneg_short (a b c:ℝ) : 0 ≤ lyapunovExponent a b c := by
  apply le_csInf (Set.nonempty_Ici.image _)
  rintro _ ⟨n, hn, rfl⟩
  exact div_nonneg (lyapunovSum_nonneg a b c n) (by positivity)
end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
open Matrix
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open scoped Matrix.Norms.Frobenius
section SL2SVD
def dot2 (x y : Fin 2 → ℝ) : ℝ := x 0*y 0 + x 1*y 1
def normSq2 (x : Fin 2 → ℝ) : ℝ := x 0^2 + x 1^2
noncomputable def norm2 (x : Fin 2 → ℝ) : ℝ := Real.sqrt (normSq2 x)
def perp2 (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1, x 0]
def det2 (x y : Fin 2 → ℝ) : ℝ := x 0*y 1 - x 1*y 0
theorem normSq2_nonneg (x : Fin 2 → ℝ) : 0 ≤ normSq2 x := by
  unfold normSq2; positivity
theorem norm2_nonneg (x : Fin 2 → ℝ) : 0 ≤ norm2 x := Real.sqrt_nonneg _
theorem norm2_sq (x : Fin 2 → ℝ) : norm2 x^2 = normSq2 x :=
  Real.sq_sqrt (normSq2_nonneg x)
theorem dot2_self (x : Fin 2 → ℝ) : dot2 x x = normSq2 x := by
  unfold dot2 normSq2; ring
theorem dot2_comm (x y : Fin 2 → ℝ) : dot2 x y = dot2 y x := by
  unfold dot2; ring
theorem dot2_add_left (x y z : Fin 2 → ℝ) : dot2 (x + y) z = dot2 x z + dot2 y z := by
  unfold dot2; simp only [Pi.add_apply]; ring
theorem dot2_add_right (x y z : Fin 2 → ℝ) : dot2 x (y + z) = dot2 x y + dot2 x z := by
  unfold dot2; simp only [Pi.add_apply]; ring
theorem dot2_smul_left (c:ℝ) (x y : Fin 2 → ℝ) : dot2 (c • x) y = c * dot2 x y := by
  unfold dot2; simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem dot2_smul_right (c:ℝ) (x y : Fin 2 → ℝ) : dot2 x (c • y) = c * dot2 x y := by
  unfold dot2; simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem normSq2_smul (c:ℝ) (x : Fin 2 → ℝ) : normSq2 (c • x) = c^2*normSq2 x := by
  unfold normSq2; simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem norm2_smul (c:ℝ) (x : Fin 2 → ℝ) : norm2 (c • x) = |c| * norm2 x := by
  unfold norm2
  rw [normSq2_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
theorem dot2_perp2_right (x : Fin 2 → ℝ) : dot2 x (perp2 x) = 0 := by
  unfold dot2 perp2; simp; ring
theorem normSq2_perp2 (x : Fin 2 → ℝ) : normSq2 (perp2 x) = normSq2 x := by
  unfold normSq2 perp2; simp; ring
theorem abs_dot2_le (x y : Fin 2 → ℝ) : |dot2 x y| ≤ norm2 x * norm2 y := by
  have hsq : dot2 x y^2 ≤ normSq2 x * normSq2 y := by
    unfold dot2 normSq2
    nlinarith [sq_nonneg (x 0*y 1 - x 1*y 0)]
  rw [← norm2_sq x, ← norm2_sq y, ← mul_pow] at hsq
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm2_nonneg x) (norm2_nonneg y))] at this
private theorem onb2_rows {v v' : Fin 2 → ℝ} (hv : normSq2 v = 1) (hv' : normSq2 v' = 1)
    (horth : dot2 v v' = 0) :
    v 0^2 + v' 0^2 = 1 ∧ v 1^2 + v' 1^2 = 1 ∧ v 0*v 1 + v' 0*v' 1 = 0 := by
  unfold normSq2 at hv hv'
  unfold dot2 at horth
  have hdet_sq : (v 0*v' 1 - v 1*v' 0)^2 = 1 := by nlinarith
  have h1 : v 0^2 + v' 0^2 = 1 := by nlinarith [sq_nonneg (v 0*v 1 + v' 0*v' 1)]
  have h2 : v 1^2 + v' 1^2 = 1 := by nlinarith [sq_nonneg (v 0*v 1 + v' 0*v' 1)]
  have h3 : v 0*v 1 + v' 0*v' 1 = 0 := by nlinarith [sq_nonneg (v 0*v 1 + v' 0*v' 1)]
  exact ⟨h1, h2, h3⟩
theorem expand_onb2 {v v' : Fin 2 → ℝ} (hv : normSq2 v = 1) (hv' : normSq2 v' = 1)
    (horth : dot2 v v' = 0) (x : Fin 2 → ℝ) :
    x = dot2 x v • v + dot2 x v' • v' := by
  obtain ⟨h1, h2, h3⟩ := onb2_rows hv hv' horth
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, dot2]
  · linear_combination -x 0*h1 - x 1*h3
  · linear_combination -x 0*h3 - x 1*h2
theorem parseval_onb2 {v v' : Fin 2 → ℝ} (hv : normSq2 v = 1) (hv' : normSq2 v' = 1)
    (horth : dot2 v v' = 0) (x : Fin 2 → ℝ) :
    normSq2 x = dot2 x v^2 + dot2 x v'^2 := by
  conv_lhs => rw [expand_onb2 hv hv' horth x]
  rw [← dot2_self, dot2_add_left, dot2_add_right, dot2_add_right,
    dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
    dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
    dot2_self, dot2_self, hv, hv', dot2_comm v' v, horth]
  ring
theorem frobenius_norm_sq_eq_onb2 (A : Matrix (Fin 2) (Fin 2) ℝ) {v v' : Fin 2 → ℝ}
    (hv : normSq2 v = 1) (hv' : normSq2 v' = 1) (horth : dot2 v v' = 0) :
    ‖A‖^2 = normSq2 (A *ᵥ v) + normSq2 (A *ᵥ v') := by
  obtain ⟨h1, h2, h3⟩ := onb2_rows hv hv' horth
  rw [frobenius_norm_sq_fin_two]
  unfold normSq2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination -(A 0 0^2 + A 1 0^2) * h1 - (A 0 1^2 + A 1 1^2) * h2 -
    2*(A 0 0*A 0 1 + A 1 0*A 1 1) * h3
theorem det2_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ) :
    det2 (A *ᵥ x) (A *ᵥ y) = A.det * det2 x y := by
  unfold det2
  rw [Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring
structure SL2SVD (A : Matrix (Fin 2) (Fin 2) ℝ) where
  σ : ℝ
  hσ : 1 ≤ σ
  v : Fin 2 → ℝ
  v' : Fin 2 → ℝ
  u : Fin 2 → ℝ
  u' : Fin 2 → ℝ
  hv : normSq2 v = 1
  hv' : normSq2 v' = 1
  hv_orth : dot2 v v' = 0
  hu : normSq2 u = 1
  hu' : normSq2 u' = 1
  hu_orth : dot2 u u' = 0
  map_v : A *ᵥ v = σ • u
  map_v' : A *ᵥ v' = σ⁻¹ • u'
theorem SL2SVD.mulVec_eq {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) (x : Fin 2 → ℝ) :
    A *ᵥ x = (S.σ * dot2 x S.v) • S.u + (S.σ⁻¹ * dot2 x S.v') • S.u' := by
  conv_lhs => rw [expand_onb2 S.hv S.hv' S.hv_orth x]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, S.map_v, S.map_v',
    smul_smul, smul_smul]
  ring_nf
theorem SL2SVD.normSq2_mulVec {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) (x : Fin 2 → ℝ) :
    normSq2 (A *ᵥ x) = S.σ^2*dot2 x S.v^2 + S.σ⁻¹^2*dot2 x S.v'^2 := by
  rw [S.mulVec_eq, ← dot2_self, dot2_add_left, dot2_add_right, dot2_add_right,
    dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
    dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
    dot2_self, dot2_self, S.hu, S.hu', dot2_comm S.u' S.u, S.hu_orth]
  ring
theorem SL2SVD.norm2_mulVec_le {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) (x : Fin 2 → ℝ) :
    norm2 (A *ᵥ x) ≤ S.σ * norm2 x := by
  have hσ0 : 0 < S.σ := zero_lt_one.trans_le S.hσ
  refine le_of_sq_le_sq ?_ (mul_nonneg hσ0.le (norm2_nonneg x))
  rw [norm2_sq, mul_pow, norm2_sq, S.normSq2_mulVec, parseval_onb2 S.hv S.hv' S.hv_orth x]
  have hinv : S.σ⁻¹^2 ≤ S.σ^2 := by
    have h1 : S.σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ S.hσ
    have h2 : S.σ⁻¹ ≤ S.σ := h1.trans S.hσ
    nlinarith [inv_nonneg.mpr hσ0.le]
  nlinarith [sq_nonneg (dot2 x S.v')]
theorem SL2SVD.frobenius_sq {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) :
    ‖A‖^2 = S.σ^2 + S.σ⁻¹^2 := by
  rw [frobenius_norm_sq_eq_onb2 A S.hv S.hv' S.hv_orth, S.map_v, S.map_v',
    normSq2_smul, normSq2_smul, S.hu, S.hu']
  ring
noncomputable def sl2SVD {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det = 1) : SL2SVD A := by
  let p : ℝ := A 0 0^2 + A 1 0^2
  let q : ℝ := A 0 1^2 + A 1 1^2
  let r : ℝ := A 0 0*A 0 1 + A 1 0*A 1 1
  have hpq_det : p * q - r^2 = 1 := by
    rw [Matrix.det_fin_two] at hdet
    dsimp only [p, q, r]
    linear_combination (A 0 0*A 1 1 - A 0 1*A 1 0 + 1) * hdet
  have hp_pos : 0 < p := by
    have hnn : 0 ≤ p := by dsimp only [p]; positivity
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul, zero_sub] at hpq_det
      nlinarith [sq_nonneg r]
  have hq_pos : 0 < q := by
    have hnn : 0 ≤ q := by dsimp only [q]; positivity
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, zero_sub] at hpq_det
      nlinarith [sq_nonneg r]
  let disc : ℝ := Real.sqrt ((p - q)^2 + 4*r^2)
  have hdisc_nn : 0 ≤ disc := Real.sqrt_nonneg _
  have hdisc_sq : disc^2 = (p - q)^2 + 4*r^2 := Real.sq_sqrt (by positivity)
  let lam : ℝ := (p + q + disc) / 2
  have hlam_eq : lam^2 - (p + q) * lam + 1 = 0 := by
    dsimp only [lam]
    linear_combination (1/4:ℝ) * hdisc_sq - hpq_det
  have hlam_ge_one : 1 ≤ lam := by
    have hsum : 2 ≤ p + q := by nlinarith [sq_nonneg (p - q), sq_nonneg r]
    dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge_one
  let σ : ℝ := Real.sqrt lam
  have hσ_ge_one : 1 ≤ σ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlam_ge_one
  have hσ_sq : σ^2 = lam := Real.sq_sqrt hlam_pos.le
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ_ge_one
  have hMT : ∀ x : Fin 2 → ℝ,
      normSq2 (A *ᵥ x) = p * x 0^2 + 2*r * x 0*x 1 + q * x 1^2 := fun x => by
    unfold normSq2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p, q, r]
    ring
  have hMT_dot : ∀ x y : Fin 2 → ℝ,
      dot2 (A *ᵥ x) (A *ᵥ y) =
        (p * x 0 + r * x 1) * y 0 + (r * x 0 + q * x 1) * y 1 := fun x y => by
    unfold dot2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p, q, r]
    ring
  have hv_ex : ∃ v : Fin 2 → ℝ, normSq2 v = 1 ∧
      p * v 0 + r * v 1 = lam * v 0 ∧ r * v 0 + q * v 1 = lam * v 1 := by
    by_cases hdisc0 : disc = 0
    · have hpq : p = q := by nlinarith
      have hr0 : r = 0 := by nlinarith
      have hp1 : p = 1 := by nlinarith
      have hlam1 : lam = 1 := by dsimp only [lam]; linarith
      refine ⟨![1, 0], by unfold normSq2; norm_num, ?_, ?_⟩ <;> simp [hp1, hr0, hlam1]
    · have hdisc_pos : 0 < disc := hdisc_nn.lt_of_ne' hdisc0
      by_cases hpq : q ≤ p
      · let w : Fin 2 → ℝ := ![lam - q, r]
        have hlam_sub : lam - q = (p - q + disc) / 2 := by dsimp only [lam]; ring
        have hnw_eq : normSq2 w = disc * (lam - q) := by
          unfold normSq2 w
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          dsimp only [lam]
          linear_combination -(1/4:ℝ) * hdisc_sq
        have hnw_pos : 0 < normSq2 w := by
          rw [hnw_eq]; exact mul_pos hdisc_pos (by linarith)
        let nrm : ℝ := norm2 w
        have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hnw_pos
        refine ⟨nrm⁻¹ • w, ?_, ?_, ?_⟩
        · rw [normSq2_smul, inv_pow, ← norm2_sq w]
          exact inv_mul_cancel₀ (pow_ne_zero 2 hnrm_pos.ne')
        · simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          have : p * (lam - q) + r * r = lam * (lam - q) := by
            linear_combination -hlam_eq - hpq_det
          linear_combination nrm⁻¹ * this
        · simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          ring
      · push Not at hpq
        let w : Fin 2 → ℝ := ![r, lam - p]
        have hlam_sub : lam - p = (q - p + disc) / 2 := by dsimp only [lam]; ring
        have hnw_eq : normSq2 w = disc * (lam - p) := by
          unfold normSq2 w
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          dsimp only [lam]
          linear_combination -(1/4:ℝ) * hdisc_sq
        have hnw_pos : 0 < normSq2 w := by
          rw [hnw_eq]; exact mul_pos hdisc_pos (by linarith)
        let nrm : ℝ := norm2 w
        have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hnw_pos
        refine ⟨nrm⁻¹ • w, ?_, ?_, ?_⟩
        · rw [normSq2_smul, inv_pow, ← norm2_sq w]
          exact inv_mul_cancel₀ (pow_ne_zero 2 hnrm_pos.ne')
        · simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          ring
        · simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          have : r * r + q * (lam - p) = lam * (lam - p) := by
            linear_combination -hlam_eq - hpq_det
          linear_combination nrm⁻¹ * this
  let v : Fin 2 → ℝ := Classical.choose hv_ex
  have hv_spec := Classical.choose_spec hv_ex
  have hv_norm : normSq2 v = 1 := hv_spec.1
  have hv_e0 : p * v 0 + r * v 1 = lam * v 0 := hv_spec.2.1
  have hv_e1 : r * v 0 + q * v 1 = lam * v 1 := hv_spec.2.2
  let v' : Fin 2 → ℝ := perp2 v
  have hv'_norm : normSq2 v' = 1 := (normSq2_perp2 v).trans hv_norm
  have hv_orth : dot2 v v' = 0 := dot2_perp2_right v
  have hAv_norm : normSq2 (A *ᵥ v) = σ^2 := by
    rw [hMT, hσ_sq]
    unfold normSq2 at hv_norm
    linear_combination v 0*hv_e0 + v 1*hv_e1 + lam * hv_norm
  have hAv'_norm : normSq2 (A *ᵥ v') = σ⁻¹^2 := by
    have htr : normSq2 (A *ᵥ v) + normSq2 (A *ᵥ v') = p + q := by
      rw [← frobenius_norm_sq_eq_onb2 A hv_norm hv'_norm hv_orth, frobenius_norm_sq_fin_two]
      dsimp only [p, q]; ring
    rw [hAv_norm, hσ_sq] at htr
    have hlam_inv : lam + lam⁻¹ = p + q := by
      have : lam * (lam + lam⁻¹) = lam * (p + q) := by
        rw [mul_add, mul_inv_cancel₀ hlam_pos.ne']
        linear_combination hlam_eq
      exact mul_left_cancel₀ hlam_pos.ne' this
    rw [inv_pow, hσ_sq]
    linarith
  have hAv_orth : dot2 (A *ᵥ v) (A *ᵥ v') = 0 := by
    rw [hMT_dot, hv_e0, hv_e1]
    simp only [v', perp2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  let u : Fin 2 → ℝ := σ⁻¹ • (A *ᵥ v)
  let u' : Fin 2 → ℝ := σ • (A *ᵥ v')
  refine
    { σ := σ
      hσ := hσ_ge_one
      v := v
      v' := v'
      u := u
      u' := u'
      hv := hv_norm
      hv' := hv'_norm
      hv_orth := hv_orth
      hu := by
        dsimp only [u]
        rw [normSq2_smul, hAv_norm, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
      hu' := by
        dsimp only [u']
        rw [normSq2_smul, hAv'_norm, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
      hu_orth := by
        dsimp only [u, u']
        rw [dot2_smul_left, dot2_smul_right, hAv_orth, mul_zero, mul_zero]
      map_v := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
      map_v' := by
        dsimp only [u']
        rw [smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul] }
theorem frobenius_sq_mul_eq_svd {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (SA : SL2SVD A) (SB : SL2SVD B) :
    ‖B * A‖^2 =
      SB.σ^2*SA.σ^2*dot2 SA.u SB.v^2 +
      (SB.σ^2*SA.σ⁻¹^2 + SB.σ⁻¹^2*SA.σ^2) * (1 - dot2 SA.u SB.v^2) +
      SB.σ⁻¹^2*SA.σ⁻¹^2*dot2 SA.u SB.v^2 := by
  have h1 : dot2 SA.u SB.v^2 + dot2 SA.u SB.v'^2 = 1 := by
    rw [← parseval_onb2 SB.hv SB.hv' SB.hv_orth SA.u, SA.hu]
  have h2 : dot2 SA.u' SB.v^2 + dot2 SA.u' SB.v'^2 = 1 := by
    rw [← parseval_onb2 SB.hv SB.hv' SB.hv_orth SA.u', SA.hu']
  have h3 : dot2 SA.u SB.v^2 + dot2 SA.u' SB.v^2 = 1 := by
    rw [dot2_comm SA.u SB.v, dot2_comm SA.u' SB.v,
      ← parseval_onb2 SA.hu SA.hu' SA.hu_orth SB.v, SB.hv]
  have h4 : dot2 SA.u SB.v'^2 + dot2 SA.u' SB.v'^2 = 1 := by
    rw [dot2_comm SA.u SB.v', dot2_comm SA.u' SB.v',
      ← parseval_onb2 SA.hu SA.hu' SA.hu_orth SB.v', SB.hv']
  rw [frobenius_norm_sq_eq_onb2 (B * A) SA.hv SA.hv' SA.hv_orth,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, SA.map_v, SA.map_v',
    Matrix.mulVec_smul, Matrix.mulVec_smul, normSq2_smul, normSq2_smul,
    SB.normSq2_mulVec, SB.normSq2_mulVec]
  have hs1 : dot2 SA.u SB.v'^2 = 1 - dot2 SA.u SB.v^2 := by linarith
  have hs2 : dot2 SA.u' SB.v^2 = 1 - dot2 SA.u SB.v^2 := by linarith
  have hs3 : dot2 SA.u' SB.v'^2 = dot2 SA.u SB.v^2 := by linarith
  rw [hs1, hs2, hs3]
  ring
end SL2SVD
section Avalanche
def finMatProd : ∀ {n:ℕ}, (Fin n → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | _ + 1, A => A (Fin.last _) * finMatProd (fun j => A j.castSucc)
theorem det_finMatProd {n:ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ j, (A j).det = 1) : (finMatProd A).det = 1 := by
  induction n with
  | zero => simp [finMatProd]
  | succ n ih =>
    simp only [finMatProd, Matrix.det_mul, hdet, one_mul]
    exact ih _ (fun j => hdet j.castSucc)
private theorem finMatProd_congr {m n:ℕ} (h : m = n)
    (f : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (hfg : ∀ i : Fin m, f i = g ⟨i.1, h ▸ i.2⟩) :
    finMatProd f = finMatProd g := by
  subst h
  congr 1
  funext i
  exact hfg i
private theorem abs_log_one_add_le_two_mul {t:ℝ} (ht : |t| ≤ 1/2) :
    |Real.log (1 + t)| ≤ 2 * |t| := by
  have h1t : 1/2 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  have h1t_pos : 0 < 1 + t := by linarith
  rw [abs_le]
  constructor
  · have hinv : Real.log (1 + t)⁻¹ ≤ (1 + t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
    rw [Real.log_inv] at hinv
    have hfrac : (1 + t)⁻¹ - 1 = (-t) / (1 + t) := by field_simp [h1t_pos.ne']; ring
    rw [hfrac] at hinv
    have hle : (-t) / (1 + t) ≤ 2 * |t| := by
      rw [div_le_iff₀ h1t_pos]
      have hnt : -t ≤ |t| := neg_le_abs t
      nlinarith [abs_nonneg t]
    linarith
  · have hle : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos h1t_pos]
    have ht_abs : t ≤ |t| := le_abs_self t
    linarith [abs_nonneg t]
private theorem svd_sigma_bounds {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) {μ:ℝ}
    (hμ : 64 ≤ μ) (hnorm : μ ≤ ‖A‖) :
    (7/8:ℝ) * μ ≤ S.σ ∧ S.σ ≤ ‖A‖ ∧ |Real.log ‖A‖ - Real.log S.σ| ≤ 1/μ := by
  have hμ_pos : 0 < μ := by linarith
  have hσp : 0 < S.σ := zero_lt_one.trans_le S.hσ
  have hnp : 0 < ‖A‖ := hμ_pos.trans_le hnorm
  have hfr := S.frobenius_sq
  have hσ_lb : (7/8:ℝ) * μ ≤ S.σ := by
    have h2 : μ^2 ≤ ‖A‖^2 := pow_le_pow_left₀ hμ_pos.le hnorm 2
    have hinv : S.σ⁻¹^2 ≤ 1 := by
      have : S.σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ S.hσ
      nlinarith only [this, inv_nonneg.mpr hσp.le]
    exact le_of_sq_le_sq (by nlinarith only [h2, hfr, hinv, hμ]) hσp.le
  have hσ_le : S.σ ≤ ‖A‖ :=
    le_of_sq_le_sq (by nlinarith only [hfr, sq_nonneg S.σ⁻¹]) (norm_nonneg _)
  have hlog : |Real.log ‖A‖ - Real.log S.σ| ≤ 1/μ := by
    have hσ4 : (7/8:ℝ)^4*μ^4 ≤ S.σ^4 := by
      have hsq : ((7/8:ℝ) * μ)^2 ≤ S.σ^2 := by nlinarith only [hσ_lb, hμ_pos]
      nlinarith only [hsq, hμ_pos]
    have hnn : 0 ≤ Real.log ‖A‖ - Real.log S.σ := sub_nonneg.mpr (Real.log_le_log hσp hσ_le)
    have hsub : Real.log (‖A‖^2/S.σ^2) ≤ ‖A‖^2/S.σ^2 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (pow_pos hnp 2) (pow_pos hσp 2))
    have h2 : Real.log (‖A‖^2/S.σ^2) = 2*(Real.log ‖A‖ - Real.log S.σ) := by
      rw [Real.log_div (pow_ne_zero 2 hnp.ne') (pow_ne_zero 2 hσp.ne'), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hd : ‖A‖^2/S.σ^2 - 1 = (S.σ^4)⁻¹ := by
      rw [hfr]; field_simp [hσp.ne']; ring
    have hinv_le : (S.σ^4)⁻¹ / 2 ≤ 1/μ := by
      rw [div_le_div_iff₀ (by norm_num) hμ_pos, inv_mul_eq_div, div_le_iff₀ (pow_pos hσp 4)]
      have hμ3 : (64:ℝ)^3 ≤ μ^3 := pow_le_pow_left₀ (by norm_num) hμ 3
      have hμ4 : μ^4 = μ * μ^3 := by ring
      nlinarith only [hσ4, hμ3, hμ4, hμ_pos]
    rw [abs_of_nonneg hnn]
    linarith only [hsub, h2, hd, hinv_le]
  exact ⟨hσ_lb, hσ_le, hlog⟩
private theorem avalanche_pair_bounds {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (SA : SL2SVD A) (SB : SL2SVD B) {μ:ℝ} (hμ : 64 ≤ μ)
    (hdetA : A.det = 1) (hdetB : B.det = 1)
    (hnA : μ ≤ ‖A‖) (hnB : μ ≤ ‖B‖)
    (hpair : (Real.sqrt μ)⁻¹ * ‖B‖ * ‖A‖ ≤ ‖B * A‖) :
    let c := |dot2 SA.u SB.v|
    (Real.sqrt (2*μ))⁻¹ ≤ c ∧ c ≤ 1 ∧
      |Real.log ‖B * A‖ - Real.log SB.σ - Real.log SA.σ - Real.log c| ≤ 1/μ := by
  intro c
  have hμ_pos : 0 < μ := by linarith
  have hσAp : 0 < SA.σ := zero_lt_one.trans_le SA.hσ
  have hσBp : 0 < SB.σ := zero_lt_one.trans_le SB.hσ
  obtain ⟨hσA_lb, hσA_le, -⟩ := svd_sigma_bounds SA hμ hnA
  obtain ⟨hσB_lb, hσB_le, -⟩ := svd_sigma_bounds SB hμ hnB
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    have h := abs_dot2_le SA.u SB.v
    have hu1 : norm2 SA.u = 1 := by unfold norm2; rw [SA.hu, Real.sqrt_one]
    have hv1 : norm2 SB.v = 1 := by unfold norm2; rw [SB.hv, Real.sqrt_one]
    rw [hu1, hv1, mul_one] at h
    exact h
  have hcsq_le : c^2 ≤ 1 := by nlinarith only [hc_le1, abs_nonneg (dot2 SA.u SB.v)]
  have hσA_4 : (7/8:ℝ)^4*μ^4 ≤ SA.σ^4 := by
    have hsq : ((7/8:ℝ) * μ)^2 ≤ SA.σ^2 := by nlinarith only [hσA_lb, hμ_pos]
    nlinarith only [hsq, hμ_pos]
  have hσB_4 : (7/8:ℝ)^4*μ^4 ≤ SB.σ^4 := by
    have hsq : ((7/8:ℝ) * μ)^2 ≤ SB.σ^2 := by nlinarith only [hσB_lb, hμ_pos]
    nlinarith only [hsq, hμ_pos]
  have hfr := frobenius_sq_mul_eq_svd SA SB
  have hdot_sq : dot2 SA.u SB.v^2 = c^2 := (sq_abs _).symm
  have hdiv_ub : ‖B * A‖^2/(SB.σ^2*SA.σ^2) ≤ c^2 + 6/μ^4 := by
    rw [hfr, hdot_sq]
    have hrew : (SB.σ^2*SA.σ^2*c^2 +
        (SB.σ^2*SA.σ⁻¹^2 + SB.σ⁻¹^2*SA.σ^2) * (1 - c^2) +
        SB.σ⁻¹^2*SA.σ⁻¹^2*c^2) / (SB.σ^2*SA.σ^2) =
        c^2 + ((SA.σ^4)⁻¹ + (SB.σ^4)⁻¹) * (1 - c^2) +
          (SB.σ^4*SA.σ^4)⁻¹ * c^2 := by
      field_simp [hσAp.ne', hσBp.ne']
    rw [hrew]
    have hiA : (SA.σ^4)⁻¹ ≤ 2/μ^4 := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hσAp 4), div_mul_eq_mul_div,
        le_div_iff₀ (pow_pos hμ_pos 4)]
      nlinarith only [hσA_4, pow_pos hμ_pos 4]
    have hiB : (SB.σ^4)⁻¹ ≤ 2/μ^4 := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hσBp 4), div_mul_eq_mul_div,
        le_div_iff₀ (pow_pos hμ_pos 4)]
      nlinarith only [hσB_4, pow_pos hμ_pos 4]
    have hiAB : (SB.σ^4*SA.σ^4)⁻¹ ≤ 2/μ^4 := by
      have hprod : SA.σ^4 ≤ SB.σ^4*SA.σ^4 := by
        have h1 : (1:ℝ) ≤ SB.σ^4 := one_le_pow₀ SB.hσ
        nlinarith only [h1, pow_pos hσAp 4]
      exact (inv_anti₀ (pow_pos hσAp 4) hprod).trans hiA
    have h1mc : 0 ≤ 1 - c^2 := by linarith only [hcsq_le]
    have h1mc1 : 1 - c^2 ≤ 1 := by linarith only [sq_nonneg c]
    have hsumAB : (SA.σ^4)⁻¹ + (SB.σ^4)⁻¹ ≤ 4/μ^4 := by
      have h4 : 2/μ^4 + 2/μ^4 = 4/μ^4 := by ring
      linarith only [hiA, hiB, h4]
    have hterm1 : ((SA.σ^4)⁻¹ + (SB.σ^4)⁻¹) * (1 - c^2) ≤ (4/μ^4) * 1 :=
      mul_le_mul hsumAB h1mc1 h1mc (by positivity)
    have hterm2 : (SB.σ^4*SA.σ^4)⁻¹ * c^2 ≤ (2/μ^4) * 1 :=
      mul_le_mul hiAB hcsq_le (sq_nonneg c) (by positivity)
    have h6 : 4/μ^4*1 + 2/μ^4*1 = 6/μ^4 := by ring
    linarith only [hterm1, hterm2, h6]
  have hmul_lb : (Real.sqrt μ)⁻¹ * SB.σ * SA.σ ≤ ‖B * A‖ := by
    have h1 : (Real.sqrt μ)⁻¹ * SB.σ * SA.σ ≤ (Real.sqrt μ)⁻¹ * ‖B‖ * ‖A‖ := by gcongr
    exact h1.trans hpair
  have hsq_lb : μ⁻¹ * SB.σ^2*SA.σ^2 ≤ ‖B * A‖^2 := by
    have := pow_le_pow_left₀ (by positivity) hmul_lb 2
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hμ_pos.le] at this
    exact this
  have hdiv_lb : μ⁻¹ ≤ ‖B * A‖^2/(SB.σ^2*SA.σ^2) := by
    rw [le_div_iff₀ (mul_pos (pow_pos hσBp 2) (pow_pos hσAp 2))]
    linarith only [hsq_lb]
  have hc_ge : (Real.sqrt (2*μ))⁻¹ ≤ c := by
    have hκ_sq : ((Real.sqrt (2*μ))⁻¹)^2 = (2*μ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by linarith only [hμ_pos])]
    have h6 : 6/μ^4 ≤ (2*μ)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hμ_pos 4) (by linarith only [hμ_pos])]
      have hμ3 : (64:ℝ)^3 ≤ μ^3 := pow_le_pow_left₀ (by norm_num) hμ 3
      have hμ4 : μ^4 = μ * μ^3 := by ring
      nlinarith only [hμ3, hμ4, hμ_pos]
    have hhalf : (2*μ)⁻¹ + (2*μ)⁻¹ = μ⁻¹ := by field_simp [hμ_pos.ne']; ring
    exact le_of_sq_le_sq (by linarith only [hκ_sq, h6, hhalf, hdiv_lb, hdiv_ub]) (abs_nonneg _)
  have hcp : 0 < c :=
    lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hμ_pos]))) hc_ge
  have hnp : 0 < ‖B * A‖ :=
    zero_lt_one.trans_le (one_le_norm_of_det_eq_one (by rw [Matrix.det_mul, hdetB, hdetA, one_mul]))
  set R : ℝ := ‖B * A‖^2/(SB.σ^2*SA.σ^2*c^2)
  have hR_ge : 1 ≤ R := by
    dsimp only [R]
    rw [one_le_div (by positivity), hfr, hdot_sq]
    have h1mc : 0 ≤ 1 - c^2 := by linarith only [hcsq_le]
    have hmid : 0 ≤ (SB.σ^2*SA.σ⁻¹^2 + SB.σ⁻¹^2*SA.σ^2) * (1 - c^2) :=
      mul_nonneg (by positivity) h1mc
    have hend : 0 ≤ SB.σ⁻¹^2*SA.σ⁻¹^2*c^2 := by positivity
    linarith only [hmid, hend]
  have hR_le : R ≤ 1 + 12/μ^3 := by
    have hReq : R = (‖B * A‖^2/(SB.σ^2*SA.σ^2)) / c^2 := by
      dsimp only [R]; field_simp [hσAp.ne', hσBp.ne', hcp.ne']
    rw [hReq, div_le_iff₀ (pow_pos hcp 2)]
    have hcsq_ge : (2*μ)⁻¹ ≤ c^2 := by
      have := pow_le_pow_left₀ (by positivity) hc_ge 2
      rwa [inv_pow, Real.sq_sqrt (by linarith only [hμ_pos])] at this
    have h6 : 6/μ^4 ≤ (12/μ^3) * c^2 := by
      calc 6/μ^4 = (12/μ^3) * (2*μ)⁻¹ := by field_simp [hμ_pos.ne']; ring
        _ ≤ (12/μ^3) * c^2 := by gcongr
    linarith only [hdiv_ub, h6]
  have hlogR :
      Real.log R = 2*(Real.log ‖B * A‖ - Real.log SB.σ - Real.log SA.σ - Real.log c) := by
    dsimp only [R]
    rw [Real.log_div (pow_ne_zero 2 hnp.ne') (by positivity),
      Real.log_mul (by positivity) (pow_ne_zero 2 hcp.ne'),
      Real.log_mul (pow_ne_zero 2 hσBp.ne') (pow_ne_zero 2 hσAp.ne'),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge
  have hlog_ub : Real.log R ≤ 12/μ^3 :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hR_ge)).trans (by linarith only [hR_le])
  have h12 : 6/μ^3 ≤ 1/μ := by
    rw [div_le_div_iff₀ (pow_pos hμ_pos 3) hμ_pos]
    have hμ2 : (64:ℝ)^2 ≤ μ^2 := pow_le_pow_left₀ (by norm_num) hμ 2
    have hμ3 : μ^3 = μ * μ^2 := by ring
    nlinarith only [hμ2, hμ3, hμ_pos]
  have h12_eq : 12/μ^3 = 2*(6/μ^3) := by ring
  exact ⟨hc_ge, hc_le1, by
    rw [abs_of_nonneg (by linarith only [hlog_nn, hlogR])]
    linarith only [hlog_ub, hlogR, h12, h12_eq]⟩
private theorem avalanche_angle_step {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (SA : SL2SVD A) (SB : SL2SVD B) {μ:ℝ} (hμ : 64 ≤ μ)
    (hσB_lb : (7/8:ℝ) * μ ≤ SB.σ)
    {w : Fin 2 → ℝ} (hw_norm : normSq2 w = 1)
    (hw_perp : |dot2 w SA.u'| ≤ 4/((Real.sqrt (2*μ))⁻¹ * μ^2))
    (hc_ge : (Real.sqrt (2*μ))⁻¹ ≤ |dot2 SA.u SB.v|)
    (hc_le1 : |dot2 SA.u SB.v| ≤ 1) :
    let κ := (Real.sqrt (2*μ))⁻¹
    let δ := 4/(κ * μ^2)
    let c := |dot2 SA.u SB.v|
    SB.σ * (κ / 2) ≤ norm2 (B *ᵥ w) ∧
    2 ≤ norm2 (B *ᵥ w) ∧
    |dot2 (B *ᵥ w) SB.u'| ≤ δ * norm2 (B *ᵥ w) ∧
    |Real.log (norm2 (B *ᵥ w)) - Real.log SB.σ - Real.log c| ≤ 34/μ := by
  intro κ δ c
  have hμ_pos : 0 < μ := by linarith only [hμ]
  have hκ_pos : 0 < κ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hμ_pos]))
  have hκ_sq : κ^2 = (2*μ)⁻¹ := by
    dsimp only [κ]; rw [inv_pow, Real.sq_sqrt (by linarith only [hμ_pos])]
  have hδ_pos : 0 < δ := by positivity
  have h2δ_div_κ : 2*δ / κ = 16/μ := by
    dsimp only [δ]
    have h1 : 2*(4/(κ * μ^2)) / κ = 8/(κ^2*μ^2) := by
      field_simp [hκ_pos.ne', hμ_pos.ne']; ring
    rw [h1, hκ_sq]; field_simp [hμ_pos.ne']; ring
  have hδ_le_half : δ ≤ 1/2 := by
    have h1 : δ = 4*Real.sqrt (2*μ) / μ^2 := by
      dsimp only [δ, κ]; field_simp [hμ_pos.ne']
    rw [h1, div_le_iff₀ (pow_pos hμ_pos 2)]
    have hsq : Real.sqrt (2*μ) ≤ μ := calc
      Real.sqrt (2*μ) ≤ Real.sqrt (μ^2) := Real.sqrt_le_sqrt (by nlinarith only [hμ])
      _ = μ := Real.sqrt_sq hμ_pos.le
    nlinarith only [hsq, hμ]
  have hcp : 0 < c := hκ_pos.trans_le hc_ge
  have hσBp : 0 < SB.σ := zero_lt_one.trans_le SB.hσ
  let αw : ℝ := dot2 w SA.u
  let βw : ℝ := dot2 w SA.u'
  have hαβ : αw^2 + βw^2 = 1 := by
    dsimp only [αw, βw]; rw [← parseval_onb2 SA.hu SA.hu' SA.hu_orth w, hw_norm]
  have hα_abs_ge : 1 - δ^2 ≤ |αw| := by
    have hβ2 : βw^2 ≤ δ^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw_perp 2
    have hα2 : 1 - δ^2 ≤ αw^2 := by linarith only [hαβ, hβ2]
    have hδ2 : δ^2 ≤ 1/4 := by nlinarith only [hδ_pos, hδ_le_half]
    have hsq : (1 - δ^2)^2 ≤ |αw|^2 := by
      rw [sq_abs]; nlinarith only [hα2, hδ2, sq_nonneg δ]
    exact le_of_sq_le_sq hsq (abs_nonneg αw)
  have hα_abs_le : |αw| ≤ 1 := by
    have hsq : |αw|^2 ≤ 1 := by rw [sq_abs]; linarith only [hαβ, sq_nonneg βw]
    nlinarith only [hsq, abs_nonneg αw]
  have hdot_wv : dot2 w SB.v = αw * dot2 SA.u SB.v + βw * dot2 SA.u' SB.v := by
    conv_lhs => rw [expand_onb2 SA.hu SA.hu' SA.hu_orth w]
    rw [dot2_add_left, dot2_smul_left, dot2_smul_left]
  have hu'_v_le : |dot2 SA.u' SB.v| ≤ 1 := by
    have h := abs_dot2_le SA.u' SB.v
    have h1 : norm2 SA.u' = 1 := by unfold norm2; rw [SA.hu', Real.sqrt_one]
    have h2 : norm2 SB.v = 1 := by unfold norm2; rw [SB.hv, Real.sqrt_one]
    rw [h1, h2, mul_one] at h
    exact h
  have hdwv_diff : |(|dot2 w SB.v| - c)| ≤ 2*δ := by
    have h1 : |(|dot2 w SB.v| - |αw| * c)| ≤ δ := by
      have htri := abs_abs_sub_abs_le_abs_sub (dot2 w SB.v) (αw * dot2 SA.u SB.v)
      rw [abs_mul] at htri
      have hsub : dot2 w SB.v - αw * dot2 SA.u SB.v = βw * dot2 SA.u' SB.v := by
        linarith only [hdot_wv]
      rw [hsub, abs_mul] at htri
      exact htri.trans ((mul_le_of_le_one_right (abs_nonneg _) hu'_v_le).trans hw_perp)
    have h2 : |(|αw| * c - c)| ≤ δ^2 := by
      rw [show |αw| * c - c = -(c * (1 - |αw|)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hcp.le (by linarith only [hα_abs_le]))]
      nlinarith only [hα_abs_ge, hc_le1, hcp]
    have h3 : |(|dot2 w SB.v| - c)| ≤ |(|dot2 w SB.v| - |αw| * c)| + |(|αw| * c - c)| :=
      abs_sub_le _ _ _
    nlinarith only [h1, h2, h3, hδ_pos, hδ_le_half]
  have hdwv_ratio : |(|dot2 w SB.v| / c - 1)| ≤ 16/μ := by
    rw [show |dot2 w SB.v| / c - 1 = (|dot2 w SB.v| - c) / c by field_simp [hcp.ne'],
      abs_div, abs_of_pos hcp, div_le_iff₀ hcp]
    calc |(|dot2 w SB.v| - c)| ≤ 2*δ := hdwv_diff
      _ = (2*δ / κ) * κ := by field_simp [hκ_pos.ne']
      _ = (16/μ) * κ := by rw [h2δ_div_κ]
      _ ≤ (16/μ) * c := by gcongr
  have hdwv_lb : (1/2:ℝ) * c ≤ |dot2 w SB.v| := by
    have h := (abs_le.mp hdwv_ratio).1
    rw [le_sub_iff_add_le, le_div_iff₀ hcp] at h
    have h16 : (16:ℝ) / μ ≤ 1/4 := by
      rw [div_le_div_iff₀ hμ_pos (by norm_num)]; linarith only [hμ]
    nlinarith only [h, h16, hcp]
  have hdwv_κ : κ / 2 ≤ |dot2 w SB.v| := by linarith only [hdwv_lb, hc_ge]
  have hdwv_pos : 0 < |dot2 w SB.v| := lt_of_lt_of_le (by positivity) hdwv_κ
  have hBw_sq : normSq2 (B *ᵥ w) =
      SB.σ^2*dot2 w SB.v^2 + SB.σ⁻¹^2*dot2 w SB.v'^2 := SB.normSq2_mulVec w
  have hBw_lb_v : SB.σ * |dot2 w SB.v| ≤ norm2 (B *ᵥ w) := by
    refine le_of_sq_le_sq ?_ (norm2_nonneg _)
    rw [mul_pow, sq_abs, norm2_sq, hBw_sq]
    have hnn : 0 ≤ SB.σ⁻¹^2*dot2 w SB.v'^2 := by positivity
    linarith only [hnn]
  have hBw_lb_κ : SB.σ * (κ / 2) ≤ norm2 (B *ᵥ w) :=
    (mul_le_mul_of_nonneg_left hdwv_κ hσBp.le).trans hBw_lb_v
  have hBw_pos : 0 < norm2 (B *ᵥ w) := lt_of_lt_of_le (mul_pos hσBp hdwv_pos) hBw_lb_v
  have hgrow : 2 ≤ norm2 (B *ᵥ w) := by
    have hstep1 : (7/8:ℝ) * μ * (κ / 2) ≤ norm2 (B *ᵥ w) :=
      (mul_le_mul hσB_lb le_rfl (by positivity) hσBp.le).trans hBw_lb_κ
    have hstep2 : 2 ≤ (7/8:ℝ) * μ * (κ / 2) := by
      dsimp only [κ]
      have hsq2μ : 0 < Real.sqrt (2*μ) := Real.sqrt_pos.mpr (by linarith only [hμ_pos])
      rw [show (7/8:ℝ) * μ * ((Real.sqrt (2*μ))⁻¹ / 2) =
          7*μ / (16*Real.sqrt (2*μ)) by ring, le_div_iff₀ (by positivity)]
      have hsq : (2*(16*Real.sqrt (2*μ)))^2 ≤ (7*μ)^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hμ_pos])]; nlinarith only [hμ]
      exact le_of_sq_le_sq hsq (by positivity)
    linarith only [hstep1, hstep2]
  have hang : |dot2 (B *ᵥ w) SB.u'| ≤ δ * norm2 (B *ᵥ w) := by
    have hdot_u' : dot2 (B *ᵥ w) SB.u' = SB.σ⁻¹ * dot2 w SB.v' := by
      rw [SB.mulVec_eq, dot2_add_left, dot2_smul_left, dot2_smul_left,
        SB.hu_orth, dot2_self, SB.hu']
      ring
    have hwv'_le1 : |dot2 w SB.v'| ≤ 1 := by
      have h := abs_dot2_le w SB.v'
      have h1 : norm2 w = 1 := by unfold norm2; rw [hw_norm, Real.sqrt_one]
      have h2 : norm2 SB.v' = 1 := by unfold norm2; rw [SB.hv', Real.sqrt_one]
      rw [h1, h2, mul_one] at h
      exact h
    rw [hdot_u', abs_mul, abs_of_pos (inv_pos.mpr hσBp)]
    calc SB.σ⁻¹ * |dot2 w SB.v'| ≤ SB.σ⁻¹ * 1 := by gcongr
      _ = SB.σ⁻¹ := mul_one _
      _ ≤ δ * (SB.σ * (κ / 2)) := by
          dsimp only [δ]
          rw [show 4/(κ * μ^2) * (SB.σ * (κ / 2)) = 2*SB.σ / μ^2 by
            field_simp [hκ_pos.ne', hμ_pos.ne']; ring,
            inv_le_iff_one_le_mul₀ hσBp, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμ_pos 2)]
          nlinarith only [hσB_lb, hμ]
      _ ≤ δ * norm2 (B *ᵥ w) := by gcongr
  have hlog : |Real.log (norm2 (B *ᵥ w)) - Real.log SB.σ - Real.log c| ≤ 34/μ := by
    have hpart1 : |Real.log (norm2 (B *ᵥ w)) - Real.log (SB.σ * |dot2 w SB.v|)| ≤ 2/μ := by
      have hratio_ge : 1 ≤ norm2 (B *ᵥ w)^2/(SB.σ * |dot2 w SB.v|)^2 := by
        rw [one_le_div (by positivity), norm2_sq, hBw_sq, mul_pow, sq_abs]
        have hnn : 0 ≤ SB.σ⁻¹^2*dot2 w SB.v'^2 := by positivity
        linarith only [hnn]
      have hwv'_sq : dot2 w SB.v'^2 ≤ 1 := by
        have h := parseval_onb2 SB.hv SB.hv' SB.hv_orth w
        rw [hw_norm] at h
        linarith only [h, sq_nonneg (dot2 w SB.v)]
      have hratio_le : norm2 (B *ᵥ w)^2/(SB.σ * |dot2 w SB.v|)^2 ≤ 1 + 4/μ := by
        rw [norm2_sq, hBw_sq, mul_pow, sq_abs]
        have hdwv_ne : dot2 w SB.v ≠ 0 := abs_ne_zero.mp hdwv_pos.ne'
        have hrew : (SB.σ^2*dot2 w SB.v^2 + SB.σ⁻¹^2*dot2 w SB.v'^2) /
            (SB.σ^2*dot2 w SB.v^2) =
            1 + dot2 w SB.v'^2/(SB.σ^4*dot2 w SB.v^2) := by
          field_simp [hσBp.ne', hdwv_ne]
        rw [hrew]
        have hσ4 : (7/8:ℝ)^4*μ^4 ≤ SB.σ^4 := by
          have h2 : ((7/8:ℝ) * μ)^2 ≤ SB.σ^2 := by nlinarith only [hσB_lb, hμ_pos]
          nlinarith only [h2, hμ_pos]
        have hd2 : (2*μ)⁻¹ / 4 ≤ dot2 w SB.v^2 := by
          rw [← sq_abs]
          have h := pow_le_pow_left₀ (by positivity) hdwv_κ 2
          rw [div_pow, hκ_sq] at h
          linarith only [h]
        have hden : (7/8:ℝ)^4/8*μ^3 ≤ SB.σ^4*dot2 w SB.v^2 := by
          have h1 := mul_le_mul hσ4 hd2 (by positivity) (pow_nonneg hσBp.le 4)
          have h2 : (7/8:ℝ)^4*μ^4*((2*μ)⁻¹ / 4) =
              (7/8:ℝ)^4/8*μ^3 := by field_simp [hμ_pos.ne']; ring
          linarith only [h1, h2]
        have hden_pos : 0 < SB.σ^4*dot2 w SB.v^2 :=
          mul_pos (pow_pos hσBp 4) (by rw [← sq_abs]; exact pow_pos hdwv_pos 2)
        have hfrac : dot2 w SB.v'^2/(SB.σ^4*dot2 w SB.v^2) ≤ 4/μ := by
          rw [div_le_div_iff₀ hden_pos hμ_pos]
          have hμ2 : (64:ℝ)^2 ≤ μ^2 := by nlinarith only [hμ]
          have hμ3 : μ^3 = μ * μ^2 := by ring
          have hbig : μ ≤ 4*((7/8:ℝ)^4/8*μ^3) := by
            nlinarith only [hμ2, hμ3, hμ_pos]
          nlinarith only [hwv'_sq, hden, hbig, hμ_pos]
        linarith only [hfrac]
      have hlog2 : Real.log (norm2 (B *ᵥ w)^2/(SB.σ * |dot2 w SB.v|)^2) =
          2*(Real.log (norm2 (B *ᵥ w)) - Real.log (SB.σ * |dot2 w SB.v|)) := by
        rw [Real.log_div (pow_ne_zero 2 hBw_pos.ne') (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast; ring
      have hnn := Real.log_nonneg hratio_ge
      have hub : Real.log (norm2 (B *ᵥ w)^2/(SB.σ * |dot2 w SB.v|)^2) ≤ 4/μ :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hratio_ge)).trans
          (by linarith only [hratio_le])
      have h4_eq : 4/μ = 2*(2/μ) := by ring
      rw [abs_of_nonneg (by linarith only [hnn, hlog2])]
      linarith only [hub, hlog2, h4_eq]
    have hpart2 : |Real.log (|dot2 w SB.v| / c)| ≤ 32/μ := by
      set t : ℝ := |dot2 w SB.v| / c - 1
      have ht : |t| ≤ 1/2 :=
        hdwv_ratio.trans (by rw [div_le_div_iff₀ hμ_pos (by norm_num)]; linarith only [hμ])
      rw [show |dot2 w SB.v| / c = 1 + t by dsimp only [t]; ring]
      have h32 : 2*(16/μ) = 32/μ := by ring
      exact (abs_log_one_add_le_two_mul ht).trans (by linarith only [hdwv_ratio, h32])
    have hsplit : Real.log (norm2 (B *ᵥ w)) - Real.log SB.σ - Real.log c =
        (Real.log (norm2 (B *ᵥ w)) - Real.log (SB.σ * |dot2 w SB.v|)) +
          Real.log (|dot2 w SB.v| / c) := by
      rw [Real.log_mul hσBp.ne' hdwv_pos.ne', Real.log_div hdwv_pos.ne' hcp.ne']; ring
    rw [hsplit]
    have h34 : 2/μ + 32/μ = 34/μ := by ring
    exact (abs_add_le _ _).trans (by linarith only [hpart1, hpart2, h34])
  exact ⟨hBw_lb_κ, hgrow, hang, hlog⟩
private theorem area_orth_decomp {a b : Fin 2 → ℝ} (ha : 0 < norm2 a) (hdet : |det2 a b| = 1) :
    let τ := dot2 b a / normSq2 a
    let r := b - τ • a
    dot2 r a = 0 ∧ norm2 r = (norm2 a)⁻¹ ∧ normSq2 b = τ^2*normSq2 a + normSq2 r := by
  intro τ r
  have ha2 : 0 < normSq2 a := by rw [← norm2_sq]; positivity
  have horth : dot2 r a = 0 := by
    dsimp only [r, τ]
    have hsub : dot2 (b - (dot2 b a / normSq2 a) • a) a =
        dot2 b a - (dot2 b a / normSq2 a) * dot2 a a := by
      unfold dot2; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, dot2_self, div_mul_cancel₀ _ ha2.ne', sub_self]
  have hnorm_r : norm2 r = (norm2 a)⁻¹ := by
    have hdet_ar : det2 a r = det2 a b := by
      unfold det2 r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have harea : normSq2 a * normSq2 r = det2 a r^2 + dot2 r a^2 := by
      unfold det2 normSq2 dot2; ring
    rw [horth, hdet_ar, ← sq_abs (det2 a b), hdet] at harea
    have hsq : (norm2 a * norm2 r)^2 = 1 := by
      rw [mul_pow, norm2_sq, norm2_sq]; linarith
    have hmul : norm2 a * norm2 r = 1 := by
      nlinarith [mul_nonneg ha.le (norm2_nonneg r)]
    exact eq_inv_of_mul_eq_one_right hmul
  have hpyth : normSq2 b = τ^2*normSq2 a + normSq2 r := by
    have hb_eq : b = τ • a + r := by dsimp only [r]; abel
    conv_lhs => rw [hb_eq]
    rw [← dot2_self, dot2_add_left, dot2_add_right, dot2_add_right,
      dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
      dot2_self, dot2_self, dot2_comm a r, horth]
    ring
  exact ⟨horth, hnorm_r, hpyth⟩
theorem avalanche_principle_sl2 {n:ℕ} (hn : 2 ≤ n)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ) {μ:ℝ} (hμ : 64 ≤ μ)
    (hdet : ∀ j, (A j).det = 1)
    (hnorm : ∀ j, μ ≤ ‖A j‖)
    (hpair : ∀ (j:ℕ) (hj : j + 1 < n),
      (Real.sqrt μ)⁻¹ * ‖A ⟨j + 1, hj⟩‖ * ‖A ⟨j, by omega⟩‖ ≤
        ‖A ⟨j + 1, hj⟩ * A ⟨j, by omega⟩‖) :
    |Real.log ‖finMatProd A‖ +
      (∑ j : Fin (n - 2), Real.log ‖A ⟨j.1 + 1, by omega⟩‖) -
      (∑ j : Fin (n - 1), Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖)| ≤
      40*(n:ℝ) / μ := by
  have hμ_pos : 0 < μ := by linarith
  let S : ∀ j : Fin n, SL2SVD (A j) := fun j => sl2SVD (hdet j)
  let κ : ℝ := (Real.sqrt (2*μ))⁻¹
  have hκ_pos : 0 < κ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hκ_sq : κ^2 = (2*μ)⁻¹ := by dsimp only [κ]; rw [inv_pow, Real.sq_sqrt (by linarith)]
  let δ : ℝ := 4/(κ * μ^2)
  have hδ_pos : 0 < δ := by positivity
  let c : Fin (n - 1) → ℝ := fun j => |dot2 (S ⟨j.1, by omega⟩).u (S ⟨j.1 + 1, by omega⟩).v|
  have hσ_all : ∀ j : Fin n,
      (7/8:ℝ) * μ ≤ (S j).σ ∧ (S j).σ ≤ ‖A j‖ ∧ |Real.log ‖A j‖ - Real.log (S j).σ| ≤ 1/μ :=
    fun j => svd_sigma_bounds (S j) hμ (hnorm j)
  have hpair_all : ∀ j : Fin (n - 1),
      κ ≤ c j ∧ c j ≤ 1 ∧
      |Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖ -
        Real.log (S ⟨j.1 + 1, by omega⟩).σ - Real.log (S ⟨j.1, by omega⟩).σ -
        Real.log (c j)| ≤ 1/μ := fun j =>
    avalanche_pair_bounds (S ⟨j.1, by omega⟩) (S ⟨j.1 + 1, by omega⟩) hμ (hdet _) (hdet _)
      (hnorm _) (hnorm _) (hpair j.1 (by omega))
  let P : ∀ k:ℕ, k < n → Matrix (Fin 2) (Fin 2) ℝ := fun k hk =>
    finMatProd (fun i : Fin (k + 1) => A ⟨i.1, by omega⟩)
  have hP_zero : P 0 (by omega) = A ⟨0, by omega⟩ := by simp [P, finMatProd]
  have hP_succ : ∀ (k:ℕ) (hk : k + 1 < n),
      P (k + 1) hk = A ⟨k + 1, hk⟩ * P k (by omega) := fun k hk => by simp [P, finMatProd]
  have hP_last : P (n - 1) (by omega) = finMatProd A :=
    finMatProd_congr (by omega) _ _ fun _ => rfl
  let a : ∀ k:ℕ, k < n → (Fin 2 → ℝ) := fun k hk => P k hk *ᵥ (S ⟨0, by omega⟩).v
  let b : ∀ k:ℕ, k < n → (Fin 2 → ℝ) := fun k hk => P k hk *ᵥ (S ⟨0, by omega⟩).v'
  have hdet_v : |det2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v'| = 1 := by
    have h1 : det2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v'^2 =
        normSq2 (S ⟨0, by omega⟩).v * normSq2 (S ⟨0, by omega⟩).v' -
        dot2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v'^2 := by
      unfold det2 normSq2 dot2; ring
    rw [(S ⟨0, by omega⟩).hv, (S ⟨0, by omega⟩).hv', (S ⟨0, by omega⟩).hv_orth] at h1
    have hsq : |det2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v'|^2 = 1 := by
      rw [sq_abs]; linarith only [h1]
    nlinarith only [hsq, abs_nonneg (det2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v')]
  have hdet_ab : ∀ (k:ℕ) (hk : k < n), |det2 (a k hk) (b k hk)| = 1 := fun k hk => by
    dsimp only [a, b]
    rw [det2_mulVec, det_finMatProd _ (fun _ => hdet _), one_mul, hdet_v]
  let fσ : ℕ → ℝ := fun j => if h : j < n then Real.log (S ⟨j, h⟩).σ else 0
  let fc : ℕ → ℝ := fun j => if h : j < n - 1 then Real.log (c ⟨j, h⟩) else 0
  let τ : ∀ k:ℕ, k < n → ℝ := fun k hk => dot2 (b k hk) (a k hk) / normSq2 (a k hk)
  have hind : ∀ (k:ℕ) (hk : k < n),
      (2:ℝ)^k * ((7/8:ℝ) * μ) ≤ norm2 (a k hk) ∧
      |dot2 (a k hk) (S ⟨k, hk⟩).u'| ≤ δ * norm2 (a k hk) ∧
      |Real.log (norm2 (a k hk)) -
        (∑ j ∈ Finset.range (k + 1), fσ j) -
        (∑ j ∈ Finset.range k, fc j)| ≤ 34*(k:ℝ) / μ ∧
      |τ k hk| ≤ (4/(κ * μ^2)) * (1 - (1/4:ℝ)^k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have ha0 : a 0 hk = (S ⟨0, hk⟩).σ • (S ⟨0, hk⟩).u := by
        dsimp only [a]; rw [hP_zero]; exact (S ⟨0, hk⟩).map_v
      have hb0 : b 0 hk = (S ⟨0, hk⟩).σ⁻¹ • (S ⟨0, hk⟩).u' := by
        dsimp only [b]; rw [hP_zero]; exact (S ⟨0, hk⟩).map_v'
      have hna0 : norm2 (a 0 hk) = (S ⟨0, hk⟩).σ := by
        rw [ha0, norm2_smul, abs_of_pos (zero_lt_one.trans_le (S ⟨0, hk⟩).hσ)]
        unfold norm2; rw [(S ⟨0, hk⟩).hu, Real.sqrt_one, mul_one]
      have hτ0 : τ 0 hk = 0 := by
        dsimp only [τ]
        rw [ha0, hb0, dot2_smul_left, dot2_smul_right, dot2_comm (S ⟨0, hk⟩).u',
          (S ⟨0, hk⟩).hu_orth, mul_zero, mul_zero, zero_div]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hna0, pow_zero, one_mul]; exact (hσ_all ⟨0, hk⟩).1
      · rw [ha0, dot2_smul_left, (S ⟨0, hk⟩).hu_orth, mul_zero, abs_zero]
        exact mul_nonneg hδ_pos.le (norm2_nonneg _)
      · rw [hna0]; simp [fσ, hk]
      · simp [hτ0]
    | succ k ih =>
      intro hk
      obtain ⟨hna_k, hang_k, hlog_k, hτ_k⟩ := ih (by omega)
      have hna_k_pos : 0 < norm2 (a k (by omega)) := lt_of_lt_of_le (by positivity) hna_k
      let w : Fin 2 → ℝ := (norm2 (a k (by omega)))⁻¹ • a k (by omega)
      have hw_norm : normSq2 w = 1 := by
        dsimp only [w]; rw [normSq2_smul, inv_pow, ← norm2_sq]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hna_k_pos.ne')
      have hw_perp : |dot2 w (S ⟨k, by omega⟩).u'| ≤ δ := by
        dsimp only [w]
        rw [dot2_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hna_k_pos),
          inv_mul_le_iff₀ hna_k_pos, mul_comm]
        exact hang_k
      obtain ⟨hBw_κ, hBw_2, hBw_ang, hBw_log⟩ :=
        avalanche_angle_step (S ⟨k, by omega⟩) (S ⟨k + 1, hk⟩) hμ (hσ_all ⟨k + 1, hk⟩).1
          hw_norm hw_perp (hpair_all ⟨k, by omega⟩).1 (hpair_all ⟨k, by omega⟩).2.1
      have hBw_pos : 0 < norm2 (A ⟨k + 1, hk⟩ *ᵥ w) := by linarith only [hBw_2]
      have ha_step : a (k + 1) hk = norm2 (a k (by omega)) • (A ⟨k + 1, hk⟩ *ᵥ w) := by
        dsimp only [a, w]
        rw [hP_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, smul_smul,
          mul_inv_cancel₀ hna_k_pos.ne', one_smul]
      have hna1_eq : norm2 (a (k + 1) hk) =
          norm2 (a k (by omega)) * norm2 (A ⟨k + 1, hk⟩ *ᵥ w) := by
        rw [ha_step, norm2_smul, abs_of_pos hna_k_pos]
      have hna1_pos : 0 < norm2 (a (k + 1) hk) := hna1_eq ▸ mul_pos hna_k_pos hBw_pos
      have hna1_lb : (2:ℝ)^(k + 1) * ((7/8:ℝ) * μ) ≤ norm2 (a (k + 1) hk) := by
        rw [hna1_eq, pow_succ]
        have hmul := mul_le_mul hna_k hBw_2 (by norm_num) hna_k_pos.le
        linarith only [hmul]
      have hang1 : |dot2 (a (k + 1) hk) (S ⟨k + 1, hk⟩).u'| ≤ δ * norm2 (a (k + 1) hk) := by
        rw [hna1_eq, ha_step, dot2_smul_left, abs_mul, abs_of_pos hna_k_pos]
        have hmul := mul_le_mul_of_nonneg_left hBw_ang hna_k_pos.le
        linarith only [hmul]
      have hlog1 : |Real.log (norm2 (a (k + 1) hk)) -
          (∑ j ∈ Finset.range (k + 1 + 1), fσ j) -
          (∑ j ∈ Finset.range (k + 1), fc j)| ≤
            34*((k + 1:ℕ):ℝ) / μ := by
        rw [hna1_eq, Real.log_mul hna_k_pos.ne' hBw_pos.ne', Finset.sum_range_succ fσ (k + 1),
          Finset.sum_range_succ fc k]
        have hfσ_eq : fσ (k + 1) = Real.log (S ⟨k + 1, hk⟩).σ := by simp [fσ, hk]
        have hfc_eq : fc k = Real.log (c ⟨k, by omega⟩) := by simp [fc, show k < n - 1 by omega]
        rw [hfσ_eq, hfc_eq]
        have hrew : Real.log (norm2 (a k (by omega))) + Real.log (norm2 (A ⟨k + 1, hk⟩ *ᵥ w)) -
            ((∑ j ∈ Finset.range (k + 1), fσ j) + Real.log (S ⟨k + 1, hk⟩).σ) -
            ((∑ j ∈ Finset.range k, fc j) + Real.log (c ⟨k, by omega⟩)) =
            (Real.log (norm2 (a k (by omega))) -
              (∑ j ∈ Finset.range (k + 1), fσ j) - (∑ j ∈ Finset.range k, fc j)) +
            (Real.log (norm2 (A ⟨k + 1, hk⟩ *ᵥ w)) - Real.log (S ⟨k + 1, hk⟩).σ -
              Real.log (c ⟨k, by omega⟩)) := by ring
        rw [hrew, show 34*((k + 1:ℕ):ℝ) / μ = 34*(k:ℝ) / μ + 34/μ by push_cast; ring]
        exact (abs_add_le _ _).trans (add_le_add hlog_k hBw_log)
      have hτ1 : |τ (k + 1) hk| ≤ (4/(κ * μ^2)) * (1 - (1/4:ℝ)^(k + 1)) := by
        let rk : Fin 2 → ℝ := b k (by omega) - (τ k (by omega)) • a k (by omega)
        obtain ⟨-, hrk_norm, -⟩ := area_orth_decomp hna_k_pos (hdet_ab k (by omega))
        change norm2 rk = (norm2 (a k (by omega)))⁻¹ at hrk_norm
        have hb_step : b (k + 1) hk = (τ k (by omega)) • a (k + 1) hk + A ⟨k + 1, hk⟩ *ᵥ rk := by
          have hbk : b k (by omega) = (τ k (by omega)) • a k (by omega) + rk := by
            dsimp only [rk]; abel
          dsimp only [b, a]
          rw [hP_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          conv_lhs => rw [show P k (by omega) *ᵥ (S ⟨0, by omega⟩).v' =
            (τ k (by omega)) • (P k (by omega) *ᵥ (S ⟨0, by omega⟩).v) + rk from hbk]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        have hdiff_eq : τ (k + 1) hk - τ k (by omega) =
            dot2 (A ⟨k + 1, hk⟩ *ᵥ rk) (a (k + 1) hk) / normSq2 (a (k + 1) hk) := by
          dsimp only [τ]
          rw [hb_step, dot2_add_left, dot2_smul_left, dot2_self, add_div,
            mul_div_cancel_right₀ _ (by rw [← norm2_sq]; exact pow_ne_zero 2 hna1_pos.ne')]
          ring
        have hna1_sq_pos : 0 < normSq2 (a (k + 1) hk) := by rw [← norm2_sq]; positivity
        have hτ_diff : |τ (k + 1) hk - τ k (by omega)| ≤
            (S ⟨k + 1, hk⟩).σ / (norm2 (a k (by omega)) * norm2 (a (k + 1) hk)) := by
          rw [hdiff_eq, abs_div, abs_of_pos hna1_sq_pos]
          calc |dot2 (A ⟨k + 1, hk⟩ *ᵥ rk) (a (k + 1) hk)| / normSq2 (a (k + 1) hk)
              ≤ (norm2 (A ⟨k + 1, hk⟩ *ᵥ rk) * norm2 (a (k + 1) hk)) / normSq2 (a (k + 1) hk) :=
                div_le_div_of_nonneg_right (abs_dot2_le _ _) hna1_sq_pos.le
            _ ≤ ((S ⟨k + 1, hk⟩).σ * norm2 rk * norm2 (a (k + 1) hk)) / normSq2 (a (k + 1) hk) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ((S ⟨k + 1, hk⟩).norm2_mulVec_le rk)
                    (norm2_nonneg _)) hna1_sq_pos.le
            _ = (S ⟨k + 1, hk⟩).σ / (norm2 (a k (by omega)) * norm2 (a (k + 1) hk)) := by
                rw [hrk_norm, ← norm2_sq]
                field_simp [hna_k_pos.ne', hna1_pos.ne']
        have hna1_vs_na : (S ⟨k + 1, hk⟩).σ * (κ / 2) * norm2 (a k (by omega)) ≤
            norm2 (a (k + 1) hk) := by
          rw [hna1_eq]
          have hmul := mul_le_mul_of_nonneg_left hBw_κ hna_k_pos.le
          linarith only [hmul]
        have hstep_bd : (S ⟨k + 1, hk⟩).σ / (norm2 (a k (by omega)) * norm2 (a (k + 1) hk)) ≤
            (4/(κ * μ^2)) * (3/4:ℝ) * (1/4:ℝ)^k := by
          have h1 : (S ⟨k + 1, hk⟩).σ / (norm2 (a k (by omega)) * norm2 (a (k + 1) hk)) ≤
              2/(κ * norm2 (a k (by omega))^2) := by
            rw [div_le_div_iff₀ (mul_pos hna_k_pos hna1_pos) (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hna1_vs_na
              (show 0 ≤ 2*norm2 (a k (by omega)) by positivity)
            linarith only [hmul]
          have h2 : (4:ℝ)^k * (49/64*μ^2) ≤ norm2 (a k (by omega))^2 := by
            have hsq := pow_le_pow_left₀ (by positivity) hna_k 2
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul] at hsq
            norm_num at hsq; exact hsq
          have h3 : 2/(κ * norm2 (a k (by omega))^2) ≤
              (4/(κ * μ^2)) * (3/4:ℝ) * (1/4:ℝ)^k := by
            rw [show (4/(κ * μ^2)) * (3/4:ℝ) * (1/4:ℝ)^k =
                3/(κ * (4:ℝ)^k * μ^2) by
              rw [one_div, inv_pow]; field_simp [hκ_pos.ne', hμ_pos.ne'],
              div_le_div_iff₀ (by positivity) (by positivity)]
            have h4k : (0:ℝ) < (4:ℝ)^k := by positivity
            have hpos := mul_pos hκ_pos (mul_pos h4k (pow_pos hμ_pos 2))
            have hmul := mul_le_mul_of_nonneg_left h2 hκ_pos.le
            nlinarith only [hmul, hpos]
          exact h1.trans h3
        have htri : |τ (k + 1) hk| ≤ |τ k (by omega)| + |τ (k + 1) hk - τ k (by omega)| := by
          simpa [add_sub_cancel] using abs_add_le (τ k (by omega)) (τ (k + 1) hk - τ k (by omega))
        calc |τ (k + 1) hk|
            ≤ (4/(κ * μ^2)) * (1 - (1/4:ℝ)^k) +
                (4/(κ * μ^2)) * (3/4:ℝ) * (1/4:ℝ)^k :=
              htri.trans (add_le_add hτ_k (hτ_diff.trans hstep_bd))
          _ = (4/(κ * μ^2)) * (1 - (1/4:ℝ)^(k + 1)) := by rw [pow_succ]; ring
      exact ⟨hna1_lb, hang1, hlog1, hτ1⟩
  have hlast_lt : n - 1 < n := by omega
  obtain ⟨hna_last, -, hlog_a_last, hτ_last⟩ := hind (n - 1) hlast_lt
  have hna_last_pos : 0 < norm2 (a (n - 1) hlast_lt) := lt_of_lt_of_le (by positivity) hna_last
  have hlog_P_vs_a : |Real.log ‖finMatProd A‖ - Real.log (norm2 (a (n - 1) hlast_lt))| ≤ 1/μ := by
    have hP_pos : 0 < ‖finMatProd A‖ :=
      zero_lt_one.trans_le (one_le_norm_of_det_eq_one (det_finMatProd A hdet))
    have hfr_P : ‖finMatProd A‖^2 =
        normSq2 (a (n - 1) hlast_lt) + normSq2 (b (n - 1) hlast_lt) := by
      dsimp only [a, b]; rw [hP_last]
      exact frobenius_norm_sq_eq_onb2 (finMatProd A) (S ⟨0, by omega⟩).hv
        (S ⟨0, by omega⟩).hv' (S ⟨0, by omega⟩).hv_orth
    have hτ_le : |τ (n - 1) hlast_lt| ≤ 4/(κ * μ^2) := by
      have hnn : (0:ℝ) ≤ (1/4:ℝ)^(n - 1) := by positivity
      have h4pos : 0 < 4/(κ * μ^2) := by positivity
      nlinarith only [hτ_last, hnn, h4pos]
    obtain ⟨-, hrL_norm, hrL_sq⟩ := area_orth_decomp hna_last_pos (hdet_ab (n - 1) hlast_lt)
    have hrL_norm_sq : normSq2 (b (n - 1) hlast_lt - (τ (n - 1) hlast_lt) • a (n - 1) hlast_lt) =
        (normSq2 (a (n - 1) hlast_lt))⁻¹ := by
      rw [← norm2_sq, hrL_norm, inv_pow, norm2_sq]
    have hratio_ge : 1 ≤ ‖finMatProd A‖^2/normSq2 (a (n - 1) hlast_lt) := by
      rw [one_le_div (by rw [← norm2_sq]; positivity), hfr_P]
      linarith only [normSq2_nonneg (b (n - 1) hlast_lt)]
    have hratio_le : ‖finMatProd A‖^2/normSq2 (a (n - 1) hlast_lt) ≤ 1 + 2/μ := by
      rw [hfr_P, hrL_sq, hrL_norm_sq]
      have hna_sq_pos : 0 < normSq2 (a (n - 1) hlast_lt) := by rw [← norm2_sq]; positivity
      have hrew : (normSq2 (a (n - 1) hlast_lt) +
          (τ (n - 1) hlast_lt^2*normSq2 (a (n - 1) hlast_lt) +
            (normSq2 (a (n - 1) hlast_lt))⁻¹)) / normSq2 (a (n - 1) hlast_lt) =
          1 + τ (n - 1) hlast_lt^2 + (normSq2 (a (n - 1) hlast_lt)^2)⁻¹ := by
        field_simp [hna_sq_pos.ne']; ring
      rw [hrew]
      have hτ2 : τ (n - 1) hlast_lt^2 ≤ 1/μ := by
        rw [← sq_abs]
        calc |τ (n - 1) hlast_lt|^2 ≤ (4/(κ * μ^2))^2 :=
              pow_le_pow_left₀ (abs_nonneg _) hτ_le 2
          _ = 32/μ^3 := by
              rw [div_pow, mul_pow, hκ_sq]; field_simp [hμ_pos.ne']; ring
          _ ≤ 1/μ := by
              rw [div_le_div_iff₀ (pow_pos hμ_pos 3) hμ_pos]
              have hμ2 : (64:ℝ)^2 ≤ μ^2 := pow_le_pow_left₀ (by norm_num) hμ 2
              have hμ3 : μ^3 = μ * μ^2 := by ring
              nlinarith only [hμ2, hμ3, hμ_pos]
      have hna_ge : (7/8:ℝ) * μ ≤ norm2 (a (n - 1) hlast_lt) := by
        have h1 : (1:ℝ) ≤ (2:ℝ)^(n - 1) := one_le_pow₀ (by norm_num)
        nlinarith only [hna_last, h1, hμ_pos]
      have hinv4 : (normSq2 (a (n - 1) hlast_lt)^2)⁻¹ ≤ 1/μ := by
        rw [← norm2_sq, ← pow_mul, inv_le_iff_one_le_mul₀ (pow_pos hna_last_pos 4),
          one_div, inv_mul_eq_div, le_div_iff₀ hμ_pos]
        have h2 : ((7/8:ℝ) * μ)^2 ≤ norm2 (a (n - 1) hlast_lt)^2 := by
          nlinarith only [hna_ge, hμ_pos]
        have h4 : ((7/8:ℝ) * μ)^4 ≤ norm2 (a (n - 1) hlast_lt)^4 := by
          nlinarith only [h2, hμ_pos]
        have hμ3 : (64:ℝ)^3 ≤ μ^3 := pow_le_pow_left₀ (by norm_num) hμ 3
        have hμ4 : μ^4 = μ * μ^3 := by ring
        nlinarith only [h4, hμ3, hμ4, hμ_pos]
      have h2μ : 1/μ + 1/μ = 2/μ := by ring
      linarith only [hτ2, hinv4, h2μ]
    have hlog2 : Real.log (‖finMatProd A‖^2/normSq2 (a (n - 1) hlast_lt)) =
        2*(Real.log ‖finMatProd A‖ - Real.log (norm2 (a (n - 1) hlast_lt))) := by
      rw [← norm2_sq, Real.log_div (pow_ne_zero 2 hP_pos.ne') (pow_ne_zero 2 hna_last_pos.ne'),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    have hnn := Real.log_nonneg hratio_ge
    have hub : Real.log (‖finMatProd A‖^2/normSq2 (a (n - 1) hlast_lt)) ≤ 2/μ :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hratio_ge)).trans
        (by linarith only [hratio_le])
    have h2_eq : 2/μ = 2*(1/μ) := by ring
    rw [abs_of_nonneg (by linarith only [hnn, hlog2])]
    linarith only [hub, hlog2, h2_eq]
  have hsum_σ_split :
      (∑ j : Fin (n - 1), Real.log (S ⟨j.1 + 1, by omega⟩).σ) +
      (∑ j : Fin (n - 1), Real.log (S ⟨j.1, by omega⟩).σ) -
      (∑ j : Fin (n - 2), Real.log (S ⟨j.1 + 1, by omega⟩).σ) =
      ∑ j ∈ Finset.range (n - 1 + 1), fσ j := by
    have h1 : ∑ j : Fin (n - 1), Real.log (S ⟨j.1 + 1, by omega⟩).σ =
        (∑ j : Fin (n - 2), Real.log (S ⟨j.1 + 1, by omega⟩).σ) + fσ (n - 1) := by
      have ha1 : ∑ j : Fin (n - 1), Real.log (S ⟨j.1 + 1, by omega⟩).σ =
          ∑ j ∈ Finset.range (n - 1), fσ (j + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => fσ (j + 1))]
        refine Finset.sum_congr rfl fun j _ => by simp [fσ, show j.1 + 1 < n by omega]
      have ha2 : ∑ j : Fin (n - 2), Real.log (S ⟨j.1 + 1, by omega⟩).σ =
          ∑ j ∈ Finset.range (n - 2), fσ (j + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => fσ (j + 1))]
        refine Finset.sum_congr rfl fun j _ => by simp [fσ, show j.1 + 1 < n by omega]
      rw [ha1, ha2, show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ,
        show n - 2 + 1 = n - 1 by omega]
    have h2 : ∑ j : Fin (n - 1), Real.log (S ⟨j.1, by omega⟩).σ =
        ∑ j ∈ Finset.range (n - 1), fσ j := by
      rw [← Fin.sum_univ_eq_sum_range fσ]
      refine Finset.sum_congr rfl fun j _ => by simp [fσ, show j.1 < n by omega]
    rw [h1, h2, Finset.sum_range_succ]
    ring
  have hsum_c : ∑ j : Fin (n - 1), Real.log (c j) =
      ∑ j ∈ Finset.range (n - 1), fc j := by
    rw [← Fin.sum_univ_eq_sum_range fc]
    refine Finset.sum_congr rfl fun j _ => by simp [fc, j.2]
  set T1 : ℝ := Real.log ‖finMatProd A‖ - Real.log (norm2 (a (n - 1) hlast_lt))
  set T2 : ℝ := Real.log (norm2 (a (n - 1) hlast_lt)) -
      (∑ j ∈ Finset.range (n - 1 + 1), fσ j) -
      (∑ j ∈ Finset.range (n - 1), fc j)
  set T3 : ℝ := ∑ j : Fin (n - 2),
      (Real.log ‖A ⟨j.1 + 1, by omega⟩‖ - Real.log (S ⟨j.1 + 1, by omega⟩).σ)
  set T4 : ℝ := ∑ j : Fin (n - 1),
      (Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖ -
        Real.log (S ⟨j.1 + 1, by omega⟩).σ - Real.log (S ⟨j.1, by omega⟩).σ - Real.log (c j))
  have htarget_eq : Real.log ‖finMatProd A‖ +
      (∑ j : Fin (n - 2), Real.log ‖A ⟨j.1 + 1, by omega⟩‖) -
      (∑ j : Fin (n - 1), Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖) =
      T1 + T2 + T3 - T4 := by
    dsimp only [T1, T2, T3, T4]
    simp only [Finset.sum_sub_distrib, ← hsum_c]
    linarith only [hsum_σ_split]
  rw [htarget_eq]
  have hT3 : |T3| ≤ ((n - 2:ℕ):ℝ) / μ := by
    dsimp only [T3]
    calc |∑ j : Fin (n - 2), _|
        ≤ ∑ j : Fin (n - 2),
            |Real.log ‖A ⟨j.1 + 1, by omega⟩‖ - Real.log (S ⟨j.1 + 1, by omega⟩).σ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n - 2), (1/μ) := Finset.sum_le_sum fun j _ => (hσ_all _).2.2
      _ = ((n - 2:ℕ):ℝ) / μ := by simp [Finset.sum_const]; ring
  have hT4 : |T4| ≤ ((n - 1:ℕ):ℝ) / μ := by
    dsimp only [T4]
    calc |∑ j : Fin (n - 1), _|
        ≤ ∑ j : Fin (n - 1), |Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖ -
            Real.log (S ⟨j.1 + 1, by omega⟩).σ - Real.log (S ⟨j.1, by omega⟩).σ -
            Real.log (c j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n - 1), (1/μ) := Finset.sum_le_sum fun j _ => (hpair_all j).2.2
      _ = ((n - 1:ℕ):ℝ) / μ := by simp [Finset.sum_const]; ring
  have htri : |T1 + T2 + T3 - T4| ≤ |T1| + |T2| + |T3| + |T4| := by
    calc |T1 + T2 + T3 - T4| ≤ |T1 + T2 + T3| + |T4| := abs_sub _ _
      _ ≤ |T1 + T2| + |T3| + |T4| := by linarith only [abs_add_le (T1 + T2) T3]
      _ ≤ |T1| + |T2| + |T3| + |T4| := by linarith only [abs_add_le T1 T2]
  have hn1 : ((n - 1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hn2 : ((n - 2:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 2
  have hn_ge2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  calc |T1 + T2 + T3 - T4|
      ≤ 1/μ + 34*((n - 1:ℕ):ℝ) / μ + ((n - 2:ℕ):ℝ) / μ + ((n - 1:ℕ):ℝ) / μ := by
        linarith only [htri, hlog_P_vs_a, hlog_a_last, hT3, hT4]
    _ = (1 + 34*((n - 1:ℕ):ℝ) + ((n - 2:ℕ):ℝ) + ((n - 1:ℕ):ℝ)) / μ := by ring
    _ ≤ 40*(n:ℝ) / μ := by gcongr; linarith only [hn1, hn2, hn_ge2]
end Avalanche
end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
open Complex Matrix MeasureTheory Filter Topology Polynomial
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open scoped Matrix.Norms.Frobenius
section PolynomialFourier
noncomputable abbrev e2pi (t:ℝ) : ℂ := Complex.exp (2*Real.pi * t * I)
theorem norm_e2pi (t:ℝ) : ‖e2pi t‖ = 1 := by
  unfold e2pi
  rw [show (2:ℂ) * Real.pi * t * I = ((2*Real.pi * t:ℝ):ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
theorem e2pi_add (s t:ℝ) : e2pi (s + t) = e2pi s * e2pi t := by
  unfold e2pi; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem e2pi_zero : e2pi 0 = 1 := by simp [e2pi]
theorem e2pi_neg (t:ℝ) : e2pi (-t) = (e2pi t)⁻¹ := by
  unfold e2pi; rw [← Complex.exp_neg]; congr 1; push_cast; ring
theorem conj_e2pi (t:ℝ) : starRingEnd ℂ (e2pi t) = e2pi (-t) := by
  unfold e2pi
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]
theorem e2pi_nat_mul (n:ℕ) (t:ℝ) : e2pi ((n:ℝ) * t) = e2pi t^n := by
  unfold e2pi
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem integral_e2pi_int (k:ℤ) :
    (∫ x in (0:ℝ)..1, e2pi ((k:ℝ) * x)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [e2pi_zero]
  · have hc : (2*Real.pi * (k:ℂ) * I) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        · exact_mod_cast hk
      · exact Complex.I_ne_zero
    have hfun : (fun x : ℝ => e2pi ((k:ℝ) * x)) =
        fun x : ℝ => Complex.exp ((2*Real.pi * (k:ℂ) * I) * (x:ℂ)) := by
      funext x; unfold e2pi; congr 1; push_cast; ring
    rw [hfun]
    have hderiv : ∀ x ∈ Set.uIcc (0:ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp ((2*Real.pi * (k:ℂ) * I) * (t:ℂ)) /
            (2*Real.pi * (k:ℂ) * I))
          (Complex.exp ((2*Real.pi * (k:ℂ) * I) * (x:ℂ))) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => (2*Real.pi * (k:ℂ) * I) * (t:ℂ))
          (2*Real.pi * (k:ℂ) * I) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2*Real.pi * (k:ℂ) * I)
      have h2 := h1.cexp.div_const (2*Real.pi * (k:ℂ) * I)
      rwa [mul_div_cancel_right₀ _ hc] at h2
    have hint : IntervalIntegrable
        (fun x : ℝ => Complex.exp ((2*Real.pi * (k:ℂ) * I) * (x:ℂ))) volume 0 1 :=
      (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (2*Real.pi * (k:ℂ) * I) = 1 := by
      rw [show (2:ℂ) * Real.pi * (k:ℂ) * I = (k:ℂ) * (2*Real.pi * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1]
private theorem eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z:ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
  map_sum (Polynomial.evalRingHom z) f s
noncomputable def hermanPolyMat (α V E:ℝ) (n:ℕ) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  !![C (E:ℂ) * X - C (V:ℂ) *
      (C (e2pi ((n:ℝ) * α)) * X^2 + C (e2pi (-((n:ℝ) * α)))), -X; X, 0]
noncomputable def hermanPolyProd (α V E:ℝ) : ℕ → Matrix (Fin 2) (Fin 2) (Polynomial ℂ)
  | 0 => 1
  | n + 1 => hermanPolyMat α V E n * hermanPolyProd α V E n
theorem eval_hermanPolyMat (α V E:ℝ) (n:ℕ) (z:ℂ) (i j : Fin 2) :
    (hermanPolyMat α V E n i j).eval z = hermanMatrix α V E n z i j := by
  fin_cases i <;> fin_cases j <;> simp [hermanPolyMat, hermanMatrix, e2pi]
  · ring_nf
theorem eval_hermanPolyProd (α V E:ℝ) (N:ℕ) (z:ℂ) (i j : Fin 2) :
    (hermanPolyProd α V E N i j).eval z = hermanProd α V E N z i j := by
  induction N generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [hermanPolyProd, hermanProd]
  | succ N ih =>
    simp only [hermanPolyProd, hermanProd, Matrix.mul_apply, Fin.sum_univ_two,
      Polynomial.eval_add, Polynomial.eval_mul, eval_hermanPolyMat, ih]
theorem natDegree_hermanPolyMat_le (α V E:ℝ) (n:ℕ) (i j : Fin 2) :
    (hermanPolyMat α V E n i j).natDegree ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp only [hermanPolyMat, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp [Polynomial.natDegree_neg]
  · simp
  · simp
theorem natDegree_hermanPolyProd_le (α V E:ℝ) (N:ℕ) (i j : Fin 2) :
    (hermanPolyProd α V E N i j).natDegree ≤ 2*N := by
  induction N generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [hermanPolyProd]
  | succ N ih =>
    simp only [hermanPolyProd, Matrix.mul_apply, Fin.sum_univ_two]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by
        have h1 := natDegree_hermanPolyMat_le α V E N i 0
        have h2 := ih 0 j
        omega)
    · exact Polynomial.natDegree_mul_le.trans (by
        have h1 := natDegree_hermanPolyMat_le α V E N i 1
        have h2 := ih 1 j
        omega)
noncomputable def conjRecip (D:ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range (D + 1), C (starRingEnd ℂ (p.coeff m)) * X^(D - m)
theorem natDegree_conjRecip_le (D:ℕ) (p : Polynomial ℂ) :
    (conjRecip D p).natDegree ≤ D := by
  unfold conjRecip
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
theorem eval_conjRecip_e2pi {D:ℕ} {p : Polynomial ℂ} (hdeg : p.natDegree ≤ D) (x:ℝ) :
    (conjRecip D p).eval (e2pi x) =
      e2pi x^D * starRingEnd ℂ (p.eval (e2pi x)) := by
  unfold conjRecip
  rw [eval_finset_sum_poly]
  have hpeval : p.eval (e2pi x) =
      ∑ m ∈ Finset.range (D + 1), p.coeff m * e2pi x^m :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (e2pi x)
  rw [hpeval, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmD : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_pow, conj_e2pi, e2pi_neg, inv_pow]
  have hene : e2pi x ≠ 0 := Complex.exp_ne_zero _
  have hpow : e2pi x^(D - m) = e2pi x^D * (e2pi x^m)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero m hene), ← pow_add, Nat.sub_add_cancel hmD]
  rw [hpow]
  ring
noncomputable def frobPoly (α V E:ℝ) (N:ℕ) : Polynomial ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    hermanPolyProd α V E N i j * conjRecip (2*N) (hermanPolyProd α V E N i j)
theorem natDegree_frobPoly_le (α V E:ℝ) (N:ℕ) :
    (frobPoly α V E N).natDegree ≤ 4*N := by
  unfold frobPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact Polynomial.natDegree_mul_le.trans (by
    have h1 := natDegree_hermanPolyProd_le α V E N i j
    have h2 := natDegree_conjRecip_le (2*N) (hermanPolyProd α V E N i j)
    omega)
theorem eval_frobPoly_e2pi (α V E:ℝ) (N:ℕ) (x:ℝ) :
    (frobPoly α V E N).eval (e2pi x) =
      e2pi x^(2*N) * ((‖almostMathieuCocycle α V x E N‖^2:ℝ):ℂ) := by
  unfold frobPoly
  rw [eval_finset_sum_poly]
  have hrow : ∀ i : Fin 2,
      (∑ j : Fin 2,
        hermanPolyProd α V E N i j *
          conjRecip (2*N) (hermanPolyProd α V E N i j)).eval (e2pi x) =
      ∑ j : Fin 2,
        e2pi x^(2*N) * ((almostMathieuCocycle α V x E N i j^2:ℝ):ℂ) := by
    intro i
    rw [eval_finset_sum_poly]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, eval_conjRecip_e2pi (natDegree_hermanPolyProd_le α V E N i j),
      eval_hermanPolyProd, hermanProd_exp]
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      ofRealHom_eq_coe, smul_eq_mul, map_mul, map_pow, Complex.conj_ofReal,
      conj_e2pi, e2pi_neg, inv_pow]
    have hene : e2pi x^N ≠ 0 := pow_ne_zero N (Complex.exp_ne_zero _)
    have hcancel : e2pi x^N * (e2pi x^N)⁻¹ = 1 := mul_inv_cancel₀ hene
    push_cast
    linear_combination e2pi x^(2*N) *
      ((almostMathieuCocycle α V x E N i j:ℂ)^2) * hcancel
  simp_rw [hrow, ← Finset.mul_sum, frobenius_norm_sq_fin_two]
  simp only [Fin.sum_univ_two]
  push_cast
  ring
theorem norm_eval_frobPoly_e2pi (α V E:ℝ) (N:ℕ) (x:ℝ) :
    ‖(frobPoly α V E N).eval (e2pi x)‖ = ‖almostMathieuCocycle α V x E N‖^2 := by
  rw [eval_frobPoly_e2pi, norm_mul, norm_pow, norm_e2pi, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
theorem frobPoly_ne_zero (α V E:ℝ) (N:ℕ) :
    frobPoly α V E N ≠ 0 := by
  intro h0
  have h := norm_eval_frobPoly_e2pi α V E N 0
  rw [h0, Polynomial.eval_zero, norm_zero] at h
  have hge := two_le_norm_sq_of_det_eq_one (det_almostMathieuCocycle α V 0 E N)
  linarith
theorem eval_frobPoly_ne_zero_of_norm_eq_one (α V E:ℝ) (N:ℕ) {z:ℂ}
    (hz : ‖z‖ = 1) : (frobPoly α V E N).eval z ≠ 0 := by
  obtain ⟨θ, hθ⟩ : ∃ θ:ℝ, z = e2pi θ := by
    refine ⟨Complex.arg z / (2*Real.pi), ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h1
    have hpi : (2*Real.pi:ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2*Real.pi:ℝ) ≠ 0)
    calc z = Complex.exp ((Complex.arg z:ℂ) * I) := h1.symm
      _ = e2pi (Complex.arg z / (2*Real.pi)) := by
          unfold e2pi; congr 1; push_cast; field_simp [hpi]
  rw [hθ]
  intro h0
  have h := norm_eval_frobPoly_e2pi α V E N θ
  rw [h0, norm_zero] at h
  have hge := two_le_norm_sq_of_det_eq_one (det_almostMathieuCocycle α V θ E N)
  linarith
noncomputable def rootLogCoeff (r:ℂ) (k:ℤ) : ℂ :=
  if ‖r‖ < 1 then
    match k with
    | Int.ofNat 0 => 0
    | Int.ofNat (m + 1) => -(starRingEnd ℂ r^(m + 1)) / (2*((m + 1:ℕ):ℂ))
    | Int.negSucc m => -(r^(m + 1)) / (2*((m + 1:ℕ):ℂ))
  else
    match k with
    | Int.ofNat 0 => (Real.log ‖r‖ : ℂ)
    | Int.ofNat (m + 1) => -(r⁻¹^(m + 1)) / (2*((m + 1:ℕ):ℂ))
    | Int.negSucc m => -(starRingEnd ℂ r⁻¹^(m + 1)) / (2*((m + 1:ℕ):ℂ))
theorem norm_rootLogCoeff_le {r:ℂ} (hr : ‖r‖ ≠ 1) {k:ℤ} (hk : k ≠ 0) :
    ‖rootLogCoeff r k‖ ≤ 1/(2 * |(k:ℝ)|) := by
  unfold rootLogCoeff
  split_ifs with hlt
  · cases k with
    | ofNat n =>
      cases n with
      | zero => exact absurd rfl hk
      | succ m =>
        simp only [norm_div, norm_neg, norm_pow, Complex.norm_conj, norm_mul,
          Complex.norm_ofNat, Complex.norm_natCast]
        have h1 : ‖r‖^(m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg r) hlt.le
        have hpos : (0:ℝ) < 2*((m + 1:ℕ):ℝ) := by positivity
        have habs : |((Int.ofNat (m + 1):ℤ):ℝ)| = ((m + 1:ℕ):ℝ) := by
          rw [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [habs]
        exact div_le_div_of_nonneg_right h1 hpos.le
    | negSucc m =>
      simp only [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat,
        Complex.norm_natCast]
      have h1 : ‖r‖^(m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg r) hlt.le
      have hpos : (0:ℝ) < 2*((m + 1:ℕ):ℝ) := by positivity
      have habs : |((Int.negSucc m:ℤ):ℝ)| = ((m + 1:ℕ):ℝ) := by
        rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
      rw [habs]
      exact div_le_div_of_nonneg_right h1 hpos.le
  · have hgt : 1 < ‖r‖ := lt_of_le_of_ne (not_lt.mp hlt) hr.symm
    have hinv : ‖r⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact absurd rfl hk
      | succ m =>
        simp only [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat,
          Complex.norm_natCast]
        have h1 : ‖r⁻¹‖^(m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hinv.le
        have hpos : (0:ℝ) < 2*((m + 1:ℕ):ℝ) := by positivity
        have habs : |((Int.ofNat (m + 1):ℤ):ℝ)| = ((m + 1:ℕ):ℝ) := by
          rw [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [habs]
        exact div_le_div_of_nonneg_right h1 hpos.le
    | negSucc m =>
      simp only [norm_div, norm_neg, norm_pow, Complex.norm_conj, norm_mul,
        Complex.norm_ofNat, Complex.norm_natCast]
      have h1 : ‖r⁻¹‖^(m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hinv.le
      have hpos : (0:ℝ) < 2*((m + 1:ℕ):ℝ) := by positivity
      have habs : |((Int.negSucc m:ℤ):ℝ)| = ((m + 1:ℕ):ℝ) := by
        rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
      rw [habs]
      exact div_le_div_of_nonneg_right h1 hpos.le
private def natSumEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun := fun k => match k with | Int.ofNat n => Sum.inl n | Int.negSucc m => Sum.inr m
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun k => by cases k <;> rfl
private theorem summable_int_of_nat_negSucc {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : ℤ → M} (hpos : Summable fun n : ℕ => f (Int.ofNat n))
    (hneg : Summable fun m : ℕ => f (Int.negSucc m)) : Summable f :=
  natSumEquivInt.summable_iff.mp (Summable.sum (f ∘ natSumEquivInt) hpos hneg)
private theorem tsum_int_eq_nat_add_negSucc {M : Type*} [AddCommGroup M] [UniformSpace M]
    [IsUniformAddGroup M] [CompleteSpace M] [T2Space M] {f : ℤ → M} (hf : Summable f) :
    ∑' k:ℤ, f k = (∑' n:ℕ, f (Int.ofNat n)) + ∑' m:ℕ, f (Int.negSucc m) := by
  have hpos : Summable fun n : ℕ => f (Int.ofNat n) := hf.comp_injective Int.ofNat_injective
  have hneg : Summable fun m : ℕ => f (Int.negSucc m) :=
    hf.comp_injective fun _ _ h => Int.negSucc.inj h
  rw [← natSumEquivInt.tsum_eq f]
  exact Summable.tsum_sum hpos hneg
theorem summable_norm_rootLogCoeff {r:ℂ} (hr : ‖r‖ ≠ 1) :
    Summable fun k : ℤ => ‖rootLogCoeff r k‖ := by
  let ρ : ℝ := if ‖r‖ < 1 then ‖r‖ else ‖r⁻¹‖
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; split_ifs <;> exact norm_nonneg _
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]; split_ifs with hlt
    · exact hlt
    · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.mp hlt) hr.symm)
  have hgeom : Summable fun m : ℕ => ρ^(m + 1) :=
    (summable_geometric_of_lt_one hρ_nn hρ_lt).comp_injective Nat.succ_injective
  have hpos_sum : Summable fun n : ℕ => ‖rootLogCoeff r (Int.ofNat n)‖ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
    unfold rootLogCoeff ρ
    split_ifs with hlt
    · simp only [norm_div, norm_neg, norm_pow, Complex.norm_conj, norm_mul,
        Complex.norm_ofNat, Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by
        have : (1:ℝ) ≤ ((m + 1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)
    · simp only [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat,
        Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by
        have : (1:ℝ) ≤ ((m + 1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)
  have hneg_sum : Summable fun m : ℕ => ‖rootLogCoeff r (Int.negSucc m)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
    unfold rootLogCoeff ρ
    split_ifs with hlt
    · simp only [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat,
        Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by
        have : (1:ℝ) ≤ ((m + 1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)
    · simp only [norm_div, norm_neg, norm_pow, Complex.norm_conj, norm_mul,
        Complex.norm_ofNat, Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by
        have : (1:ℝ) ≤ ((m + 1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)
  exact summable_int_of_nat_negSucc hpos_sum hneg_sum
theorem hasSum_rootLogCoeff {r:ℂ} (hr : ‖r‖ ≠ 1) (x:ℝ) :
    HasSum (fun k : ℤ => rootLogCoeff r k * e2pi ((k:ℝ) * x))
      ((Real.log ‖e2pi x - r‖ : ℝ):ℂ) := by
  have hnorm_sum : Summable fun k : ℤ => ‖rootLogCoeff r k * e2pi ((k:ℝ) * x)‖ := by
    simpa [norm_mul, norm_e2pi] using summable_norm_rootLogCoeff hr
  have hfs : Summable fun k : ℤ => rootLogCoeff r k * e2pi ((k:ℝ) * x) := hnorm_sum.of_norm
  have hunit_log : ∀ z:ℂ, ‖z‖ < 1 →
      HasSum (fun m : ℕ =>
        (-(starRingEnd ℂ z^(m + 1)) / (2*((m + 1:ℕ):ℂ)) +
          -(z^(m + 1)) / (2*((m + 1:ℕ):ℂ))))
        ((Real.log ‖1 - z‖ : ℝ):ℂ) := fun z hz => by
    have h1 := Complex.hasSum_taylorSeries_neg_log' hz
    have h2 : HasSum (fun m : ℕ => starRingEnd ℂ (z^(m + 1) / ((m:ℂ) + 1)))
        (starRingEnd ℂ (-Complex.log (1 - z))) :=
      h1.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
    have hsum := ((h2.add h1).mul_left (-(1/2:ℂ)))
    have htarget : -(1/2:ℂ) * (starRingEnd ℂ (-Complex.log (1 - z)) + -Complex.log (1 - z)) =
        ((Real.log ‖1 - z‖ : ℝ):ℂ) := by
      have hre : ((Complex.log (1 - z)).re:ℂ) = ((Real.log ‖1 - z‖ : ℝ):ℂ) := by
        rw [Complex.log_re]
      have hadd := Complex.add_conj (Complex.log (1 - z))
      push_cast at hadd
      rw [← hre]
      simp only [map_neg]
      linear_combination (1/2:ℂ) * hadd
    rw [htarget] at hsum
    refine hsum.congr_fun fun m => ?_
    simp only [map_div₀, map_pow, map_add, map_natCast, map_one]
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hsplit_int : ∀ g : ℤ → ℂ, Summable g →
      ∑' k:ℤ, g k = g 0 + ∑' m:ℕ, (g (Int.ofNat (m + 1)) + g (Int.negSucc m)) := fun g hg => by
    have hg_pos : Summable fun n : ℕ => g (Int.ofNat n) := hg.comp_injective Int.ofNat_injective
    have hg_neg : Summable fun m : ℕ => g (Int.negSucc m) :=
      hg.comp_injective fun _ _ h => Int.negSucc.inj h
    have hg_pos1 : Summable fun m : ℕ => g (Int.ofNat (m + 1)) :=
      (summable_nat_add_iff 1).mpr hg_pos
    rw [tsum_int_eq_nat_add_negSucc hg, hg_pos.tsum_eq_zero_add, hg_pos1.tsum_add hg_neg]
    simp [add_assoc]
  suffices htsum : ∑' k:ℤ, rootLogCoeff r k * e2pi ((k:ℝ) * x) =
      ((Real.log ‖e2pi x - r‖ : ℝ):ℂ) by
    exact htsum ▸ hfs.hasSum
  rw [hsplit_int _ hfs]
  by_cases hlt : ‖r‖ < 1
  · have h0 : rootLogCoeff r 0*e2pi ((0:ℤ) * x) = 0 := by simp [rootLogCoeff, hlt]
    rw [h0, zero_add]
    have hz : ‖r * e2pi (-x)‖ < 1 := by rwa [norm_mul, norm_e2pi, mul_one]
    have hlog_eq : ‖e2pi x - r‖ = ‖1 - r * e2pi (-x)‖ := by
      have hfac : e2pi x - r = e2pi x * (1 - r * e2pi (-x)) := by
        rw [mul_sub, mul_one, ← mul_assoc, mul_comm (e2pi x) r, mul_assoc,
          ← e2pi_add, add_neg_cancel, e2pi_zero, mul_one]
      rw [hfac, norm_mul, norm_e2pi, one_mul]
    rw [hlog_eq]
    have hpair := hunit_log (r * e2pi (-x)) hz
    rw [← hpair.tsum_eq]
    congr 1; funext m
    simp only [rootLogCoeff, hlt, ↓reduceIte, Int.ofNat_eq_natCast, Int.cast_natCast,
      Int.cast_negSucc, e2pi_nat_mul, map_mul, conj_e2pi, neg_neg, mul_pow]
    have hneg_e : e2pi (-((m + 1:ℕ):ℝ) * x) = e2pi (-x)^(m + 1) := by
      rw [show -((m + 1:ℕ):ℝ) * x = ((m + 1:ℕ):ℝ) * (-x) by ring, e2pi_nat_mul]
    rw [hneg_e]
    ring
  · have hgt : 1 < ‖r‖ := lt_of_le_of_ne (not_lt.mp hlt) hr.symm
    have h0 : rootLogCoeff r 0*e2pi ((0:ℤ) * x) = ((Real.log ‖r‖ : ℝ):ℂ) := by
      simp [rootLogCoeff, hlt, e2pi_zero]
    rw [h0]
    have hz : ‖r⁻¹ * e2pi x‖ < 1 := by
      rw [norm_mul, norm_e2pi, mul_one, norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    have hlog_eq : Real.log ‖e2pi x - r‖ = Real.log ‖r‖ + Real.log ‖1 - r⁻¹ * e2pi x‖ := by
      have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hfac : e2pi x - r = (-r) * (1 - r⁻¹ * e2pi x) := by
        rw [mul_sub, mul_one, ← mul_assoc, neg_mul, mul_inv_cancel₀ hr0]; ring
      have h1z : ‖1 - r⁻¹ * e2pi x‖ ≠ 0 := by
        have htri := norm_sub_norm_le 1 (r⁻¹ * e2pi x)
        rw [norm_one] at htri
        linarith
      rw [hfac, norm_mul, norm_neg, Real.log_mul (by linarith) h1z]
    rw [hlog_eq, Complex.ofReal_add]
    congr 1
    have hpair := hunit_log (r⁻¹ * e2pi x) hz
    rw [← hpair.tsum_eq]
    congr 1; funext m
    simp only [rootLogCoeff, hlt, ↓reduceIte, Int.ofNat_eq_natCast, Int.cast_natCast,
      Int.cast_negSucc, e2pi_nat_mul, map_mul, conj_e2pi, mul_pow]
    have hneg_e : e2pi (-((m + 1:ℕ):ℝ) * x) = e2pi (-x)^(m + 1) := by
      rw [show -((m + 1:ℕ):ℝ) * x = ((m + 1:ℕ):ℝ) * (-x) by ring, e2pi_nat_mul]
    rw [hneg_e]
    ring
private theorem multiset_norm_sum_le (s : Multiset ℂ) :
    ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (norm_add_le _ _).trans (by gcongr)
private theorem multiset_sum_le_card_mul (s : Multiset ℂ) (f : ℂ → ℝ) (B:ℝ)
    (h : ∀ r ∈ s, f r ≤ B) : (s.map f).sum ≤ (s.card:ℝ) * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
    linarith
private theorem multiset_summable_rootLogCoeff (R : Multiset ℂ) (hR : ∀ r ∈ R, ‖r‖ ≠ 1) :
    Summable fun k : ℤ => (R.map fun r => ‖rootLogCoeff r k‖).sum := by
  induction R using Multiset.induction_on with
  | empty => simp [summable_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (summable_norm_rootLogCoeff (hR a (Multiset.mem_cons_self a s))).add
      (ih fun r hr => hR r (Multiset.mem_cons_of_mem hr))
private theorem multiset_log_prod_norm (R : Multiset ℂ) (x:ℝ)
    (hR : ∀ r ∈ R, ‖e2pi x - r‖ ≠ 0) :
    Real.log (R.map fun r => ‖e2pi x - r‖).prod = (R.map fun r => Real.log ‖e2pi x - r‖).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : ‖e2pi x - a‖ ≠ 0 := hR a (Multiset.mem_cons_self a s)
    have hs : (s.map fun r => ‖e2pi x - r‖).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 => by
        obtain ⟨r, hr, hre⟩ := Multiset.mem_map.mp h0
        exact hR r (Multiset.mem_cons_of_mem hr) hre
    rw [Real.log_mul ha hs, ih fun r hr => hR r (Multiset.mem_cons_of_mem hr)]
private theorem multiset_ofReal_sum (R : Multiset ℂ) (f : ℂ → ℝ) :
    (((R.map f).sum:ℝ):ℂ) = (R.map fun r => ((f r:ℝ):ℂ)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]
private theorem multiset_hasSum_rootLogCoeff (R : Multiset ℂ) (hR : ∀ r ∈ R, ‖r‖ ≠ 1) (x:ℝ) :
    HasSum (fun k : ℤ => (R.map fun r => rootLogCoeff r k).sum * e2pi ((k:ℝ) * x))
      (R.map fun r => ((Real.log ‖e2pi x - r‖ : ℝ):ℂ)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp [hasSum_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    exact (hasSum_rootLogCoeff (hR a (Multiset.mem_cons_self a s)) x).add
      (ih fun r hr => hR r (Multiset.mem_cons_of_mem hr))
theorem exists_fourier_coeffs_log_norm (α V E:ℝ) {N:ℕ} (hN : 1 ≤ N) :
    ∃ c : ℤ → ℂ,
      Summable (fun k : ℤ => ‖c k‖) ∧
      c 0 = ((lyapunovSum α V E N / N:ℝ):ℂ) ∧
      (∀ k:ℤ, k ≠ 0 → ‖c k‖ ≤ 1 / |(k:ℝ)|) ∧
      (∀ x:ℝ, HasSum (fun k : ℤ => c k * e2pi ((k:ℝ) * x))
        (((Real.log ‖almostMathieuCocycle α V x E N‖ / N:ℝ)):ℂ)) := by
  set Q := frobPoly α V E N
  have hQ0 : Q ≠ 0 := frobPoly_ne_zero α V E N
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  obtain ⟨R, hQ_eq⟩ := Polynomial.splits_iff_exists_multiset.mp hsplits
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hR_card : R.card ≤ 4*N := by
    have hdeg_eq : Q.natDegree = R.card := by
      conv_lhs => rw [hQ_eq]
      rw [Polynomial.natDegree_C_mul hlc]
      have hmon : ∀ p ∈ R.map (fun a => X - C a), p.Monic := fun p hp => by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
        exact Polynomial.monic_X_sub_C a
      rw [Polynomial.natDegree_multiset_prod_of_monic _ hmon]
      simp
    exact hdeg_eq ▸ natDegree_frobPoly_le α V E N
  have hR_ne1 : ∀ r ∈ R, ‖r‖ ≠ 1 := by
    intro r hr h1
    have hev : Q.eval r = 0 := by
      rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_multiset_prod]
      have h0 : (0:ℂ) ∈ (R.map (fun a => X - C a)).map (Polynomial.eval r) := by
        rw [Multiset.mem_map]
        refine ⟨X - C r, Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩
      rw [Multiset.prod_eq_zero h0, mul_zero]
    exact eval_frobPoly_ne_zero_of_norm_eq_one α V E N h1 hev
  let c : ℤ → ℂ := fun k =>
    (2*(N:ℂ))⁻¹ * ((if k = 0 then (Real.log ‖Q.leadingCoeff‖ : ℂ) else 0) +
      (R.map fun r => rootLogCoeff r k).sum)
  have hN_pos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsumm : Summable fun k : ℤ => ‖c k‖ := by
    have hsum_R := multiset_summable_rootLogCoeff R hR_ne1
    have hsum_0 : Summable fun k : ℤ => ‖if k = 0 then (Real.log ‖Q.leadingCoeff‖ : ℂ) else 0‖ :=
      summable_of_ne_finset_zero (s := {0}) fun k hk => by
        have hk0 : k ≠ 0 := by simpa using hk
        simp [hk0]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hsum_0.add hsum_R).mul_left (2*(N:ℝ))⁻¹)
    dsimp only [c]
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    gcongr
    have hnormR : ‖(R.map fun r => rootLogCoeff r k).sum‖ ≤
        (R.map fun r => ‖rootLogCoeff r k‖).sum := by
      simpa [Multiset.map_map] using multiset_norm_sum_le (R.map fun r => rootLogCoeff r k)
    exact (norm_add_le _ _).trans (by gcongr)
  have hhasSum : ∀ x:ℝ, HasSum (fun k : ℤ => c k * e2pi ((k:ℝ) * x))
      (((Real.log ‖almostMathieuCocycle α V x E N‖ / N:ℝ)):ℂ) := by
    intro x
    have hQnorm : ‖Q.eval (e2pi x)‖ = ‖Q.leadingCoeff‖ * (R.map fun r => ‖e2pi x - r‖).prod := by
      conv_lhs => rw [hQ_eq]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        norm_mul, atlas_multiset_product_norm, Multiset.map_map, Multiset.map_map]
      congr 2; exact congrArg (fun f => Multiset.map f R) (funext fun r => by simp)
    have hprod_ne : ∀ r ∈ R, ‖e2pi x - r‖ ≠ 0 := fun r hr h0 => by
      have h1 : e2pi x = r := sub_eq_zero.mp (norm_eq_zero.mp h0)
      exact hR_ne1 r hr (h1 ▸ norm_e2pi x)
    have hlog_Q : Real.log ‖Q.eval (e2pi x)‖ =
        Real.log ‖Q.leadingCoeff‖ + (R.map fun r => Real.log ‖e2pi x - r‖).sum := by
      rw [hQnorm]
      have hlc_pos : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr hlc
      have hprod_pos : (R.map fun r => ‖e2pi x - r‖).prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 => by
          obtain ⟨r, hr, hre⟩ := Multiset.mem_map.mp h0
          exact hprod_ne r hr hre
      rw [Real.log_mul hlc_pos.ne' hprod_pos, multiset_log_prod_norm R x hprod_ne]
    have htarget : (((Real.log ‖almostMathieuCocycle α V x E N‖ / N:ℝ)):ℂ) =
        (2*(N:ℂ))⁻¹ * ((Real.log ‖Q.leadingCoeff‖ : ℂ) +
          (R.map fun r => ((Real.log ‖e2pi x - r‖ : ℝ):ℂ)).sum) := by
      have h2 : Real.log ‖Q.eval (e2pi x)‖ =
          2*Real.log ‖almostMathieuCocycle α V x E N‖ := by
        rw [norm_eval_frobPoly_e2pi, Real.log_pow]; push_cast; ring
      have hC : ((Real.log ‖Q.eval (e2pi x)‖ : ℝ):ℂ) =
          (Real.log ‖Q.leadingCoeff‖ : ℂ) +
            (R.map fun r => ((Real.log ‖e2pi x - r‖ : ℝ):ℂ)).sum := by
        rw [hlog_Q, Complex.ofReal_add, multiset_ofReal_sum]
      rw [← hC, h2]
      push_cast
      have hNne : (N:ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      field_simp [hNne]
    rw [htarget]
    have h0 : HasSum (fun k : ℤ => (if k = 0 then (Real.log ‖Q.leadingCoeff‖ : ℂ) else 0) *
        e2pi ((k:ℝ) * x)) (Real.log ‖Q.leadingCoeff‖ : ℂ) := by
      convert hasSum_ite_eq (0:ℤ) (Real.log ‖Q.leadingCoeff‖ : ℂ) using 1
      funext k; split_ifs with hk <;> simp [hk, e2pi_zero]
    have hRsum := multiset_hasSum_rootLogCoeff R hR_ne1 x
    simpa [c, mul_add, add_mul, mul_assoc] using (h0.add hRsum).mul_left (2*(N:ℂ))⁻¹
  have hc0 : c 0 = ((lyapunovSum α V E N / N:ℝ):ℂ) := by
    have hint_tsum : HasSum (fun k : ℤ => ∫ x in (0:ℝ)..1, c k * e2pi ((k:ℝ) * x))
        (∫ x in (0:ℝ)..1, (((Real.log ‖almostMathieuCocycle α V x E N‖ / N:ℝ)):ℂ)) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => ‖c k‖)
        (fun k => (continuous_const.mul (Continuous.cexp (by fun_prop))).aestronglyMeasurable)
        (fun k => Filter.Eventually.of_forall fun x _ => by rw [norm_mul, norm_e2pi, mul_one])
        (Filter.Eventually.of_forall fun _ _ => hsumm)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun x _ => hhasSum x)
    have hlhs : HasSum (fun k : ℤ => ∫ x in (0:ℝ)..1, c k * e2pi ((k:ℝ) * x)) (c 0) := by
      convert hasSum_ite_eq (0:ℤ) (c 0) using 1
      funext k
      rw [intervalIntegral.integral_const_mul, integral_e2pi_int]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hlhs.unique hint_tsum, intervalIntegral.integral_ofReal, intervalIntegral.integral_div,
      lyapunovSum]
  have hck : ∀ k:ℤ, k ≠ 0 → ‖c k‖ ≤ 1 / |(k:ℝ)| := by
    intro k hk
    dsimp only [c]
    rw [if_neg hk, zero_add, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat,
      Complex.norm_natCast]
    have hR_le : ‖(R.map fun r => rootLogCoeff r k).sum‖ ≤
        (R.card:ℝ) * (1/(2 * |(k:ℝ)|)) := by
      calc ‖(R.map fun r => rootLogCoeff r k).sum‖
          ≤ (R.map fun r => ‖rootLogCoeff r k‖).sum := by
            simpa [Multiset.map_map] using multiset_norm_sum_le (R.map fun r => rootLogCoeff r k)
        _ ≤ (R.card:ℝ) * (1/(2 * |(k:ℝ)|)) :=
            multiset_sum_le_card_mul R (fun r => ‖rootLogCoeff r k‖) (1/(2 * |(k:ℝ)|))
              fun r hr => norm_rootLogCoeff_le (hR_ne1 r hr) hk
    have hcardR : (R.card:ℝ) ≤ 4*(N:ℝ) := by exact_mod_cast hR_card
    have hk_pos : 0 < |(k:ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
    calc (2*(N:ℝ))⁻¹ * ‖(R.map fun r => rootLogCoeff r k).sum‖
        ≤ (2*(N:ℝ))⁻¹ * ((R.card:ℝ) * (1/(2 * |(k:ℝ)|))) := by gcongr
      _ ≤ (2*(N:ℝ))⁻¹ * ((4*(N:ℝ)) * (1/(2 * |(k:ℝ)|))) := by gcongr
      _ = 1 / |(k:ℝ)| := by field_simp [hN_pos.ne', hk_pos.ne']; ring
  exact ⟨c, hsumm, hc0, hck, hhasSum⟩
theorem card_level_set_le (α V E:ℝ) {N:ℕ} (hN : 1 ≤ N) (t:ℝ) :
    (∀ x:ℝ, Real.log ‖almostMathieuCocycle α V x E N‖ / N = t) ∨
    ∃ S : Finset ℝ, S.card ≤ 4*N ∧
      ∀ x ∈ Set.Ioo (0:ℝ) 1,
        Real.log ‖almostMathieuCocycle α V x E N‖ / N = t → x ∈ S := by
  let R : Polynomial ℂ := frobPoly α V E N -
    C ((Real.exp (2*(N:ℝ) * t):ℝ):ℂ) * X^(2*N)
  have hN_pos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have heval_iff : ∀ x:ℝ, R.eval (e2pi x) = 0 ↔
      Real.log ‖almostMathieuCocycle α V x E N‖ / N = t := fun x => by
    have hR : R.eval (e2pi x) =
        e2pi x^(2*N) *
          (((‖almostMathieuCocycle α V x E N‖^2 -
            Real.exp (2*(N:ℝ) * t):ℝ)):ℂ) := by
      dsimp only [R]
      rw [Polynomial.eval_sub, eval_frobPoly_e2pi, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      push_cast; ring
    rw [hR, mul_eq_zero]
    have hene : e2pi x^(2*N) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    rw [or_iff_right hene, Complex.ofReal_eq_zero, sub_eq_zero]
    have hnorm_pos : 0 < ‖almostMathieuCocycle α V x E N‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    constructor
    · intro h
      have hlog := congrArg Real.log h
      rw [Real.log_pow, Real.log_exp] at hlog
      push_cast at hlog
      rw [div_eq_iff hN_pos.ne']
      linarith
    · intro h
      have h1 : Real.log (‖almostMathieuCocycle α V x E N‖^2) = 2*(N:ℝ) * t := by
        rw [Real.log_pow]; push_cast; rw [div_eq_iff hN_pos.ne'] at h; linarith
      have h2 := congrArg Real.exp h1
      rwa [Real.exp_log (pow_pos hnorm_pos 2)] at h2
  by_cases hR0 : R = 0
  · left; intro x; exact (heval_iff x).mp (by simp [hR0])
  · right
    classical
    have hdeg : R.natDegree ≤ 4*N := by
      dsimp only [R]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_frobPoly_le _ _ _ _) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
    have hinj : Set.InjOn e2pi (Set.Ioo (0:ℝ) 1) := by
      intro x hx y hy hxy
      have h1 : e2pi (x - y) = 1 := by
        rw [sub_eq_add_neg, e2pi_add, e2pi_neg, hxy, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
      unfold e2pi at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2*Real.pi * I:ℂ) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (by positivity : (2*Real.pi:ℝ) ≠ 0)
        · exact Complex.I_ne_zero
      have hdiff : ((x - y:ℝ):ℂ) = (k:ℂ) := by
        apply mul_right_cancel₀ hpi
        have hrew : (2:ℂ) * Real.pi * (x - y:ℝ) * I =
            ((x - y:ℝ):ℂ) * (2*Real.pi * I) := by push_cast; ring
        rw [← hrew, hk]
      have hdiffR : x - y = (k:ℝ) := by exact_mod_cast hdiff
      have hlt : -1 < (k:ℝ) ∧ (k:ℝ) < 1 := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hk0 : k = 0 := by
        have h1 : (-1:ℤ) < k := by exact_mod_cast hlt.1
        have h2 : k < (1:ℤ) := by exact_mod_cast hlt.2
        omega
      rw [hk0, Int.cast_zero] at hdiffR
      linarith
    let f_inv : ℂ → ℝ := fun z =>
      if h : ∃ x ∈ Set.Ioo (0:ℝ) 1, e2pi x = z then Classical.choose h else 0
    let S : Finset ℝ := R.roots.toFinset.image f_inv
    refine ⟨S, ?_, ?_⟩
    · calc S.card ≤ R.roots.toFinset.card := Finset.card_image_le
        _ ≤ R.roots.card := Multiset.toFinset_card_le _
        _ ≤ R.natDegree := Polynomial.card_roots' R
        _ ≤ 4*N := hdeg
    · intro x hx hux
      have hroot : e2pi x ∈ R.roots := (Polynomial.mem_roots hR0).mpr ((heval_iff x).mpr hux)
      refine Finset.mem_image.mpr ⟨e2pi x, Multiset.mem_toFinset.mpr hroot, ?_⟩
      have hex : ∃ y ∈ Set.Ioo (0:ℝ) 1, e2pi y = e2pi x := ⟨x, hx, rfl⟩
      dsimp only [f_inv]
      rw [dif_pos hex]
      exact hinj (Classical.choose_spec hex).1 hx (Classical.choose_spec hex).2
theorem exists_shrunken_good_set (α V E:ℝ) {N:ℕ} (hN : 1 ≤ N)
    {κ η:ℝ} (_hκ : 0 < κ) (hη : 0 < η) :
    let uN : ℝ → ℝ := fun x => Real.log ‖almostMathieuCocycle α V x E N‖ / (N:ℝ)
    let u2N : ℝ → ℝ := fun x =>
      Real.log ‖almostMathieuCocycle α V x E (2*N)‖ / ((2*N:ℕ):ℝ)
    let LN : ℝ := lyapunovSum α V E N / (N:ℝ)
    let L2N : ℝ := lyapunovSum α V E (2*N) / ((2*N:ℕ):ℝ)
    ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ Set.Icc (0:ℝ) 1 ∧
      (∀ x ∈ G, ∀ y:ℝ, (∃ k:ℤ, |y - x - k| < η) →
        |uN y - LN| ≤ κ ∧ |u2N y - L2N| ≤ κ) ∧
      volume.real (Set.Icc (0:ℝ) 1 \ G) ≤
        volume.real {x ∈ Set.Icc (0:ℝ) 1 | |uN x - LN| > κ} +
        volume.real {x ∈ Set.Icc (0:ℝ) 1 | |u2N x - L2N| > κ} +
        50*(N:ℝ) * η := by
  intro uN u2N LN L2N
  have h2N : 1 ≤ 2*N := by omega
  have hS : ∀ (M:ℕ) (hM : 1 ≤ M) (t:ℝ),
      ∃ S : Finset ℝ, S.card ≤ 4*M ∧
        (∀ x ∈ S, x ∈ Set.Ioo (0:ℝ) 1) ∧
        ((∀ x:ℝ, Real.log ‖almostMathieuCocycle α V x E M‖ / (M:ℝ) = t) ∨
          ∀ x ∈ Set.Ioo (0:ℝ) 1,
            Real.log ‖almostMathieuCocycle α V x E M‖ / (M:ℝ) = t → x ∈ S) := by
    intro M hM t
    rcases card_level_set_le α V E hM t with hall | ⟨S, hScard, hSmem⟩
    · exact ⟨∅, by simp, by simp, Or.inl hall⟩
    · refine ⟨S.filter (fun x => 0 < x ∧ x < 1),
        (Finset.card_filter_le _ _).trans hScard,
        fun x hx => (Finset.mem_filter.mp hx).2,
        Or.inr fun x hx hxt => Finset.mem_filter.mpr ⟨hSmem x hx hxt, hx⟩⟩
  obtain ⟨S1, hS1c, hS1o, hS1⟩ := hS N hN (LN + κ)
  obtain ⟨S2, hS2c, hS2o, hS2⟩ := hS N hN (LN - κ)
  obtain ⟨S3, hS3c, hS3o, hS3⟩ := hS (2*N) h2N (L2N + κ)
  obtain ⟨S4, hS4c, hS4o, hS4⟩ := hS (2*N) h2N (L2N - κ)
  let P0 : Finset ℝ := {0, 1} ∪ S1 ∪ S2 ∪ S3 ∪ S4
  have hP0_card : P0.card ≤ 24*N + 2 := by
    dsimp only [P0]
    have h1 := Finset.card_union_le ({0, 1} ∪ S1 ∪ S2 ∪ S3) S4
    have h2 := Finset.card_union_le ({0, 1} ∪ S1 ∪ S2) S3
    have h3 := Finset.card_union_le ({0, 1} ∪ S1) S2
    have h4 := Finset.card_union_le ({0, 1} : Finset ℝ) S1
    have h01 : ({0, 1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    omega
  let pts : List ℝ := P0.sort (· ≤ ·)
  have hpts_len : pts.length = P0.card := Finset.length_sort _
  have hpts_le : pts.Pairwise (· ≤ ·) := P0.pairwise_sort (· ≤ ·)
  have hpts_nodup : pts.Nodup := P0.sort_nodup (· ≤ ·)
  have h0_mem : (0:ℝ) ∈ P0 := by simp [P0]
  have h1_mem : (1:ℝ) ∈ P0 := by simp [P0]
  have hP0_sub : ∀ x ∈ P0, x ∈ Set.Icc (0:ℝ) 1 := by
    intro x hx
    simp only [P0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((h01 | h) | h) | h) | h
    · rcases h01 with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · exact Set.Ioo_subset_Icc_self (hS1o x h)
    · exact Set.Ioo_subset_Icc_self (hS2o x h)
    · exact Set.Ioo_subset_Icc_self (hS3o x h)
    · exact Set.Ioo_subset_Icc_self (hS4o x h)
  have h2_le_len : 2 ≤ pts.length := by
    rw [hpts_len]
    have hsub : ({0, 1} : Finset ℝ) ⊆ P0 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard01 : ({0, 1} : Finset ℝ).card = 2 := by simp
    exact hcard01 ▸ Finset.card_le_card hsub
  let m : ℕ := pts.length - 1
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ 24*N + 1 := by omega
  have hpt_mem : ∀ (i:ℕ) (hi : i < pts.length), pts[i] ∈ P0 := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hpt_strict : ∀ (i j:ℕ) (hi : i < pts.length) (hj : j < pts.length),
      i < j → pts[i] < pts[j] := fun i j hi hj hij => by
    have hle := List.pairwise_iff_getElem.mp hpts_le i j hi hj hij
    have hne : pts[i] ≠ pts[j] := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hpts_nodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      have hij' : i = j := congrArg Fin.val this
      omega
    exact lt_of_le_of_ne hle hne
  have hpt_zero : pts[0]'(by omega) = 0 := by
    apply le_antisymm
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr h0_mem)
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hkeq.le
      · exact (hpt_strict 0 k (by omega) hk hkpos).le.trans hkeq.le
    · exact (hP0_sub _ (hpt_mem 0 (by omega))).1
  have hpt_last : pts[m]'(by omega) = 1 := by
    apply le_antisymm
    · exact (hP0_sub _ (hpt_mem m (by omega))).2
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr h1_mem)
      have hkm : k ≤ m := by dsimp only [m, pts] at *; omega
      rcases hkm.lt_or_eq with hklt | rfl
      · exact hkeq.ge.trans (hpt_strict k m hk (by omega) hklt).le
      · exact hkeq.ge
  have hno_pt : ∀ (i:ℕ) (hi : i < m) (x:ℝ),
      pts[i]'(by omega) < x → x < pts[i + 1]'(by omega) → x ∉ P0 := by
    intro i hi x hlo hhi hxP0
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxP0)
    have h1 : i < k := by
      by_contra h; push Not at h
      rcases h.lt_or_eq with hlt | rfl
      · exact not_lt_of_gt hlo (hpt_strict k i hk (by omega) hlt)
      · exact lt_irrefl _ hlo
    have h2 : k < i + 1 := by
      by_contra h; push Not at h
      rcases h.lt_or_eq with hlt | rfl
      · exact not_lt_of_gt hhi (hpt_strict (i + 1) k (by omega) hk hlt)
      · exact lt_irrefl _ hhi
    omega
  have huN_cont : Continuous uN :=
    (continuous_log_norm_almostMathieuCocycle α V E N).div_const _
  have hu2N_cont : Continuous u2N :=
    (continuous_log_norm_almostMathieuCocycle α V E (2*N)).div_const _
  have hgood_or_bad : ∀ (i:ℕ) (hi : i < m),
      (∀ x ∈ Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'(by omega)),
        |uN x - LN| ≤ κ ∧ |u2N x - L2N| ≤ κ) ∨
      (∀ x ∈ Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'(by omega)),
        |uN x - LN| > κ ∨ |u2N x - L2N| > κ) := by
    intro i hi
    let a := pts[i]'(by omega)
    let b := pts[i + 1]'(by omega)
    have hno_cross : ∀ (f : ℝ → ℝ) (hf : Continuous f) (t:ℝ),
        ((∀ x:ℝ, f x = t) ∨ (∀ x ∈ Set.Ioo a b, f x ≠ t)) →
        (∀ x ∈ Set.Ioo a b, f x ≤ t) ∨ (∀ x ∈ Set.Ioo a b, t < f x) := by
      intro f hf t hne
      rcases hne with hall | hne
      · left; intro x _; exact (hall x).le
      · by_cases hex : ∃ x₀ ∈ Set.Ioo a b, t < f x₀
        · right
          obtain ⟨x₀, hx₀, hfx₀⟩ := hex
          intro x hx
          by_contra hle; push Not at hle
          have hlt : f x < t := lt_of_le_of_ne hle (hne x hx)
          rcases le_total x x₀ with hxx₀ | hx₀x
          · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hxx₀ hf.continuousOn ⟨hlt.le, hfx₀.le⟩
            exact hne c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hx₀.2⟩ hfc
          · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx₀x hf.continuousOn ⟨hlt.le, hfx₀.le⟩
            exact hne c ⟨lt_of_lt_of_le hx₀.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hfc
        · left; push Not at hex; exact hex
    have hno_cross_neg : ∀ (f : ℝ → ℝ) (hf : Continuous f) (t:ℝ),
        ((∀ x:ℝ, f x = t) ∨ (∀ x ∈ Set.Ioo a b, f x ≠ t)) →
        (∀ x ∈ Set.Ioo a b, t ≤ f x) ∨ (∀ x ∈ Set.Ioo a b, f x < t) := by
      intro f hf t hne
      rcases hno_cross (fun x => -f x) hf.neg (-t) (by
        rcases hne with hall | hne
        · exact Or.inl fun x => by simp [hall x]
        · exact Or.inr fun x hx h => hne x hx (neg_inj.mp h)) with h | h
      · left; intro x hx; linarith [h x hx]
      · right; intro x hx; linarith [h x hx]
    have hIoo_sub : Set.Ioo a b ⊆ Set.Ioo (0:ℝ) 1 := fun x hx =>
      ⟨(hP0_sub _ (hpt_mem i (by omega))).1.trans_lt hx.1,
       hx.2.trans_le (hP0_sub _ (hpt_mem (i + 1) (by omega))).2⟩
    have h1 := hno_cross uN huN_cont (LN + κ) (by
      rcases hS1 with hall | hmem
      · exact Or.inl hall
      · exact Or.inr fun x hx hEq =>
          hno_pt i hi x hx.1 hx.2 (by have := hmem x (hIoo_sub hx) hEq; simp [P0, this]))
    have h2 := hno_cross_neg uN huN_cont (LN - κ) (by
      rcases hS2 with hall | hmem
      · exact Or.inl hall
      · exact Or.inr fun x hx hEq =>
          hno_pt i hi x hx.1 hx.2 (by have := hmem x (hIoo_sub hx) hEq; simp [P0, this]))
    have h3 := hno_cross u2N hu2N_cont (L2N + κ) (by
      rcases hS3 with hall | hmem
      · exact Or.inl hall
      · exact Or.inr fun x hx hEq =>
          hno_pt i hi x hx.1 hx.2 (by have := hmem x (hIoo_sub hx) hEq; simp [P0, this]))
    have h4 := hno_cross_neg u2N hu2N_cont (L2N - κ) (by
      rcases hS4 with hall | hmem
      · exact Or.inl hall
      · exact Or.inr fun x hx hEq =>
          hno_pt i hi x hx.1 hx.2 (by have := hmem x (hIoo_sub hx) hEq; simp [P0, this]))
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h3 with h3 | h3
        · rcases h4 with h4 | h4
          · left; intro x hx
            exact ⟨abs_sub_le_iff.mpr ⟨by linarith [h1 x hx], by linarith [h2 x hx]⟩,
                   abs_sub_le_iff.mpr ⟨by linarith [h3 x hx], by linarith [h4 x hx]⟩⟩
          · right; intro x hx; right; exact lt_abs.mpr (Or.inr (by linarith [h4 x hx]))
        · right; intro x hx; right; exact lt_abs.mpr (Or.inl (by linarith [h3 x hx]))
      · right; intro x hx; left; exact lt_abs.mpr (Or.inr (by linarith [h2 x hx]))
    · right; intro x hx; left; exact lt_abs.mpr (Or.inl (by linarith [h1 x hx]))
  let isGood : Fin m → Prop := fun i =>
    ∀ x ∈ Set.Ioo (pts[i.1]'(by omega)) (pts[i.1 + 1]'(by omega)),
      |uN x - LN| ≤ κ ∧ |u2N x - L2N| ≤ κ
  let G : Set ℝ := ⋃ (i : Fin m) (_ : isGood i),
    Set.Ioo (pts[i.1]'(by omega) + η) (pts[i.1 + 1]'(by omega) - η)
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo
  have hG_sub : G ⊆ Set.Icc (0:ℝ) 1 := by
    intro x hx
    simp only [G, Set.mem_iUnion] at hx
    obtain ⟨i, _, hlo, hhi⟩ := hx
    exact ⟨by linarith [(hP0_sub _ (hpt_mem i.1 (by omega))).1],
           by linarith [(hP0_sub _ (hpt_mem (i.1 + 1) (by omega))).2]⟩
  have hG_good : ∀ x ∈ G, ∀ y:ℝ, (∃ k:ℤ, |y - x - k| < η) →
      |uN y - LN| ≤ κ ∧ |u2N y - L2N| ≤ κ := by
    intro x hx y ⟨k, hk⟩
    simp only [G, Set.mem_iUnion] at hx
    obtain ⟨i, hgi, hlo, hhi⟩ := hx
    have hshift : y - k ∈ Set.Ioo (pts[i.1]'(by omega)) (pts[i.1 + 1]'(by omega)) := by
      have habs := abs_lt.mp hk
      exact ⟨by linarith, by linarith⟩
    have hperN : uN y = uN (y - k) := by
      dsimp only [uN]
      have h := almostMathieuCocycle_phase_add_int α V (y - k) E k N
      rw [sub_add_cancel] at h
      rw [h]
    have hper2N : u2N y = u2N (y - k) := by
      dsimp only [u2N]
      have h := almostMathieuCocycle_phase_add_int α V (y - k) E k (2*N)
      rw [sub_add_cancel] at h
      rw [h]
    rw [hperN, hper2N]
    exact hgi (y - k) hshift
  let ΩN : Set ℝ := {x ∈ Set.Icc (0:ℝ) 1 | |uN x - LN| > κ}
  let Ω2N : Set ℝ := {x ∈ Set.Icc (0:ℝ) 1 | |u2N x - L2N| > κ}
  have hcover : Set.Icc (0:ℝ) 1 \ G ⊆
      (↑P0 : Set ℝ) ∪ ΩN ∪ Ω2N ∪
        ⋃ i : Fin m, (Set.Ioc (pts[i.1]'(by omega)) (pts[i.1]'(by omega) + η) ∪
          Set.Ico (pts[i.1 + 1]'(by omega) - η) (pts[i.1 + 1]'(by omega))) := by
    intro x ⟨hxIcc, hxnotG⟩
    by_cases hxP0 : x ∈ P0
    · exact Or.inl (Or.inl (Or.inl hxP0))
    · have hx0 : 0 < x := lt_of_le_of_ne hxIcc.1 (fun h => hxP0 (h ▸ h0_mem))
      have hx1 : x < 1 := lt_of_le_of_ne hxIcc.2 (fun h => hxP0 (h ▸ h1_mem))
      have hex_i : ∃ i : Fin m, pts[i.1]'(by omega) < x ∧ x < pts[i.1 + 1]'(by omega) := by
        have hex_gt : ∃ k:ℕ, ∃ hk : k < pts.length, x < pts[k] :=
          ⟨m, by omega, hpt_last.symm ▸ hx1⟩
        let k := Nat.find hex_gt
        have hk_spec : ∃ hk : k < pts.length, x < pts[k] := Nat.find_spec hex_gt
        obtain ⟨hk_lt, hxk⟩ := hk_spec
        have hk_pos : 0 < k := by
          by_contra h0; push Not at h0
          have hk0 : k = 0 := by omega
          simp only [hk0, hpt_zero] at hxk
          linarith
        refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
        · have hprev_not : ¬ (∃ h : k - 1 < pts.length, x < pts[k - 1]) :=
            Nat.find_min hex_gt (by omega)
          push Not at hprev_not
          have hle : pts[k - 1]'(by omega) ≤ x := hprev_not (by omega)
          exact lt_of_le_of_ne hle (fun heq => hxP0 (heq ▸ hpt_mem (k - 1) (by omega)))
        · simpa [show k - 1 + 1 = k by omega] using hxk
      obtain ⟨i, hlo, hhi⟩ := hex_i
      rcases hgood_or_bad i.1 i.2 with hgood | hbad
      · right
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        by_contra hnot
        simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ico, not_or, not_and, not_le] at hnot
        have hx1' : pts[i.1]'(by omega) + η < x := hnot.1 hlo
        have hx2' : x < pts[i.1 + 1]'(by omega) - η := by
          by_contra hge; push Not at hge
          exact (hnot.2 hge) hhi
        exact hxnotG (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hgood, hx1', hx2'⟩⟩)
      · rcases hbad x ⟨hlo, hhi⟩ with hb1 | hb2
        · exact Or.inl (Or.inl (Or.inr ⟨hxIcc, hb1⟩))
        · exact Or.inl (Or.inr ⟨hxIcc, hb2⟩)
  have hfin_Icc : volume (Set.Icc (0:ℝ) 1) ≠ ⊤ := by simp
  have hfin_ΩN : volume ΩN ≠ ⊤ := ne_top_of_le_ne_top hfin_Icc (measure_mono fun _ h => h.1)
  have hfin_Ω2N : volume Ω2N ≠ ⊤ := ne_top_of_le_ne_top hfin_Icc (measure_mono fun _ h => h.1)
  let B : Set ℝ := ⋃ i : Fin m,
    (Set.Ioc (pts[i.1]'(by omega)) (pts[i.1]'(by omega) + η) ∪
      Set.Ico (pts[i.1 + 1]'(by omega) - η) (pts[i.1 + 1]'(by omega)))
  have hvol_B : volume B ≤ ENNReal.ofReal (2*(m:ℝ) * η) := by
    calc volume B
        ≤ ∑ i : Fin m, volume (Set.Ioc (pts[i.1]'(by omega)) (pts[i.1]'(by omega) + η) ∪
            Set.Ico (pts[i.1 + 1]'(by omega) - η) (pts[i.1 + 1]'(by omega))) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin m, (ENNReal.ofReal η + ENNReal.ofReal η) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (measure_union_le _ _).trans ?_
          rw [Real.volume_Ioc, Real.volume_Ico]
          simp [sub_sub_cancel]
      _ = ENNReal.ofReal (2*(m:ℝ) * η) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hvol_P0 : volume (↑P0 : Set ℝ) = 0 := P0.finite_toSet.measure_zero volume
  have hvol_le : volume (Set.Icc (0:ℝ) 1 \ G) ≤
      volume ΩN + volume Ω2N + ENNReal.ofReal (2*(m:ℝ) * η) := by
    calc volume (Set.Icc (0:ℝ) 1 \ G)
        ≤ volume ((↑P0 : Set ℝ) ∪ ΩN ∪ Ω2N ∪ B) := measure_mono hcover
      _ ≤ volume ((↑P0 : Set ℝ) ∪ ΩN ∪ Ω2N) + volume B := measure_union_le _ _
      _ ≤ volume ((↑P0 : Set ℝ) ∪ ΩN) + volume Ω2N + volume B := by
          gcongr; exact measure_union_le _ _
      _ ≤ volume (↑P0 : Set ℝ) + volume ΩN + volume Ω2N + volume B := by
          gcongr; exact measure_union_le _ _
      _ = volume ΩN + volume Ω2N + volume B := by rw [hvol_P0, zero_add]
      _ ≤ volume ΩN + volume Ω2N + ENNReal.ofReal (2*(m:ℝ) * η) := by gcongr
  have hreal_le : volume.real (Set.Icc (0:ℝ) 1 \ G) ≤
      volume.real ΩN + volume.real Ω2N + 2*(m:ℝ) * η := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hfin_ΩN, hfin_Ω2N⟩, ENNReal.ofReal_ne_top⟩) hvol_le
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_ΩN, hfin_Ω2N⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hfin_ΩN hfin_Ω2N, ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hm_real : 2*(m:ℝ) * η ≤ 50*(N:ℝ) * η := by
    have hmN : (m:ℝ) ≤ 25*(N:ℝ) := by
      have : m ≤ 25*N := by omega
      exact_mod_cast this
    nlinarith
  exact ⟨G, hG_meas, hG_sub, hG_good, by linarith⟩
end PolynomialFourier
section LargeDeviations
noncomputable def distInt (t:ℝ) : ℝ := |t - (round t:ℝ)|
theorem distInt_nonneg (t:ℝ) : 0 ≤ distInt t := abs_nonneg _
theorem distInt_le_half (t:ℝ) : distInt t ≤ 1/2 := abs_sub_round t
theorem distInt_le_abs_sub_int (t:ℝ) (k:ℤ) : distInt t ≤ |t - (k:ℝ)| := by
  unfold distInt
  by_contra hlt
  push Not at hlt
  have hhalf : |t - (round t:ℝ)| ≤ 1/2 := abs_sub_round t
  have hdiff : |(k:ℝ) - (round t:ℝ)| < 1 := by
    have htri : |(k:ℝ) - (round t:ℝ)| ≤ |(k:ℝ) - t| + |t - (round t:ℝ)| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (k:ℝ) t] at htri
    linarith
  have ⟨hlo, hhi⟩ := abs_lt.mp hdiff
  have hloZ : (-1:ℤ) < k - round t := by
    exact_mod_cast (by push_cast; linarith : ((-1:ℤ):ℝ) < ((k - round t:ℤ):ℝ))
  have hhiZ : k - round t < (1:ℤ) := by
    exact_mod_cast (by push_cast; linarith : ((k - round t:ℤ):ℝ) < ((1:ℤ):ℝ))
  have heq : k = round t := by omega
  rw [heq] at hlt
  exact lt_irrefl _ hlt
theorem distInt_neg (t:ℝ) : distInt (-t) = distInt t := by
  apply le_antisymm
  · calc distInt (-t) ≤ |-t - (-(round t):ℤ)| := distInt_le_abs_sub_int (-t) (-(round t))
      _ = |-(t - (round t:ℝ))| := by push_cast; ring_nf
      _ = distInt t := by rw [abs_neg]; rfl
  · calc distInt t ≤ |t - (-(round (-t)):ℤ)| := distInt_le_abs_sub_int t (-(round (-t)))
      _ = |-((-t) - (round (-t):ℝ))| := by push_cast; ring_nf
      _ = distInt (-t) := by rw [abs_neg]; rfl
theorem distInt_add_le (s t:ℝ) : distInt (s + t) ≤ distInt s + distInt t := by
  calc distInt (s + t) ≤ |(s + t) - ((round s + round t:ℤ):ℝ)| :=
        distInt_le_abs_sub_int (s + t) (round s + round t)
    _ = |(s - (round s:ℝ)) + (t - (round t:ℝ))| := by push_cast; ring_nf
    _ ≤ |s - (round s:ℝ)| + |t - (round t:ℝ)| := abs_add_le _ _
theorem distInt_sub_ge (s t:ℝ) : distInt s - distInt t ≤ distInt (s - t) := by
  have h := distInt_add_le (s - t) t
  rw [sub_add_cancel] at h
  linarith
theorem four_mul_distInt_le_norm_e2pi_sub_one (t:ℝ) :
    4*distInt t ≤ ‖e2pi t - 1‖ := by
  set u : ℝ := t - (round t:ℝ)
  have hu_abs : |u| = distInt t := rfl
  have hu_le : |u| ≤ 1/2 := abs_sub_round t
  have he_eq : e2pi t = e2pi u := by
    have ht : t = u + (round t:ℝ) := by dsimp only [u]; ring
    rw [ht, e2pi_add]
    have h1 : e2pi ((round t:ℤ):ℝ) = 1 := by
      unfold e2pi
      rw [show (2:ℂ) * Real.pi * (((round t:ℤ):ℝ):ℂ) * I =
        ((round t:ℤ):ℂ) * (2*Real.pi * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (round t)
    rw [h1, mul_one]
  rw [he_eq]
  have hnorm_eq : ‖e2pi u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have hfac : e2pi u - 1 = e2pi (u / 2) * (e2pi (u / 2) - e2pi (-(u / 2))) := by
      rw [mul_sub, ← e2pi_add, ← e2pi_add, add_neg_cancel, e2pi_zero]
      congr 2; ring
    have hsin : e2pi (u / 2) - e2pi (-(u / 2)) = 2*I * Complex.sin ((Real.pi * u:ℝ):ℂ) := by
      rw [Complex.sin]
      unfold e2pi
      have ha : ((Real.pi * u:ℝ):ℂ) * I = 2*Real.pi * ((u / 2:ℝ):ℂ) * I := by
        push_cast; ring
      have hb : -((Real.pi * u:ℝ):ℂ) * I = 2*Real.pi * ((-(u / 2):ℝ):ℂ) * I := by
        push_cast; ring
      rw [ha, hb]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hfac, norm_mul, norm_e2pi, one_mul, hsin, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, ← Complex.ofReal_sin,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, ← hu_abs]
  have hjordan : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have h1 : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos, (abs_le.mp hu_le).2]))]
      · have hpiu : Real.pi * |u| = -(Real.pi * u) := by rw [abs_of_nonpos hu]; ring
        have hsin_nn : 0 ≤ Real.sin (Real.pi * |u|) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by nlinarith [Real.pi_pos, hu_le])
        rw [show Real.sin (Real.pi * u) = -Real.sin (Real.pi * |u|) by
          rw [hpiu, Real.sin_neg, neg_neg], abs_neg, abs_of_nonneg hsin_nn]
    rw [h1]
    have hmul := Real.mul_le_sin (x := Real.pi * |u|) (by positivity)
      (by nlinarith [Real.pi_pos])
    have hsimp : 2/Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [Real.pi_ne_zero]
    linarith
  linarith
theorem exists_coprime_rat_approx (ω:ℝ) {Q:ℕ} (hQ : 1 ≤ Q) :
    ∃ (a:ℤ) (q:ℕ), 1 ≤ q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
      |ω - (a:ℝ) / q| < 1/((q:ℝ) * Q) := by
  have hQ_pos : (0:ℝ) < (Q:ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let bin : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊Int.fract ((k.1:ℝ) * ω) * (Q:ℝ)⌋.toNat, by
      have hnn : 0 ≤ Int.fract ((k.1:ℝ) * ω) * (Q:ℝ) :=
        mul_nonneg (Int.fract_nonneg _) hQ_pos.le
      have hlt : Int.fract ((k.1:ℝ) * ω) * (Q:ℝ) < (Q:ℝ) := by
        have := Int.fract_lt_one ((k.1:ℝ) * ω); nlinarith
      have hfl : ⌊Int.fract ((k.1:ℝ) * ω) * (Q:ℝ)⌋ < (Q:ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hfl_nn : 0 ≤ ⌊Int.fract ((k.1:ℝ) * ω) * (Q:ℝ)⌋ := Int.floor_nonneg.mpr hnn
      omega⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hex_raw : ∃ (a₀:ℤ) (q₀:ℕ), 1 ≤ q₀ ∧ q₀ ≤ Q ∧
      |(q₀:ℝ) * ω - (a₀:ℝ)| < 1/(Q:ℝ) := by
    have hpair : ∀ i j : Fin (Q + 1), i.1 < j.1 → bin i = bin j →
        ∃ (a₀:ℤ) (q₀:ℕ), 1 ≤ q₀ ∧ q₀ ≤ Q ∧ |(q₀:ℝ) * ω - (a₀:ℝ)| < 1/(Q:ℝ) := by
      intro i j hij hbij
      refine ⟨⌊(j.1:ℝ) * ω⌋ - ⌊(i.1:ℝ) * ω⌋, j.1 - i.1, by omega, by omega, ?_⟩
      have heq_fl : ⌊Int.fract ((i.1:ℝ) * ω) * (Q:ℝ)⌋ =
          ⌊Int.fract ((j.1:ℝ) * ω) * (Q:ℝ)⌋ := by
        have hval := congrArg Fin.val hbij
        dsimp only [bin] at hval
        have hi_nn : 0 ≤ ⌊Int.fract ((i.1:ℝ) * ω) * (Q:ℝ)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hQ_pos.le)
        have hj_nn : 0 ≤ ⌊Int.fract ((j.1:ℝ) * ω) * (Q:ℝ)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hQ_pos.le)
        omega
      have hfi_lo := Int.floor_le (Int.fract ((i.1:ℝ) * ω) * (Q:ℝ))
      have hfi_hi := Int.lt_floor_add_one (Int.fract ((i.1:ℝ) * ω) * (Q:ℝ))
      have hfj_lo := Int.floor_le (Int.fract ((j.1:ℝ) * ω) * (Q:ℝ))
      have hfj_hi := Int.lt_floor_add_one (Int.fract ((j.1:ℝ) * ω) * (Q:ℝ))
      rw [heq_fl] at hfi_lo hfi_hi
      have hdiff_lt : |Int.fract ((j.1:ℝ) * ω) - Int.fract ((i.1:ℝ) * ω)| < 1/(Q:ℝ) := by
        rw [abs_lt]
        have h1 : Int.fract ((j.1:ℝ) * ω) * (Q:ℝ) - Int.fract ((i.1:ℝ) * ω) * (Q:ℝ) < 1 :=
          by linarith
        have h2 : -(1:ℝ) < Int.fract ((j.1:ℝ) * ω) * (Q:ℝ) -
            Int.fract ((i.1:ℝ) * ω) * (Q:ℝ) := by linarith
        constructor
        · rw [← neg_div, div_lt_iff₀ hQ_pos]; linarith
        · rw [lt_div_iff₀ hQ_pos]; linarith
      have hrew : (((j.1 - i.1:ℕ):ℝ) * ω - ((⌊(j.1:ℝ) * ω⌋ - ⌊(i.1:ℝ) * ω⌋ : ℤ):ℝ)) =
          Int.fract ((j.1:ℝ) * ω) - Int.fract ((i.1:ℝ) * ω) := by
        rw [Nat.cast_sub hij.le, Int.cast_sub, Int.fract, Int.fract]; ring
      rwa [hrew]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpair k₁ k₂ hlt hbin
    · exact hpair k₂ k₁ hgt hbin.symm
  obtain ⟨a₀, q₀, hq₀_pos, hq₀_le, happ⟩ := hex_raw
  let g : ℕ := Int.gcd a₀ q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_dvd_a : (g:ℤ) ∣ a₀ := Int.gcd_dvd_left a₀ q₀
  have hg_dvd_q : g ∣ q₀ := by
    have h : (g:ℤ) ∣ (q₀:ℤ) := Int.gcd_dvd_right a₀ q₀
    exact Int.natCast_dvd_natCast.mp h
  let a : ℤ := a₀ / (g:ℤ)
  let q : ℕ := q₀ / g
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q
  have ha_mul : a * (g:ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a
  have hq_pos : 1 ≤ q := by
    by_contra h0; push Not at h0
    have hq0 : q = 0 := Nat.lt_one_iff.mp h0
    rw [hq0, zero_mul] at hq_mul; omega
  have hq_le : q ≤ Q := (Nat.div_le_self q₀ g).trans hq₀_le
  have hcop : Int.gcd a q = 1 := by
    have h1 : (a.natAbs * g).gcd (q * g) = a.natAbs.gcd q * g :=
      Nat.gcd_mul_right a.natAbs g q
    have ha_abs : a.natAbs * g = a₀.natAbs := by
      have := congrArg Int.natAbs ha_mul
      simpa [Int.natAbs_mul] using this
    rw [ha_abs, hq_mul] at h1
    have h2 : g = Int.gcd a q * g := h1
    exact (Nat.eq_of_mul_eq_mul_right hg_pos (by omega)).symm
  refine ⟨a, q, hq_pos, hq_le, hcop, ?_⟩
  have hq0_posR : (0:ℝ) < (q₀:ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hq_posR : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hg_posR : (0:ℝ) < (g:ℝ) := by exact_mod_cast hg_pos
  have hfrac_eq : (a:ℝ) / (q:ℝ) = (a₀:ℝ) / (q₀:ℝ) := by
    have hqR : (q:ℝ) * (g:ℝ) = (q₀:ℝ) := by exact_mod_cast hq_mul
    have haR : (a:ℝ) * (g:ℝ) = (a₀:ℝ) := by exact_mod_cast ha_mul
    rw [← haR, ← hqR]
    field_simp [hq_posR.ne', hg_posR.ne']
  rw [hfrac_eq]
  have hdiv : |ω - (a₀:ℝ) / (q₀:ℝ)| = |(q₀:ℝ) * ω - (a₀:ℝ)| / (q₀:ℝ) := by
    rw [show ω - (a₀:ℝ) / (q₀:ℝ) = ((q₀:ℝ) * ω - (a₀:ℝ)) / (q₀:ℝ) by
      field_simp [hq0_posR.ne'], abs_div, abs_of_pos hq0_posR]
  rw [hdiv]
  calc |(q₀:ℝ) * ω - (a₀:ℝ)| / (q₀:ℝ)
      < (1/(Q:ℝ)) / (q₀:ℝ) := div_lt_div_of_pos_right happ hq0_posR
    _ = 1/((q₀:ℝ) * (Q:ℝ)) := by ring
    _ ≤ 1/((q:ℝ) * (Q:ℝ)) := by gcongr; exact_mod_cast Nat.div_le_self q₀ g
noncomputable def fejerKernel (R:ℕ) (t:ℝ) : ℝ :=
  (‖∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t)‖ / (R:ℝ))^2
theorem fejerKernel_nonneg (R:ℕ) (t:ℝ) : 0 ≤ fejerKernel R t := sq_nonneg _
theorem fejerKernel_le_one {R:ℕ} (hR : 1 ≤ R) (t:ℝ) : fejerKernel R t ≤ 1 := by
  unfold fejerKernel
  have hR_pos : (0:ℝ) < (R:ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hsum : ‖∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t)‖ ≤ (R:ℝ) := by
    calc ‖∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t)‖
        ≤ ∑ j ∈ Finset.range R, ‖e2pi ((j:ℝ) * t)‖ := norm_sum_le _ _
      _ = (R:ℝ) := by simp [norm_e2pi]
  have hdiv : ‖∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t)‖ / (R:ℝ) ≤ 1 :=
    (div_le_one hR_pos).mpr hsum
  nlinarith [div_nonneg (norm_nonneg (∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t))) hR_pos.le]
theorem fejerKernel_le_inv_distInt_sq {R:ℕ} (hR : 1 ≤ R) {t:ℝ} (ht : 0 < distInt t) :
    fejerKernel R t ≤ 1/(4*(R:ℝ)^2*distInt t^2) := by
  unfold fejerKernel
  have hR_pos : (0:ℝ) < (R:ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hne : e2pi t ≠ 1 := by
    intro h1
    have h4 := four_mul_distInt_le_norm_e2pi_sub_one t
    rw [h1, sub_self, norm_zero] at h4
    linarith
  have hgeom : (∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t)) = (e2pi t^R - 1) / (e2pi t - 1) := by
    have : (fun j : ℕ => e2pi ((j:ℝ) * t)) = fun j : ℕ => e2pi t^j := funext fun j =>
      e2pi_nat_mul j t
    rw [this, geom_sum_eq hne]
  have hnorm_sum : ‖∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t)‖ ≤ 1/(2*distInt t) := by
    rw [hgeom, norm_div]
    have hnum : ‖e2pi t^R - 1‖ ≤ 2 := by
      calc ‖e2pi t^R - 1‖ ≤ ‖e2pi t^R‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_e2pi, one_pow, norm_one]; norm_num
    have hden := four_mul_distInt_le_norm_e2pi_sub_one t
    have hden_pos : 0 < 4*distInt t := by positivity
    calc ‖e2pi t^R - 1‖ / ‖e2pi t - 1‖
        ≤ 2/(4*distInt t) := div_le_div₀ (by norm_num) hnum hden_pos hden
      _ = 1/(2*distInt t) := by ring
  have hdiv : ‖∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t)‖ / (R:ℝ) ≤
      1/(2*(R:ℝ) * distInt t) := by
    calc ‖∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t)‖ / (R:ℝ)
        ≤ (1/(2*distInt t)) / (R:ℝ) := div_le_div_of_nonneg_right hnorm_sum hR_pos.le
      _ = 1/(2*(R:ℝ) * distInt t) := by ring
  calc (‖∑ j ∈ Finset.range R, e2pi ((j:ℝ) * t)‖ / (R:ℝ))^2
      ≤ (1/(2*(R:ℝ) * distInt t))^2 := pow_le_pow_left₀ (by positivity) hdiv 2
    _ = 1/(4*(R:ℝ)^2*distInt t^2) := by ring
theorem fejer_double_sum_e2pi {R:ℕ} (hR : 1 ≤ R) (t:ℝ) :
    (((R:ℝ)^2:ℝ):ℂ)⁻¹ *
      ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R, e2pi (((j₁:ℝ) - (j₂:ℝ)) * t) =
      (fejerKernel R t:ℂ) := by
  have hR_pos : (0:ℝ) < (R:ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hprod : ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R, e2pi (((j₁:ℝ) - (j₂:ℝ)) * t) =
      (∑ j₁ ∈ Finset.range R, e2pi ((j₁:ℝ) * t)) *
        starRingEnd ℂ (∑ j₂ ∈ Finset.range R, e2pi ((j₂:ℝ) * t)) := by
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [conj_e2pi, ← e2pi_add]; congr 1; ring
  rw [hprod, Complex.mul_conj']
  unfold fejerKernel
  rw [div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, div_eq_inv_mul]
theorem abs_log_norm_cocycle_shift_le {α V E B:ℝ} (hE : |E| ≤ B)
    (x:ℝ) (N:ℕ) (j:ℤ) :
    |Real.log ‖almostMathieuCocycle α V (x + (j:ℝ) * α) E N‖ -
      Real.log ‖almostMathieuCocycle α V x E N‖| ≤
      2 * |(j:ℝ)| * Real.log (Real.sqrt ((B + 2 * |V|)^2 + 2)) := by
  set M : ℝ := Real.sqrt ((B + 2 * |V|)^2 + 2)
  have hM_ge : Real.sqrt 2 ≤ M := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (B + 2 * |V|)])
  have hM_gt1 : 1 < M := lt_of_lt_of_le (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hM_ge
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have hT_le : ∀ (θ:ℝ) (n:ℤ), ‖almostMathieuTransferMatrix α V θ E n‖ ≤ M := fun θ n =>
    (norm_almostMathieuTransferMatrix_le α V θ E n).trans
      (Real.sqrt_le_sqrt (by nlinarith [abs_nonneg E, abs_nonneg V]))
  have hstep : ∀ θ:ℝ,
      |Real.log ‖almostMathieuCocycle α V (θ + α) E N‖ -
        Real.log ‖almostMathieuCocycle α V θ E N‖| ≤ 2*Real.log M := by
    intro θ
    have hnorm_inv : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det = 1 →
        ∃ Ainv : Matrix (Fin 2) (Fin 2) ℝ, Ainv * A = 1 ∧ A * Ainv = 1 ∧ ‖Ainv‖ = ‖A‖ := by
      intro A hdetA
      refine ⟨!![A 1 1, -A 0 1; -A 1 0, A 0 0], ?_, ?_, ?_⟩
      · rw [Matrix.det_fin_two] at hdetA
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
      · rw [Matrix.det_fin_two] at hdetA
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
      · rw [norm_fin_two_eq, norm_fin_two_eq]; congr 1; simp; ring
    have hcoc1 := almostMathieuCocycle_succ α V θ E N
    have hcoc2 := almostMathieuCocycle_add α V θ E 1 N
    rw [Nat.cast_one, one_mul, almostMathieuCocycle_succ, almostMathieuCocycle_zero,
      Matrix.mul_one, add_comm 1 N] at hcoc2
    simp only [Nat.cast_zero] at hcoc2
    obtain ⟨T0inv, -, hT0R, hT0n⟩ :=
      hnorm_inv _ (det_almostMathieuTransferMatrix α V θ E 0)
    obtain ⟨TNinv, hTNL, -, hTNn⟩ :=
      hnorm_inv _ (det_almostMathieuTransferMatrix α V θ E N)
    have hrel1 : almostMathieuCocycle α V (θ + α) E N =
        almostMathieuTransferMatrix α V θ E N *
          almostMathieuCocycle α V θ E N * T0inv := by
      have h := congrArg (· * T0inv) hcoc2
      rw [Matrix.mul_assoc, hT0R, Matrix.mul_one, hcoc1] at h; exact h.symm
    have hrel2 : almostMathieuCocycle α V θ E N =
        TNinv * almostMathieuCocycle α V (θ + α) E N *
          almostMathieuTransferMatrix α V θ E 0 := by
      have h := congrArg (TNinv * ·) hcoc1
      rw [← Matrix.mul_assoc, hTNL, Matrix.one_mul, hcoc2, ← Matrix.mul_assoc] at h; exact h.symm
    have h1 : ‖almostMathieuCocycle α V (θ + α) E N‖ ≤
        M^2 * ‖almostMathieuCocycle α V θ E N‖ := by
      rw [hrel1]
      calc ‖almostMathieuTransferMatrix α V θ E N *
              almostMathieuCocycle α V θ E N * T0inv‖
          ≤ ‖almostMathieuTransferMatrix α V θ E N *
              almostMathieuCocycle α V θ E N‖ * ‖T0inv‖ := norm_mul_le _ _
        _ ≤ (‖almostMathieuTransferMatrix α V θ E N‖ *
              ‖almostMathieuCocycle α V θ E N‖) * ‖T0inv‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (M * ‖almostMathieuCocycle α V θ E N‖) * M := by
            rw [hT0n]; gcongr
            · exact hT_le θ N
            · exact hT_le θ 0
        _ = M^2 * ‖almostMathieuCocycle α V θ E N‖ := by ring
    have h2 : ‖almostMathieuCocycle α V θ E N‖ ≤
        M^2 * ‖almostMathieuCocycle α V (θ + α) E N‖ := by
      rw [hrel2]
      calc ‖TNinv * almostMathieuCocycle α V (θ + α) E N *
              almostMathieuTransferMatrix α V θ E 0‖
          ≤ ‖TNinv * almostMathieuCocycle α V (θ + α) E N‖ *
              ‖almostMathieuTransferMatrix α V θ E 0‖ := norm_mul_le _ _
        _ ≤ (‖TNinv‖ * ‖almostMathieuCocycle α V (θ + α) E N‖) *
              ‖almostMathieuTransferMatrix α V θ E 0‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (M * ‖almostMathieuCocycle α V (θ + α) E N‖) * M := by
            rw [hTNn]; gcongr
            · exact hT_le θ N
            · exact hT_le θ 0
        _ = M^2 * ‖almostMathieuCocycle α V (θ + α) E N‖ := by ring
    have hp1 : 0 < ‖almostMathieuCocycle α V (θ + α) E N‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    have hp2 : 0 < ‖almostMathieuCocycle α V θ E N‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    have hl1 := Real.log_le_log hp1 h1
    have hl2 := Real.log_le_log hp2 h2
    rw [Real.log_mul (pow_ne_zero 2 hM_pos.ne') hp2.ne', Real.log_pow] at hl1
    rw [Real.log_mul (pow_ne_zero 2 hM_pos.ne') hp1.ne', Real.log_pow] at hl2
    push_cast at hl1 hl2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnat : ∀ (m:ℕ) (θ:ℝ),
      |Real.log ‖almostMathieuCocycle α V (θ + (m:ℝ) * α) E N‖ -
        Real.log ‖almostMathieuCocycle α V θ E N‖| ≤ 2*(m:ℝ) * Real.log M := by
    intro m
    induction m with
    | zero => intro θ; simp
    | succ m ih =>
      intro θ
      rw [show θ + ((m + 1:ℕ):ℝ) * α = (θ + (m:ℝ) * α) + α by push_cast; ring]
      have htri := abs_sub_le
        (Real.log ‖almostMathieuCocycle α V ((θ + (m:ℝ) * α) + α) E N‖)
        (Real.log ‖almostMathieuCocycle α V (θ + (m:ℝ) * α) E N‖)
        (Real.log ‖almostMathieuCocycle α V θ E N‖)
      have h1 := hstep (θ + (m:ℝ) * α)
      have h2 := ih θ
      push_cast; linarith
  cases j with
  | ofNat m => simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using hnat m x
  | negSucc m =>
    have hrew : x = (x + ((Int.negSucc m:ℤ):ℝ) * α) + ((m + 1:ℕ):ℝ) * α := by
      rw [Int.cast_negSucc]; push_cast; ring
    have h := hnat (m + 1) (x + ((Int.negSucc m:ℤ):ℝ) * α)
    rw [← hrew, abs_sub_comm] at h
    have habs : |((Int.negSucc m:ℤ):ℝ)| = ((m + 1:ℕ):ℝ) := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
    rwa [habs]
private theorem tsum_inv_sq_tail_le {K:ℕ} (hK : 1 ≤ K) :
    (∑' n:ℕ, 1/(((K + 1 + n:ℕ):ℝ))^2) ≤ 2/(K:ℝ) := by
  have hK_pos : (0:ℝ) < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have htele : ∀ N:ℕ,
      (∑ n ∈ Finset.range N, 1/(((K + 1 + n:ℕ):ℝ))^2) ≤ 1/(K:ℝ) := by
    intro N
    have hterm : ∀ n:ℕ, 1/(((K + 1 + n:ℕ):ℝ))^2 ≤
        1/((K + n:ℕ):ℝ) - 1/((K + n + 1:ℕ):ℝ) := by
      intro n
      have hp1 : (0:ℝ) < ((K + n:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < K + n)
      have hp2 : (0:ℝ) < ((K + 1 + n:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < K + 1 + n)
      have hcast : ((K + n + 1:ℕ):ℝ) = ((K + 1 + n:ℕ):ℝ) := by push_cast; ring
      rw [hcast, div_sub_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ (pow_pos hp2 2) (mul_pos hp1 hp2)]
      push_cast; nlinarith
    calc ∑ n ∈ Finset.range N, 1/(((K + 1 + n:ℕ):ℝ))^2
        ≤ ∑ n ∈ Finset.range N, (1/((K + n:ℕ):ℝ) - 1/((K + n + 1:ℕ):ℝ)) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = 1/(K:ℝ) - 1/((K + N:ℕ):ℝ) := by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih, show K + (N + 1) = K + N + 1 by omega]; ring
      _ ≤ 1/(K:ℝ) := sub_le_self _ (by positivity)
  have hsum : Summable fun n : ℕ => 1/(((K + 1 + n:ℕ):ℝ))^2 := by
    have h0 : Summable fun n : ℕ => (1:ℝ) / (n:ℝ)^2 := by simp
    exact ((summable_nat_add_iff (K + 1)).mpr h0).congr fun n => by congr 2; push_cast; ring
  have hle := hsum.tsum_le_of_sum_range_le htele
  have h2 : 1/(K:ℝ) ≤ 2/(K:ℝ) := by gcongr; norm_num
  exact hle.trans h2
private theorem harmonic_sum_le_one_add_log {L:ℕ} (hL : 1 ≤ L) :
    (∑ ℓ ∈ Finset.Icc 1 L, (1:ℝ) / (ℓ:ℝ)) ≤ 1 + Real.log (L:ℝ) := by
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · simp
    · have hstep : (1:ℝ) / ((L + 1:ℕ):ℝ) ≤
          Real.log ((L + 1:ℕ):ℝ) - Real.log (L:ℝ) := by
        have hLp : (0:ℝ) < (L:ℝ) := by exact_mod_cast hLpos
        have hL1p : (0:ℝ) < ((L + 1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos L
        have h1 := Real.log_le_sub_one_of_pos (div_pos hLp hL1p)
        rw [Real.log_div hLp.ne' hL1p.ne'] at h1
        have hfrac : (L:ℝ) / ((L + 1:ℕ):ℝ) - 1 = -(1/((L + 1:ℕ):ℝ)) := by
          field_simp [hL1p.ne']; push_cast; ring
        linarith
      have hunion : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hunion, Finset.sum_insert (by simp)]
      linarith [ih hLpos]
private theorem rat_approx_bucket_card {ω:ℝ} {a:ℤ} {q:ℕ} (hq : 4 ≤ q)
    (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    (k₀:ℕ) {m:ℕ} (hm : m ≤ q / 2) :
    let bucket : ℕ → ℕ := fun k => ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋.toNat
    (∀ k, bucket k < 2*q + 1) ∧
    ((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0)).card ≤ 1 ∧
    (∀ s:ℕ, 1 ≤ s → ((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s)).card ≤ 2) := by
  intro bucket
  have hq_pos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  let u : ℕ → ℝ := fun k => (k:ℝ) * ω - (round ((k:ℝ) * ω):ℝ)
  have hu_abs : ∀ k, |u k| = distInt ((k:ℝ) * ω) := fun _ => rfl
  have hbucket_lt : ∀ k, bucket k < 2*q + 1 := fun k => by
    dsimp only [bucket]
    have h1 : 4*(q:ℝ) * distInt ((k:ℝ) * ω) ≤ 2*(q:ℝ) := by
      have := distInt_le_half ((k:ℝ) * ω); nlinarith
    have hfl : ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋ ≤ (2*q:ℤ) :=
      Int.floor_le_iff.mpr (by push_cast; linarith)
    have hnn : 0 ≤ ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by positivity) (distInt_nonneg _))
    omega
  have hu_sep : ∀ k₁ ∈ Finset.Ico k₀ (k₀ + m), ∀ k₂ ∈ Finset.Ico k₀ (k₀ + m), k₁ ≠ k₂ →
      1/(2*(q:ℝ)) ≤ |u k₁ - u k₂| := by
    intro k₁ hk₁ k₂ hk₂ hne
    simp only [Finset.mem_Ico] at hk₁ hk₂
    set d : ℤ := (k₁:ℤ) - (k₂:ℤ)
    have hd_ne : d ≠ 0 := by omega
    have hd_abs : d.natAbs < q := by omega
    have hd_le : |(d:ℝ)| ≤ (q:ℝ) / 2 := by
      have h1 : d.natAbs ≤ q / 2 := by omega
      have h2 : (d.natAbs:ℝ) ≤ ((q / 2:ℕ):ℝ) := by exact_mod_cast h1
      have h3 : |(d:ℝ)| = (d.natAbs:ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith [Nat.cast_div_le (m := q) (n := 2) (α := ℝ)]
    have hnot_dvd : ¬ ((q:ℤ) ∣ d * a) := by
      intro hdvd
      have hcopZ : IsCoprime (q:ℤ) a :=
        (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hcop)).symm
      have hq_le : q ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd_ne)
        (Int.natCast_dvd.mp (hcopZ.dvd_of_dvd_mul_right hdvd))
      omega
    have hrat_lb : 1/(q:ℝ) ≤ distInt ((d:ℝ) * ((a:ℝ) / (q:ℝ))) := by
      unfold distInt
      set r := round ((d:ℝ) * ((a:ℝ) / (q:ℝ)))
      have hnum_ne : d * a - r * (q:ℤ) ≠ 0 := fun h0 => hnot_dvd ⟨r, by linarith⟩
      have hnum_ge : (1:ℝ) ≤ |((d * a - r * (q:ℤ):ℤ):ℝ)| := by
        have h1 : (1:ℤ) ≤ |d * a - r * (q:ℤ)| := Int.one_le_abs hnum_ne
        exact_mod_cast h1
      have hrew : (d:ℝ) * ((a:ℝ) / (q:ℝ)) - (r:ℝ) =
          ((d * a - r * (q:ℤ):ℤ):ℝ) / (q:ℝ) := by
        push_cast; field_simp [hq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right hnum_ge hq_pos.le
    have herr : distInt ((d:ℝ) * (ω - (a:ℝ) / (q:ℝ))) ≤ 1/(2*(q:ℝ)) := by
      calc distInt ((d:ℝ) * (ω - (a:ℝ) / (q:ℝ)))
          ≤ |(d:ℝ) * (ω - (a:ℝ) / (q:ℝ)) - ((0:ℤ):ℝ)| := distInt_le_abs_sub_int _ 0
        _ = |(d:ℝ)| * |ω - (a:ℝ) / (q:ℝ)| := by simp [abs_mul]
        _ ≤ ((q:ℝ) / 2) * (1/(q:ℝ)^2) :=
            mul_le_mul hd_le happ.le (abs_nonneg _) (by positivity)
        _ = 1/(2*(q:ℝ)) := by field_simp [hq_pos.ne']
    have hdist : 1/(2*(q:ℝ)) ≤ distInt ((d:ℝ) * ω) := by
      rw [show (d:ℝ) * ω = (d:ℝ) * ((a:ℝ) / (q:ℝ)) +
          (d:ℝ) * (ω - (a:ℝ) / (q:ℝ)) by ring]
      have htri := distInt_sub_ge ((d:ℝ) * ((a:ℝ) / (q:ℝ)))
        (-((d:ℝ) * (ω - (a:ℝ) / (q:ℝ))))
      rw [sub_neg_eq_add, distInt_neg] at htri
      have hhalf : 1/(q:ℝ) - 1/(2*(q:ℝ)) = 1/(2*(q:ℝ)) := by ring
      linarith
    have hdiff : (d:ℝ) * ω - ((round ((k₁:ℝ) * ω) - round ((k₂:ℝ) * ω):ℤ):ℝ) =
        u k₁ - u k₂ := by dsimp only [d, u]; push_cast; ring
    exact hdist.trans (hdiff ▸ distInt_le_abs_sub_int ((d:ℝ) * ω) _)
  have hcard_zero : ((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
    by_contra hne
    simp only [Finset.mem_filter] at hk₁ hk₂
    have hlt1 : ∀ k, bucket k = 0 → 4*(q:ℝ) * |u k| < 1 := fun k hbk => by
      have hfl0 : ⌊4*(q:ℝ) * |u k|⌋ = 0 := by
        have hnn : 0 ≤ ⌊4*(q:ℝ) * |u k|⌋ := Int.floor_nonneg.mpr (by positivity)
        dsimp only [bucket] at hbk; rw [← hu_abs] at hbk; omega
      have := Int.lt_floor_add_one (4*(q:ℝ) * |u k|)
      rw [hfl0] at this; norm_num at this; exact this
    have h1 := hlt1 k₁ hk₁.2
    have h2 := hlt1 k₂ hk₂.2
    have hsep12 := hu_sep k₁ hk₁.1 k₂ hk₂.1 hne
    have htri : |u k₁ - u k₂| ≤ |u k₁| + |u k₂| := abs_sub _ _
    have hmul := mul_le_mul_of_nonneg_left (hsep12.trans htri)
      (by positivity : (0:ℝ) ≤ 4*(q:ℝ))
    have h4q : 4*(q:ℝ) * (1/(2*(q:ℝ))) = 2 := by field_simp [hq_pos.ne']; ring
    linarith
  have hcard_pos : ∀ s:ℕ, 1 ≤ s →
      ((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s)).card ≤ 2 := fun s _ => by
    let S := (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s)
    let Spos := S.filter (fun k => 0 ≤ u k)
    let Sneg := S.filter (fun k => ¬ 0 ≤ u k)
    have hcard_half : ∀ (T : Finset ℕ), T ⊆ S →
        (∀ k₁ ∈ T, ∀ k₂ ∈ T, |u k₁ - u k₂| = |(|u k₁| - |u k₂|)|) → T.card ≤ 1 := by
      intro T hT hsame
      refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
      by_contra hne
      have hS₁ := Finset.mem_filter.mp (hT hk₁)
      have hS₂ := Finset.mem_filter.mp (hT hk₂)
      have hfl : ∀ k, bucket k = s → (s:ℝ) ≤ 4*(q:ℝ) * |u k| ∧
          4*(q:ℝ) * |u k| < (s:ℝ) + 1 := fun k hbk => by
        have hfls : ⌊4*(q:ℝ) * |u k|⌋ = (s:ℤ) := by
          have hnn : 0 ≤ ⌊4*(q:ℝ) * |u k|⌋ := Int.floor_nonneg.mpr (by positivity)
          dsimp only [bucket] at hbk; rw [← hu_abs] at hbk; omega
        refine ⟨?_, ?_⟩
        · have h := Int.floor_le (4*(q:ℝ) * |u k|); rw [hfls] at h; exact_mod_cast h
        · have h := Int.lt_floor_add_one (4*(q:ℝ) * |u k|); rw [hfls] at h; exact_mod_cast h
      obtain ⟨h1lo, h1hi⟩ := hfl k₁ hS₁.2
      obtain ⟨h2lo, h2hi⟩ := hfl k₂ hS₂.2
      have hdiff_lt : 4*(q:ℝ) * |(|u k₁| - |u k₂|)| < 1 := by
        rw [show 4*(q:ℝ) * |(|u k₁| - |u k₂|)| =
            |(4*(q:ℝ) * |u k₁| - 4*(q:ℝ) * |u k₂|)| by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4*(q:ℝ))], abs_lt]
        constructor <;> linarith
      have hsep12 := hu_sep k₁ hS₁.1 k₂ hS₂.1 hne
      rw [hsame k₁ hk₁ k₂ hk₂] at hsep12
      have hmul := mul_le_mul_of_nonneg_left hsep12 (by positivity : (0:ℝ) ≤ 4*(q:ℝ))
      have h4q : 4*(q:ℝ) * (1/(2*(q:ℝ))) = 2 := by field_simp [hq_pos.ne']; ring
      linarith
    have h1 : Spos.card ≤ 1 := hcard_half Spos (Finset.filter_subset _ _) fun k₁ hk₁ k₂ hk₂ => by
      rw [abs_of_nonneg (Finset.mem_filter.mp hk₁).2, abs_of_nonneg (Finset.mem_filter.mp hk₂).2]
    have h2 : Sneg.card ≤ 1 := hcard_half Sneg (Finset.filter_subset _ _) fun k₁ hk₁ k₂ hk₂ => by
      rw [abs_of_neg (not_le.mp (Finset.mem_filter.mp hk₁).2),
        abs_of_neg (not_le.mp (Finset.mem_filter.mp hk₂).2),
        show -u k₁ - -u k₂ = -(u k₁ - u k₂) by ring, abs_neg]
    have htot := Finset.card_filter_add_card_filter_not (s := S) (p := fun k => 0 ≤ u k)
    dsimp only [S, Spos, Sneg] at h1 h2 htot
    omega
  exact ⟨hbucket_lt, hcard_zero, hcard_pos⟩
private theorem sum_inv_sq_range_le_two (n:ℕ) :
    (∑ s ∈ Finset.range n, (1:ℝ) / (((s + 1:ℕ):ℝ))^2) ≤ 2 := by
  have hsub : ∀ m:ℕ, (∑ s ∈ Finset.range (m + 1), (1:ℝ) / (((s + 1:ℕ):ℝ))^2) ≤
      2 - 1/((m + 1:ℕ):ℝ) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ihk =>
      rw [Finset.sum_range_succ]
      have hk1 : (0:ℝ) < ((k + 1:ℕ):ℝ) := by positivity
      have hk2 : (0:ℝ) < ((k + 2:ℕ):ℝ) := by positivity
      have hstep : (1:ℝ) / (((k + 2:ℕ):ℝ))^2 ≤
          1/((k + 1:ℕ):ℝ) - 1/((k + 2:ℕ):ℝ) := by
        rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (pow_pos hk2 2) (mul_pos hk1 hk2)]
        push_cast; nlinarith
      linarith
  cases n with
  | zero => norm_num
  | succ m => linarith [hsub m, show (0:ℝ) ≤ 1/((m + 1:ℕ):ℝ) by positivity]
private theorem block_fejer_sum_le {ω:ℝ} {a:ℤ} {q:ℕ} (hq : 4 ≤ q)
    (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    {R:ℕ} (hR : 4*q ≤ R) (k₀:ℕ) {m:ℕ} (hm : m ≤ q / 2) :
    (∑ k ∈ Finset.Ico k₀ (k₀ + m), fejerKernel R ((k:ℝ) * ω)) ≤ 2 := by
  have hq_pos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hR_pos : (0:ℝ) < (R:ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR1 : 1 ≤ R := by omega
  let bucket : ℕ → ℕ := fun k => ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋.toNat
  obtain ⟨hbucket_lt, hcard_zero, hcard_pos⟩ := rat_approx_bucket_card hq hcop happ k₀ hm
  rw [← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := Finset.range (2*q + 1))
    (fun k _ => Finset.mem_range.mpr (hbucket_lt k)), Finset.sum_range_succ']
  have hs0 : (∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0),
      fejerKernel R ((k:ℝ) * ω)) ≤ 1 := by
    calc ∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0),
            fejerKernel R ((k:ℝ) * ω)
        ≤ ∑ _k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0), (1:ℝ) :=
          Finset.sum_le_sum fun k _ => fejerKernel_le_one hR1 _
      _ = (((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0)).card:ℝ) := by simp
      _ ≤ 1 := by dsimp only [bucket]; exact_mod_cast hcard_zero
  have hs_pos : ∀ s:ℕ,
      (∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1),
        fejerKernel R ((k:ℝ) * ω)) ≤
      (8*(q:ℝ)^2/(R:ℝ)^2) * (1/(((s + 1:ℕ):ℝ))^2) := fun s => by
    have hterm : ∀ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1),
        fejerKernel R ((k:ℝ) * ω) ≤
          (4*(q:ℝ)^2/(R:ℝ)^2) * (1/(((s + 1:ℕ):ℝ))^2) := by
      intro k hk
      have hb := (Finset.mem_filter.mp hk).2
      have hfl : ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋ = ((s + 1:ℕ):ℤ) := by
        have hnn : 0 ≤ ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg (by positivity) (distInt_nonneg _))
        dsimp only [bucket] at hb; omega
      have hlo : ((s + 1:ℕ):ℝ) ≤ 4*(q:ℝ) * distInt ((k:ℝ) * ω) := by
        have h := Int.floor_le (4*(q:ℝ) * distInt ((k:ℝ) * ω))
        rw [hfl] at h
        exact_mod_cast h
      have hs1p : (0:ℝ) < ((s + 1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos s
      have hdist_ge : ((s + 1:ℕ):ℝ) / (4*(q:ℝ)) ≤ distInt ((k:ℝ) * ω) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc fejerKernel R ((k:ℝ) * ω)
          ≤ 1/(4*(R:ℝ)^2*distInt ((k:ℝ) * ω)^2) :=
            fejerKernel_le_inv_distInt_sq hR1 (lt_of_lt_of_le (by positivity) hdist_ge)
        _ ≤ 1/(4*(R:ℝ)^2*(((s + 1:ℕ):ℝ) / (4*(q:ℝ)))^2) := by gcongr
        _ = (4*(q:ℝ)^2/(R:ℝ)^2) * (1/(((s + 1:ℕ):ℝ))^2) := by
            field_simp [hq_pos.ne', hR_pos.ne', hs1p.ne']
    calc ∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1), _
        ≤ ∑ _k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1),
            ((4*(q:ℝ)^2/(R:ℝ)^2) * (1/(((s + 1:ℕ):ℝ))^2)) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1)).card:ℝ) *
            ((4*(q:ℝ)^2/(R:ℝ)^2) * (1/(((s + 1:ℕ):ℝ))^2)) := by
          simp [Finset.sum_const]
      _ ≤ 2*((4*(q:ℝ)^2/(R:ℝ)^2) * (1/(((s + 1:ℕ):ℝ))^2)) := by
          gcongr; dsimp only [bucket]; exact_mod_cast hcard_pos (s + 1) (Nat.succ_pos s)
      _ = (8*(q:ℝ)^2/(R:ℝ)^2) * (1/(((s + 1:ℕ):ℝ))^2) := by ring
  have hpos_sum : (∑ s ∈ Finset.range (2*q),
      ∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1),
        fejerKernel R ((k:ℝ) * ω)) ≤ 1 := by
    calc ∑ s ∈ Finset.range (2*q), _
        ≤ ∑ s ∈ Finset.range (2*q),
            ((8*(q:ℝ)^2/(R:ℝ)^2) * (1/(((s + 1:ℕ):ℝ))^2)) :=
          Finset.sum_le_sum fun s _ => hs_pos s
      _ = (8*(q:ℝ)^2/(R:ℝ)^2) *
            (∑ s ∈ Finset.range (2*q), (1:ℝ) / (((s + 1:ℕ):ℝ))^2) := by
          rw [Finset.mul_sum]
      _ ≤ (8*(q:ℝ)^2/(R:ℝ)^2) * 2 := by gcongr; exact sum_inv_sq_range_le_two (2*q)
      _ = 16*(q:ℝ)^2/(R:ℝ)^2 := by ring
      _ ≤ 1 := by
          rw [div_le_one (pow_pos hR_pos 2)]
          have h4qR : 4*(q:ℝ) ≤ (R:ℝ) := by exact_mod_cast hR
          nlinarith
  linarith
private theorem first_block_fejer_sum_le {ω:ℝ} {a:ℤ} {q:ℕ} (hq : 4 ≤ q)
    (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    {R:ℕ} (hR : 1 ≤ R) :
    (∑ k ∈ Finset.Icc 1 (q / 2), (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω)) ≤
      4*(q:ℝ) / (R:ℝ) := by
  have hq_pos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hR_pos : (0:ℝ) < (R:ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hIcc_eq : Finset.Icc 1 (q / 2) = Finset.Ico 1 (1 + q / 2) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hlb_each : ∀ k ∈ Finset.Icc 1 (q / 2), 1/(2*(q:ℝ)) ≤ distInt ((k:ℝ) * ω) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hnot_dvd : ¬ ((q:ℤ) ∣ (k:ℤ) * a) := by
      intro hdvd
      have hcopZ : IsCoprime (q:ℤ) a :=
        (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hcop)).symm
      have hle : q ≤ k := Nat.le_of_dvd (by omega)
        (Int.natCast_dvd_natCast.mp (hcopZ.dvd_of_dvd_mul_right hdvd))
      omega
    have hrat_lb : 1/(q:ℝ) ≤ distInt ((k:ℝ) * ((a:ℝ) / (q:ℝ))) := by
      unfold distInt
      set r := round ((k:ℝ) * ((a:ℝ) / (q:ℝ)))
      have hnum_ne : (k:ℤ) * a - r * (q:ℤ) ≠ 0 := fun h0 => hnot_dvd ⟨r, by linarith⟩
      have hnum_ge : (1:ℝ) ≤ |(((k:ℤ) * a - r * (q:ℤ):ℤ):ℝ)| := by
        have h1 : (1:ℤ) ≤ |(k:ℤ) * a - r * (q:ℤ)| := Int.one_le_abs hnum_ne
        exact_mod_cast h1
      have hrew : (k:ℝ) * ((a:ℝ) / (q:ℝ)) - (r:ℝ) =
          (((k:ℤ) * a - r * (q:ℤ):ℤ):ℝ) / (q:ℝ) := by
        push_cast; field_simp [hq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right hnum_ge hq_pos.le
    have hk_le : (k:ℝ) ≤ (q:ℝ) / 2 := by
      have h1 : (k:ℝ) ≤ ((q / 2:ℕ):ℝ) := by exact_mod_cast hk.2
      exact h1.trans Nat.cast_div_le
    have herr : distInt ((k:ℝ) * (ω - (a:ℝ) / (q:ℝ))) ≤ 1/(2*(q:ℝ)) := by
      calc distInt ((k:ℝ) * (ω - (a:ℝ) / (q:ℝ)))
          ≤ |(k:ℝ) * (ω - (a:ℝ) / (q:ℝ)) - ((0:ℤ):ℝ)| := distInt_le_abs_sub_int _ 0
        _ = (k:ℝ) * |ω - (a:ℝ) / (q:ℝ)| := by
            simp only [Int.cast_zero, sub_zero, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        _ ≤ ((q:ℝ) / 2) * (1/(q:ℝ)^2) :=
            mul_le_mul hk_le happ.le (abs_nonneg _) (by positivity)
        _ = 1/(2*(q:ℝ)) := by field_simp [hq_pos.ne']
    rw [show (k:ℝ) * ω = (k:ℝ) * ((a:ℝ) / (q:ℝ)) +
        (k:ℝ) * (ω - (a:ℝ) / (q:ℝ)) by ring]
    have htri := distInt_sub_ge ((k:ℝ) * ((a:ℝ) / (q:ℝ)))
      (-((k:ℝ) * (ω - (a:ℝ) / (q:ℝ))))
    rw [sub_neg_eq_add, distInt_neg] at htri
    have hhalf : 1/(q:ℝ) - 1/(2*(q:ℝ)) = 1/(2*(q:ℝ)) := by ring
    linarith
  have hfk_le : ∀ k ∈ Finset.Icc 1 (q / 2),
      fejerKernel R ((k:ℝ) * ω) ≤ 1/(2*(R:ℝ) * distInt ((k:ℝ) * ω)) := by
    intro k hk
    have hd_pos : 0 < distInt ((k:ℝ) * ω) := lt_of_lt_of_le (by positivity) (hlb_each k hk)
    have h1 := fejerKernel_le_one hR ((k:ℝ) * ω)
    have h2 := fejerKernel_le_inv_distInt_sq hR hd_pos
    set y : ℝ := 1/(2*(R:ℝ) * distInt ((k:ℝ) * ω))
    have hy_sq : fejerKernel R ((k:ℝ) * ω) ≤ y^2 := by
      dsimp only [y]; convert h2 using 1; ring
    rcases le_total y 1 with hy1 | hy1
    · exact hy_sq.trans (by nlinarith [show 0 ≤ y by positivity])
    · exact h1.trans hy1
  have hsum_inv_k_sq : (∑ k ∈ Finset.Icc 1 (q / 2), (1/(k:ℝ))^2) ≤ 2 := by
    rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
    have hrew : (∑ s ∈ Finset.range (1 + q / 2 - 1), (1/((1 + s:ℕ):ℝ))^2) =
        ∑ s ∈ Finset.range (q / 2), (1:ℝ) / (((s + 1:ℕ):ℝ))^2 := by
      rw [Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun s _ => by rw [div_pow, one_pow]; congr 2; push_cast; ring
    rw [hrew]
    exact sum_inv_sq_range_le_two (q / 2)
  have hsum_inv_dist_sq : (∑ k ∈ Finset.Icc 1 (q / 2), (1/distInt ((k:ℝ) * ω))^2) ≤
      32*(q:ℝ)^2 := by
    let bucket : ℕ → ℕ := fun k => ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋.toNat
    obtain ⟨hbucket_lt, -, hcard_pos⟩ := rat_approx_bucket_card hq hcop happ 1 le_rfl
    have hbucket_ge2 : ∀ k ∈ Finset.Ico 1 (1 + q / 2), 2 ≤ bucket k := fun k hk => by
      have h1 : 2 ≤ 4*(q:ℝ) * distInt ((k:ℝ) * ω) := by
        have := hlb_each k (hIcc_eq ▸ hk)
        have h4q : 4*(q:ℝ) * (1/(2*(q:ℝ))) = 2 := by field_simp [hq_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 4*(q:ℝ))
        linarith
      have hfl : (2:ℤ) ≤ ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋ :=
        Int.le_floor.mpr (by exact_mod_cast h1)
      dsimp only [bucket]; omega
    rw [hIcc_eq, ← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := Finset.Ico 2 (2*q + 1))
      (fun k hk => Finset.mem_Ico.mpr ⟨hbucket_ge2 k hk, hbucket_lt k⟩)]
    have hterm_s : ∀ s ∈ Finset.Ico 2 (2*q + 1),
        (∑ k ∈ (Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s),
          (1/distInt ((k:ℝ) * ω))^2) ≤
        32*(q:ℝ)^2*(1/((s:ℝ))^2) := by
      intro s hs
      have hs2 : 2 ≤ s := (Finset.mem_Ico.mp hs).1
      have hsp : (0:ℝ) < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hpt : ∀ k ∈ (Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s),
          (1/distInt ((k:ℝ) * ω))^2 ≤ 16*(q:ℝ)^2*(1/(s:ℝ)^2) := by
        intro k hk
        have hb := (Finset.mem_filter.mp hk).2
        have hfl : ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋ = (s:ℤ) := by
          have hnn : 0 ≤ ⌊4*(q:ℝ) * distInt ((k:ℝ) * ω)⌋ :=
            Int.floor_nonneg.mpr (mul_nonneg (by positivity) (distInt_nonneg _))
          dsimp only [bucket] at hb; omega
        have hlo : (s:ℝ) ≤ 4*(q:ℝ) * distInt ((k:ℝ) * ω) := by
          have h := Int.floor_le (4*(q:ℝ) * distInt ((k:ℝ) * ω))
          rw [hfl] at h
          exact_mod_cast h
        have hge : (s:ℝ) / (4*(q:ℝ)) ≤ distInt ((k:ℝ) * ω) :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hinv : 1/distInt ((k:ℝ) * ω) ≤ 4*(q:ℝ) / (s:ℝ) := by
          rw [div_le_div_iff₀ (lt_of_lt_of_le (div_pos hsp (by positivity)) hge) hsp]; linarith
        calc (1/distInt ((k:ℝ) * ω))^2 ≤ (4*(q:ℝ) / (s:ℝ))^2 :=
              pow_le_pow_left₀ (div_nonneg zero_le_one (distInt_nonneg _)) hinv 2
          _ = 16*(q:ℝ)^2*(1/(s:ℝ)^2) := by ring
      calc ∑ k ∈ (Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s), _
          ≤ ∑ _k ∈ (Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s),
              (16*(q:ℝ)^2*(1/(s:ℝ)^2)) := Finset.sum_le_sum hpt
        _ = (((Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s)).card:ℝ) *
              (16*(q:ℝ)^2*(1/(s:ℝ)^2)) := by simp [Finset.sum_const]
        _ ≤ 2*(16*(q:ℝ)^2*(1/(s:ℝ)^2)) := by
            gcongr; dsimp only [bucket]; exact_mod_cast hcard_pos s (by omega)
        _ = 32*(q:ℝ)^2*(1/(s:ℝ)^2) := by ring
    have hsum_s2 : (∑ s ∈ Finset.Ico 2 (2*q + 1), (1:ℝ) / (s:ℝ)^2) ≤ 1 := by
      have h1 : (∑ s ∈ Finset.Ico 2 (2*q + 1), (1:ℝ) / (s:ℝ)^2) + 1 =
          ∑ s ∈ Finset.range (2*q), (1:ℝ) / (((s + 1:ℕ):ℝ))^2 := by
        conv_rhs => rw [show 2*q = (2*q - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.cast_one, one_pow, div_one, add_left_inj]
        rw [Finset.sum_Ico_eq_sum_range, show 2*q + 1 - 2 = 2*q - 1 by omega]
        refine Finset.sum_congr rfl fun s _ => by congr 2; push_cast; ring
      have h2 := sum_inv_sq_range_le_two (2*q)
      linarith
    calc ∑ s ∈ Finset.Ico 2 (2*q + 1), _
        ≤ ∑ s ∈ Finset.Ico 2 (2*q + 1), (32*(q:ℝ)^2*(1/(s:ℝ)^2)) :=
          Finset.sum_le_sum hterm_s
      _ = 32*(q:ℝ)^2 * ∑ s ∈ Finset.Ico 2 (2*q + 1), (1:ℝ) / (s:ℝ)^2 := by
          rw [Finset.mul_sum]
      _ ≤ 32*(q:ℝ)^2*1 := by gcongr
      _ = 32*(q:ℝ)^2 := mul_one _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (q / 2))
    (fun k : ℕ => (1:ℝ) / (k:ℝ)) (fun k : ℕ => 1/distInt ((k:ℝ) * ω))
  have hprod_le : (∑ k ∈ Finset.Icc 1 (q / 2), (1/(k:ℝ)) * (1/distInt ((k:ℝ) * ω))) ≤
      8*(q:ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (∑ k ∈ Finset.Icc 1 (q / 2), (1/(k:ℝ)) * (1/distInt ((k:ℝ) * ω)))^2
        ≤ (∑ k ∈ Finset.Icc 1 (q / 2), (1/(k:ℝ))^2) *
            (∑ k ∈ Finset.Icc 1 (q / 2), (1/distInt ((k:ℝ) * ω))^2) := hcs
      _ ≤ 2*(32*(q:ℝ)^2) :=
            mul_le_mul hsum_inv_k_sq hsum_inv_dist_sq
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      _ = (8*(q:ℝ))^2 := by ring
  calc ∑ k ∈ Finset.Icc 1 (q / 2), (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω)
      ≤ ∑ k ∈ Finset.Icc 1 (q / 2),
          (1/(k:ℝ)) * (1/(2*(R:ℝ) * distInt ((k:ℝ) * ω))) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hfk_le k hk) (by positivity)
    _ = (1/(2*(R:ℝ))) *
          ∑ k ∈ Finset.Icc 1 (q / 2), (1/(k:ℝ)) * (1/distInt ((k:ℝ) * ω)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (1/(2*(R:ℝ))) * (8*(q:ℝ)) := by gcongr
    _ = 4*(q:ℝ) / (R:ℝ) := by ring
private theorem tail_L2_le {tailCoeff : ℤ → ℂ} (hsumm : Summable fun k : ℤ => ‖tailCoeff k‖)
    {K:ℕ} (hK : 1 ≤ K)
    (hbound : ∀ k:ℤ, ‖tailCoeff k‖ ≤ if (K:ℤ) < |k| then 1 / |(k:ℝ)| else 0) :
    (∫ x in (0:ℝ)..1, ‖∑' k:ℤ, tailCoeff k * e2pi ((k:ℝ) * x)‖^2) ≤ 4/(K:ℝ) := by
  let tailFun : ℝ → ℂ := fun x => ∑' k:ℤ, tailCoeff k * e2pi ((k:ℝ) * x)
  have hprod_summ : Summable fun p : ℤ × ℤ => ‖tailCoeff p.1*starRingEnd ℂ (tailCoeff p.2)‖ := by
    have h1 : (fun p : ℤ × ℤ => ‖tailCoeff p.1*starRingEnd ℂ (tailCoeff p.2)‖) =
        fun p : ℤ × ℤ => ‖tailCoeff p.1‖ * ‖tailCoeff p.2‖ := by
      funext p; rw [norm_mul, Complex.norm_conj]
    rw [h1]
    exact hsumm.mul_of_nonneg hsumm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hsq_hasSum : ∀ x:ℝ,
      HasSum (fun p : ℤ × ℤ =>
        (tailCoeff p.1*starRingEnd ℂ (tailCoeff p.2)) * e2pi (((p.1 - p.2:ℤ):ℝ) * x))
        (((‖tailFun x‖^2:ℝ)):ℂ) := by
    intro x
    have hs1_n : Summable fun k : ℤ => ‖tailCoeff k * e2pi ((k:ℝ) * x)‖ :=
      hsumm.congr fun k => by rw [norm_mul, norm_e2pi, mul_one]
    have hs2_n : Summable fun k : ℤ => ‖starRingEnd ℂ (tailCoeff k * e2pi ((k:ℝ) * x))‖ :=
      hsumm.congr fun k => by rw [Complex.norm_conj, norm_mul, norm_e2pi, mul_one]
    have hs1 : Summable fun k : ℤ => tailCoeff k * e2pi ((k:ℝ) * x) := hs1_n.of_norm
    have hprod_s := summable_mul_of_summable_norm hs1_n hs2_n
    have htsum_eq := tsum_mul_tsum_of_summable_norm hs1_n hs2_n
    have hmul : HasSum (fun p : ℤ × ℤ => (tailCoeff p.1*e2pi ((p.1:ℝ) * x)) *
        starRingEnd ℂ (tailCoeff p.2*e2pi ((p.2:ℝ) * x)))
        ((∑' k:ℤ, tailCoeff k * e2pi ((k:ℝ) * x)) *
          (∑' k:ℤ, starRingEnd ℂ (tailCoeff k * e2pi ((k:ℝ) * x)))) := by
      rw [htsum_eq]
      exact hprod_s.hasSum
    have hval : (∑' k:ℤ, tailCoeff k * e2pi ((k:ℝ) * x)) *
        (∑' k:ℤ, starRingEnd ℂ (tailCoeff k * e2pi ((k:ℝ) * x))) =
        (((‖tailFun x‖^2:ℝ)):ℂ) := by
      have hconj_tsum : (∑' k:ℤ, starRingEnd ℂ (tailCoeff k * e2pi ((k:ℝ) * x))) =
          starRingEnd ℂ (tailFun x) :=
        (hs1.hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq
      rw [hconj_tsum]
      simpa [Complex.ofReal_pow] using Complex.mul_conj' (tailFun x)
    rw [hval] at hmul
    refine hmul.congr_fun fun p => ?_
    simp only [map_mul, conj_e2pi]
    rw [show tailCoeff p.1*e2pi ((p.1:ℝ) * x) *
        (starRingEnd ℂ (tailCoeff p.2) * e2pi (-((p.2:ℝ) * x))) =
        tailCoeff p.1*starRingEnd ℂ (tailCoeff p.2) *
          (e2pi ((p.1:ℝ) * x) * e2pi (-((p.2:ℝ) * x))) by ring, ← e2pi_add]
    congr 2; push_cast; ring
  have hint_hasSum : HasSum
      (fun p : ℤ × ℤ => ∫ x in (0:ℝ)..1,
        (tailCoeff p.1*starRingEnd ℂ (tailCoeff p.2)) * e2pi (((p.1 - p.2:ℤ):ℝ) * x))
      (∫ x in (0:ℝ)..1, (((‖tailFun x‖^2:ℝ)):ℂ)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ => ‖tailCoeff p.1*starRingEnd ℂ (tailCoeff p.2)‖)
      (fun p => (continuous_const.mul (Continuous.cexp (by fun_prop))).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun x _ => by rw [norm_mul, norm_e2pi, mul_one])
      (Filter.Eventually.of_forall fun _ _ => hprod_summ)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ => hsq_hasSum x)
  have hdiag_summ : Summable fun k : ℤ => ‖tailCoeff k‖^2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (hsumm.mul_left (∑' j:ℤ, ‖tailCoeff j‖))
    rw [sq]; exact mul_le_mul_of_nonneg_right
      (Summable.le_tsum hsumm k fun _ _ => norm_nonneg _) (norm_nonneg _)
  have hdiag_hasSum : HasSum
      (fun p : ℤ × ℤ => ∫ x in (0:ℝ)..1,
        (tailCoeff p.1*starRingEnd ℂ (tailCoeff p.2)) * e2pi (((p.1 - p.2:ℤ):ℝ) * x))
      (((∑' k:ℤ, ‖tailCoeff k‖^2:ℝ)):ℂ) := by
    have heval : ∀ p : ℤ × ℤ,
        (∫ x in (0:ℝ)..1,
          (tailCoeff p.1*starRingEnd ℂ (tailCoeff p.2)) * e2pi (((p.1 - p.2:ℤ):ℝ) * x)) =
        if p.1 = p.2 then (((‖tailCoeff p.1‖^2:ℝ)):ℂ) else 0 := fun p => by
      rcases p with ⟨p₁, p₂⟩
      rw [intervalIntegral.integral_const_mul, integral_e2pi_int]
      by_cases h : p₁ = p₂
      · subst h; simp [Complex.mul_conj', Complex.ofReal_pow]
      · have hsub : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr h
        simp [h, hsub]
    simp_rw [heval]
    have h1 : HasSum (fun k : ℤ => (((‖tailCoeff k‖^2:ℝ)):ℂ))
        (((∑' k:ℤ, ‖tailCoeff k‖^2:ℝ)):ℂ) :=
      Complex.ofRealCLM.hasSum hdiag_summ.hasSum
    refine (hasSum_subtype_iff_of_support_subset (s := {p : ℤ × ℤ | p.1 = p.2}) ?_).mp ?_
    · intro p hp
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
      exact hp.1
    · let e : ℤ ≃ {p : ℤ × ℤ | p.1 = p.2} :=
        { toFun := fun k => ⟨(k, k), rfl⟩
          invFun := fun p => p.1.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl h) }
      exact e.hasSum_iff.mp (h1.congr_fun fun k => by simp [e])
  have heqC := hint_hasSum.unique hdiag_hasSum
  rw [intervalIntegral.integral_ofReal] at heqC
  have hparseval : (∫ x in (0:ℝ)..1, ‖tailFun x‖^2) = ∑' k:ℤ, ‖tailCoeff k‖^2 := by
    exact_mod_cast heqC
  rw [hparseval]
  have hpt_le : ∀ k:ℤ, ‖tailCoeff k‖^2 ≤
      if (K:ℤ) < |k| then 1 / |(k:ℝ)|^2 else 0 := fun k => by
    have hb := hbound k
    split_ifs at hb ⊢
    · calc ‖tailCoeff k‖^2 ≤ (1 / |(k:ℝ)|)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = 1 / |(k:ℝ)|^2 := by ring
    · have h0 : ‖tailCoeff k‖ = 0 := le_antisymm hb (norm_nonneg _)
      simp [h0]
  have hnat : Summable fun n : ℕ => 1/(((K + 1 + n:ℕ):ℝ))^2 := by
    have h0 : Summable fun n : ℕ => (1:ℝ) / (n:ℝ)^2 := by simp
    exact ((summable_nat_add_iff (K + 1)).mpr h0).congr fun n => by congr 2; push_cast; ring
  have hpos_val : ∀ n:ℕ,
      (if (K:ℤ) < |(Int.ofNat (n + (K + 1)))| then
        1 / |((Int.ofNat (n + (K + 1)):ℤ):ℝ)|^2 else 0) =
      1/(((K + 1 + n:ℕ):ℝ))^2 := fun n => by
    have hgt : (K:ℤ) < |(Int.ofNat (n + (K + 1)))| := by
      rw [Int.ofNat_eq_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]; omega
    rw [ite_eq_left_iff.mpr fun h => absurd hgt h, Int.ofNat_eq_natCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    congr 2; push_cast; ring
  have hneg_val : ∀ n:ℕ,
      (if (K:ℤ) < |(Int.negSucc (n + K))| then
        1 / |((Int.negSucc (n + K):ℤ):ℝ)|^2 else 0) =
      1/(((K + 1 + n:ℕ):ℝ))^2 := fun n => by
    have hgt : (K:ℤ) < |(Int.negSucc (n + K))| := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity : (0:ℤ) ≤ ↑(n + K) + 1)]; omega
    rw [ite_eq_left_iff.mpr fun h => absurd hgt h, Int.cast_negSucc, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    congr 2; push_cast; ring
  have hpos : Summable fun n : ℕ =>
      if (K:ℤ) < |(Int.ofNat n)| then 1 / |((Int.ofNat n:ℤ):ℝ)|^2 else 0 := by
    rw [← summable_nat_add_iff (K + 1)]
    exact hnat.congr fun n => (hpos_val n).symm
  have hneg : Summable fun m : ℕ =>
      if (K:ℤ) < |(Int.negSucc m)| then 1 / |((Int.negSucc m:ℤ):ℝ)|^2 else 0 := by
    rw [← summable_nat_add_iff K]
    exact hnat.congr fun n => (hneg_val n).symm
  have hdom_summ : Summable fun k : ℤ => if (K:ℤ) < |k| then 1 / |(k:ℝ)|^2 else 0 :=
    summable_int_of_nat_negSucc hpos hneg
  have htsum_bound : (∑' k:ℤ, if (K:ℤ) < |k| then 1 / |(k:ℝ)|^2 else 0) ≤ 4/(K:ℝ) := by
    rw [tsum_int_eq_nat_add_negSucc hdom_summ]
    have hp_eq :
        (∑' n:ℕ, if (K:ℤ) < |(Int.ofNat n)| then 1 / |((Int.ofNat n:ℤ):ℝ)|^2 else 0) =
        ∑' n:ℕ, 1/(((K + 1 + n:ℕ):ℝ))^2 := by
      rw [← hpos.sum_add_tsum_nat_add (K + 1)]
      have hzero : (∑ n ∈ Finset.range (K + 1),
          if (K:ℤ) < |(Int.ofNat n)| then 1 / |((Int.ofNat n:ℤ):ℝ)|^2 else 0) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have hlt : n < K + 1 := Finset.mem_range.mp hn
          have hnot : ¬ (K:ℤ) < |(Int.ofNat n)| := by
            rw [Int.ofNat_eq_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]; omega
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
      rw [hzero, zero_add]
      exact tsum_congr hpos_val
    have hn_eq :
        (∑' m:ℕ,
          if (K:ℤ) < |(Int.negSucc m)| then 1 / |((Int.negSucc m:ℤ):ℝ)|^2 else 0) =
        ∑' n:ℕ, 1/(((K + 1 + n:ℕ):ℝ))^2 := by
      rw [← hneg.sum_add_tsum_nat_add K]
      have hzero : (∑ m ∈ Finset.range K,
          if (K:ℤ) < |(Int.negSucc m)| then 1 / |((Int.negSucc m:ℤ):ℝ)|^2 else 0) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hlt : m < K := Finset.mem_range.mp hm
          have hnot : ¬ (K:ℤ) < |(Int.negSucc m)| := by
            rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity : (0:ℤ) ≤ ↑m + 1)]; omega
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
      rw [hzero, zero_add]
      exact tsum_congr hneg_val
    rw [hp_eq, hn_eq]
    have hle := tsum_inv_sq_tail_le hK
    have h4 : 2/(K:ℝ) + 2/(K:ℝ) = 4/(K:ℝ) := by ring
    linarith only [hle, h4]
  exact (hdiag_summ.tsum_le_tsum hpt_le hdom_summ).trans htsum_bound
private theorem finset_sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith
private theorem finset_sum_biUnion_le {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x :=
      finset_sum_union_le fun x hx => hf x (by simpa [Finset.biUnion_insert] using hx)
    have h2 : ∑ x ∈ s.biUnion t, f x ≤ ∑ b ∈ s, ∑ x ∈ t b, f x :=
      ih fun x hx => hf x (Finset.mem_biUnion.mpr (let ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
        ⟨b, Finset.mem_insert_of_mem hb, hxb⟩))
    linarith
theorem ldt_almostMathieu {ω V E B:ℝ} (hE : |E| ≤ B)
    {a:ℤ} {q:ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    {κ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hqκ : 1000 ≤ κ^2*(q:ℝ))
    {N:ℕ}
    (hN : 200*Real.log (Real.sqrt ((B + 2 * |V|)^2 + 2)) * (q:ℝ) / κ^2 ≤ N) :
    volume.real {x ∈ Set.Icc (0:ℝ) 1 |
        |Real.log ‖almostMathieuCocycle ω V x E N‖ / (N:ℝ) -
          lyapunovSum ω V E N / (N:ℝ)| > κ} ≤
      Real.exp (-(κ * (q:ℝ)) / 400) := by
  set C₀ : ℝ := Real.log (Real.sqrt ((B + 2 * |V|)^2 + 2))
  have hC₀_ge : 1/4 ≤ C₀ := by
    have hM : Real.sqrt 2 ≤ Real.sqrt ((B + 2 * |V|)^2 + 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (B + 2 * |V|)])
    have hlog2 : (1/2:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have hlogsq2 : Real.log (Real.sqrt 2) = Real.log 2/2 := Real.log_sqrt (by norm_num)
    have hle := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) hM
    linarith only [hlog2, hlogsq2, hle]
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hq_ge : 1000 ≤ (q:ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hq4 : 4 ≤ q := Nat.cast_le.mp (by linarith only [hq_ge] : (4:ℝ) ≤ (q:ℝ))
  have hq_pos : (0:ℝ) < (q:ℝ) := by linarith only [hq_ge]
  have hN_pos : 1 ≤ N := by
    have h1 : (1:ℝ) ≤ (N:ℝ) := by
      have : 1 ≤ 200*C₀ * (q:ℝ) / κ^2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1
  have hN_posR : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨c, hsumm_c, hc0, hck, hhasSum⟩ := exists_fourier_coeffs_log_norm ω V E hN_pos
  let uN : ℝ → ℝ := fun x => Real.log ‖almostMathieuCocycle ω V x E N‖ / (N:ℝ)
  let LN : ℝ := lyapunovSum ω V E N / (N:ℝ)
  let R : ℕ := Nat.ceil (40*(q:ℝ) / κ)
  have hR_ge : 40*(q:ℝ) / κ ≤ (R:ℝ) := Nat.le_ceil _
  have hR_le : (R:ℝ) ≤ 40*(q:ℝ) / κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hR_4q : 4*q ≤ R := by
    have : (4*q:ℝ) ≤ (R:ℝ) := by
      have h1 : 4*(q:ℝ) ≤ 40*(q:ℝ) / κ := by
        rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hq_pos]
      linarith only [h1, hR_ge]
    exact_mod_cast this
  have hR1 : 1 ≤ R := by omega
  have hR_pos : (0:ℝ) < (R:ℝ) := by exact_mod_cast (by omega : 0 < R)
  let K : ℕ := Nat.ceil (κ⁻¹^2*Real.exp (κ * (q:ℝ) / 100))
  have hK_ge : κ⁻¹^2*Real.exp (κ * (q:ℝ) / 100) ≤ (K:ℝ) := Nat.le_ceil _
  have hK_le : (K:ℝ) ≤ κ⁻¹^2*Real.exp (κ * (q:ℝ) / 100) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hK1 : 1 ≤ K := by
    have h1 : (1:ℝ) ≤ κ⁻¹^2*Real.exp (κ * (q:ℝ) / 100) := by
      have hinv : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).mpr hκ1.le
      have hexp : 1 ≤ Real.exp (κ * (q:ℝ) / 100) := Real.one_le_exp (by positivity)
      nlinarith only [hinv, hexp]
    exact_mod_cast (h1.trans hK_ge)
  have hK_pos : (0:ℝ) < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  let F_avg : ℝ → ℝ := fun x =>
    ((R:ℝ)^2)⁻¹ * ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
      uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω))
  have hshift_err : ∀ x:ℝ, |uN x - F_avg x| ≤ κ / 2 := fun x => by
    have h1 : uN x - F_avg x =
        ((R:ℝ)^2)⁻¹ * ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
          (uN x - uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω))) := by
      dsimp only [F_avg]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_sub, ← mul_assoc, ← mul_assoc]
      have hcancel : ((R:ℝ)^2)⁻¹ * (R:ℝ) * (R:ℝ) = 1 := by field_simp [hR_pos.ne']
      rw [hcancel, one_mul]
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hR_pos 2))]
    have hterm : ∀ j₁ ∈ Finset.range R, ∀ j₂ ∈ Finset.range R,
        |uN x - uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω))| ≤ 2*(R:ℝ) * C₀ / (N:ℝ) := by
      intro j₁ hj₁ j₂ hj₂
      have hj₁_lt : j₁ < R := Finset.mem_range.mp hj₁
      have hj₂_lt : j₂ < R := Finset.mem_range.mp hj₂
      dsimp only [uN]
      rw [← sub_div, abs_div, abs_of_pos hN_posR, abs_sub_comm]
      rw [show ((j₁:ℝ) - (j₂:ℝ)) * ω = (((j₁:ℤ) - (j₂:ℤ):ℤ):ℝ) * ω by push_cast; ring]
      have hsh := abs_log_norm_cocycle_shift_le (α := ω) (V := V)
        hE x N ((j₁:ℤ) - (j₂:ℤ))
      have habs_j : |(((j₁:ℤ) - (j₂:ℤ):ℤ):ℝ)| ≤ (R:ℝ) := by
        rw [abs_le]
        have h1 : (j₁:ℝ) ≤ (R:ℝ) := by exact_mod_cast hj₁_lt.le
        have h2 : (j₂:ℝ) ≤ (R:ℝ) := by exact_mod_cast hj₂_lt.le
        push_cast
        constructor <;>
          linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) j₁, Nat.cast_nonneg (α := ℝ) j₂]
      gcongr
      exact hsh.trans (by gcongr)
    have hsum_le : |∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
        (uN x - uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω)))| ≤
        (R:ℝ)^2*(2*(R:ℝ) * C₀ / (N:ℝ)) := by
      calc |∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
              (uN x - uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω)))|
          ≤ ∑ j₁ ∈ Finset.range R, |∑ j₂ ∈ Finset.range R,
              (uN x - uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
              |uN x - uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω))| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j₁ ∈ Finset.range R, ∑ _j₂ ∈ Finset.range R, (2*(R:ℝ) * C₀ / (N:ℝ)) :=
            Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hterm j₁ hj₁ j₂ hj₂
        _ = (R:ℝ)^2*(2*(R:ℝ) * C₀ / (N:ℝ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    calc ((R:ℝ)^2)⁻¹ * |∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
            (uN x - uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω)))|
        ≤ ((R:ℝ)^2)⁻¹ * ((R:ℝ)^2*(2*(R:ℝ) * C₀ / (N:ℝ))) := by gcongr
      _ = 2*(R:ℝ) * C₀ / (N:ℝ) := by field_simp [hR_pos.ne']
      _ ≤ κ / 2 := by
          rw [div_le_div_iff₀ hN_posR (by norm_num)]
          have hR_ub : (R:ℝ) ≤ 41*(q:ℝ) / κ := by
            have h1 : (1:ℝ) ≤ (q:ℝ) / κ := by
              rw [le_div_iff₀ hκ0]; linarith only [hκ1, hq_ge]
            have hsplit : 40*(q:ℝ) / κ + (q:ℝ) / κ = 41*(q:ℝ) / κ := by ring
            linarith only [hR_le, h1, hsplit]
          have hN_mul : 200*C₀ * (q:ℝ) ≤ κ^2*(N:ℝ) := by
            have h1 := (div_le_iff₀ (pow_pos hκ0 2)).mp hN
            have h2 : (N:ℝ) * κ^2 = κ^2*(N:ℝ) := by ring
            linarith only [h1, h2]
          have h4 : 2*(2*(R:ℝ) * C₀) ≤ 164*C₀ * (q:ℝ) / κ := by
            have h1 : 4*(R:ℝ) * C₀ ≤ 4*(41*(q:ℝ) / κ) * C₀ := by gcongr
            have h2 : 4*(41*(q:ℝ) / κ) * C₀ = 164*C₀ * (q:ℝ) / κ := by ring
            linarith only [h1, h2]
          have h5 : 164*C₀ * (q:ℝ) / κ ≤ κ * (N:ℝ) := by
            rw [div_le_iff₀ hκ0]
            have h1 : κ * (N:ℝ) * κ = κ^2*(N:ℝ) := by ring
            have h2 : 0 ≤ C₀ * (q:ℝ) := mul_nonneg hC₀_pos.le hq_pos.le
            linarith only [hN_mul, h1, h2]
          have h6 : κ * (N:ℝ) = (N:ℝ) * κ := mul_comm _ _
          linarith only [h4, h5, h6]
  have hF_hasSum : ∀ x:ℝ,
      HasSum (fun k : ℤ => (if k = 0 then 0 else c k * (fejerKernel R ((k:ℝ) * ω):ℂ)) *
          e2pi ((k:ℝ) * x))
        (((F_avg x - LN:ℝ)):ℂ) := by
    intro x
    have hsum_j : HasSum (fun k : ℤ =>
        c k * ((((R:ℝ)^2:ℝ):ℂ)⁻¹ *
          ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
            e2pi (((j₁:ℝ) - (j₂:ℝ)) * ((k:ℝ) * ω))) * e2pi ((k:ℝ) * x))
        ((F_avg x:ℝ):ℂ) := by
      have hterm_j : ∀ j₁ j₂:ℕ,
          HasSum (fun k : ℤ => c k * e2pi (((j₁:ℝ) - (j₂:ℝ)) * ((k:ℝ) * ω)) *
              e2pi ((k:ℝ) * x))
            ((uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω)):ℝ):ℂ) := fun j₁ j₂ => by
        refine (hhasSum (x + (((j₁:ℝ) - (j₂:ℝ)) * ω))).congr_fun fun k => ?_
        rw [mul_assoc, ← e2pi_add]; congr 2; ring
      have hfin := hasSum_sum (s := Finset.range R) fun j₁ _ =>
        hasSum_sum (s := Finset.range R) fun j₂ _ => hterm_j j₁ j₂
      have hmul := hfin.mul_left ((((R:ℝ)^2:ℝ):ℂ)⁻¹)
      have htarget : (((R:ℝ)^2:ℝ):ℂ)⁻¹ *
          ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
            ((uN (x + (((j₁:ℝ) - (j₂:ℝ)) * ω)):ℝ):ℂ) = ((F_avg x:ℝ):ℂ) := by
        dsimp only [F_avg]; push_cast; rfl
      rw [htarget] at hmul
      refine hmul.congr_fun fun k => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    have hF_all : HasSum (fun k : ℤ => c k * (fejerKernel R ((k:ℝ) * ω):ℂ) * e2pi ((k:ℝ) * x))
        ((F_avg x:ℝ):ℂ) := by
      refine hsum_j.congr_fun fun k => by rw [fejer_double_sum_e2pi hR1 ((k:ℝ) * ω)]
    have h0_val :
        c 0*(fejerKernel R (((0:ℤ):ℝ) * ω):ℂ) * e2pi (((0:ℤ):ℝ) * x) =
          ((LN:ℝ):ℂ) := by
      have hfk0 : fejerKernel R 0 = 1 := by unfold fejerKernel; simp [e2pi_zero, hR_pos.ne']
      simp [hc0, hfk0, e2pi_zero, LN]
    have hsub := hF_all.sub (hasSum_ite_eq 0 ((LN:ℝ):ℂ))
    rw [← Complex.ofReal_sub] at hsub
    refine hsub.congr_fun fun k => ?_
    split_ifs with hk
    · subst hk; rw [h0_val, sub_self, zero_mul]
    · simp
  let midFinset : Finset ℤ := (Finset.Icc (-(K:ℤ)) (K:ℤ)).erase 0
  let tailCoeff : ℤ → ℂ := fun k =>
    if (K:ℤ) < |k| then c k * (fejerKernel R ((k:ℝ) * ω):ℂ) else 0
  let tailFun : ℝ → ℂ := fun x => ∑' k:ℤ, tailCoeff k * e2pi ((k:ℝ) * x)
  have hsumm_tail : Summable fun k : ℤ => ‖tailCoeff k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsumm_c
    dsimp only [tailCoeff]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (fejerKernel_le_one hR1 _)
    · rw [norm_zero]; exact norm_nonneg _
  have hF_split : ∀ x:ℝ,
      (((F_avg x - LN:ℝ)):ℂ) =
        (∑ k ∈ midFinset, c k * (fejerKernel R ((k:ℝ) * ω):ℂ) * e2pi ((k:ℝ) * x)) +
        tailFun x := by
    intro x
    have hmid_sum : HasSum (fun k : ℤ => if k ∈ midFinset then
        c k * (fejerKernel R ((k:ℝ) * ω):ℂ) * e2pi ((k:ℝ) * x) else 0)
        (∑ k ∈ midFinset, c k * (fejerKernel R ((k:ℝ) * ω):ℂ) * e2pi ((k:ℝ) * x)) := by
      refine (hasSum_sum (s := midFinset) fun j _ => hasSum_ite_eq j
        (c j * (fejerKernel R ((j:ℝ) * ω):ℂ) * e2pi ((j:ℝ) * x))).congr_fun fun k => ?_
      simp
    have htail_summ : Summable fun k : ℤ => tailCoeff k * e2pi ((k:ℝ) * x) :=
      (hsumm_tail.congr fun k => by rw [norm_mul, norm_e2pi, mul_one]).of_norm
    refine (hF_hasSum x).unique ((hmid_sum.add htail_summ.hasSum).congr_fun fun k => ?_)
    dsimp only [midFinset, tailCoeff]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hle : |k| ≤ (K:ℤ)
      · have hmem : k ∈ (Finset.Icc (-(K:ℤ)) (K:ℤ)).erase 0 :=
          Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr (abs_le.mp hle)⟩
        simp [hk0, hmem, not_lt.mpr hle]
      · have hgt : (K:ℤ) < |k| := not_le.mp hle
        have hnotmem : k ∉ (Finset.Icc (-(K:ℤ)) (K:ℤ)).erase 0 := fun hm =>
          hle (abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2))
        simp [hk0, hnotmem, hgt]
  have hmid_le : ∀ x:ℝ,
      ‖∑ k ∈ midFinset, c k * (fejerKernel R ((k:ℝ) * ω):ℂ) * e2pi ((k:ℝ) * x)‖ ≤
        2*κ / 5 := by
    intro x
    have hsym : ∀ k:ℕ, fejerKernel R (((-(k:ℤ):ℤ):ℝ) * ω) =
        fejerKernel R ((k:ℝ) * ω) := fun k => by
      unfold fejerKernel; congr 2
      have hconj : starRingEnd ℂ (∑ j ∈ Finset.range R, e2pi ((j:ℝ) * ((k:ℝ) * ω))) =
          ∑ j ∈ Finset.range R, e2pi ((j:ℝ) * (((-(k:ℤ):ℤ):ℝ) * ω)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [conj_e2pi]; congr 1; push_cast; ring
      rw [← hconj, Complex.norm_conj]
    have hnorm_mid :
        ‖∑ k ∈ midFinset, c k * (fejerKernel R ((k:ℝ) * ω):ℂ) * e2pi ((k:ℝ) * x)‖ ≤
        2 * ∑ k ∈ Finset.Icc 1 K, (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω) := by
      calc ‖∑ k ∈ midFinset, c k * (fejerKernel R ((k:ℝ) * ω):ℂ) * e2pi ((k:ℝ) * x)‖
          ≤ ∑ k ∈ midFinset, ‖c k * (fejerKernel R ((k:ℝ) * ω):ℂ) * e2pi ((k:ℝ) * x)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ midFinset, (1 / |(k:ℝ)|) * fejerKernel R ((k:ℝ) * ω) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, norm_mul, norm_e2pi, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (fejerKernel_nonneg _ _)]
            exact mul_le_mul_of_nonneg_right
              (hck k (Finset.mem_erase.mp hk).1) (fejerKernel_nonneg _ _)
        _ = 2 * ∑ k ∈ Finset.Icc 1 K, (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω) := by
            have hpart : midFinset =
                (Finset.Icc 1 K).image (fun n : ℕ => (n:ℤ)) ∪
                (Finset.Icc 1 K).image (fun n : ℕ => -(n:ℤ)) := by
              ext k
              simp only [midFinset, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
                Finset.mem_image]
              constructor
              · rintro ⟨hk0, hlo, hhi⟩
                rcases lt_or_gt_of_ne hk0 with hlt | hgt
                · right; refine ⟨(-k).toNat, ⟨by omega, by omega⟩, by omega⟩
                · left; refine ⟨k.toNat, ⟨by omega, by omega⟩, by omega⟩
              · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;>
                  refine ⟨by omega, by omega, by omega⟩
            have hdisj : Disjoint ((Finset.Icc 1 K).image (fun n : ℕ => (n:ℤ)))
                ((Finset.Icc 1 K).image (fun n : ℕ => -(n:ℤ))) := by
              rw [Finset.disjoint_left]
              intro k hk1 hk2
              obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp hk1
              obtain ⟨n₂, hn₂, h2⟩ := Finset.mem_image.mp hk2
              simp only [Finset.mem_Icc] at hn₁ hn₂; omega
            rw [hpart, Finset.sum_union hdisj,
              Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
              Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_inj.mp h))]
            have h1 : ∀ n ∈ Finset.Icc 1 K,
                (1 / |((n:ℤ):ℝ)|) * fejerKernel R (((n:ℤ):ℝ) * ω) =
                (1/(n:ℝ)) * fejerKernel R ((n:ℝ) * ω) := fun n _ => by
              simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
            have h2 : ∀ n ∈ Finset.Icc 1 K,
                (1 / |((-(n:ℤ):ℤ):ℝ)|) * fejerKernel R (((-(n:ℤ):ℤ):ℝ) * ω) =
                (1/(n:ℝ)) * fejerKernel R ((n:ℝ) * ω) := fun n _ => by
              rw [hsym n, Int.cast_neg, abs_neg, Int.cast_natCast,
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
            rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]; ring
    let m : ℕ := q / 2
    have hm_pos : 1 ≤ m := by omega
    have hm_ge : (q:ℝ) / 3 ≤ (m:ℝ) := by
      have : q ≤ 3*(q / 2) := by omega
      have hR' : (q:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast this
      linarith only [hR']
    have hfirst : (∑ k ∈ Finset.Icc 1 (min K m), (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω)) ≤
        4*(q:ℝ) / (R:ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_right _ _))
        (fun _ _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _))).trans
        (first_block_fejer_sum_le hq4 hcop happ hR1)
    let L : ℕ := K / m + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hrest : (∑ k ∈ Finset.Icc (m + 1) K, (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω)) ≤
        (6/(q:ℝ)) * (1 + Real.log (L:ℝ)) := by
      have hcov : Finset.Icc (m + 1) K ⊆
          (Finset.Icc 1 L).biUnion (fun ℓ => Finset.Ico (ℓ * m + 1) (ℓ * m + 1 + m)) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
        refine ⟨(k - 1) / m, ⟨?_, ?_⟩, ?_, ?_⟩
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        · have : (k - 1) / m ≤ K / m := Nat.div_le_div_right (by omega)
          dsimp only [L]; omega
        · have hdiv := Nat.div_add_mod (k - 1) m
          have : (k - 1) / m * m ≤ k - 1 := Nat.div_mul_le_self (k - 1) m
          omega
        · have hdiv := Nat.div_add_mod (k - 1) m
          rw [mul_comm] at hdiv
          have hmod := Nat.mod_lt (k - 1) (by omega : 0 < m)
          omega
      calc ∑ k ∈ Finset.Icc (m + 1) K, (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω)
          ≤ ∑ k ∈ (Finset.Icc 1 L).biUnion
              (fun ℓ => Finset.Ico (ℓ * m + 1) (ℓ * m + 1 + m)),
              (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov
              (fun _ _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _))
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 L,
              ∑ k ∈ Finset.Ico (ℓ * m + 1) (ℓ * m + 1 + m),
                (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω) :=
            finset_sum_biUnion_le (fun _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _))
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 L,
              (3/((ℓ:ℝ) * (q:ℝ))) *
                ∑ k ∈ Finset.Ico (ℓ * m + 1) (ℓ * m + 1 + m), fejerKernel R ((k:ℝ) * ω) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk => ?_
            have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
            have hℓp : (0:ℝ) < (ℓ:ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
            have hk_ge : ℓ * m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hlb : (ℓ:ℝ) * (q:ℝ) / 3 ≤ (k:ℝ) := by
              have h1 : (ℓ:ℝ) * ((q:ℝ) / 3) ≤ (ℓ:ℝ) * (m:ℝ) := by gcongr
              have h2 : ((ℓ * m + 1:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast hk_ge
              push_cast at h2; linarith only [h1, h2]
            have hinv : 1/(k:ℝ) ≤ 3/((ℓ:ℝ) * (q:ℝ)) := by
              have hkpos : (0:ℝ) < (k:ℝ) := by
                have hmul := mul_pos hℓp hq_pos; linarith only [hlb, hmul]
              rw [div_le_div_iff₀ hkpos (by positivity)]; linarith only [hlb]
            exact mul_le_mul_of_nonneg_right hinv (fejerKernel_nonneg _ _)
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 L, (3/((ℓ:ℝ) * (q:ℝ))) * 2 := by
            refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
              (block_fejer_sum_le hq4 hcop happ hR_4q (ℓ * m + 1) le_rfl) (by positivity)
        _ = (6/(q:ℝ)) * ∑ ℓ ∈ Finset.Icc 1 L, (1:ℝ) / (ℓ:ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
        _ ≤ (6/(q:ℝ)) * (1 + Real.log (L:ℝ)) := by
            gcongr; exact harmonic_sum_le_one_add_log hL1
    have hIcc_split : (∑ k ∈ Finset.Icc 1 K, (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω)) ≤
        (∑ k ∈ Finset.Icc 1 (min K m), (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω)) +
        (∑ k ∈ Finset.Icc (m + 1) K, (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω)) := by
      have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 (min K m) ∪ Finset.Icc (m + 1) K := by
        intro k hk; simp only [Finset.mem_Icc, Finset.mem_union] at hk ⊢; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _))).trans
        (finset_sum_union_le (fun _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _)))
    have h4qR : 4*(q:ℝ) / (R:ℝ) ≤ κ / 10 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num)]
      have h1 : 40*(q:ℝ) ≤ (R:ℝ) * κ := (div_le_iff₀ hκ0).mp hR_ge
      have h2 : (R:ℝ) * κ = κ * (R:ℝ) := mul_comm _ _
      linarith only [h1, h2]
    have hL_le : (L:ℝ) ≤ (K:ℝ) := by
      have : K / m + 1 ≤ K := by
        have hm2 : 2 ≤ m := by omega
        have hK2 : 2 ≤ K := by
          have : (2:ℝ) ≤ κ⁻¹^2*Real.exp (κ * (q:ℝ) / 100) := by
            have hinv : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).mpr hκ1.le
            have hexp : 2 ≤ Real.exp (κ * (q:ℝ) / 100) := by
              have h1 := Real.add_one_le_exp (κ * (q:ℝ) / 100)
              linarith only [h1, hκq_ge]
            nlinarith only [hinv, hexp]
          exact_mod_cast (this.trans hK_ge)
        have hdiv : K / m ≤ K / 2 := Nat.div_le_div_left hm2 (by norm_num)
        omega
      exact_mod_cast this
    have hlogK_le : Real.log (K:ℝ) ≤ κ * (q:ℝ) / 70 := by
      have hK_ub2 : (K:ℝ) ≤ 2*κ⁻¹^2*Real.exp (κ * (q:ℝ) / 100) := by
        have h1 : (1:ℝ) ≤ κ⁻¹^2*Real.exp (κ * (q:ℝ) / 100) := by
          have hinv : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).mpr hκ1.le
          have hexp : 1 ≤ Real.exp (κ * (q:ℝ) / 100) := Real.one_le_exp (by positivity)
          nlinarith only [hinv, hexp]
        linarith only [hK_le, h1]
      have hlog1 := Real.log_le_log hK_pos hK_ub2
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) (pow_ne_zero 2 (inv_ne_zero hκ0.ne')),
        Real.log_pow, Real.log_inv, Real.log_exp] at hlog1
      push_cast at hlog1
      have hlog_inv : -Real.log κ ≤ κ⁻¹ := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hκ0)
        rw [Real.log_inv] at h
        linarith only [h]
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
        linarith only [h]
      have hκinv_le : κ⁻¹ ≤ κ * (q:ℝ) / 1000 := by
        rw [inv_le_iff_one_le_mul₀ hκ0]
        have h1 : κ * (κ * (q:ℝ) / 1000) = κ^2*(q:ℝ) / 1000 := by ring
        linarith only [hqκ, h1]
      have h1_le : (1:ℝ) ≤ κ * (q:ℝ) / 1000 := by linarith only [hκq_ge]
      linarith only [hlog1, hlog_inv, hlog2, hκinv_le, h1_le]
    have hrest_le : (6/(q:ℝ)) * (1 + Real.log (L:ℝ)) ≤ κ / 10 := by
      have hlogL : Real.log (L:ℝ) ≤ κ * (q:ℝ) / 70 :=
        (Real.log_le_log (by positivity) hL_le).trans hlogK_le
      have h1_le : (1:ℝ) ≤ κ * (q:ℝ) / 1000 := by linarith only [hκq_ge]
      calc (6/(q:ℝ)) * (1 + Real.log (L:ℝ))
          ≤ (6/(q:ℝ)) * (κ * (q:ℝ) / 1000 + κ * (q:ℝ) / 70) := by gcongr
        _ = 6*(1/1000 + 1/70) * κ := by field_simp [hq_pos.ne']
        _ ≤ κ / 10 := by linarith only [hκ0]
    calc ‖∑ k ∈ midFinset, c k * (fejerKernel R ((k:ℝ) * ω):ℂ) * e2pi ((k:ℝ) * x)‖
        ≤ 2 * ∑ k ∈ Finset.Icc 1 K, (1/(k:ℝ)) * fejerKernel R ((k:ℝ) * ω) := hnorm_mid
      _ ≤ 2*(κ / 10 + κ / 10) := by linarith only [hIcc_split, hfirst, hrest, h4qR, hrest_le]
      _ = 2*κ / 5 := by ring
  have htail_cont : Continuous tailFun :=
    continuous_tsum (fun _ => continuous_const.mul (Continuous.cexp (by fun_prop)))
      hsumm_tail (fun _ _ => by rw [norm_mul, norm_e2pi, mul_one])
  have htail_L2 : (∫ x in (0:ℝ)..1, ‖tailFun x‖^2) ≤ 4/(K:ℝ) :=
    tail_L2_le hsumm_tail hK1 fun k => by
      dsimp only [tailCoeff]
      split_ifs with hk
      · have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk; omega
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg _ _)]
        exact (mul_le_of_le_one_right (norm_nonneg _) (fejerKernel_le_one hR1 _)).trans (hck k hk0)
      · simp
  let Bad : Set ℝ := {x ∈ Set.Icc (0:ℝ) 1 | |uN x - LN| > κ}
  have hBad_meas : MeasurableSet Bad := by
    have huN_cont : Continuous uN :=
      (continuous_log_norm_almostMathieuCocycle ω V E N).div_const _
    exact measurableSet_Icc.inter
      (isOpen_lt continuous_const (huN_cont.sub continuous_const).abs).measurableSet
  have hBad_tail : ∀ x ∈ Bad, (κ / 10)^2 ≤ ‖tailFun x‖^2 := by
    intro x hx
    have hF_gt : κ / 2 < |F_avg x - LN| := by
      have htri : |uN x - LN| ≤ |uN x - F_avg x| + |F_avg x - LN| := abs_sub_le _ _ _
      linarith only [htri, hx.2, hshift_err x]
    have hnorm_F : ‖(((F_avg x - LN:ℝ)):ℂ)‖ = |F_avg x - LN| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hsplit_le : ‖(((F_avg x - LN:ℝ)):ℂ)‖ ≤ 2*κ / 5 + ‖tailFun x‖ := by
      rw [hF_split x]
      exact (norm_add_le _ _).trans (by gcongr; exact hmid_le x)
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [hF_gt, hnorm_F, hsplit_le] : κ / 10 ≤ ‖tailFun x‖) 2
  have hcheb : (κ / 10)^2*volume.real Bad ≤ ∫ x in (0:ℝ)..1, ‖tailFun x‖^2 := by
    have hset_int : ∫ x in (0:ℝ)..1, ‖tailFun x‖^2 =
        ∫ x in Set.Icc (0:ℝ) 1, ‖tailFun x‖^2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hset_int]
    have hint_Icc : IntegrableOn (fun x => ‖tailFun x‖^2) (Set.Icc (0:ℝ) 1) volume :=
      (htail_cont.norm.pow 2).continuousOn.integrableOn_Icc
    have hBad_sub : Bad ⊆ Set.Icc (0:ℝ) 1 := fun _ h => h.1
    have h1 : (κ / 10)^2*volume.real Bad = ∫ _x in Bad, (κ / 10)^2 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    calc ∫ _x in Bad, (κ / 10)^2
        ≤ ∫ x in Bad, ‖tailFun x‖^2 :=
          MeasureTheory.setIntegral_mono_on (integrableOn_const (by
            have hfin : volume (Set.Icc (0:ℝ) 1) < ⊤ := by simp
            exact (lt_of_le_of_lt (measure_mono hBad_sub) hfin).ne))
            (hint_Icc.mono_set hBad_sub) hBad_meas hBad_tail
      _ ≤ ∫ x in Set.Icc (0:ℝ) 1, ‖tailFun x‖^2 :=
          MeasureTheory.setIntegral_mono_set hint_Icc
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall hBad_sub)
  have hvol_le : volume.real Bad ≤ 400/(κ^2*(K:ℝ)) := by
    have h1 : (κ / 10)^2*volume.real Bad ≤ 4/(K:ℝ) := hcheb.trans htail_L2
    rw [le_div_iff₀ (by positivity)]
    have h2 : (κ / 10)^2*volume.real Bad * (K:ℝ) ≤ 4 := by
      have := mul_le_mul_of_nonneg_right h1 hK_pos.le
      rwa [div_mul_cancel₀ _ hK_pos.ne'] at this
    have h3 : volume.real Bad * (κ^2*(K:ℝ)) =
        100*((κ / 10)^2*volume.real Bad * (K:ℝ)) := by ring
    linarith only [h2, h3]
  have h400_exp : 400/(κ^2*(K:ℝ)) ≤ Real.exp (-(κ * (q:ℝ)) / 400) := by
    have hκ2K : Real.exp (κ * (q:ℝ) / 100) ≤ κ^2*(K:ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hK_ge (pow_nonneg hκ0.le 2)
      have h2 : κ^2*(κ⁻¹^2*Real.exp (κ * (q:ℝ) / 100)) =
          Real.exp (κ * (q:ℝ) / 100) := by field_simp [hκ0.ne']
      linarith only [h1, h2]
    have hstep1 : 400/(κ^2*(K:ℝ)) ≤ 400*Real.exp (-(κ * (q:ℝ)) / 100) := by
      rw [div_le_iff₀ (by positivity), mul_assoc, neg_div]
      calc (400:ℝ) = 400*(Real.exp (-(κ * (q:ℝ) / 100)) * Real.exp (κ * (q:ℝ) / 100)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ 400*(Real.exp (-(κ * (q:ℝ) / 100)) * (κ^2*(K:ℝ))) := by gcongr
    have h400 : (400:ℝ) ≤ Real.exp (3*(κ * (q:ℝ)) / 400) := by
      have h7 : (7:ℝ) ≤ 3*(κ * (q:ℝ)) / 400 := by linarith only [hκq_ge]
      have he1 : (5/2:ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith only [this]
      have he7 : (400:ℝ) ≤ Real.exp 7 := by
        have hpow : ((5/2:ℝ)^7) ≤ Real.exp 1^7 := pow_le_pow_left₀ (by norm_num) he1 7
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        linarith only [hpow]
      exact he7.trans (Real.exp_le_exp.mpr h7)
    calc 400/(κ^2*(K:ℝ))
        ≤ 400*Real.exp (-(κ * (q:ℝ)) / 100) := hstep1
      _ ≤ Real.exp (3*(κ * (q:ℝ)) / 400) * Real.exp (-(κ * (q:ℝ)) / 100) := by gcongr
      _ = Real.exp (-(κ * (q:ℝ)) / 400) := by rw [← Real.exp_add]; congr 1; ring
  exact hvol_le.trans h400_exp
end LargeDeviations
end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont
open Real (exp log)
open Filter MeasureTheory Topology
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
open scoped Matrix.Norms.Frobenius
section AvalancheSteps
private noncomputable abbrev Lavg (ω V E:ℝ) (N:ℕ) : ℝ :=
  lyapunovSum ω V E N / (N:ℝ)
private noncomputable abbrev C0bound (B V:ℝ) : ℝ :=
  log (Real.sqrt ((B + 2 * |V|)^2 + 2))
private theorem C0bound_ge_quarter (B V:ℝ) : 1/4 ≤ C0bound B V := by
  unfold C0bound
  have hM : Real.sqrt 2 ≤ Real.sqrt ((B + 2 * |V|)^2 + 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (B + 2 * |V|)])
  have hlog2 : (1/2:ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hlogsq2 : log (Real.sqrt 2) = log 2/2 := Real.log_sqrt (by norm_num)
  have hle := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) hM
  linarith only [hlog2, hlogsq2, hle]
private theorem norm_almostMathieuCocycle_le_pow {ω V E B:ℝ} (hE : |E| ≤ B)
    (x:ℝ) {N:ℕ} (hN : 1 ≤ N) :
    ‖almostMathieuCocycle ω V x E N‖ ≤
      (Real.sqrt ((B + 2 * |V|)^2 + 2))^N := by
  set M : ℝ := Real.sqrt ((B + 2 * |V|)^2 + 2)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hT : ∀ (n:ℤ), ‖almostMathieuTransferMatrix ω V x E n‖ ≤ M := fun n =>
    (norm_almostMathieuTransferMatrix_le ω V x E n).trans
      (Real.sqrt_le_sqrt (by nlinarith [abs_nonneg E, abs_nonneg V]))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction k with
  | zero =>
    rw [zero_add, pow_one, almostMathieuCocycle_succ, almostMathieuCocycle_zero, Matrix.mul_one]
    exact hT 0
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, almostMathieuCocycle_succ, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hT _) (ih (by omega)) (norm_nonneg _) hM0)
private theorem log_norm_cocycle_bounds {ω V E B:ℝ} (hE : |E| ≤ B)
    (x:ℝ) {N:ℕ} (hN : 1 ≤ N) :
    0 ≤ log ‖almostMathieuCocycle ω V x E N‖ ∧
      log ‖almostMathieuCocycle ω V x E N‖ ≤ (N:ℝ) * C0bound B V := by
  have h1 : 1 ≤ ‖almostMathieuCocycle ω V x E N‖ :=
    one_le_norm_almostMathieuCocycle ω V x E N
  refine ⟨Real.log_nonneg h1, ?_⟩
  have hle := Real.log_le_log (zero_lt_one.trans_le h1) (norm_almostMathieuCocycle_le_pow hE x hN)
  rwa [Real.log_pow] at hle
private theorem Lavg_bounds {ω V E B:ℝ} (hE : |E| ≤ B) {N:ℕ} (hN : 1 ≤ N) :
    0 ≤ Lavg ω V E N ∧ Lavg ω V E N ≤ C0bound B V := by
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcont : Continuous fun x : ℝ => log ‖almostMathieuCocycle ω V x E N‖ :=
    continuous_log_norm_almostMathieuCocycle ω V E N
  have hlo : 0 ≤ lyapunovSum ω V E N := by
    unfold lyapunovSum
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ =>
      (log_norm_cocycle_bounds hE x hN).1
  have hhi : lyapunovSum ω V E N ≤ (N:ℝ) * C0bound B V := by
    unfold lyapunovSum
    have hconst : (∫ _x in (0:ℝ)..1, (N:ℝ) * C0bound B V) =
        (N:ℝ) * C0bound B V := by simp
    rw [← hconst]
    exact intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      intervalIntegrable_const fun x _ => (log_norm_cocycle_bounds hE x hN).2
  exact ⟨div_nonneg hlo hNpos.le, (div_le_iff₀ hNpos).mpr (by linarith only [hhi])⟩
private theorem lyapunovSum_mul_le (ω V E:ℝ) {k:ℕ} (hk : 1 ≤ k) (N:ℕ) :
    lyapunovSum ω V E (k * N) ≤ (k:ℝ) * lyapunovSum ω V E N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1 + 1) * N = (m + 1) * N + N by ring]
    have hsub := subadditive_lyapunovSum ω V E ((m + 1) * N) N
    have ih' := ih (by omega)
    have hcast : ((m + 1 + 1:ℕ):ℝ) = ((m + 1:ℕ):ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith only [hsub, ih']
private theorem Lavg_mul_le (ω V E:ℝ) {k N:ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    Lavg ω V E (k * N) ≤ Lavg ω V E N := by
  unfold Lavg
  have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmul := lyapunovSum_mul_le ω V E hk N
  rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hkpos hNpos) hNpos]
  nlinarith only [hmul, hNpos]
private theorem Lavg_two_mul_le (ω V E:ℝ) {N:ℕ} (hN : 1 ≤ N) :
    Lavg ω V E (2*N) ≤ Lavg ω V E N :=
  Lavg_mul_le ω V E (by norm_num) hN
private theorem periodic_log_norm_cocycle (ω V E:ℝ) (N:ℕ) :
    Function.Periodic (fun x : ℝ => log ‖almostMathieuCocycle ω V x E N‖) 1 := by
  intro x
  dsimp only
  have h := almostMathieuCocycle_phase_add_int ω V x E 1 N
  simp only [Int.cast_one] at h
  rw [h]
private theorem integral_log_norm_cocycle_shift (ω V E:ℝ) (N:ℕ) (t:ℝ) :
    (∫ x in (0:ℝ)..1, log ‖almostMathieuCocycle ω V (x + t) E N‖) =
      lyapunovSum ω V E N := by
  have hper := periodic_log_norm_cocycle ω V E N
  have h1 := hper.intervalIntegral_add_eq t 0
  have h2 : (∫ x in (0:ℝ)..1, log ‖almostMathieuCocycle ω V (x + t) E N‖) =
      ∫ x in t..(t + 1), log ‖almostMathieuCocycle ω V x E N‖ := by
    rw [intervalIntegral.integral_comp_add_right
      (f := fun x => log ‖almostMathieuCocycle ω V x E N‖), zero_add, add_comm 1 t]
  rw [h2, h1, zero_add]
  rfl
private theorem volume_real_shift_periodic {S : Set ℝ} (hSm : MeasurableSet S)
    (hSper : ∀ x:ℝ, x + 1 ∈ S ↔ x ∈ S) (t:ℝ) :
    volume.real {x ∈ Set.Icc (0:ℝ) 1 | x + t ∈ S} =
      volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S} := by
  let f : ℝ → ℝ := Set.indicator S (fun _ => (1:ℝ))
  have hf_per : Function.Periodic f 1 := fun x => by
    dsimp only [f]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem ((hSper x).mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (fun h => hx ((hSper x).mp h)), Set.indicator_of_notMem hx]
  have hint_eq : (∫ x in (0:ℝ)..1, f (x + t)) = ∫ x in (0:ℝ)..1, f x := by
    have h1 := hf_per.intervalIntegral_add_eq t 0
    rw [zero_add] at h1
    rw [← h1, intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 t]
  have hset1 : (∫ x in (0:ℝ)..1, f (x + t)) =
      volume.real {x ∈ Set.Icc (0:ℝ) 1 | x + t ∈ S} := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have heq : (fun x : ℝ => f (x + t)) =
        Set.indicator {x : ℝ | x + t ∈ S} (fun _ => (1:ℝ)) := by
      funext x; dsimp only [f]; by_cases h : x + t ∈ S <;> simp [h]
    have hSm' : MeasurableSet {x : ℝ | x + t ∈ S} := hSm.preimage (measurable_id.add_const t)
    rw [heq, MeasureTheory.setIntegral_indicator hSm',
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hset2 : (∫ x in (0:ℝ)..1, f x) = volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S} := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [MeasureTheory.setIntegral_indicator hSm, MeasureTheory.setIntegral_const, smul_eq_mul,
      mul_one]
    rfl
  rw [← hset1, ← hset2, hint_eq]
private theorem finMatProd_almostMathieuCocycle (ω V E x:ℝ) (N:ℕ) :
    ∀ m:ℕ,
      finMatProd (fun j : Fin m =>
        almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E N) =
      almostMathieuCocycle ω V x E (m * N)
  | 0 => by simp [finMatProd, almostMathieuCocycle_zero]
  | m + 1 => by
    simp only [finMatProd, Fin.val_castSucc, Fin.val_last]
    rw [finMatProd_almostMathieuCocycle ω V E x N m,
      show (m + 1) * N = m * N + N by ring, almostMathieuCocycle_add, Nat.cast_mul]
private theorem avalanche_integral_bound {ω V E B:ℝ} (hE : |E| ≤ B)
    {N m:ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) {κ γ:ℝ} (_hκ0 : 0 < κ) (hγ0 : 0 < γ)
    (hLN_lb : γ / 2 ≤ Lavg ω V E N)
    (hδ_ub : Lavg ω V E N - Lavg ω V E (2*N) ≤ γ / 16)
    (hκ_ub : κ ≤ γ / 40)
    (hN_exp : 5 ≤ (N:ℝ) * (Lavg ω V E N - κ))
    {G : Set ℝ} (hGm : MeasurableSet G) (hGsub : G ⊆ Set.Icc (0:ℝ) 1)
    (hG_good : ∀ x ∈ G,
      (∀ j : Fin m,
        |log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E N‖ / (N:ℝ) -
          Lavg ω V E N| ≤ κ) ∧
      (∀ j : Fin (m - 1),
        |log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E (2*N)‖ /
          ((2*N:ℕ):ℝ) - Lavg ω V E (2*N)| ≤ κ)) :
    |Lavg ω V E (m * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)| ≤
      2*C0bound B V / (m:ℝ) +
        40/((N:ℝ) * exp ((N:ℝ) * (Lavg ω V E N - κ))) +
        2*C0bound B V * volume.real (Set.Icc (0:ℝ) 1 \ G) := by
  set C₀ : ℝ := C0bound B V
  set LN : ℝ := Lavg ω V E N
  set L2N : ℝ := Lavg ω V E (2*N)
  set μ : ℝ := exp ((N:ℝ) * (LN - κ))
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmNpos : (0:ℝ) < ((m * N:ℕ):ℝ) := by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B V)
  have hμ_ge64 : 64 ≤ μ := by
    have he1 : (5/2:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    have hpow : (5/2:ℝ)^5 ≤ exp 1^5 := pow_le_pow_left₀ (by norm_num) he1 5
    rw [← Real.exp_nat_mul] at hpow
    have h64 : (64:ℝ) ≤ exp 5 := by norm_num at hpow; linarith only [hpow]
    exact h64.trans (Real.exp_le_exp.mpr hN_exp)
  have hμ_pos : 0 < μ := by linarith only [hμ_ge64]
  let F : ℝ → ℝ := fun x =>
    log ‖almostMathieuCocycle ω V x E (m * N)‖ +
      (∑ j : Fin (m - 2),
        log ‖almostMathieuCocycle ω V (x + ((j.1 + 1:ℕ):ℝ) * (N:ℝ) * ω) E N‖) -
      (∑ j : Fin (m - 1),
        log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E (2*N)‖)
  have hF_cont : Continuous F := by
    refine ((continuous_log_norm_almostMathieuCocycle ω V E (m * N)).add ?_).sub ?_
    · exact continuous_finsetSum _ fun j _ =>
        (continuous_log_norm_almostMathieuCocycle ω V E N).comp
          (continuous_id.add continuous_const)
    · exact continuous_finsetSum _ fun j _ =>
        (continuous_log_norm_almostMathieuCocycle ω V E (2*N)).comp
          (continuous_id.add continuous_const)
  have hF_on_G : ∀ x ∈ G, |F x| ≤ 40*(m:ℝ) / μ := by
    intro x hx
    obtain ⟨hN_good, h2N_good⟩ := hG_good x hx
    let A : Fin m → Matrix (Fin 2) (Fin 2) ℝ := fun j =>
      almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E N
    have hdet : ∀ j, (A j).det = 1 := fun j => det_almostMathieuCocycle _ _ _ _ _
    have hnorm : ∀ j, μ ≤ ‖A j‖ := fun j => by
      have h1 := (abs_le.mp (hN_good j)).1
      have hlog : (N:ℝ) * (LN - κ) ≤ log ‖A j‖ := by
        have h2 := (le_div_iff₀ hNpos).mp
          (by linarith only [h1] : LN - κ ≤ log ‖A j‖ / (N:ℝ))
        linarith only [h2]
      have hpos : 0 < ‖A j‖ := zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
      calc μ = exp ((N:ℝ) * (LN - κ)) := rfl
        _ ≤ exp (log ‖A j‖) := Real.exp_le_exp.mpr hlog
        _ = ‖A j‖ := Real.exp_log hpos
    have hpair_eq : ∀ (j:ℕ) (hj : j + 1 < m),
        A ⟨j + 1, hj⟩ * A ⟨j, by omega⟩ =
          almostMathieuCocycle ω V (x + (j:ℝ) * (N:ℝ) * ω) E (2*N) := fun j hj => by
      dsimp only [A]
      rw [show 2*N = N + N by omega, almostMathieuCocycle_add,
        show x + ((j + 1:ℕ):ℝ) * (N:ℝ) * ω =
          x + (j:ℝ) * (N:ℝ) * ω + (N:ℝ) * ω by push_cast; ring]
    have hpair : ∀ (j:ℕ) (hj : j + 1 < m),
        (Real.sqrt μ)⁻¹ * ‖A ⟨j + 1, hj⟩‖ * ‖A ⟨j, by omega⟩‖ ≤
          ‖A ⟨j + 1, hj⟩ * A ⟨j, by omega⟩‖ := by
      intro j hj
      rw [hpair_eq j hj]
      have hp1 : 0 < ‖A ⟨j + 1, hj⟩‖ :=
        zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
      have hp0 : 0 < ‖A ⟨j, by omega⟩‖ :=
        zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
      have hp2 : 0 < ‖almostMathieuCocycle ω V (x + (j:ℝ) * (N:ℝ) * ω) E (2*N)‖ :=
        zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
      have hl1 : log ‖A ⟨j + 1, hj⟩‖ ≤ (N:ℝ) * (LN + κ) := by
        have h := (abs_le.mp (hN_good ⟨j + 1, hj⟩)).2
        have h2 := (div_le_iff₀ hNpos).mp
          (by linarith only [h] : log ‖A ⟨j + 1, hj⟩‖ / (N:ℝ) ≤ LN + κ)
        linarith only [h2]
      have hl0 : log ‖A ⟨j, by omega⟩‖ ≤ (N:ℝ) * (LN + κ) := by
        have h := (abs_le.mp (hN_good ⟨j, by omega⟩)).2
        have h2 := (div_le_iff₀ hNpos).mp
          (by linarith only [h] : log ‖A ⟨j, Nat.lt_of_succ_lt hj⟩‖ / (N:ℝ) ≤ LN + κ)
        linarith only [h2]
      have hl2 : (2*(N:ℝ)) * (L2N - κ) ≤
          log ‖almostMathieuCocycle ω V (x + (j:ℝ) * (N:ℝ) * ω) E (2*N)‖ := by
        have h := (abs_le.mp (h2N_good ⟨j, by omega⟩)).1
        have h2Npos : (0:ℝ) < ((2*N:ℕ):ℝ) := by positivity
        have h2 := (le_div_iff₀ h2Npos).mp
          (by linarith only [h] : L2N - κ ≤
            log ‖almostMathieuCocycle ω V (x + (j:ℝ) * (N:ℝ) * ω) E (2*N)‖ /
              ((2*N:ℕ):ℝ))
        push_cast at h2
        linarith only [h2]
      have hlog_lhs : log ((Real.sqrt μ)⁻¹ * ‖A ⟨j + 1, hj⟩‖ * ‖A ⟨j, by omega⟩‖) ≤
          log ‖almostMathieuCocycle ω V (x + (j:ℝ) * (N:ℝ) * ω) E (2*N)‖ := by
        rw [Real.log_mul (by positivity) hp0.ne', Real.log_mul (by positivity) hp1.ne',
          Real.log_inv, Real.log_sqrt hμ_pos.le, Real.log_exp]
        have hgap : (N:ℝ) * (-(1/2) * (LN - κ) + (LN + κ) + (LN + κ)) ≤
            (N:ℝ) * (2*(L2N - κ)) := by
          gcongr
          have hLN_lb' : γ / 2 ≤ LN := hLN_lb
          have hδ_ub' : LN - L2N ≤ γ / 16 := hδ_ub
          linarith only [hLN_lb', hδ_ub', hκ_ub, hγ0]
        linarith only [hl0, hl1, hl2, hgap]
      exact (Real.log_le_log_iff (by positivity) hp2).mp hlog_lhs
    have hav := avalanche_principle_sl2 hm A hμ_ge64 hdet hnorm hpair
    have hprod : finMatProd A = almostMathieuCocycle ω V x E (m * N) :=
      finMatProd_almostMathieuCocycle ω V E x N m
    have hsum2 : (∑ j : Fin (m - 1), log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖) =
        ∑ j : Fin (m - 1),
          log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E (2*N)‖ :=
      Finset.sum_congr rfl fun j _ => by rw [hpair_eq j.1 (by omega)]
    rw [hprod, hsum2] at hav
    exact hav
  have hF_rough : ∀ x:ℝ, |F x| ≤ 2*(m:ℝ) * (N:ℝ) * C₀ := fun x => by
    have h1 := log_norm_cocycle_bounds (ω := ω) (V := V) hE x
      (Nat.mul_pos (by omega) hN : 1 ≤ m * N)
    have h2 : 0 ≤ ∑ j : Fin (m - 2),
        log ‖almostMathieuCocycle ω V (x + ((j.1 + 1:ℕ):ℝ) * (N:ℝ) * ω) E N‖ ∧
        (∑ j : Fin (m - 2),
          log ‖almostMathieuCocycle ω V (x + ((j.1 + 1:ℕ):ℝ) * (N:ℝ) * ω) E N‖) ≤
          ((m - 2:ℕ):ℝ) * ((N:ℝ) * C₀) := by
      refine ⟨Finset.sum_nonneg fun j _ => (log_norm_cocycle_bounds hE _ hN).1, ?_⟩
      calc ∑ j : Fin (m - 2), _
          ≤ ∑ _j : Fin (m - 2), ((N:ℝ) * C₀) :=
            Finset.sum_le_sum fun j _ => (log_norm_cocycle_bounds hE _ hN).2
        _ = ((m - 2:ℕ):ℝ) * ((N:ℝ) * C₀) := by simp [Finset.sum_const]
    have h3 : 0 ≤ ∑ j : Fin (m - 1),
        log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E (2*N)‖ ∧
        (∑ j : Fin (m - 1),
          log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E (2*N)‖) ≤
          ((m - 1:ℕ):ℝ) * ((2*N:ℕ):ℝ) * C₀ := by
      refine ⟨Finset.sum_nonneg fun j _ =>
        (log_norm_cocycle_bounds hE _ (by omega : 1 ≤ 2*N)).1, ?_⟩
      calc ∑ j : Fin (m - 1), _
          ≤ ∑ _j : Fin (m - 1), (((2*N:ℕ):ℝ) * C₀) :=
            Finset.sum_le_sum fun j _ => (log_norm_cocycle_bounds hE _ (by omega : 1 ≤ 2*N)).2
        _ = ((m - 1:ℕ):ℝ) * (((2*N:ℕ):ℝ) * C₀) := by simp [Finset.sum_const]
        _ = ((m - 1:ℕ):ℝ) * ((2*N:ℕ):ℝ) * C₀ := by ring
    have hm2 : ((m - 2:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.sub_le m 2
    have hm1 : ((m - 1:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hNC0 : 0 ≤ (N:ℝ) * C₀ := by positivity
    have hmul1 : ((m - 2:ℕ):ℝ) * ((N:ℝ) * C₀) ≤ (m:ℝ) * (N:ℝ) * C₀ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hm2 hNC0
    have hmul2 : ((m - 1:ℕ):ℝ) * ((2*N:ℕ):ℝ) * C₀ ≤ 2*(m:ℝ) * (N:ℝ) * C₀ := by
      push_cast; nlinarith only [hm1, hNC0]
    have h1hi : log ‖almostMathieuCocycle ω V x E (m * N)‖ ≤
        (m:ℝ) * (N:ℝ) * C₀ := by
      have := h1.2; push_cast at this; linarith only [this]
    rw [abs_le]
    constructor <;> dsimp only [F] <;>
      linarith only [h1.1, h1hi, h2.1, h2.2, h3.1, h3.2, hmul1, hmul2]
  have hint_F : (∫ x in (0:ℝ)..1, F x) =
      ((m * N:ℕ):ℝ) * (Lavg ω V E (m * N) - (2*L2N - LN)) +
        2*(N:ℝ) * (L2N - LN) := by
    have hi1 : IntervalIntegrable
        (fun x => log ‖almostMathieuCocycle ω V x E (m * N)‖) volume 0 1 :=
      (continuous_log_norm_almostMathieuCocycle ω V E (m * N)).intervalIntegrable 0 1
    have hi2_each : ∀ j : Fin (m - 2), IntervalIntegrable
        (fun x => log ‖almostMathieuCocycle ω V
          (x + ((j.1 + 1:ℕ):ℝ) * (N:ℝ) * ω) E N‖) volume 0 1 := fun j =>
      ((continuous_log_norm_almostMathieuCocycle ω V E N).comp
        (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hi3_each : ∀ j : Fin (m - 1), IntervalIntegrable
        (fun x => log ‖almostMathieuCocycle ω V
          (x + (j.1:ℝ) * (N:ℝ) * ω) E (2*N)‖) volume 0 1 := fun j =>
      ((continuous_log_norm_almostMathieuCocycle ω V E (2*N)).comp
        (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x => ∑ j : Fin (m - 2),
        log ‖almostMathieuCocycle ω V (x + ((j.1 + 1:ℕ):ℝ) * (N:ℝ) * ω) E N‖)
        volume 0 1 :=
      (continuous_finsetSum _ fun j _ =>
        (continuous_log_norm_almostMathieuCocycle ω V E N).comp
          (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun x => ∑ j : Fin (m - 1),
        log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E (2*N)‖)
        volume 0 1 :=
      (continuous_finsetSum _ fun j _ =>
        (continuous_log_norm_almostMathieuCocycle ω V E (2*N)).comp
          (continuous_id.add continuous_const)).intervalIntegrable 0 1
    dsimp only [F]
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_finsetSum fun j _ => hi2_each j,
      intervalIntegral.integral_finsetSum fun j _ => hi3_each j]
    simp_rw [integral_log_norm_cocycle_shift]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hL1 : lyapunovSum ω V E (m * N) =
        ((m * N:ℕ):ℝ) * Lavg ω V E (m * N) := by
      unfold Lavg; field_simp [hmNpos.ne']
    have hL2 : lyapunovSum ω V E N = (N:ℝ) * LN := by
      dsimp only [LN, Lavg]; field_simp [hNpos.ne']
    have hL3 : lyapunovSum ω V E (2*N) = 2*(N:ℝ) * L2N := by
      dsimp only [L2N, Lavg]; push_cast; field_simp [hNpos.ne']
    change lyapunovSum ω V E (m * N) + ((m - 2:ℕ):ℝ) * lyapunovSum ω V E N -
        ((m - 1:ℕ):ℝ) * lyapunovSum ω V E (2*N) = _
    rw [hL1, hL2, hL3]
    have hm2R : ((m - 2:ℕ):ℝ) = (m:ℝ) - 2 := by rw [Nat.cast_sub hm]; simp
    have hm1R : ((m - 1:ℕ):ℝ) = (m:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hm2R, hm1R, Nat.cast_mul]; ring
  have habs_int : |∫ x in (0:ℝ)..1, F x| ≤
      40*(m:ℝ) / μ + 2*(m:ℝ) * (N:ℝ) * C₀ * volume.real (Set.Icc (0:ℝ) 1 \ G) := by
    have h1 : |∫ x in (0:ℝ)..1, F x| ≤ ∫ x in (0:ℝ)..1, |F x| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have hset : (∫ x in (0:ℝ)..1, |F x|) = ∫ x in Set.Icc (0:ℝ) 1, |F x| := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hint_Icc : IntegrableOn (fun x => |F x|) (Set.Icc (0:ℝ) 1) volume :=
      hF_cont.abs.continuousOn.integrableOn_Icc
    have hunion : Set.Icc (0:ℝ) 1 = G ∪ (Set.Icc (0:ℝ) 1 \ G) :=
      (Set.union_sdiff_cancel hGsub).symm
    have hdisj : Disjoint G (Set.Icc (0:ℝ) 1 \ G) := disjoint_sdiff_self_right
    have hsplit : (∫ x in Set.Icc (0:ℝ) 1, |F x|) =
        (∫ x in G, |F x|) + ∫ x in Set.Icc (0:ℝ) 1 \ G, |F x| := by
      conv_lhs => rw [hunion]
      exact MeasureTheory.setIntegral_union hdisj (measurableSet_Icc.diff hGm)
        (hint_Icc.mono_set hGsub) (hint_Icc.mono_set Set.sdiff_subset)
    have hfin_Icc : volume (Set.Icc (0:ℝ) 1) < ⊤ := by simp
    have hint_G : (∫ x in G, |F x|) ≤ 40*(m:ℝ) / μ := by
      calc (∫ x in G, |F x|)
          ≤ ∫ _x in G, (40*(m:ℝ) / μ) :=
            MeasureTheory.setIntegral_mono_on (hint_Icc.mono_set hGsub)
              (integrableOn_const (lt_of_le_of_lt (measure_mono hGsub) hfin_Icc).ne) hGm hF_on_G
        _ = volume.real G * (40*(m:ℝ) / μ) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        _ ≤ 1*(40*(m:ℝ) / μ) := by
            gcongr
            have hvol := ENNReal.toReal_mono hfin_Icc.ne (measure_mono hGsub)
            simpa [Measure.real] using hvol
        _ = 40*(m:ℝ) / μ := one_mul _
    have hint_diff : (∫ x in Set.Icc (0:ℝ) 1 \ G, |F x|) ≤
        2*(m:ℝ) * (N:ℝ) * C₀ * volume.real (Set.Icc (0:ℝ) 1 \ G) := by
      calc (∫ x in Set.Icc (0:ℝ) 1 \ G, |F x|)
          ≤ ∫ _x in Set.Icc (0:ℝ) 1 \ G, (2*(m:ℝ) * (N:ℝ) * C₀) :=
            MeasureTheory.setIntegral_mono_on (hint_Icc.mono_set Set.sdiff_subset)
              (integrableOn_const (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hfin_Icc).ne)
              (measurableSet_Icc.diff hGm) fun x _ => hF_rough x
        _ = volume.real (Set.Icc (0:ℝ) 1 \ G) * (2*(m:ℝ) * (N:ℝ) * C₀) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        _ = 2*(m:ℝ) * (N:ℝ) * C₀ * volume.real (Set.Icc (0:ℝ) 1 \ G) := mul_comm _ _
    linarith only [h1, hset, hsplit, hint_G, hint_diff]
  have hdiff_bound : |L2N - LN| ≤ C₀ := by
    have h1 := Lavg_bounds (ω := ω) (V := V) hE hN
    have h2 := Lavg_bounds (ω := ω) (V := V) hE (by omega : 1 ≤ 2*N)
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have htri : ((m * N:ℕ):ℝ) * |Lavg ω V E (m * N) - (2*L2N - LN)| ≤
      |∫ x in (0:ℝ)..1, F x| + 2*(N:ℝ) * C₀ := by
    rw [hint_F]
    have hrew : ((m * N:ℕ):ℝ) * (Lavg ω V E (m * N) - (2*L2N - LN)) =
        (((m * N:ℕ):ℝ) * (Lavg ω V E (m * N) - (2*L2N - LN)) +
          2*(N:ℝ) * (L2N - LN)) - 2*(N:ℝ) * (L2N - LN) := by ring
    have h1 := abs_sub
      (((m * N:ℕ):ℝ) * (Lavg ω V E (m * N) - (2*L2N - LN)) +
        2*(N:ℝ) * (L2N - LN))
      (2*(N:ℝ) * (L2N - LN))
    rw [← hrew, abs_mul, abs_of_pos hmNpos] at h1
    have h2 : |2*(N:ℝ) * (L2N - LN)| ≤ 2*(N:ℝ) * C₀ := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*(N:ℝ))]
      exact mul_le_mul_of_nonneg_left hdiff_bound (by positivity)
    linarith only [h1, h2]
  have htot := htri.trans (by linarith only [habs_int] :
    |∫ x in (0:ℝ)..1, F x| + 2*(N:ℝ) * C₀ ≤
      2*(N:ℝ) * C₀ + 40*(m:ℝ) / μ +
        2*(m:ℝ) * (N:ℝ) * C₀ * volume.real (Set.Icc (0:ℝ) 1 \ G))
  rw [← le_div_iff₀' hmNpos] at htot
  refine htot.trans (le_of_eq ?_)
  rw [Nat.cast_mul]
  field_simp [hmpos.ne', hNpos.ne', hμ_pos.ne']
private theorem volume_real_shift_union_le {S1 S2 G : Set ℝ}
    (hS1m : MeasurableSet S1) (hS2m : MeasurableSet S2)
    (hS1per : ∀ x:ℝ, x + 1 ∈ S1 ↔ x ∈ S1) (hS2per : ∀ x:ℝ, x + 1 ∈ S2 ↔ x ∈ S2)
    {m:ℕ} {step p:ℝ} (_hp : 0 ≤ p)
    (hsub : Set.Icc (0:ℝ) 1 \ G ⊆
      (⋃ j : Fin m, {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S1}) ∪
      (⋃ j : Fin (m - 1), {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S2}))
    (hldt1 : volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S1} ≤ p)
    (hldt2 : volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S2} ≤ p) :
    volume.real (Set.Icc (0:ℝ) 1 \ G) ≤ 2*(m:ℝ) * p := by
  have hfin_Icc : volume (Set.Icc (0:ℝ) 1) < ⊤ := by simp
  have hfin1 : ∀ j : Fin m,
      volume {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S1} ≠ ⊤ := fun _ =>
    (lt_of_le_of_lt (measure_mono (Set.sep_subset _ _)) hfin_Icc).ne
  have hfin2 : ∀ j : Fin (m - 1),
      volume {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S2} ≠ ⊤ := fun _ =>
    (lt_of_le_of_lt (measure_mono (Set.sep_subset _ _)) hfin_Icc).ne
  have hB1 : volume (⋃ j : Fin m, {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S1}) ≤
      ∑ j : Fin m, volume {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S1} :=
    measure_iUnion_fintype_le _ _
  have hB2 : volume (⋃ j : Fin (m - 1), {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S2}) ≤
      ∑ j : Fin (m - 1), volume {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S2} :=
    measure_iUnion_fintype_le _ _
  have hvol_enn : volume (Set.Icc (0:ℝ) 1 \ G) ≤
      (∑ j : Fin m, volume {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S1}) +
      (∑ j : Fin (m - 1), volume {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S2}) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hB1 hB2))
  have hsum1_fin : (∑ j : Fin m,
      volume {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S1}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => hfin1 j
  have hsum2_fin : (∑ j : Fin (m - 1),
      volume {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S2}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => hfin2 j
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsum1_fin, hsum2_fin⟩) hvol_enn
  rw [ENNReal.toReal_add hsum1_fin hsum2_fin,
    ENNReal.toReal_sum fun j _ => hfin1 j, ENNReal.toReal_sum fun j _ => hfin2 j] at hreal
  have hs1 : (∑ j : Fin m,
      volume.real {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S1}) ≤ (m:ℝ) * p := by
    calc ∑ j : Fin m, volume.real {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S1}
        = ∑ _j : Fin m, volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S1} :=
          Finset.sum_congr rfl fun j _ => volume_real_shift_periodic hS1m hS1per _
      _ = (m:ℝ) * volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S1} := by simp [Finset.sum_const]
      _ ≤ (m:ℝ) * p := by gcongr
  have hs2 : (∑ j : Fin (m - 1),
      volume.real {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S2}) ≤ (m:ℝ) * p := by
    calc ∑ j : Fin (m - 1), volume.real {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * step ∈ S2}
        = ∑ _j : Fin (m - 1), volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S2} :=
          Finset.sum_congr rfl fun j _ => volume_real_shift_periodic hS2m hS2per _
      _ = ((m - 1:ℕ):ℝ) * volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S2} := by
          simp [Finset.sum_const]
      _ ≤ (m:ℝ) * p := by
          have hm1 : ((m - 1:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.sub_le m 1
          exact mul_le_mul hm1 hldt2 (by positivity) (by positivity)
  change volume.real (Set.Icc (0:ℝ) 1 \ G) ≤ _
  dsimp only [Measure.real] at hs1 hs2 ⊢
  linarith only [hreal, hs1, hs2]
private theorem measurableSet_Icc_shift {S : Set ℝ} (hS : MeasurableSet S) (c:ℝ) :
    MeasurableSet {x ∈ Set.Icc (0:ℝ) 1 | x + c ∈ S} :=
  measurableSet_Icc.inter (hS.preimage (measurable_id.add_const c))
private theorem exists_shifted_good_set (ω V E:ℝ) (N m:ℕ) {κ p:ℝ} (hp : 0 ≤ p)
    (hldt1 : volume.real {x ∈ Set.Icc (0:ℝ) 1 |
      |log ‖almostMathieuCocycle ω V x E N‖ / (N:ℝ) -
        Lavg ω V E N| > κ} ≤ p)
    (hldt2 : volume.real {x ∈ Set.Icc (0:ℝ) 1 |
      |log ‖almostMathieuCocycle ω V x E (2*N)‖ / ((2*N:ℕ):ℝ) -
        Lavg ω V E (2*N)| > κ} ≤ p) :
    ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ Set.Icc (0:ℝ) 1 ∧
      (∀ x ∈ G,
        (∀ j : Fin m,
          |log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E N‖ /
            (N:ℝ) - Lavg ω V E N| ≤ κ) ∧
        (∀ j : Fin (m - 1),
          |log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E (2*N)‖ /
            ((2*N:ℕ):ℝ) - Lavg ω V E (2*N)| ≤ κ)) ∧
      volume.real (Set.Icc (0:ℝ) 1 \ G) ≤ 2*(m:ℝ) * p := by
  let S1 : Set ℝ := {x : ℝ | |log ‖almostMathieuCocycle ω V x E N‖ / (N:ℝ) -
      Lavg ω V E N| > κ}
  let S2 : Set ℝ := {x : ℝ | |log ‖almostMathieuCocycle ω V x E (2*N)‖ /
      ((2*N:ℕ):ℝ) - Lavg ω V E (2*N)| > κ}
  have hS1m : MeasurableSet S1 :=
    (isOpen_lt continuous_const
      (((continuous_log_norm_almostMathieuCocycle ω V E N).div_const (N:ℝ)).sub
        continuous_const).abs).measurableSet
  have hS2m : MeasurableSet S2 :=
    (isOpen_lt continuous_const
      (((continuous_log_norm_almostMathieuCocycle ω V E (2*N)).div_const
        ((2*N:ℕ):ℝ)).sub continuous_const).abs).measurableSet
  have hS1per : ∀ x:ℝ, x + 1 ∈ S1 ↔ x ∈ S1 := fun x => by
    dsimp only [S1]; simp only [Set.mem_ofPred_eq]
    have h := periodic_log_norm_cocycle ω V E N x; dsimp only at h; rw [h]
  have hS2per : ∀ x:ℝ, x + 1 ∈ S2 ↔ x ∈ S2 := fun x => by
    dsimp only [S2]; simp only [Set.mem_ofPred_eq]
    have h := periodic_log_norm_cocycle ω V E (2*N) x; dsimp only at h; rw [h]
  let Bad1 : Set ℝ := ⋃ j : Fin m, {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * ((N:ℝ) * ω) ∈ S1}
  let Bad2 : Set ℝ :=
    ⋃ j : Fin (m - 1), {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * ((N:ℝ) * ω) ∈ S2}
  let G : Set ℝ := Set.Icc (0:ℝ) 1 \ (Bad1 ∪ Bad2)
  have hBad1m : MeasurableSet Bad1 :=
    MeasurableSet.iUnion fun j => measurableSet_Icc_shift hS1m ((j.1:ℝ) * ((N:ℝ) * ω))
  have hBad2m : MeasurableSet Bad2 :=
    MeasurableSet.iUnion fun j => measurableSet_Icc_shift hS2m ((j.1:ℝ) * ((N:ℝ) * ω))
  refine ⟨G, measurableSet_Icc.diff (hBad1m.union hBad2m), Set.sdiff_subset, ?_, ?_⟩
  · intro x hx
    refine ⟨fun j => not_lt.mp fun hlt => hx.2 (Or.inl ?_),
      fun j => not_lt.mp fun hlt => hx.2 (Or.inr ?_)⟩
    · exact Set.mem_iUnion.mpr ⟨j, hx.1, by simpa [S1, mul_assoc] using hlt⟩
    · exact Set.mem_iUnion.mpr ⟨j, hx.1, by simpa [S2, mul_assoc] using hlt⟩
  · have hsub : Set.Icc (0:ℝ) 1 \ G ⊆
        (⋃ j : Fin m, {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * ((N:ℝ) * ω) ∈ S1}) ∪
        (⋃ j : Fin (m - 1), {x ∈ Set.Icc (0:ℝ) 1 | x + (j.1:ℝ) * ((N:ℝ) * ω) ∈ S2}) :=
      fun _ hx => by by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩
    have hS1eq : {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S1} =
        {x ∈ Set.Icc (0:ℝ) 1 | |log ‖almostMathieuCocycle ω V x E N‖ / (N:ℝ) -
          Lavg ω V E N| > κ} := by
      ext x; simp only [S1, Set.mem_ofPred_eq]
    have hS2eq : {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S2} =
        {x ∈ Set.Icc (0:ℝ) 1 |
          |log ‖almostMathieuCocycle ω V x E (2*N)‖ / ((2*N:ℕ):ℝ) -
            Lavg ω V E (2*N)| > κ} := by
      ext x; simp only [S2, Set.mem_ofPred_eq]
    have hldt1' : volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S1} ≤ p := by rwa [hS1eq]
    have hldt2' : volume.real {x ∈ Set.Icc (0:ℝ) 1 | x ∈ S2} ≤ p := by rwa [hS2eq]
    exact volume_real_shift_union_le hS1m hS2m hS1per hS2per hp hsub hldt1' hldt2'
private theorem avalanche_step {ω V E B:ℝ} (hE : |E| ≤ B)
    {a:ℤ} {q:ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ)
    (hqκ : 1000 ≤ κ^2*(q:ℝ)) (hκ_ub : κ ≤ γ / 40)
    {N m:ℕ} (hm : 2 ≤ m)
    (hN : 200*C0bound B V * (q:ℝ) / κ^2 ≤ (N:ℝ))
    (hLN_lb : γ / 2 ≤ Lavg ω V E N)
    (hδ_ub : Lavg ω V E N - Lavg ω V E (2*N) ≤ γ / 16) :
    |Lavg ω V E (m * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)| ≤
      2*C0bound B V / (m:ℝ) +
        40*exp (-(800*(q:ℝ))) +
        4*(m:ℝ) * C0bound B V * exp (-(κ * (q:ℝ)) / 400) := by
  have hC₀_ge : 1/4 ≤ C0bound B V := C0bound_ge_quarter B V
  have hC₀_pos : 0 < C0bound B V := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hq_ge : 1000 ≤ (q:ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hN1 : 1 ≤ N := by
    have h1 : (1:ℝ) ≤ (N:ℝ) := by
      have : 1 ≤ 200*C0bound B V * (q:ℝ) / κ^2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_exp_big : 800*(q:ℝ) ≤ (N:ℝ) * (Lavg ω V E N - κ) := by
    have hdiff : (2/5:ℝ) * γ ≤ Lavg ω V E N - κ := by
      linarith only [hLN_lb, hκ_ub, hγ0]
    have hN_lb : 2000*(q:ℝ) / γ ≤ (N:ℝ) := by
      have h1 : 2000*(q:ℝ) / γ ≤ 200*C0bound B V * (q:ℝ) / κ^2 := by
        rw [div_le_div_iff₀ hγ0 (pow_pos hκ0 2)]
        have hκ2 : κ^2 ≤ γ / 40 := by nlinarith only [hκ0, hκ_ub, hκ1]
        have hq0 : (0:ℝ) ≤ (q:ℝ) := by linarith only [hq_ge]
        have ha : 2000*(q:ℝ) * κ^2 ≤ 50*(q:ℝ) * γ := by nlinarith only [hκ2, hq0]
        have hb : 50*(q:ℝ) * γ ≤ 200*C0bound B V * (q:ℝ) * γ := by
          have h1 : 50*(q:ℝ) ≤ 200*C0bound B V * (q:ℝ) := by
            nlinarith only [hC₀_ge, hq0]
          exact mul_le_mul_of_nonneg_right h1 hγ0.le
        linarith only [ha, hb]
      linarith only [h1, hN]
    have hmul := mul_le_mul hN_lb hdiff (by positivity) hNpos.le
    have hcancel : 2000*(q:ℝ) / γ * ((2/5:ℝ) * γ) = 800*(q:ℝ) := by
      field_simp [hγ0.ne']; ring
    linarith only [hmul, hcancel]
  have hN_exp5 : 5 ≤ (N:ℝ) * (Lavg ω V E N - κ) := by linarith only [hN_exp_big, hq_ge]
  have hldt1 := ldt_almostMathieu hE hcop happ hκ0 hκ1 hqκ hN
  have hN2 : 200*C0bound B V * (q:ℝ) / κ^2 ≤ ((2*N:ℕ):ℝ) := by
    push_cast; linarith only [hN, hNpos]
  have hldt2 := ldt_almostMathieu hE hcop happ hκ0 hκ1 hqκ hN2
  obtain ⟨G, hGm, hGsub, hG_good, hvol_bad⟩ :=
    exists_shifted_good_set ω V E N m (by positivity) hldt1 hldt2
  have hav := avalanche_integral_bound hE hN1 hm hκ0 hγ0 hLN_lb hδ_ub hκ_ub hN_exp5
    hGm hGsub hG_good
  have hexp_term : 40/((N:ℝ) * exp ((N:ℝ) * (Lavg ω V E N - κ))) ≤
      40*exp (-(800*(q:ℝ))) := by
    have h1 : exp (800*(q:ℝ)) ≤
        (N:ℝ) * exp ((N:ℝ) * (Lavg ω V E N - κ)) := by
      have hN1R : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
      calc exp (800*(q:ℝ)) = 1*exp (800*(q:ℝ)) := (one_mul _).symm
        _ ≤ (N:ℝ) * exp ((N:ℝ) * (Lavg ω V E N - κ)) :=
            mul_le_mul hN1R (Real.exp_le_exp.mpr hN_exp_big) (by positivity) hNpos.le
    rw [div_le_iff₀ (by positivity)]
    calc (40:ℝ) = 40*exp (-(800*(q:ℝ))) * exp (800*(q:ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 40*exp (-(800*(q:ℝ))) *
            ((N:ℝ) * exp ((N:ℝ) * (Lavg ω V E N - κ))) := by gcongr
  have hbad_term : 2*C0bound B V * volume.real (Set.Icc (0:ℝ) 1 \ G) ≤
      4*(m:ℝ) * C0bound B V * exp (-(κ * (q:ℝ)) / 400) := by
    have h1 := mul_le_mul_of_nonneg_left hvol_bad (by linarith only [hC₀_pos] :
      (0:ℝ) ≤ 2*C0bound B V)
    have hrew : 2*C0bound B V * (2*(m:ℝ) * exp (-(κ * (q:ℝ)) / 400)) =
        4*(m:ℝ) * C0bound B V * exp (-(κ * (q:ℝ)) / 400) := by ring
    exact h1.trans_eq hrew
  exact hav.trans (add_le_add (add_le_add le_rfl hexp_term) hbad_term)
private theorem avalanche_liouville_jump {ω V E B:ℝ} (hE : |E| ≤ B)
    {a:ℤ} {q:ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ)
    (hqκ : 1000 ≤ κ^2*(q:ℝ)) (hκ_ub : κ ≤ γ / 40)
    {N m:ℕ} (hm : 2 ≤ m) (hdvd : q ∣ N)
    (hN : 200*C0bound B V * (q:ℝ) / κ^2 ≤ (N:ℝ))
    (hLN_lb : γ / 2 ≤ Lavg ω V E N)
    (hδ_ub : Lavg ω V E N - Lavg ω V E (2*N) ≤ γ / 16)
    {η:ℝ} (hη0 : 0 < η) (hη_ge : (m:ℝ) * (N:ℝ) * |ω - (a:ℝ) / q| ≤ η) :
    |Lavg ω V E (m * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)| ≤
      2*C0bound B V / (m:ℝ) +
        40*exp (-(800*(q:ℝ))) +
        2*C0bound B V * (2*exp (-(κ * (q:ℝ)) / 400) + 50*(N:ℝ) * η) := by
  set C₀ : ℝ := C0bound B V
  have hC₀_ge : 1/4 ≤ C₀ := C0bound_ge_quarter B V
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hq_ge : 1000 ≤ (q:ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hq_pos : (0:ℝ) < (q:ℝ) := by linarith only [hq_ge]
  have hN1 : 1 ≤ N := by
    have h1 : (1:ℝ) ≤ (N:ℝ) := by
      have : 1 ≤ 200*C₀ * (q:ℝ) / κ^2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_exp_big : 800*(q:ℝ) ≤ (N:ℝ) * (Lavg ω V E N - κ) := by
    have hdiff : (2/5:ℝ) * γ ≤ Lavg ω V E N - κ := by
      linarith only [hLN_lb, hκ_ub, hγ0]
    have hN_lb : 2000*(q:ℝ) / γ ≤ (N:ℝ) := by
      have h1 : 2000*(q:ℝ) / γ ≤ 200*C₀ * (q:ℝ) / κ^2 := by
        rw [div_le_div_iff₀ hγ0 (pow_pos hκ0 2)]
        have hκ2 : κ^2 ≤ γ / 40 := by nlinarith only [hκ0, hκ_ub, hκ1]
        have hq0 : (0:ℝ) ≤ (q:ℝ) := by linarith only [hq_ge]
        have ha : 2000*(q:ℝ) * κ^2 ≤ 50*(q:ℝ) * γ := by nlinarith only [hκ2, hq0]
        have hb : 50*(q:ℝ) * γ ≤ 200*C₀ * (q:ℝ) * γ := by
          have h1 : 50*(q:ℝ) ≤ 200*C₀ * (q:ℝ) := by nlinarith only [hC₀_ge, hq0]
          exact mul_le_mul_of_nonneg_right h1 hγ0.le
        linarith only [ha, hb]
      linarith only [h1, hN]
    have hmul := mul_le_mul hN_lb hdiff (by positivity) hNpos.le
    have hcancel : 2000*(q:ℝ) / γ * ((2/5:ℝ) * γ) = 800*(q:ℝ) := by
      field_simp [hγ0.ne']; ring
    linarith only [hmul, hcancel]
  have hN_exp5 : 5 ≤ (N:ℝ) * (Lavg ω V E N - κ) := by linarith only [hN_exp_big, hq_ge]
  obtain ⟨c, hcN⟩ := hdvd
  obtain ⟨G, hGm, hGsub, hG_nbhd, hG_vol⟩ :=
    exists_shrunken_good_set ω V E hN1 hκ0 hη0
  have hG_good : ∀ x ∈ G,
      (∀ j : Fin m,
        |log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E N‖ / (N:ℝ) -
          Lavg ω V E N| ≤ κ) ∧
      (∀ j : Fin (m - 1),
        |log ‖almostMathieuCocycle ω V (x + (j.1:ℝ) * (N:ℝ) * ω) E (2*N)‖ /
          ((2*N:ℕ):ℝ) - Lavg ω V E (2*N)| ≤ κ) := by
    intro x hx
    have hshift_lt : ∀ j:ℕ, j < m →
        ∃ k:ℤ, |(x + (j:ℝ) * (N:ℝ) * ω) - x - (k:ℝ)| < η := fun j hj => by
      refine ⟨(j:ℤ) * (c:ℤ) * a, ?_⟩
      have hrew : (x + (j:ℝ) * (N:ℝ) * ω) - x - (((j:ℤ) * (c:ℤ) * a:ℤ):ℝ) =
          (j:ℝ) * (N:ℝ) * (ω - (a:ℝ) / (q:ℝ)) := by
        rw [hcN]; push_cast; field_simp [hq_pos.ne']; ring
      rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hNpos]
      by_cases hδ0 : |ω - (a:ℝ) / (q:ℝ)| = 0
      · rw [hδ0, mul_zero]; exact hη0
      · have hδpos : 0 < |ω - (a:ℝ) / (q:ℝ)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hδ0)
        have hjlt : (j:ℝ) < (m:ℝ) := by exact_mod_cast hj
        calc (j:ℝ) * (N:ℝ) * |ω - (a:ℝ) / (q:ℝ)|
            < (m:ℝ) * (N:ℝ) * |ω - (a:ℝ) / (q:ℝ)| := by gcongr
          _ ≤ η := hη_ge
    exact ⟨fun j => (hG_nbhd x hx _ (hshift_lt j.1 j.2)).1,
      fun j => (hG_nbhd x hx _ (hshift_lt j.1 (by omega))).2⟩
  have hav := avalanche_integral_bound hE hN1 hm hκ0 hγ0 hLN_lb hδ_ub hκ_ub hN_exp5
    hGm hGsub hG_good
  have hldt1 := ldt_almostMathieu hE hcop happ hκ0 hκ1 hqκ hN
  have hN2 : 200*C₀ * (q:ℝ) / κ^2 ≤ ((2*N:ℕ):ℝ) := by
    push_cast; linarith only [hN, hNpos]
  have hldt2 := ldt_almostMathieu hE hcop happ hκ0 hκ1 hqκ hN2
  have hvol_le : volume.real (Set.Icc (0:ℝ) 1 \ G) ≤
      2*exp (-(κ * (q:ℝ)) / 400) + 50*(N:ℝ) * η := by
    linarith only [hG_vol, hldt1, hldt2]
  have hexp_term : 40/((N:ℝ) * exp ((N:ℝ) * (Lavg ω V E N - κ))) ≤
      40*exp (-(800*(q:ℝ))) := by
    have h1 : exp (800*(q:ℝ)) ≤
        (N:ℝ) * exp ((N:ℝ) * (Lavg ω V E N - κ)) := by
      have hN1R : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
      calc exp (800*(q:ℝ)) = 1*exp (800*(q:ℝ)) := (one_mul _).symm
        _ ≤ (N:ℝ) * exp ((N:ℝ) * (Lavg ω V E N - κ)) :=
            mul_le_mul hN1R (Real.exp_le_exp.mpr hN_exp_big) (by positivity) hNpos.le
    rw [div_le_iff₀ (by positivity)]
    calc (40:ℝ) = 40*exp (-(800*(q:ℝ))) * exp (800*(q:ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 40*exp (-(800*(q:ℝ))) *
            ((N:ℝ) * exp ((N:ℝ) * (Lavg ω V E N - κ))) := by gcongr
  have hbad_term : 2*C₀ * volume.real (Set.Icc (0:ℝ) 1 \ G) ≤
      2*C₀ * (2*exp (-(κ * (q:ℝ)) / 400) + 50*(N:ℝ) * η) :=
    mul_le_mul_of_nonneg_left hvol_le (by positivity)
  linarith only [hav, hexp_term, hbad_term]
private theorem avalanche_step_D {ω V E B:ℝ} (hE : |E| ≤ B)
    {a:ℤ} {q:ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ)
    (hqκ : 1000 ≤ κ^2*(q:ℝ)) (hκ_ub : κ ≤ γ / 40)
    {N:ℕ} (hN : 200*C0bound B V * (q:ℝ) / κ^2 ≤ (N:ℝ))
    (hLN_lb : γ / 2 ≤ Lavg ω V E N)
    (hδ_ub : Lavg ω V E N - Lavg ω V E (2*N) ≤ γ / 16) :
    let D : ℕ := Nat.ceil (exp (κ * (q:ℝ) / 1600))
    2 ≤ D ∧
    |Lavg ω V E (D * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)| ≤
      200*C0bound B V * exp (-(κ * (q:ℝ)) / 1600) ∧
    Lavg ω V E (D * N) - Lavg ω V E (2*(D * N)) ≤
      600*C0bound B V * exp (-(κ * (q:ℝ)) / 1600) := by
  intro D
  set C₀ : ℝ := C0bound B V
  have hC₀_ge : 1/4 ≤ C₀ := C0bound_ge_quarter B V
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hq_ge : 1000 ≤ (q:ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hD_ge_exp : exp (κ * (q:ℝ) / 1600) ≤ (D:ℝ) := Nat.le_ceil _
  have hD_le_exp : (D:ℝ) ≤ 2*exp (κ * (q:ℝ) / 1600) := by
    have h1 : (1:ℝ) ≤ exp (κ * (q:ℝ) / 1600) := Real.one_le_exp (by positivity)
    have h2 : (D:ℝ) ≤ exp (κ * (q:ℝ) / 1600) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hD2 : 2 ≤ D := by
    have hgt : (1:ℝ) < exp (κ * (q:ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
    have hD_gt1 : (1:ℝ) < (D:ℝ) := lt_of_lt_of_le hgt hD_ge_exp
    have hD_gt1N : 1 < D := by exact_mod_cast hD_gt1
    omega
  have hDpos : (0:ℝ) < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have h1 := avalanche_step hE hcop happ hκ0 hκ1 hγ0 hqκ hκ_ub hD2 hN hLN_lb hδ_ub
  have h2 := avalanche_step hE hcop happ hκ0 hκ1 hγ0 hqκ hκ_ub
    (by omega : 2 ≤ 2*D) hN hLN_lb hδ_ub
  have hterm1 : 2*C₀ / (D:ℝ) ≤ 2*C₀ * exp (-(κ * (q:ℝ)) / 1600) := by
    rw [div_le_iff₀ hDpos]
    calc 2*C₀ = 2*C₀ * exp (-(κ * (q:ℝ)) / 1600) * exp (κ * (q:ℝ) / 1600) := by
          rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 2*C₀ * exp (-(κ * (q:ℝ)) / 1600) * (D:ℝ) := by gcongr
  have hterm2 : 40*exp (-(800*(q:ℝ))) ≤
      160*C₀ * exp (-(κ * (q:ℝ)) / 1600) := by
    have hexp : exp (-(800*(q:ℝ))) ≤ exp (-(κ * (q:ℝ)) / 1600) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq_ge])
    have h40 : (40:ℝ) ≤ 160*C₀ := by linarith only [hC₀_ge]
    exact mul_le_mul h40 hexp (by positivity) (by positivity)
  have hterm3 : 4*(D:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400) ≤
      8*C₀ * exp (-(κ * (q:ℝ)) / 1600) := by
    calc 4*(D:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400)
        ≤ 4*(2*exp (κ * (q:ℝ) / 1600)) * C₀ * exp (-(κ * (q:ℝ)) / 400) := by
          gcongr
      _ = 8*C₀ * exp (-(3*(κ * (q:ℝ))) / 1600) := by
          rw [show 4*(2*exp (κ * (q:ℝ) / 1600)) * C₀ * exp (-(κ * (q:ℝ)) / 400) =
            8*C₀ * (exp (κ * (q:ℝ) / 1600) * exp (-(κ * (q:ℝ)) / 400)) by ring,
            ← Real.exp_add]
          congr 2; ring
      _ ≤ 8*C₀ * exp (-(κ * (q:ℝ)) / 1600) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith only [hκq_ge])) (by positivity)
  have hbound1 : |Lavg ω V E (D * N) -
      (2*Lavg ω V E (2*N) - Lavg ω V E N)| ≤
      200*C₀ * exp (-(κ * (q:ℝ)) / 1600) := by
    have hsum : 2*C₀ * exp (-(κ * (q:ℝ)) / 1600) +
        160*C₀ * exp (-(κ * (q:ℝ)) / 1600) +
        8*C₀ * exp (-(κ * (q:ℝ)) / 1600) ≤
        200*C₀ * exp (-(κ * (q:ℝ)) / 1600) := by
      have hexp0 : 0 ≤ C₀ * exp (-(κ * (q:ℝ)) / 1600) := by positivity
      linarith only [hexp0]
    linarith only [h1, hterm1, hterm2, hterm3, hsum]
  have hbound2 : |Lavg ω V E (2*(D * N)) -
      (2*Lavg ω V E (2*N) - Lavg ω V E N)| ≤
      400*C₀ * exp (-(κ * (q:ℝ)) / 1600) := by
    rw [show 2*(D * N) = (2*D) * N by ring]
    have h2t1 : 2*C₀ / ((2*D:ℕ):ℝ) ≤ 2*C₀ / (D:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hDpos (by push_cast; linarith only [hDpos])
    have h2t3 : 4*((2*D:ℕ):ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400) =
        2*(4*(D:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400)) := by push_cast; ring
    have hsum : 2*C₀ * exp (-(κ * (q:ℝ)) / 1600) +
        160*C₀ * exp (-(κ * (q:ℝ)) / 1600) +
        2*(8*C₀ * exp (-(κ * (q:ℝ)) / 1600)) ≤
        400*C₀ * exp (-(κ * (q:ℝ)) / 1600) := by
      have hexp0 : 0 ≤ C₀ * exp (-(κ * (q:ℝ)) / 1600) := by positivity
      linarith only [hexp0]
    linarith only [h2, h2t1, h2t3, hterm1, hterm2, hterm3, hsum]
  refine ⟨hD2, hbound1, ?_⟩
  have htri : |Lavg ω V E (D * N) - Lavg ω V E (2*(D * N))| ≤
      |Lavg ω V E (D * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)| +
      |Lavg ω V E (2*(D * N)) -
        (2*Lavg ω V E (2*N) - Lavg ω V E N)| := by
    have h := abs_sub_le (Lavg ω V E (D * N))
      (2*Lavg ω V E (2*N) - Lavg ω V E N)
      (Lavg ω V E (2*(D * N)))
    rw [abs_sub_comm (2*Lavg ω V E (2*N) - Lavg ω V E N)] at h
    exact h
  have hle := (le_abs_self _).trans htri
  linarith only [hle, hbound1, hbound2]
private theorem avalanche_iterated {ω V E B:ℝ} (hE : |E| ≤ B)
    {a:ℤ} {q:ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ)
    (hqκ : 1000 ≤ κ^2*(q:ℝ)) (hκ_ub : κ ≤ γ / 40)
    (herr_ub : 600*C0bound B V * exp (-(κ * (q:ℝ)) / 1600) ≤ γ / 16)
    {N r:ℕ} (hr : 1 ≤ r)
    (hN : 200*C0bound B V * (q:ℝ) / κ^2 ≤ (N:ℝ))
    (hδ0 : Lavg ω V E N - Lavg ω V E (2*N) ≤ γ / 16)
    (hLN_lb : γ / 2 + 2*(Lavg ω V E N - Lavg ω V E (2*N)) +
      1400*(r:ℝ) * C0bound B V * exp (-(κ * (q:ℝ)) / 1600) ≤
        Lavg ω V E N) :
    let D : ℕ := Nat.ceil (exp (κ * (q:ℝ) / 1600))
    |Lavg ω V E (D^r * N) - Lavg ω V E N| ≤
      2*(Lavg ω V E N - Lavg ω V E (2*N)) +
        1400*(r:ℝ) * C0bound B V * exp (-(κ * (q:ℝ)) / 1600) ∧
    Lavg ω V E (D^r * N) - Lavg ω V E (2*(D^r * N)) ≤
      600*C0bound B V * exp (-(κ * (q:ℝ)) / 1600) := by
  intro D
  set C₀ : ℝ := C0bound B V
  set e0 : ℝ := 200*C₀ * exp (-(κ * (q:ℝ)) / 1600)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B V)
  have he0_nn : 0 ≤ e0 := by positivity
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hD2 : 2 ≤ D := by
    have hgt : (1:ℝ) < exp (κ * (q:ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
    have h1 : (1:ℝ) < (D:ℝ) := lt_of_lt_of_le hgt (Nat.le_ceil _)
    have h2 : 1 < D := by exact_mod_cast h1
    omega
  have hN1 : 1 ≤ N := by
    have hq_ge : 1000 ≤ (q:ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
    have h1 : (1:ℝ) ≤ (N:ℝ) := by
      have : 1 ≤ 200*C₀ * (q:ℝ) / κ^2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]
        nlinarith only [C0bound_ge_quarter B V, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1
  have hδ0_nn : 0 ≤ Lavg ω V E N - Lavg ω V E (2*N) :=
    sub_nonneg.mpr (Lavg_two_mul_le ω V E hN1)
  have hind : ∀ k:ℕ, 1 ≤ k → k ≤ r →
      |Lavg ω V E (D^k * N) - Lavg ω V E N| ≤
        2*(Lavg ω V E N - Lavg ω V E (2*N)) + 7*(k:ℝ) * e0 ∧
      Lavg ω V E (D^k * N) - Lavg ω V E (2*(D^k * N)) ≤ 3*e0 := by
    intro k hk hkr
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction j with
    | zero =>
      rw [zero_add, pow_one]
      have hLN0 : γ / 2 ≤ Lavg ω V E N := by
        have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
        have h7 : 0 ≤ 1400*(r:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 1600) := by positivity
        linarith only [hLN_lb, hδ0_nn, h7]
      obtain ⟨_, hs1, hs2⟩ := avalanche_step_D hE hcop happ hκ0 hκ1 hγ0 hqκ hκ_ub hN hLN0 hδ0
      refine ⟨?_, by dsimp only [e0]; linarith only [hs2]⟩
      have htri : |Lavg ω V E (D * N) - Lavg ω V E N| ≤
          |Lavg ω V E (D * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)| +
          2*(Lavg ω V E N - Lavg ω V E (2*N)) := by
        have hrew : Lavg ω V E (D * N) - Lavg ω V E N =
            (Lavg ω V E (D * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)) -
            2*(Lavg ω V E N - Lavg ω V E (2*N)) := by ring
        rw [hrew]
        have h := abs_sub
          (Lavg ω V E (D * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N))
          (2*(Lavg ω V E N - Lavg ω V E (2*N)))
        rw [abs_of_nonneg
          (show 0 ≤ 2*(Lavg ω V E N - Lavg ω V E (2*N)) by
            linarith only [hδ0_nn])] at h
        exact h
      push_cast; dsimp only [e0]; linarith only [htri, hs1, he0_nn]
    | succ j ih =>
      obtain ⟨ih_drift, ih_δ⟩ := ih (by omega) (by omega)
      set Nk : ℕ := D^(j + 1) * N
      have hNk_ge : 200*C₀ * (q:ℝ) / κ^2 ≤ (Nk:ℝ) := by
        have hle : N ≤ Nk := Nat.le_mul_of_pos_left N (pow_pos (by omega : 0 < D) (j + 1))
        exact hN.trans (by exact_mod_cast hle)
      have hNk_lb : γ / 2 ≤ Lavg ω V E Nk := by
        have hkj : ((j + 1:ℕ):ℝ) ≤ (r:ℝ) := by exact_mod_cast (by omega : j + 1 ≤ r)
        have h7 : 7*((j + 1:ℕ):ℝ) * e0 ≤
            1400*(r:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 1600) := by
          dsimp only [e0]
          have h1 : 7*((j + 1:ℕ):ℝ) * (200*C₀ * exp (-(κ * (q:ℝ)) / 1600)) =
              1400*((j + 1:ℕ):ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 1600) := by ring
          rw [h1]; gcongr
        have habs := (abs_le.mp ih_drift).1
        linarith only [hLN_lb, h7, habs]
      have hNk_δ : Lavg ω V E Nk - Lavg ω V E (2*Nk) ≤ γ / 16 := by
        have h3 : 3*e0 = 600*C₀ * exp (-(κ * (q:ℝ)) / 1600) := by dsimp only [e0]; ring
        linarith only [ih_δ, h3, herr_ub]
      obtain ⟨_, hs1, hs2⟩ :=
        avalanche_step_D hE hcop happ hκ0 hκ1 hγ0 hqκ hκ_ub hNk_ge hNk_lb hNk_δ
      have hpow_eq : D^(j + 1 + 1) * N = D * Nk := by dsimp only [Nk]; rw [pow_succ']; ring
      rw [hpow_eq]
      have hNk1 : 1 ≤ Nk := Nat.mul_pos (pow_pos (by omega) _) hN1
      have hδk_nn : 0 ≤ Lavg ω V E Nk - Lavg ω V E (2*Nk) :=
        sub_nonneg.mpr (Lavg_two_mul_le ω V E hNk1)
      have hstep_drift : |Lavg ω V E (D * Nk) - Lavg ω V E Nk| ≤ 7*e0 := by
        have hrew : Lavg ω V E (D * Nk) - Lavg ω V E Nk =
            (Lavg ω V E (D * Nk) - (2*Lavg ω V E (2*Nk) - Lavg ω V E Nk)) -
            2*(Lavg ω V E Nk - Lavg ω V E (2*Nk)) := by ring
        rw [hrew]
        have h := abs_sub
          (Lavg ω V E (D * Nk) - (2*Lavg ω V E (2*Nk) - Lavg ω V E Nk))
          (2*(Lavg ω V E Nk - Lavg ω V E (2*Nk)))
        rw [abs_of_nonneg
          (show 0 ≤ 2*(Lavg ω V E Nk - Lavg ω V E (2*Nk)) by
            linarith only [hδk_nn])] at h
        dsimp only [e0] at ih_δ ⊢
        linarith only [h, hs1, ih_δ]
      have htri : |Lavg ω V E (D * Nk) - Lavg ω V E N| ≤
          |Lavg ω V E (D * Nk) - Lavg ω V E Nk| +
          |Lavg ω V E Nk - Lavg ω V E N| := abs_sub_le _ _ _
      refine ⟨?_, by dsimp only [e0]; linarith only [hs2]⟩
      push_cast at ih_drift ⊢
      linarith only [htri, hstep_drift, ih_drift]
  obtain ⟨h1, h2⟩ := hind r hr le_rfl
  dsimp only [e0] at h1 h2
  exact ⟨by linarith only [h1], by linarith only [h2]⟩
end AvalancheSteps
section Continuity
private theorem exp_div_20_mono {A:ℝ} (_hA : 0 ≤ A) {q q':ℕ} (hq20 : 20 ≤ q) (hqq' : q ≤ q')
    (h : A * (q:ℝ) ≤ exp ((q:ℝ) / 20)) :
    A * (q':ℝ) ≤ exp ((q':ℝ) / 20) := by
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq20R : (20:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq20
  have hqq'R : (q:ℝ) ≤ (q':ℝ) := by exact_mod_cast hqq'
  have hratio : (q':ℝ) / (q:ℝ) ≤ exp (((q':ℝ) - (q:ℝ)) / 20) := by
    have h1 := Real.add_one_le_exp (((q':ℝ) - (q:ℝ)) / 20)
    have h2 : ((q':ℝ) - (q:ℝ)) / (q:ℝ) ≤ ((q':ℝ) - (q:ℝ)) / 20 :=
      div_le_div_of_nonneg_left (by linarith only [hqq'R]) (by norm_num) hq20R
    have h3 : (q':ℝ) / (q:ℝ) = ((q':ℝ) - (q:ℝ)) / (q:ℝ) + 1 := by
      field_simp [hqpos.ne']; ring
    linarith only [h1, h2, h3]
  calc A * (q':ℝ) = (A * (q:ℝ)) * ((q':ℝ) / (q:ℝ)) := by field_simp [hqpos.ne']
    _ ≤ exp ((q:ℝ) / 20) * exp (((q':ℝ) - (q:ℝ)) / 20) :=
        mul_le_mul h hratio (by positivity) (by positivity)
    _ = exp ((q':ℝ) / 20) := by rw [← Real.exp_add]; congr 1; ring
private structure ScaleThresholds (B V κ γ:ℝ) (q:ℕ) : Prop where
  hqκ : 1000 ≤ κ^2*(q:ℝ)
  hq_exp : (10:ℝ)^9*C0bound B V / κ ≤ exp (κ * (q:ℝ) / 3200)
  hq_lin : 200*C0bound B V * (q:ℝ) / κ^2 ≤ exp ((q:ℝ) / 20)
  hq_small : exp (-(κ * (q:ℝ)) / 6400) ≤ min (1/2) (γ / 16)
private theorem ScaleThresholds.mono {B V κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {q q':ℕ} (hqq' : q ≤ q') (ht : ScaleThresholds B V κ γ q) :
    ScaleThresholds B V κ γ q' := by
  have hqq'R : (q:ℝ) ≤ (q':ℝ) := by exact_mod_cast hqq'
  have hq_ge : 1000 ≤ (q:ℝ) := by
    have h1 : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
    nlinarith only [hκ0, hκ1, h1]
  have hq20 : 20 ≤ q := Nat.cast_le.mp (by linarith only [hq_ge] : (20:ℝ) ≤ (q:ℝ))
  have hC₀_pos : 0 < C0bound B V :=
    lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B V)
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [ht.hqκ, hqq'R, hκ0]
  · exact ht.hq_exp.trans (Real.exp_le_exp.mpr (by nlinarith only [hκ0, hqq'R]))
  · have hlin := exp_div_20_mono (A := 200*C0bound B V / κ^2) (by positivity) hq20 hqq'
      (by have := ht.hq_lin; rw [show 200*C0bound B V / κ^2*(q:ℝ) =
        200*C0bound B V * (q:ℝ) / κ^2 by ring]; exact this)
    rwa [show 200*C0bound B V / κ^2*(q':ℝ) =
      200*C0bound B V * (q':ℝ) / κ^2 by ring] at hlin
  · exact (Real.exp_le_exp.mpr (by nlinarith only [hκ0, hqq'R])).trans ht.hq_small
private theorem exists_min_pow_ge {D N Rmax:ℕ} {T:ℝ} (_hD : 2 ≤ D) (_hN : 1 ≤ N)
    (hreach : T ≤ ((D^Rmax * N:ℕ):ℝ)) (hRmax : 1 ≤ Rmax) :
    ∃ r:ℕ, 1 ≤ r ∧ r ≤ Rmax ∧ T ≤ ((D^r * N:ℕ):ℝ) ∧
      (r = 1 ∨ ((D^(r - 1) * N:ℕ):ℝ) < T) := by
  classical
  have hex : ∃ r:ℕ, 1 ≤ r ∧ T ≤ ((D^r * N:ℕ):ℝ) := ⟨Rmax, hRmax, hreach⟩
  let r := Nat.find hex
  have hr_spec := Nat.find_spec hex
  have hr_le : r ≤ Rmax := Nat.find_min' hex ⟨hRmax, hreach⟩
  refine ⟨r, hr_spec.1, hr_le, hr_spec.2, ?_⟩
  by_cases hr1 : r = 1
  · exact Or.inl hr1
  · right
    by_contra hge
    push Not at hge
    have hmin := Nat.find_min hex (show r - 1 < r by omega)
    exact hmin ⟨by omega, hge⟩
private theorem iterated_err_le_scale_err {B V κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {q:ℕ} (ht : ScaleThresholds B V κ γ q) {r:ℕ} (hr : (r:ℝ) ≤ 20000/κ + 2) :
    1400*(r:ℝ) * C0bound B V * exp (-(κ * (q:ℝ)) / 1600) ≤
      (1/30:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
  set C₀ : ℝ := C0bound B V
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B V)
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hr_ub : (r:ℝ) ≤ 20002/κ := by
    have h2 : (2:ℝ) ≤ 2/κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
    have hsplit : 20000/κ + 2/κ = 20002/κ := by ring
    linarith only [hr, h2, hsplit]
  have hcoeff : 1400*(r:ℝ) * C₀ ≤ (1/30:ℝ) * ((10:ℝ)^9*C₀ / κ) := by
    have h1 : 1400*(r:ℝ) * C₀ ≤ 1400*(20002/κ) * C₀ := by gcongr
    have h2 : 1400*(20002/κ) * C₀ = 28002800*(C₀ / κ) := by ring
    have h3 : (1/30:ℝ) * ((10:ℝ)^9*C₀ / κ) = ((10:ℝ)^9/30) * (C₀ / κ) := by ring
    have hCκ : 0 ≤ C₀ / κ := by positivity
    linarith only [h1, h2, h3, hCκ]
  have hexp_split : exp (-(κ * (q:ℝ)) / 1600) =
      exp (-(κ * (q:ℝ)) / 3200) * exp (-(κ * (q:ℝ)) / 3200) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkill : ((10:ℝ)^9*C₀ / κ) * exp (-(κ * (q:ℝ)) / 3200) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right ht.hq_exp
      (Real.exp_pos (-(κ * (q:ℝ)) / 3200)).le
    rw [← Real.exp_add, show κ * (q:ℝ) / 3200 + -(κ * (q:ℝ)) / 3200 = 0 by ring,
      Real.exp_zero] at h1
    exact h1
  have hexp_mono : exp (-(κ * (q:ℝ)) / 3200) ≤ exp (-(κ * (q:ℝ)) / 6400) :=
    Real.exp_le_exp.mpr (by linarith only [hκq_ge])
  calc 1400*(r:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 1600)
      ≤ ((1/30:ℝ) * ((10:ℝ)^9*C₀ / κ)) *
          (exp (-(κ * (q:ℝ)) / 3200) * exp (-(κ * (q:ℝ)) / 3200)) := by
        rw [← hexp_split]; gcongr
    _ = (1/30:ℝ) * (((10:ℝ)^9*C₀ / κ) * exp (-(κ * (q:ℝ)) / 3200)) *
          exp (-(κ * (q:ℝ)) / 3200) := by ring
    _ ≤ (1/30:ℝ) * 1*exp (-(κ * (q:ℝ)) / 6400) := by gcongr
    _ = (1/30:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by ring
private theorem step_err_le_scale_err {B V κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {q:ℕ} (ht : ScaleThresholds B V κ γ q) :
    600*C0bound B V * exp (-(κ * (q:ℝ)) / 1600) ≤
      (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
  have hcoeff : 600*C0bound B V ≤
      (1/100:ℝ) * ((10:ℝ)^9*C0bound B V / κ) := by
    have hC₀_pos : 0 < C0bound B V :=
      lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B V)
    have h1κ : C0bound B V ≤ C0bound B V / κ := by
      rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
    have hrew : (1/100:ℝ) * ((10:ℝ)^9*C0bound B V / κ) =
        10^7*(C0bound B V / κ) := by ring
    linarith only [h1κ, hC₀_pos, hrew]
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hexp_split : exp (-(κ * (q:ℝ)) / 1600) =
      exp (-(κ * (q:ℝ)) / 3200) * exp (-(κ * (q:ℝ)) / 3200) := by
    rw [← Real.exp_add]; congr 1; ring
  have hkill : ((10:ℝ)^9*C0bound B V / κ) * exp (-(κ * (q:ℝ)) / 3200) ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_right ht.hq_exp (Real.exp_pos (-(κ * (q:ℝ)) / 3200)).le
    rw [← Real.exp_add, show κ * (q:ℝ) / 3200 + -(κ * (q:ℝ)) / 3200 = 0 by ring,
      Real.exp_zero] at h'
    exact h'
  have hexp_mono : exp (-(κ * (q:ℝ)) / 3200) ≤ exp (-(κ * (q:ℝ)) / 6400) :=
    Real.exp_le_exp.mpr (by linarith only [hκq_ge])
  calc 600*C0bound B V * exp (-(κ * (q:ℝ)) / 1600)
      ≤ ((1/100:ℝ) * ((10:ℝ)^9*C0bound B V / κ)) *
          (exp (-(κ * (q:ℝ)) / 3200) * exp (-(κ * (q:ℝ)) / 3200)) := by
        rw [← hexp_split]; gcongr
    _ = (1/100:ℝ) * (((10:ℝ)^9*C0bound B V / κ) *
          exp (-(κ * (q:ℝ)) / 3200)) * exp (-(κ * (q:ℝ)) / 3200) := by ring
    _ ≤ (1/100:ℝ) * 1*exp (-(κ * (q:ℝ)) / 6400) := by gcongr
    _ = (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by ring
private theorem avalanche_div_jump {ω V E B:ℝ} (hE : |E| ≤ B)
    {a:ℤ} {q:ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    (ht : ScaleThresholds B V κ γ q)
    {N:ℕ} (hN : 200*C0bound B V * (q:ℝ) / κ^2 ≤ (N:ℝ))
    (hLN_lb : γ / 2 ≤ Lavg ω V E N)
    (hδ_ub : Lavg ω V E N - Lavg ω V E (2*N) ≤ γ / 16) :
    let m₀ : ℕ := q * Nat.ceil (exp (κ * (q:ℝ) / 1600))
    q ∣ m₀ * N ∧
    (m₀:ℝ) ≤ 2*(q:ℝ) * exp (κ * (q:ℝ) / 1600) ∧
    |Lavg ω V E (m₀ * N) - Lavg ω V E N| ≤
      2*(Lavg ω V E N - Lavg ω V E (2*N)) +
        (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400) ∧
    Lavg ω V E (m₀ * N) - Lavg ω V E (2*(m₀ * N)) ≤
      (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
  intro m₀
  set C₀ : ℝ := C0bound B V
  set D : ℕ := Nat.ceil (exp (κ * (q:ℝ) / 1600))
  have hC₀_ge : 1/4 ≤ C₀ := C0bound_ge_quarter B V
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hq_ge : 1000 ≤ (q:ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hqpos : (0:ℝ) < (q:ℝ) := by linarith only [hq_ge]
  have hD_ge_exp : exp (κ * (q:ℝ) / 1600) ≤ (D:ℝ) := Nat.le_ceil _
  have hD_le_exp : (D:ℝ) ≤ 2*exp (κ * (q:ℝ) / 1600) := by
    have h1 : (1:ℝ) ≤ exp (κ * (q:ℝ) / 1600) := Real.one_le_exp (by positivity)
    have h2 : (D:ℝ) ≤ exp (κ * (q:ℝ) / 1600) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hD2 : 2 ≤ D := by
    have hgt : (1:ℝ) < exp (κ * (q:ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
    have h1 : (1:ℝ) < (D:ℝ) := lt_of_lt_of_le hgt hD_ge_exp
    have h2 : 1 < D := by exact_mod_cast h1
    omega
  have hq2 : 2 ≤ q := Nat.cast_le.mp (by linarith only [hq_ge] : (2:ℝ) ≤ (q:ℝ))
  have hm0_2 : 2 ≤ m₀ := by dsimp only [m₀]; nlinarith only [hq2, hD2]
  have hm0_ub : (m₀:ℝ) ≤ 2*(q:ℝ) * exp (κ * (q:ℝ) / 1600) := by
    dsimp only [m₀]; push_cast
    have := mul_le_mul_of_nonneg_left hD_le_exp hqpos.le
    linarith only [this]
  have hm0_lb : exp (κ * (q:ℝ) / 1600) ≤ (m₀:ℝ) := by
    dsimp only [m₀]; push_cast
    have h1 : (1:ℝ) ≤ (q:ℝ) := by linarith only [hq_ge]
    nlinarith only [h1, hD_ge_exp]
  have h1 := avalanche_step hE hcop happ hκ0 hκ1 hγ0 ht.hqκ hκ_ub hm0_2 hN hLN_lb hδ_ub
  have h2 := avalanche_step hE hcop happ hκ0 hκ1 hγ0 ht.hqκ hκ_ub
    (by omega : 2 ≤ 2*m₀) hN hLN_lb hδ_ub
  have hq_exp_bound : (q:ℝ) * exp (-(κ * (q:ℝ)) / 1600) ≤ 1600/κ := by
    have hlin := Real.add_one_le_exp (κ * (q:ℝ) / 1600)
    have hpos : κ * (q:ℝ) / 1600 ≤ exp (κ * (q:ℝ) / 1600) := by linarith only [hlin]
    rw [le_div_iff₀ hκ0]
    have hmul := mul_le_mul_of_nonneg_right hpos (Real.exp_pos (-(κ * (q:ℝ)) / 1600)).le
    rw [← Real.exp_add, show κ * (q:ℝ) / 1600 + -(κ * (q:ℝ)) / 1600 = 0 by ring,
      Real.exp_zero] at hmul
    have hrew : (q:ℝ) * exp (-(κ * (q:ℝ)) / 1600) * κ =
        1600*(κ * (q:ℝ) / 1600*exp (-(κ * (q:ℝ)) / 1600)) := by ring
    linarith only [hmul, hrew]
  have hkill : ((10:ℝ)^9*C₀ / κ) * exp (-(κ * (q:ℝ)) / 3200) ≤ 1 := by
    have h' := mul_le_mul_of_nonneg_right ht.hq_exp (Real.exp_pos (-(κ * (q:ℝ)) / 3200)).le
    rw [← Real.exp_add, show κ * (q:ℝ) / 3200 + -(κ * (q:ℝ)) / 3200 = 0 by ring,
      Real.exp_zero] at h'
    exact h'
  have hexp_mono : exp (-(κ * (q:ℝ)) / 3200) ≤ exp (-(κ * (q:ℝ)) / 6400) :=
    Real.exp_le_exp.mpr (by linarith only [hκq_ge])
  have hterm1 : 2*C₀ / (m₀:ℝ) ≤ (1/1000:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
    have hm0pos : (0:ℝ) < (m₀:ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    have ha : 2*C₀ / (m₀:ℝ) ≤ 2*C₀ * exp (-(κ * (q:ℝ)) / 1600) := by
      rw [div_le_iff₀ hm0pos]
      calc 2*C₀ = 2*C₀ * exp (-(κ * (q:ℝ)) / 1600) * exp (κ * (q:ℝ) / 1600) := by
            rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ 2*C₀ * exp (-(κ * (q:ℝ)) / 1600) * (m₀:ℝ) := by gcongr
    have hb := step_err_le_scale_err hκ0 hκ1 ht
    have hnn : 0 ≤ C₀ * exp (-(κ * (q:ℝ)) / 1600) := by positivity
    linarith only [ha, hb, hnn]
  have hterm2 : 40*exp (-(800*(q:ℝ))) ≤
      (1/1000:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
    have hexp : exp (-(800*(q:ℝ))) ≤ exp (-(κ * (q:ℝ)) / 1600) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq_ge])
    have h40 : (40:ℝ) ≤ 160*C₀ := by linarith only [hC₀_ge]
    have ha : 40*exp (-(800*(q:ℝ))) ≤ 160*C₀ * exp (-(κ * (q:ℝ)) / 1600) :=
      mul_le_mul h40 hexp (by positivity) (by positivity)
    have hb : 160*C₀ ≤ (1/1000:ℝ) * ((10:ℝ)^9*C₀ / κ) := by
      have h1κ : C₀ ≤ C₀ / κ := by rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
      have hrew : (1/1000:ℝ) * ((10:ℝ)^9*C₀ / κ) = 10^6*(C₀ / κ) := by ring
      linarith only [h1κ, hC₀_pos, hrew]
    have hexp_split : exp (-(κ * (q:ℝ)) / 1600) =
        exp (-(κ * (q:ℝ)) / 3200) * exp (-(κ * (q:ℝ)) / 3200) := by
      rw [← Real.exp_add]; congr 1; ring
    calc 40*exp (-(800*(q:ℝ)))
        ≤ 160*C₀ * exp (-(κ * (q:ℝ)) / 1600) := ha
      _ ≤ ((1/1000:ℝ) * ((10:ℝ)^9*C₀ / κ)) *
            (exp (-(κ * (q:ℝ)) / 3200) * exp (-(κ * (q:ℝ)) / 3200)) := by
          rw [← hexp_split]; gcongr
      _ = (1/1000:ℝ) * (((10:ℝ)^9*C₀ / κ) * exp (-(κ * (q:ℝ)) / 3200)) *
            exp (-(κ * (q:ℝ)) / 3200) := by ring
      _ ≤ (1/1000:ℝ) * 1*exp (-(κ * (q:ℝ)) / 6400) := by gcongr
      _ = (1/1000:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by ring
  have hterm3 : 4*(m₀:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400) ≤
      (1/1000:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
    have ha : 4*(m₀:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400) ≤
        8*C₀ * ((q:ℝ) * exp (-(κ * (q:ℝ)) / 1600)) *
          exp (-(κ * (q:ℝ)) / 800) := by
      calc 4*(m₀:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400)
          ≤ 4*(2*(q:ℝ) * exp (κ * (q:ℝ) / 1600)) * C₀ *
              exp (-(κ * (q:ℝ)) / 400) := by gcongr
        _ = 8*C₀ * ((q:ℝ) * (exp (κ * (q:ℝ) / 1600) *
              exp (-(κ * (q:ℝ)) / 400))) := by ring
        _ = 8*C₀ * ((q:ℝ) * exp (-(κ * (q:ℝ)) / 1600)) *
              exp (-(κ * (q:ℝ)) / 800) := by
            have hrhs : 8*C₀ * ((q:ℝ) * exp (-(κ * (q:ℝ)) / 1600)) *
                exp (-(κ * (q:ℝ)) / 800) =
                8*C₀ * ((q:ℝ) * (exp (-(κ * (q:ℝ)) / 1600) *
                  exp (-(κ * (q:ℝ)) / 800))) := by ring
            rw [hrhs, ← Real.exp_add, ← Real.exp_add]
            congr 3; ring
    have hb : 8*C₀ * ((q:ℝ) * exp (-(κ * (q:ℝ)) / 1600)) ≤
        (1/1000:ℝ) * ((10:ℝ)^9*C₀ / κ) := by
      have h' := mul_le_mul_of_nonneg_left hq_exp_bound (by positivity : (0:ℝ) ≤ 8*C₀)
      have hrew : 8*C₀ * (1600/κ) = 12800*(C₀ / κ) := by ring
      have hrew2 : (1/1000:ℝ) * ((10:ℝ)^9*C₀ / κ) = 1000000*(C₀ / κ) := by ring
      have hCκ : 0 ≤ C₀ / κ := by positivity
      linarith only [h', hrew, hrew2, hCκ]
    have hsplit : exp (-(κ * (q:ℝ)) / 800) ≤
        exp (-(κ * (q:ℝ)) / 3200) * exp (-(κ * (q:ℝ)) / 6400) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hκq_ge])
    calc 4*(m₀:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400)
        ≤ ((1/1000:ℝ) * ((10:ℝ)^9*C₀ / κ)) * exp (-(κ * (q:ℝ)) / 800) :=
          ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
      _ ≤ ((1/1000:ℝ) * ((10:ℝ)^9*C₀ / κ)) *
            (exp (-(κ * (q:ℝ)) / 3200) * exp (-(κ * (q:ℝ)) / 6400)) := by gcongr
      _ = (1/1000:ℝ) * (((10:ℝ)^9*C₀ / κ) * exp (-(κ * (q:ℝ)) / 3200)) *
            exp (-(κ * (q:ℝ)) / 6400) := by ring
      _ ≤ (1/1000:ℝ) * 1*exp (-(κ * (q:ℝ)) / 6400) := by gcongr
      _ = (1/1000:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by ring
  have hb1 : |Lavg ω V E (m₀ * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)| ≤
      (3/1000:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
    linarith only [h1, hterm1, hterm2, hterm3]
  have hb2 : |Lavg ω V E (2*(m₀ * N)) -
      (2*Lavg ω V E (2*N) - Lavg ω V E N)| ≤
      (6/1000:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
    rw [show 2*(m₀ * N) = (2*m₀) * N by ring]
    have hm0pos : (0:ℝ) < (m₀:ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    have h2t1 : 2*C₀ / ((2*m₀:ℕ):ℝ) ≤ 2*C₀ / (m₀:ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hm0pos (by push_cast; linarith only [hm0pos])
    have h2t3 : 4*((2*m₀:ℕ):ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400) =
        2*(4*(m₀:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 400)) := by push_cast; ring
    have he_nn : 0 ≤ exp (-(κ * (q:ℝ)) / 6400) := by positivity
    linarith only [h2, h2t1, h2t3, hterm1, hterm2, hterm3, he_nn]
  have hN1 : 1 ≤ N := by
    have h1' : (1:ℝ) ≤ (N:ℝ) := by
      have : 1 ≤ 200*C₀ * (q:ℝ) / κ^2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1'
  have hδ_nn : 0 ≤ Lavg ω V E N - Lavg ω V E (2*N) :=
    sub_nonneg.mpr (Lavg_two_mul_le ω V E hN1)
  have hdrift : |Lavg ω V E (m₀ * N) - Lavg ω V E N| ≤
      2*(Lavg ω V E N - Lavg ω V E (2*N)) +
        (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
    have hrew : Lavg ω V E (m₀ * N) - Lavg ω V E N =
        (Lavg ω V E (m₀ * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)) -
        2*(Lavg ω V E N - Lavg ω V E (2*N)) := by ring
    rw [hrew]
    have h := abs_sub
      (Lavg ω V E (m₀ * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N))
      (2*(Lavg ω V E N - Lavg ω V E (2*N)))
    rw [abs_of_nonneg
      (show 0 ≤ 2*(Lavg ω V E N - Lavg ω V E (2*N)) by
        linarith only [hδ_nn])] at h
    have he_nn : 0 ≤ exp (-(κ * (q:ℝ)) / 6400) := by positivity
    linarith only [h, hb1, he_nn]
  have hδ_next : Lavg ω V E (m₀ * N) - Lavg ω V E (2*(m₀ * N)) ≤
      (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
    have htri : |Lavg ω V E (m₀ * N) - Lavg ω V E (2*(m₀ * N))| ≤
        |Lavg ω V E (m₀ * N) - (2*Lavg ω V E (2*N) - Lavg ω V E N)| +
        |Lavg ω V E (2*(m₀ * N)) -
          (2*Lavg ω V E (2*N) - Lavg ω V E N)| := by
      have h := abs_sub_le (Lavg ω V E (m₀ * N))
        (2*Lavg ω V E (2*N) - Lavg ω V E N)
        (Lavg ω V E (2*(m₀ * N)))
      rw [abs_sub_comm (2*Lavg ω V E (2*N) - Lavg ω V E N)] at h
      exact h
    have he_nn : 0 ≤ exp (-(κ * (q:ℝ)) / 6400) := by positivity
    linarith only [(le_abs_self _).trans htri, hb1, hb2, he_nn]
  exact ⟨⟨D * N, by dsimp only [m₀]; ring⟩, hm0_ub, hdrift, hδ_next⟩
private def Prop9Next (ω V E B κ:ℝ) (q N:ℕ) : Prop :=
  ∃ (a':ℤ) (q' N':ℕ),
    2*q ≤ q' ∧
    Int.gcd a' q' = 1 ∧
    |ω - (a':ℝ) / q'| < 1/((q':ℝ)^2) ∧
    200*C0bound B V * (q':ℝ) / κ^2 ≤ (N':ℝ) ∧
    (N':ℝ) ≤ exp ((q':ℝ) / 10) ∧
    |Lavg ω V E N' - Lavg ω V E N| ≤
      2*(Lavg ω V E N - Lavg ω V E (2*N)) +
        (1/5:ℝ) * exp (-(κ * (q:ℝ)) / 6400) ∧
    Lavg ω V E N' - Lavg ω V E (2*N') ≤
      (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400)
private theorem prop9_step_case1 {ω V E B:ℝ} (hE : |E| ≤ B)
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {a:ℤ} {q N:ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    (ht : ScaleThresholds B V κ γ q)
    (hN_lo : 200*C0bound B V * (q:ℝ) / κ^2 ≤ (N:ℝ))
    (hN_hi : (N:ℝ) ≤ exp ((q:ℝ) / 10))
    (hLN_lb : (5/8:ℝ) * γ ≤ Lavg ω V E N)
    (hδ_ub : Lavg ω V E N - Lavg ω V E (2*N) ≤ γ / 32)
    {a₁:ℤ} {q₁:ℕ} (hq_le_q₁ : q ≤ q₁) (hq₁_exp : (q₁:ℝ) ≤ exp (10*(q:ℝ)))
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁:ℝ) / q₁| < 1/((q₁:ℝ)^2))
    (hcase1 : exp (q:ℝ) < (q₁:ℝ)) :
    Prop9Next ω V E B κ q N := by
  set C₀ : ℝ := C0bound B V
  set Eq : ℝ := exp (-(κ * (q:ℝ)) / 6400)
  set δ0 : ℝ := Lavg ω V E N - Lavg ω V E (2*N)
  have hC₀_ge : 1/4 ≤ C₀ := C0bound_ge_quarter B V
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hq_ge : 1000 ≤ (q:ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have hN1 : 1 ≤ N := by
    have h1 : (1:ℝ) ≤ (N:ℝ) := by
      have : 1 ≤ 200*C₀ * (q:ℝ) / κ^2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN_lo]
    exact_mod_cast h1
  have herr_q : 600*C₀ * exp (-(κ * (q:ℝ)) / 1600) ≤ γ / 16 := by
    have h1 := step_err_le_scale_err hκ0 hκ1 ht
    linarith only [h1, hEq_γ, hEq_pos]
  have ht₁ : ScaleThresholds B V κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  set D : ℕ := Nat.ceil (exp (κ * (q:ℝ) / 1600))
  have hD_ge_exp : exp (κ * (q:ℝ) / 1600) ≤ (D:ℝ) := Nat.le_ceil _
  have hD_le_exp : (D:ℝ) ≤ 2*exp (κ * (q:ℝ) / 1600) := by
    have h1 : (1:ℝ) ≤ exp (κ * (q:ℝ) / 1600) := Real.one_le_exp (by positivity)
    have h2 : (D:ℝ) ≤ exp (κ * (q:ℝ) / 1600) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hD2 : 2 ≤ D := by
    have hgt : (1:ℝ) < exp (κ * (q:ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
    have h2 : 1 < D := by exact_mod_cast (lt_of_lt_of_le hgt hD_ge_exp)
    omega
  let Rmax : ℕ := Nat.ceil (16000/κ)
  have hRmax_1 : 1 ≤ Rmax := by
    have : (1:ℝ) ≤ 16000/κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
    exact_mod_cast (this.trans (Nat.le_ceil _))
  have hRmax_ub : (Rmax:ℝ) ≤ 20000/κ + 2 := by
    have h1 : (Rmax:ℝ) ≤ 16000/κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 0 ≤ 4000/κ := by positivity
    have h3 : 16000/κ + 4000/κ = 20000/κ := by ring
    linarith only [h1, h2, h3]
  have hreach : 200*C₀ * (q₁:ℝ) / κ^2 ≤ ((D^Rmax * N:ℕ):ℝ) := by
    have hDR : exp (10*(q:ℝ)) ≤ (D:ℝ)^Rmax := by
      have h1 : exp ((Rmax:ℝ) * (κ * (q:ℝ) / 1600)) ≤ (D:ℝ)^Rmax := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) hD_ge_exp Rmax
      have h2 : 10*(q:ℝ) ≤ (Rmax:ℝ) * (κ * (q:ℝ) / 1600) := by
        have hRge : 16000/κ ≤ (Rmax:ℝ) := Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_right hRge (by positivity : 0 ≤ κ * (q:ℝ) / 1600)
        have hcancel : 16000/κ * (κ * (q:ℝ) / 1600) = 10*(q:ℝ) := by
          field_simp [hκ0.ne']; ring
        linarith only [hmul, hcancel]
      exact (Real.exp_le_exp.mpr h2).trans h1
    push_cast
    have h1 : (q₁:ℝ) ≤ (D:ℝ)^Rmax * (q:ℝ) := by
      have hq1 : (1:ℝ) ≤ (q:ℝ) := by linarith only [hq_ge]
      calc (q₁:ℝ) ≤ exp (10*(q:ℝ)) := hq₁_exp
        _ ≤ (D:ℝ)^Rmax := hDR
        _ = (D:ℝ)^Rmax * 1 := (mul_one _).symm
        _ ≤ (D:ℝ)^Rmax * (q:ℝ) := by gcongr
    calc 200*C₀ * (q₁:ℝ) / κ^2
        ≤ (D:ℝ)^Rmax * (200*C₀ * (q:ℝ) / κ^2) := by
          have hrew : (D:ℝ)^Rmax * (200*C₀ * (q:ℝ) / κ^2) =
              200*C₀ * ((D:ℝ)^Rmax * (q:ℝ)) / κ^2 := by ring
          rw [hrew]; gcongr
      _ ≤ (D:ℝ)^Rmax * (N:ℝ) := by gcongr
  obtain ⟨r, hr1, hr_le, hN'_lo, hr_min⟩ := exists_min_pow_ge hD2 hN1 hreach hRmax_1
  have hr_ub : (r:ℝ) ≤ 20000/κ + 2 :=
    (by exact_mod_cast hr_le : (r:ℝ) ≤ (Rmax:ℝ)).trans hRmax_ub
  have hit_err := iterated_err_le_scale_err hκ0 hκ1 ht hr_ub
  have hLN_av : γ / 2 + 2*δ0 +
      1400*(r:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 1600) ≤ Lavg ω V E N := by
    linarith only [hLN_lb, hδ_ub, hit_err, hEq_γ, hEq_pos]
  obtain ⟨hdrift, hδ_next⟩ := avalanche_iterated hE hcop happ hκ0 hκ1 hγ0 ht.hqκ hκ_ub
    herr_q hr1 hN_lo (by linarith only [hδ_ub, hγ0]) hLN_av
  have h2q : 2*q ≤ q₁ := by
    have h1 : 2*(q:ℝ) < (q₁:ℝ) := by
      have hsq : 2*(q:ℝ) ≤ exp (q:ℝ) := by
        have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ (q:ℝ)) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        nlinarith only [h2, hq_ge]
      linarith only [hsq, hcase1]
    have h2 : 2*q < q₁ := by exact_mod_cast h1
    omega
  have hN'_hi : ((D^r * N:ℕ):ℝ) ≤ exp ((q₁:ℝ) / 10) := by
    have hD_small : (D:ℝ) ≤ exp ((q₁:ℝ) / 20) := by
      have h2e : (2:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
      have hq₁_gt_q : 20*(q:ℝ) ≤ (q₁:ℝ) := by
        have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ (q:ℝ)) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        nlinarith only [h2, hq_ge, hcase1]
      calc (D:ℝ) ≤ 2*exp (κ * (q:ℝ) / 1600) := hD_le_exp
        _ ≤ exp 1*exp (κ * (q:ℝ) / 1600) := by gcongr
        _ = exp (1 + κ * (q:ℝ) / 1600) := (Real.exp_add _ _).symm
        _ ≤ exp ((q₁:ℝ) / 20) :=
            Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq_ge, hq₁_gt_q])
    rcases hr_min with rfl | hprev_lt
    · rw [pow_one, Nat.cast_mul]
      have hq_le_q1 : (q:ℝ) / 10 ≤ (q₁:ℝ) / 20 := by
        have h2 : 2*(q:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast h2q
        linarith only [h2]
      calc (D:ℝ) * (N:ℝ) ≤ exp ((q₁:ℝ) / 20) * exp ((q:ℝ) / 10) :=
            mul_le_mul hD_small hN_hi (by positivity) (by positivity)
        _ ≤ exp ((q₁:ℝ) / 20) * exp ((q₁:ℝ) / 20) := by gcongr
        _ = exp ((q₁:ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
    · have hsplit : ((D^r * N:ℕ):ℝ) = (D:ℝ) * ((D^(r - 1) * N:ℕ):ℝ) := by
        have : D^r * N = D * (D^(r - 1) * N) := by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr1]
        rw [this, Nat.cast_mul]
      rw [hsplit]
      calc (D:ℝ) * ((D^(r - 1) * N:ℕ):ℝ)
          ≤ exp ((q₁:ℝ) / 20) * exp ((q₁:ℝ) / 20) :=
            mul_le_mul hD_small (hprev_lt.le.trans ht₁.hq_lin) (by positivity) (by positivity)
        _ = exp ((q₁:ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨a₁, q₁, D^r * N, h2q, hcop₁, happ₁_sq, hN'_lo, hN'_hi, ?_, ?_⟩
  · linarith only [hdrift, hit_err, hEq_pos]
  · have hs := step_err_le_scale_err hκ0 hκ1 ht
    linarith only [hδ_next, hs, hEq_pos]
private theorem prop9_step_case2a {ω V E B:ℝ} (hE : |E| ≤ B)
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {q N:ℕ} (ht : ScaleThresholds B V κ γ q)
    {a₁:ℤ} {q₁ Ntmp:ℕ} (hq_le_q₁ : q ≤ q₁) (hNtmp1 : 1 ≤ Ntmp)
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁:ℝ) / q₁| < 1/((q₁:ℝ)^2))
    (hNtmp_lo : 200*C0bound B V * (q₁:ℝ) / κ^2 ≤ (Ntmp:ℝ))
    (hLtmp_lb : (11/20:ℝ) * γ ≤ Lavg ω V E Ntmp)
    (hδ_tmp_Eq : Lavg ω V E Ntmp - Lavg ω V E (2*Ntmp) ≤
      (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400))
    (hdrift_tmp : |Lavg ω V E Ntmp - Lavg ω V E N| ≤
      2*(Lavg ω V E N - Lavg ω V E (2*N)) +
        (1/30:ℝ) * exp (-(κ * (q:ℝ)) / 6400))
    (hδ_zero : |ω - (a₁:ℝ) / (q₁:ℝ)| = 0) :
    |lyapunovExponent ω V E - Lavg ω V E N| ≤
      2*(Lavg ω V E N - Lavg ω V E (2*N)) +
        (1/5:ℝ) * exp (-(κ * (q:ℝ)) / 6400) := by
  set C₀ : ℝ := C0bound B V
  set Eq : ℝ := exp (-(κ * (q:ℝ)) / 6400)
  have hC₀_ge : 1/4 ≤ C₀ := C0bound_ge_quarter B V
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hq_ge : 1000 ≤ (q:ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hq₁_ge : 1000 ≤ (q₁:ℝ) := by
    have hqq1 : (q:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast hq_le_q₁
    linarith only [hqq1, hq_ge]
  have hq₁_1 : 1 ≤ q₁ := by
    have h1 : (1:ℝ) ≤ (q₁:ℝ) := by linarith only [hq₁_ge]
    exact_mod_cast h1
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have ht₁ : ScaleThresholds B V κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  have hEq₁_le_Eq : exp (-(κ * (q₁:ℝ)) / 6400) ≤ Eq :=
    Real.exp_le_exp.mpr (by
      have : (q:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast hq_le_q₁
      nlinarith only [hκ0, this])
  obtain ⟨hdvd, _, hdiv_drift, hdiv_δ⟩ := avalanche_div_jump hE hcop₁ happ₁_sq
    hκ0 hκ1 hγ0 hκ_ub ht₁ hNtmp_lo (by linarith only [hLtmp_lb, hγ0])
    (by linarith only [hδ_tmp_Eq, hEq_γ, hEq_pos])
  set m₀ : ℕ := q₁ * Nat.ceil (exp (κ * (q₁:ℝ) / 1600))
  set Ndiv : ℕ := m₀ * Ntmp
  have hD1_pos : 1 ≤ Nat.ceil (exp (κ * (q₁:ℝ) / 1600)) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  have hm₀_pos : 1 ≤ m₀ := Nat.mul_pos hq₁_1 hD1_pos
  have hNdiv_1 : 1 ≤ Ndiv := Nat.mul_pos hm₀_pos hNtmp1
  have hNdiv_pos : (0:ℝ) < (Ndiv:ℝ) := by exact_mod_cast (by omega : 0 < Ndiv)
  have hNdiv_lo : 200*C₀ * (q₁:ℝ) / κ^2 ≤ (Ndiv:ℝ) :=
    hNtmp_lo.trans (by exact_mod_cast Nat.le_mul_of_pos_left Ntmp hm₀_pos)
  have hLdiv_lb : γ / 2 ≤ Lavg ω V E Ndiv := by
    have habs := (abs_le.mp hdiv_drift).1
    linarith only [hLtmp_lb, hδ_tmp_Eq, hEq₁_le_Eq, hEq_γ, hEq_pos, habs, hγ0]
  have hδdiv_ub : Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv) ≤ γ / 16 := by
    linarith only [hdiv_δ, hEq₁_le_Eq, hEq_γ, hEq_pos]
  set η : ℝ := exp (-(κ * (q₁:ℝ)) / 400) / (50*(Ndiv:ℝ))
  have hη_pos : 0 < η := by positivity
  have hlim_bound : ∀ m:ℕ, 2 ≤ m →
      |Lavg ω V E (m * Ndiv) - Lavg ω V E Ndiv| ≤
        2*C₀ / (m:ℝ) +
          (2*(Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv)) +
            40*exp (-(800*(q₁:ℝ))) +
            6*C₀ * exp (-(κ * (q₁:ℝ)) / 400)) := by
    intro m hm
    have hη_ge : (m:ℝ) * (Ndiv:ℝ) * |ω - (a₁:ℝ) / (q₁:ℝ)| ≤ η := by
      rw [hδ_zero, mul_zero]; exact hη_pos.le
    have hj := avalanche_liouville_jump hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ hκ_ub
      hm hdvd hNdiv_lo hLdiv_lb hδdiv_ub hη_pos hη_ge
    have h50 : 50*(Ndiv:ℝ) * η = exp (-(κ * (q₁:ℝ)) / 400) := by
      dsimp only [η]; field_simp [hNdiv_pos.ne']
    rw [h50] at hj
    have hδd_nn : 0 ≤ Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv) :=
      sub_nonneg.mpr (Lavg_two_mul_le ω V E hNdiv_1)
    have hrew : Lavg ω V E (m * Ndiv) - Lavg ω V E Ndiv =
        (Lavg ω V E (m * Ndiv) -
          (2*Lavg ω V E (2*Ndiv) - Lavg ω V E Ndiv)) -
        2*(Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv)) := by ring
    rw [hrew]
    have htri := abs_sub
      (Lavg ω V E (m * Ndiv) -
        (2*Lavg ω V E (2*Ndiv) - Lavg ω V E Ndiv))
      (2*(Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv)))
    rw [abs_of_nonneg
      (show 0 ≤ 2*(Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv)) by
        linarith only [hδd_nn])] at htri
    linarith only [htri, hj]
  set B_lim : ℝ :=
    2*(Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv)) +
      40*exp (-(800*(q₁:ℝ))) +
      6*C₀ * exp (-(κ * (q₁:ℝ)) / 400)
  have hL_vs_div : |lyapunovExponent ω V E - Lavg ω V E Ndiv| ≤ B_lim := by
    have htend1 : Tendsto (fun m : ℕ => |Lavg ω V E (m * Ndiv) - Lavg ω V E Ndiv|)
        atTop (𝓝 |lyapunovExponent ω V E - Lavg ω V E Ndiv|) := by
      have hsub : Tendsto (fun m : ℕ => m * Ndiv) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm =>
          hm.trans (Nat.le_mul_of_pos_right m hNdiv_1)⟩
      exact (((tendsto_lyapunovSum_div ω V E).comp hsub).sub_const _).abs
    have htend2 : Tendsto (fun m : ℕ => 2*C₀ / (m:ℝ) + B_lim) atTop (𝓝 (0 + B_lim)) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
    rw [zero_add] at htend2
    exact le_of_tendsto_of_tendsto htend1 htend2
      (Filter.eventually_atTop.mpr ⟨2, fun m hm => hlim_bound m hm⟩)
  have h40_le : 40*exp (-(800*(q₁:ℝ))) +
      6*C₀ * exp (-(κ * (q₁:ℝ)) / 400) ≤ (1/100:ℝ) * Eq := by
    have hstep := step_err_le_scale_err hκ0 hκ1 ht₁
    have he1 : exp (-(800*(q₁:ℝ))) ≤ exp (-(κ * (q₁:ℝ)) / 1600) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
    have he2 : exp (-(κ * (q₁:ℝ)) / 400) ≤ exp (-(κ * (q₁:ℝ)) / 1600) :=
      Real.exp_le_exp.mpr (by nlinarith only [hκ0, hq₁_ge])
    have h40 : (40:ℝ) ≤ 160*C₀ := by linarith only [hC₀_ge]
    have h1 : 40*exp (-(800*(q₁:ℝ))) ≤
        160*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) :=
      mul_le_mul h40 he1 (by positivity) (by positivity)
    have h2 : 6*C₀ * exp (-(κ * (q₁:ℝ)) / 400) ≤
        6*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) := by gcongr
    have hnn : 0 ≤ C₀ * exp (-(κ * (q₁:ℝ)) / 1600) := by positivity
    linarith only [h1, h2, hstep, hEq₁_le_Eq, hnn]
  have htri1 : |lyapunovExponent ω V E - Lavg ω V E N| ≤
      |lyapunovExponent ω V E - Lavg ω V E Ndiv| +
      |Lavg ω V E Ndiv - Lavg ω V E Ntmp| +
      |Lavg ω V E Ntmp - Lavg ω V E N| := by
    have ha := abs_sub_le (lyapunovExponent ω V E) (Lavg ω V E Ndiv)
      (Lavg ω V E N)
    have hb := abs_sub_le (Lavg ω V E Ndiv) (Lavg ω V E Ntmp)
      (Lavg ω V E N)
    linarith only [ha, hb]
  linarith only [htri1, hL_vs_div, h40_le, hdiv_δ, hdiv_drift, hδ_tmp_Eq, hdrift_tmp,
    hEq₁_le_Eq, hEq_pos]
private theorem prop9_step_case2b1 {ω V E B:ℝ} (hE : |E| ≤ B)
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {q N:ℕ} (ht : ScaleThresholds B V κ γ q)
    {a₁:ℤ} {q₁ Ntmp:ℕ} (hq_le_q₁ : q ≤ q₁) (hNtmp1 : 1 ≤ Ntmp)
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁:ℝ) / q₁| < 1/((q₁:ℝ)^2))
    (hNtmp_lo : 200*C0bound B V * (q₁:ℝ) / κ^2 ≤ (Ntmp:ℝ))
    (hNtmp_hi : (Ntmp:ℝ) ≤ exp ((q₁:ℝ) / 9))
    (hLtmp_lb : (11/20:ℝ) * γ ≤ Lavg ω V E Ntmp)
    (hδ_tmp_Eq : Lavg ω V E Ntmp - Lavg ω V E (2*Ntmp) ≤
      (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400))
    (hdrift_tmp : |Lavg ω V E Ntmp - Lavg ω V E N| ≤
      2*(Lavg ω V E N - Lavg ω V E (2*N)) +
        (1/30:ℝ) * exp (-(κ * (q:ℝ)) / 6400))
    {a':ℤ} {q':ℕ} (hcop' : Int.gcd a' q' = 1)
    (happ'_sq : |ω - (a':ℝ) / q'| < 1/((q':ℝ)^2))
    (hq'_ub : (q':ℝ) ≤ 3 / |ω - (a₁:ℝ) / (q₁:ℝ)|)
    (h10q₁_le_q' : 20*(q₁:ℝ) ≤ (q':ℝ))
    (hδ_pos : 0 < |ω - (a₁:ℝ) / (q₁:ℝ)|)
    (hδ_mod : 1 / |ω - (a₁:ℝ) / (q₁:ℝ)| ≤ exp (3*(q₁:ℝ))) :
    Prop9Next ω V E B κ q N := by
  set C₀ : ℝ := C0bound B V
  set Eq : ℝ := exp (-(κ * (q:ℝ)) / 6400)
  set δ : ℝ := |ω - (a₁:ℝ) / (q₁:ℝ)|
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have ht₁ : ScaleThresholds B V κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  have hκq₁_ge : 1000 ≤ κ * (q₁:ℝ) := by nlinarith only [hκ0, hκ1, ht₁.hqκ]
  have hq₁_ge : 1000 ≤ (q₁:ℝ) := by nlinarith only [hκ0, hκ1, hκq₁_ge]
  have hq₁_le_q' : q₁ ≤ q' :=
    (Nat.cast_le (α := ℝ)).mp (by linarith only [h10q₁_le_q', hq₁_ge])
  have h2q_le_q' : 2*q ≤ q' := by
    have h1 : (q:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast hq_le_q₁
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith only [h1, h10q₁_le_q', hq₁_ge])
  have ht' : ScaleThresholds B V κ γ q' := ht₁.mono hκ0 hκ1 hq₁_le_q'
  have hEq₁_le_Eq : exp (-(κ * (q₁:ℝ)) / 6400) ≤ Eq :=
    Real.exp_le_exp.mpr (by
      have : (q:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast hq_le_q₁
      nlinarith only [hκ0, this])
  have herr_q₁ : 600*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) ≤ γ / 16 := by
    have h1 := step_err_le_scale_err hκ0 hκ1 ht₁
    linarith only [h1, hEq₁_le_Eq, hEq_γ, hEq_pos]
  set D₁ : ℕ := Nat.ceil (exp (κ * (q₁:ℝ) / 1600))
  have hD₁_ge : exp (κ * (q₁:ℝ) / 1600) ≤ (D₁:ℝ) := Nat.le_ceil _
  have hD₁_le : (D₁:ℝ) ≤ 2*exp (κ * (q₁:ℝ) / 1600) := by
    have h1 : (1:ℝ) ≤ exp (κ * (q₁:ℝ) / 1600) := Real.one_le_exp (by positivity)
    have h2 : (D₁:ℝ) ≤ exp (κ * (q₁:ℝ) / 1600) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [h1, h2]
  have hD₁2 : 2 ≤ D₁ := by
    have hgt : (1:ℝ) < exp (κ * (q₁:ℝ) / 1600) :=
      Real.one_lt_exp_iff.mpr (by linarith only [hκq₁_ge])
    have h2 : 1 < D₁ := by exact_mod_cast (lt_of_lt_of_le hgt hD₁_ge)
    omega
  have hD₁_small_q' : (D₁:ℝ) ≤ exp ((q':ℝ) / 20) := by
    have h2e : (2:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
    calc (D₁:ℝ) ≤ 2*exp (κ * (q₁:ℝ) / 1600) := hD₁_le
      _ ≤ exp 1*exp (κ * (q₁:ℝ) / 1600) := by gcongr
      _ = exp (1 + κ * (q₁:ℝ) / 1600) := (Real.exp_add _ _).symm
      _ ≤ exp ((q':ℝ) / 20) :=
          Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge, h10q₁_le_q'])
  let R₁ : ℕ := Nat.ceil (6400/κ)
  have hR₁_1 : 1 ≤ R₁ := by
    have : (1:ℝ) ≤ 6400/κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
    exact_mod_cast (this.trans (Nat.le_ceil _))
  have hR₁_ub : (R₁:ℝ) ≤ 20000/κ + 2 := by
    have h1 : (R₁:ℝ) ≤ 6400/κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 0 ≤ 13600/κ := by positivity
    have h3 : 6400/κ + 13600/κ = 20000/κ := by ring
    linarith only [h1, h2, h3]
  have hreach₁ : 200*C₀ * (q':ℝ) / κ^2 ≤ ((D₁^R₁ * Ntmp:ℕ):ℝ) := by
    have hDR : exp (4*(q₁:ℝ)) ≤ (D₁:ℝ)^R₁ := by
      have h1 : exp ((R₁:ℝ) * (κ * (q₁:ℝ) / 1600)) ≤ (D₁:ℝ)^R₁ := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) hD₁_ge R₁
      have h2 : 4*(q₁:ℝ) ≤ (R₁:ℝ) * (κ * (q₁:ℝ) / 1600) := by
        have hRge : 6400/κ ≤ (R₁:ℝ) := Nat.le_ceil _
        have hmul := mul_le_mul_of_nonneg_right hRge (by positivity : 0 ≤ κ * (q₁:ℝ) / 1600)
        have hcancel : 6400/κ * (κ * (q₁:ℝ) / 1600) = 4*(q₁:ℝ) := by
          field_simp [hκ0.ne']; ring
        linarith only [hmul, hcancel]
      exact (Real.exp_le_exp.mpr h2).trans h1
    have hq'_exp4 : (q':ℝ) ≤ exp (4*(q₁:ℝ)) := by
      have h3 : (3:ℝ) ≤ exp (q₁:ℝ) := by
        have := Real.add_one_le_exp (q₁:ℝ); linarith only [this, hq₁_ge]
      calc (q':ℝ) ≤ 3/δ := hq'_ub
        _ = 3*(1/δ) := by ring
        _ ≤ exp (q₁:ℝ) * exp (3*(q₁:ℝ)) := by gcongr
        _ = exp (4*(q₁:ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    push_cast
    have h1 : (q':ℝ) ≤ (D₁:ℝ)^R₁ * (q₁:ℝ) := by
      have hq1 : (1:ℝ) ≤ (q₁:ℝ) := by linarith only [hq₁_ge]
      calc (q':ℝ) ≤ exp (4*(q₁:ℝ)) := hq'_exp4
        _ ≤ (D₁:ℝ)^R₁ := hDR
        _ = (D₁:ℝ)^R₁ * 1 := (mul_one _).symm
        _ ≤ (D₁:ℝ)^R₁ * (q₁:ℝ) := by gcongr
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B V)
    calc 200*C₀ * (q':ℝ) / κ^2
        ≤ (D₁:ℝ)^R₁ * (200*C₀ * (q₁:ℝ) / κ^2) := by
          have hrew : (D₁:ℝ)^R₁ * (200*C₀ * (q₁:ℝ) / κ^2) =
              200*C₀ * ((D₁:ℝ)^R₁ * (q₁:ℝ)) / κ^2 := by ring
          rw [hrew]; gcongr
      _ ≤ (D₁:ℝ)^R₁ * (Ntmp:ℝ) := by gcongr
  obtain ⟨r₁, hr₁1, hr₁_le, hN'_lo, hr₁_min⟩ := exists_min_pow_ge hD₁2 hNtmp1 hreach₁ hR₁_1
  have hr₁_ub : (r₁:ℝ) ≤ 20000/κ + 2 :=
    (by exact_mod_cast hr₁_le : (r₁:ℝ) ≤ (R₁:ℝ)).trans hR₁_ub
  have hit₁ := iterated_err_le_scale_err hκ0 hκ1 ht₁ hr₁_ub
  have hLN_av₁ : γ / 2 + 2*(Lavg ω V E Ntmp - Lavg ω V E (2*Ntmp)) +
      1400*(r₁:ℝ) * C₀ * exp (-(κ * (q₁:ℝ)) / 1600) ≤ Lavg ω V E Ntmp := by
    linarith only [hLtmp_lb, hδ_tmp_Eq, hit₁, hEq₁_le_Eq, hEq_γ, hEq_pos, hγ0]
  obtain ⟨hdrift₁, hδ_next₁⟩ := avalanche_iterated hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ hκ_ub
    herr_q₁ hr₁1 hNtmp_lo (by linarith only [hδ_tmp_Eq, hEq_γ, hEq_pos]) hLN_av₁
  have hN'_hi : ((D₁^r₁ * Ntmp:ℕ):ℝ) ≤ exp ((q':ℝ) / 10) := by
    rcases hr₁_min with rfl | hprev_lt
    · rw [pow_one, Nat.cast_mul]
      calc (D₁:ℝ) * (Ntmp:ℝ)
          ≤ exp ((q':ℝ) / 20) * exp ((q₁:ℝ) / 9) :=
            mul_le_mul hD₁_small_q' hNtmp_hi (by positivity) (by positivity)
        _ ≤ exp ((q':ℝ) / 20) * exp ((q':ℝ) / 20) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith only [h10q₁_le_q'])) (by positivity)
        _ = exp ((q':ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
    · have hsplit : ((D₁^r₁ * Ntmp:ℕ):ℝ) =
          (D₁:ℝ) * ((D₁^(r₁ - 1) * Ntmp:ℕ):ℝ) := by
        have : D₁^r₁ * Ntmp = D₁ * (D₁^(r₁ - 1) * Ntmp) := by
          calc D₁^r₁ * Ntmp = D₁^(r₁ - 1 + 1) * Ntmp := by rw [Nat.sub_add_cancel hr₁1]
            _ = D₁ * (D₁^(r₁ - 1) * Ntmp) := by rw [pow_succ']; ring
        rw [this, Nat.cast_mul]
      rw [hsplit]
      calc (D₁:ℝ) * ((D₁^(r₁ - 1) * Ntmp:ℕ):ℝ)
          ≤ exp ((q':ℝ) / 20) * exp ((q':ℝ) / 20) :=
            mul_le_mul hD₁_small_q' (hprev_lt.le.trans ht'.hq_lin)
              (by positivity) (by positivity)
        _ = exp ((q':ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
  have htri := abs_sub_le (Lavg ω V E (D₁^r₁ * Ntmp))
    (Lavg ω V E Ntmp) (Lavg ω V E N)
  have hstep₁ := step_err_le_scale_err hκ0 hκ1 ht₁
  refine ⟨a', q', D₁^r₁ * Ntmp, h2q_le_q', hcop', happ'_sq, hN'_lo, hN'_hi, ?_, ?_⟩
  · linarith only [htri, hdrift₁, hit₁, hδ_tmp_Eq, hdrift_tmp, hEq₁_le_Eq, hEq_pos]
  · linarith only [hδ_next₁, hstep₁, hEq₁_le_Eq, hEq_pos]
private theorem prop9_step_case2b2_liouville {ω V E B:ℝ} (hE : |E| ≤ B)
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {q:ℕ} (ht : ScaleThresholds B V κ γ q)
    {a₁:ℤ} {q₁ Ntmp q':ℕ} (hq_le_q₁ : q ≤ q₁) (hNtmp1 : 1 ≤ Ntmp)
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁:ℝ) / q₁| < 1/((q₁:ℝ)^2))
    (hNtmp_lo : 200*C0bound B V * (q₁:ℝ) / κ^2 ≤ (Ntmp:ℝ))
    (hNtmp_hi : (Ntmp:ℝ) ≤ exp ((q₁:ℝ) / 9))
    (hLtmp_lb : (11/20:ℝ) * γ ≤ Lavg ω V E Ntmp)
    (hδ_tmp_Eq : Lavg ω V E Ntmp - Lavg ω V E (2*Ntmp) ≤
      (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400))
    (hq'_lb : 2/(3*(q₁:ℝ) * |ω - (a₁:ℝ) / (q₁:ℝ)|) ≤ (q':ℝ))
    (h10q₁_le_q' : 20*(q₁:ℝ) ≤ (q':ℝ))
    (hδ_pos : 0 < |ω - (a₁:ℝ) / (q₁:ℝ)|)
    (hδ_mod : exp (3*(q₁:ℝ)) < 1 / |ω - (a₁:ℝ) / (q₁:ℝ)|) :
    ∃ (Ndiv N'':ℕ),
      1 ≤ Ndiv ∧
      1 ≤ N'' ∧
      200*C0bound B V * (q₁:ℝ) / κ^2 ≤ (N'':ℝ) ∧
      (N'':ℝ) ≤ exp ((q':ℝ) / 10) ∧
      (Ndiv:ℝ) ≤ exp ((q₁:ℝ) / 4) ∧
      exp (-(κ * (q₁:ℝ)) / 800) /
        (200*C0bound B V * (Ndiv:ℝ) * |ω - (a₁:ℝ) / (q₁:ℝ)|) ≤ (N'':ℝ) ∧
      (51/100:ℝ) * γ ≤ Lavg ω V E N'' ∧
      |Lavg ω V E N'' - Lavg ω V E Ntmp| ≤
        (6/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400) ∧
      Lavg ω V E N'' - Lavg ω V E (2*N'') ≤
        (1/100:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) := by
  set C₀ : ℝ := C0bound B V
  set Eq : ℝ := exp (-(κ * (q:ℝ)) / 6400)
  set δ : ℝ := |ω - (a₁:ℝ) / (q₁:ℝ)|
  have hC₀_ge : 1/4 ≤ C₀ := C0bound_ge_quarter B V
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have ht₁ : ScaleThresholds B V κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  have hκq₁_ge : 1000 ≤ κ * (q₁:ℝ) := by nlinarith only [hκ0, hκ1, ht₁.hqκ]
  have hq₁_ge : 1000 ≤ (q₁:ℝ) := by nlinarith only [hκ0, hκ1, hκq₁_ge]
  have hq₁_pos : (0:ℝ) < (q₁:ℝ) := by linarith only [hq₁_ge]
  have hq₁_1 : 1 ≤ q₁ := by
    have h1 : (1:ℝ) ≤ (q₁:ℝ) := by linarith only [hq₁_ge]
    exact_mod_cast h1
  have hq'_pos : (0:ℝ) < (q':ℝ) := by linarith only [h10q₁_le_q', hq₁_pos]
  have hEq₁_le_Eq : exp (-(κ * (q₁:ℝ)) / 6400) ≤ Eq :=
    Real.exp_le_exp.mpr (by
      have : (q:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast hq_le_q₁
      nlinarith only [hκ0, this])
  set D₁ : ℕ := Nat.ceil (exp (κ * (q₁:ℝ) / 1600))
  have hD₁_pos : 1 ≤ D₁ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'
  obtain ⟨hdvd, hm₀_ub, hdiv_drift, hdiv_δ⟩ := avalanche_div_jump hE hcop₁ happ₁_sq
    hκ0 hκ1 hγ0 hκ_ub ht₁ hNtmp_lo (by linarith only [hLtmp_lb, hγ0])
    (by linarith only [hδ_tmp_Eq, hEq_γ, hEq_pos])
  set m₀ : ℕ := q₁ * D₁
  set Ndiv : ℕ := m₀ * Ntmp
  have hm₀_pos : 1 ≤ m₀ := Nat.mul_pos hq₁_1 hD₁_pos
  have hNdiv1 : 1 ≤ Ndiv := Nat.mul_pos hm₀_pos hNtmp1
  have hNdiv_pos : (0:ℝ) < (Ndiv:ℝ) := by exact_mod_cast (by omega : 0 < Ndiv)
  have hNdiv_lo : 200*C₀ * (q₁:ℝ) / κ^2 ≤ (Ndiv:ℝ) :=
    hNtmp_lo.trans (by exact_mod_cast Nat.le_mul_of_pos_left Ntmp hm₀_pos)
  have hLdiv_lb : (13/25:ℝ) * γ ≤ Lavg ω V E Ndiv := by
    have habs := (abs_le.mp hdiv_drift).1
    linarith only [hLtmp_lb, hδ_tmp_Eq, hEq₁_le_Eq, hEq_γ, hEq_pos, habs, hγ0]
  have hδdiv_ub : Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv) ≤ γ / 16 := by
    linarith only [hdiv_δ, hEq₁_le_Eq, hEq_γ, hEq_pos]
  have hNdiv_hi : (Ndiv:ℝ) ≤ exp ((q₁:ℝ) / 4) := by
    have h2q_exp : 2*(q₁:ℝ) ≤ exp ((q₁:ℝ) / 10) := by
      have h2 := Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ (q₁:ℝ) / 10) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      nlinarith only [h2, hq₁_ge]
    calc (Ndiv:ℝ) = (m₀:ℝ) * (Ntmp:ℝ) := by dsimp only [Ndiv]; push_cast; rfl
      _ ≤ (2*(q₁:ℝ) * exp (κ * (q₁:ℝ) / 1600)) * exp ((q₁:ℝ) / 9) :=
          mul_le_mul hm₀_ub hNtmp_hi (by positivity) (by positivity)
      _ ≤ (exp ((q₁:ℝ) / 10) * exp (κ * (q₁:ℝ) / 1600)) *
            exp ((q₁:ℝ) / 9) := by gcongr
      _ = exp ((q₁:ℝ) / 10 + κ * (q₁:ℝ) / 1600 + (q₁:ℝ) / 9) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ exp ((q₁:ℝ) / 4) :=
          Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
  set Mreal : ℝ := exp (-(κ * (q₁:ℝ)) / 800) / (100*C₀ * (Ndiv:ℝ)^2*δ)
  have hMreal_ge : exp (2*(q₁:ℝ)) ≤ Mreal := by
    have hC100 : 100*C₀ ≤ exp (κ * (q₁:ℝ) / 3200) := by
      have h1 : 100*C₀ ≤ (10:ℝ)^9*C₀ / κ := by
        have h1κ : C₀ ≤ C₀ / κ := by rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
        have hrew : (10:ℝ)^9*C₀ / κ = 10^9*(C₀ / κ) := by ring
        linarith only [h1κ, hC₀_pos, hrew]
      exact h1.trans ht₁.hq_exp
    have hden : 100*C₀ * (Ndiv:ℝ)^2 ≤ exp ((3/4:ℝ) * (q₁:ℝ)) := by
      have hsq : (Ndiv:ℝ)^2 ≤ exp ((q₁:ℝ) / 2) := by
        calc (Ndiv:ℝ)^2 ≤ (exp ((q₁:ℝ) / 4))^2 :=
              pow_le_pow_left₀ (by positivity) hNdiv_hi 2
          _ = exp ((q₁:ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      calc 100*C₀ * (Ndiv:ℝ)^2
          ≤ exp (κ * (q₁:ℝ) / 3200) * exp ((q₁:ℝ) / 2) :=
            mul_le_mul hC100 hsq (by positivity) (by positivity)
        _ = exp (κ * (q₁:ℝ) / 3200 + (q₁:ℝ) / 2) := (Real.exp_add _ _).symm
        _ ≤ exp ((3/4:ℝ) * (q₁:ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
    dsimp only [Mreal]
    rw [le_div_iff₀ (by positivity)]
    have hδ_lt : δ < exp (-(3*(q₁:ℝ))) := by
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
      have h1 := (lt_div_iff₀ hδ_pos).mp hδ_mod
      linarith only [h1]
    calc exp (2*(q₁:ℝ)) * (100*C₀ * (Ndiv:ℝ)^2*δ)
        = exp (2*(q₁:ℝ)) * (100*C₀ * (Ndiv:ℝ)^2) * δ := by ring
      _ ≤ exp (2*(q₁:ℝ)) * exp ((3/4:ℝ) * (q₁:ℝ)) *
            exp (-(3*(q₁:ℝ))) := by gcongr
      _ = exp (-(1/4:ℝ) * (q₁:ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ exp (-(κ * (q₁:ℝ)) / 800) :=
          Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
  let m : ℕ := Nat.floor Mreal
  have hMreal_pos : 0 ≤ Mreal := (Real.exp_pos _).le.trans hMreal_ge
  have hm_le : (m:ℝ) ≤ Mreal := Nat.floor_le hMreal_pos
  have hm_ge_half : Mreal / 2 ≤ (m:ℝ) := by
    have hexp2 : (2:ℝ) ≤ exp (2*(q₁:ℝ)) := by
      have h1 := Real.add_one_le_exp (2*(q₁:ℝ)); linarith only [h1, hq₁_ge]
    have hM2 : (2:ℝ) ≤ Mreal := hexp2.trans hMreal_ge
    have hfl : Mreal - 1 < (m:ℝ) := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one Mreal)
    have hhalf : Mreal / 2 ≤ Mreal - 1 := by linarith only [hM2]
    exact hhalf.trans hfl.le
  have hm_ge_exp : exp (2*(q₁:ℝ)) / 2 ≤ (m:ℝ) :=
    (div_le_div_of_nonneg_right hMreal_ge (by norm_num)).trans hm_ge_half
  have hm2 : 2 ≤ m := by
    have h1 : (2:ℝ) ≤ exp (2*(q₁:ℝ)) / 2 := by
      have h2 := Real.add_one_le_exp (2*(q₁:ℝ)); linarith only [h2, hq₁_ge]
    exact_mod_cast (h1.trans hm_ge_exp)
  have hm_pos : (0:ℝ) < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  set η : ℝ := (m:ℝ) * (Ndiv:ℝ) * δ
  have hη_pos : 0 < η := by positivity
  have hj1 := avalanche_liouville_jump hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ hκ_ub
    hm2 hdvd hNdiv_lo (by linarith only [hLdiv_lb, hγ0]) hδdiv_ub hη_pos le_rfl
  have hj2 := avalanche_liouville_jump hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ hκ_ub
    (by omega : 2 ≤ 2*m) hdvd hNdiv_lo (by linarith only [hLdiv_lb, hγ0]) hδdiv_ub
    (by positivity : 0 < 2*η) (by dsimp only [η]; push_cast; linarith only [hη_pos])
  have hη_bound : 2*C₀ * (50*(Ndiv:ℝ) * η) ≤ exp (-(κ * (q₁:ℝ)) / 800) := by
    have h1 := (le_div_iff₀
      (by positivity : (0:ℝ) < 100*C₀ * (Ndiv:ℝ)^2*δ)).mp hm_le
    have hrew : 2*C₀ * (50*(Ndiv:ℝ) * η) =
        (m:ℝ) * (100*C₀ * (Ndiv:ℝ)^2*δ) := by dsimp only [η]; ring
    linarith only [h1, hrew]
  have hEq1_small : exp (-(κ * (q₁:ℝ)) / 800) ≤
      (1/1000:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) := by
    have h1 : (1000:ℝ) ≤ exp (7*(κ * (q₁:ℝ)) / 6400) := by
      have hbig : (1000:ℝ) ≤ (10:ℝ)^9*C₀ / κ := by
        have h1κ : C₀ ≤ C₀ / κ := by rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
        have hrew : (10:ℝ)^9*C₀ / κ = 10^9*(C₀ / κ) := by ring
        linarith only [h1κ, hC₀_ge, hrew]
      have hle : exp (κ * (q₁:ℝ) / 3200) ≤ exp (7*(κ * (q₁:ℝ)) / 6400) :=
        Real.exp_le_exp.mpr (by linarith only [hκq₁_ge])
      exact hbig.trans (ht₁.hq_exp.trans hle)
    rw [show (1/1000:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) =
      exp (-(κ * (q₁:ℝ)) / 6400) / 1000 by ring, le_div_iff₀ (by norm_num)]
    calc exp (-(κ * (q₁:ℝ)) / 800) * 1000
        ≤ exp (-(κ * (q₁:ℝ)) / 800) * exp (7*(κ * (q₁:ℝ)) / 6400) := by gcongr
      _ = exp (-(κ * (q₁:ℝ)) / 6400) := by rw [← Real.exp_add]; congr 1; ring
  have hj_err1 : 2*C₀ / (m:ℝ) + 40*exp (-(800*(q₁:ℝ))) +
      2*C₀ * (2*exp (-(κ * (q₁:ℝ)) / 400) + 50*(Ndiv:ℝ) * η) ≤
      (4/1000:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) := by
    have ht1 : 2*C₀ / (m:ℝ) ≤ (1/1000:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) := by
      have hm_big : exp (κ * (q₁:ℝ) / 1600) ≤ (m:ℝ) := by
        have h2e : (2:ℝ) ≤ exp (q₁:ℝ) := by
          have := Real.add_one_le_exp (q₁:ℝ); linarith only [this, hq₁_ge]
        have h1 : 2*exp (κ * (q₁:ℝ) / 1600) ≤ exp (2*(q₁:ℝ)) := by
          calc 2*exp (κ * (q₁:ℝ) / 1600)
              ≤ exp (q₁:ℝ) * exp (κ * (q₁:ℝ) / 1600) := by gcongr
            _ = exp ((q₁:ℝ) + κ * (q₁:ℝ) / 1600) := (Real.exp_add _ _).symm
            _ ≤ exp (2*(q₁:ℝ)) :=
                Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
        linarith only [h1, hm_ge_exp]
      have ha : 2*C₀ / (m:ℝ) ≤ 2*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) := by
        rw [div_le_iff₀ hm_pos]
        calc 2*C₀ = 2*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) *
                exp (κ * (q₁:ℝ) / 1600) := by
              rw [mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ 2*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) * (m:ℝ) := by gcongr
      have hb := step_err_le_scale_err hκ0 hκ1 ht₁
      have hnn : 0 ≤ C₀ * exp (-(κ * (q₁:ℝ)) / 1600) := by positivity
      linarith only [ha, hb, hnn]
    have ht2 : 40*exp (-(800*(q₁:ℝ))) +
        4*C₀ * exp (-(κ * (q₁:ℝ)) / 400) ≤
        (2/1000:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) := by
      have he1 : exp (-(800*(q₁:ℝ))) ≤ exp (-(κ * (q₁:ℝ)) / 1600) :=
        Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
      have he2 : exp (-(κ * (q₁:ℝ)) / 400) ≤ exp (-(κ * (q₁:ℝ)) / 1600) :=
        Real.exp_le_exp.mpr (by nlinarith only [hκ0, hq₁_ge])
      have h40 : (40:ℝ) ≤ 160*C₀ := by linarith only [hC₀_ge]
      have ha : 40*exp (-(800*(q₁:ℝ))) +
          4*C₀ * exp (-(κ * (q₁:ℝ)) / 400) ≤
          164*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) := by
        have h1 := mul_le_mul h40 he1 (by positivity) (by positivity)
        have h2 : 4*C₀ * exp (-(κ * (q₁:ℝ)) / 400) ≤
            4*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) := by gcongr
        linarith only [h1, h2]
      have h1κ : C₀ ≤ C₀ / κ := by rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hC₀_pos]
      have hkill : ((10:ℝ)^9*C₀ / κ) * exp (-(κ * (q₁:ℝ)) / 3200) ≤ 1 := by
        have h' := mul_le_mul_of_nonneg_right ht₁.hq_exp
          (Real.exp_pos (-(κ * (q₁:ℝ)) / 3200)).le
        rw [← Real.exp_add, show κ * (q₁:ℝ) / 3200 + -(κ * (q₁:ℝ)) / 3200 = 0 by ring,
          Real.exp_zero] at h'
        exact h'
      have hsplit : exp (-(κ * (q₁:ℝ)) / 1600) =
          exp (-(κ * (q₁:ℝ)) / 3200) * exp (-(κ * (q₁:ℝ)) / 3200) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmono : exp (-(κ * (q₁:ℝ)) / 3200) ≤ exp (-(κ * (q₁:ℝ)) / 6400) :=
        Real.exp_le_exp.mpr (by linarith only [hκq₁_ge])
      have hc : 164*C₀ ≤ (2/1000:ℝ) * ((10:ℝ)^9*C₀ / κ) := by
        have hrew : (2/1000:ℝ) * ((10:ℝ)^9*C₀ / κ) =
            2*10^6*(C₀ / κ) := by ring
        linarith only [h1κ, hC₀_pos, hrew]
      calc 40*exp (-(800*(q₁:ℝ))) + 4*C₀ * exp (-(κ * (q₁:ℝ)) / 400)
          ≤ 164*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) := ha
        _ ≤ ((2/1000:ℝ) * ((10:ℝ)^9*C₀ / κ)) *
              (exp (-(κ * (q₁:ℝ)) / 3200) * exp (-(κ * (q₁:ℝ)) / 3200)) := by
            rw [← hsplit]; gcongr
        _ = (2/1000:ℝ) * (((10:ℝ)^9*C₀ / κ) * exp (-(κ * (q₁:ℝ)) / 3200)) *
              exp (-(κ * (q₁:ℝ)) / 3200) := by ring
        _ ≤ (2/1000:ℝ) * 1*exp (-(κ * (q₁:ℝ)) / 6400) := by gcongr
        _ = (2/1000:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) := by ring
    linarith only [ht1, ht2, hη_bound, hEq1_small]
  set N'' : ℕ := m * Ndiv
  have hN''1 : 1 ≤ N'' := Nat.mul_pos (by omega) hNdiv1
  have hN''_lo : 200*C₀ * (q₁:ℝ) / κ^2 ≤ (N'':ℝ) :=
    hNdiv_lo.trans (by exact_mod_cast Nat.le_mul_of_pos_left Ndiv (by omega : 0 < m))
  have hδdiv_nn : 0 ≤ Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv) :=
    sub_nonneg.mpr (Lavg_two_mul_le ω V E hNdiv1)
  have hN''_drift : |Lavg ω V E N'' - Lavg ω V E Ndiv| ≤
      2*(Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv)) +
        (4/1000:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) := by
    have hrew : Lavg ω V E N'' - Lavg ω V E Ndiv =
        (Lavg ω V E N'' -
          (2*Lavg ω V E (2*Ndiv) - Lavg ω V E Ndiv)) -
        2*(Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv)) := by ring
    rw [hrew]
    have h := abs_sub
      (Lavg ω V E N'' - (2*Lavg ω V E (2*Ndiv) - Lavg ω V E Ndiv))
      (2*(Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv)))
    rw [abs_of_nonneg
      (show 0 ≤ 2*(Lavg ω V E Ndiv - Lavg ω V E (2*Ndiv)) by
        linarith only [hδdiv_nn])] at h
    linarith only [h, hj1, hj_err1]
  have hN''_δ : Lavg ω V E N'' - Lavg ω V E (2*N'') ≤
      (1/100:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) := by
    have hj2' : |Lavg ω V E (2*N'') -
        (2*Lavg ω V E (2*Ndiv) - Lavg ω V E Ndiv)| ≤
        (6/1000:ℝ) * exp (-(κ * (q₁:ℝ)) / 6400) := by
      rw [show 2*N'' = (2*m) * Ndiv by dsimp only [N'']; ring]
      have h2t1 : 2*C₀ / ((2*m:ℕ):ℝ) ≤ 2*C₀ / (m:ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hm_pos (by push_cast; linarith only [hm_pos])
      have h2η : 2*C₀ * (50*(Ndiv:ℝ) * (2*η)) =
          2*(2*C₀ * (50*(Ndiv:ℝ) * η)) := by ring
      have hnn : 0 ≤ exp (-(κ * (q₁:ℝ)) / 6400) := by positivity
      linarith only [hj2, h2t1, h2η, hj_err1, hη_bound, hEq1_small, hnn]
    have htri : |Lavg ω V E N'' - Lavg ω V E (2*N'')| ≤
        |Lavg ω V E N'' -
          (2*Lavg ω V E (2*Ndiv) - Lavg ω V E Ndiv)| +
        |Lavg ω V E (2*N'') -
          (2*Lavg ω V E (2*Ndiv) - Lavg ω V E Ndiv)| := by
      have h := abs_sub_le (Lavg ω V E N'')
        (2*Lavg ω V E (2*Ndiv) - Lavg ω V E Ndiv)
        (Lavg ω V E (2*N''))
      rw [abs_sub_comm (2*Lavg ω V E (2*Ndiv) - Lavg ω V E Ndiv)] at h
      exact h
    linarith only [(le_abs_self _).trans htri, hj1, hj_err1, hj2']
  have hN''_ub_q' : (N'':ℝ) ≤ exp ((q':ℝ) / 10) := by
    have h1 : (N'':ℝ) ≤ 1/δ := by
      have h100 : (1:ℝ) ≤ 100*C₀ * (Ndiv:ℝ) := by
        have hNdiv1R : (1:ℝ) ≤ (Ndiv:ℝ) := by exact_mod_cast hNdiv1
        nlinarith only [hC₀_ge, hNdiv1R]
      have he1 : exp (-(κ * (q₁:ℝ)) / 800) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [hκq₁_ge])
      have hm_inv : (m:ℝ) ≤ 1/((Ndiv:ℝ) * δ) := by
        refine hm_le.trans ?_
        dsimp only [Mreal]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : exp (-(κ * (q₁:ℝ)) / 800) * ((Ndiv:ℝ) * δ) ≤
            1*((Ndiv:ℝ) * δ) := by gcongr
        have hmul2 : (Ndiv:ℝ) * δ ≤ 100*C₀ * (Ndiv:ℝ)^2*δ := by
          have hrew : 100*C₀ * (Ndiv:ℝ)^2*δ =
              (100*C₀ * (Ndiv:ℝ)) * ((Ndiv:ℝ) * δ) := by ring
          rw [hrew]; nlinarith only [h100, mul_pos hNdiv_pos hδ_pos]
        linarith only [hmul, hmul2]
      have hmul := mul_le_mul_of_nonneg_right hm_inv hNdiv_pos.le
      have hrew : 1/((Ndiv:ℝ) * δ) * (Ndiv:ℝ) = 1/δ := by
        field_simp [hNdiv_pos.ne', hδ_pos.ne']
      have hcast : (N'':ℝ) = (m:ℝ) * (Ndiv:ℝ) := by dsimp only [N'']; push_cast; rfl
      linarith only [hmul, hrew, hcast]
    have h2 : 1/δ ≤ (q':ℝ)^2 := by
      have hmul := (div_le_iff₀ (by positivity : (0:ℝ) < 3*(q₁:ℝ) * δ)).mp hq'_lb
      have h1δ : 1/δ ≤ (3/2:ℝ) * (q₁:ℝ) * (q':ℝ) := by
        rw [div_le_iff₀ hδ_pos]; linarith only [hmul]
      have h32 : (3/2:ℝ) * (q₁:ℝ) ≤ (q':ℝ) := by linarith only [h10q₁_le_q', hq₁_pos]
      nlinarith only [h1δ, h32, hq'_pos]
    have h3 : (q':ℝ)^2 ≤ exp ((q':ℝ) / 10) := by
      have hq'_ge : (20000:ℝ) ≤ (q':ℝ) := by linarith only [h10q₁_le_q', hq₁_ge]
      have h4 : 1 + (q':ℝ) / 10 + ((q':ℝ) / 10)^2/2 + ((q':ℝ) / 10)^3/6 ≤
          exp ((q':ℝ) / 10) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ (q':ℝ) / 10) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
        linarith only [h]
      have hcub : ((q':ℝ) / 10)^3/6 = (q':ℝ) * (q':ℝ)^2/6000 := by ring
      nlinarith only [h4, hcub, hq'_ge, sq_nonneg (q':ℝ)]
    linarith only [h1, h2, h3]
  have hN''_lb : exp (-(κ * (q₁:ℝ)) / 800) / (200*C₀ * (Ndiv:ℝ) * δ) ≤ (N'':ℝ) := by
    have hcast : (N'':ℝ) = (m:ℝ) * (Ndiv:ℝ) := by dsimp only [N'']; push_cast; rfl
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_right hm_ge_half hNdiv_pos.le
    have hrew : Mreal / 2*(Ndiv:ℝ) =
        exp (-(κ * (q₁:ℝ)) / 800) / (200*C₀ * (Ndiv:ℝ) * δ) := by
      dsimp only [Mreal]; field_simp [hC₀_pos.ne', hNdiv_pos.ne', hδ_pos.ne']; ring
    linarith only [h1, hrew]
  have hLN''_lb : (51/100:ℝ) * γ ≤ Lavg ω V E N'' := by
    have habs := (abs_le.mp hN''_drift).1
    linarith only [hLdiv_lb, hdiv_δ, hEq₁_le_Eq, hEq_γ, hEq_pos, habs, hγ0]
  have hN''_vs_tmp : |Lavg ω V E N'' - Lavg ω V E Ntmp| ≤ (6/100:ℝ) * Eq := by
    have htri := abs_sub_le (Lavg ω V E N'') (Lavg ω V E Ndiv)
      (Lavg ω V E Ntmp)
    linarith only [htri, hN''_drift, hdiv_δ, hdiv_drift, hδ_tmp_Eq, hEq₁_le_Eq, hEq_pos]
  exact ⟨Ndiv, N'', hNdiv1, hN''1, hN''_lo, hN''_ub_q', hNdiv_hi, hN''_lb, hLN''_lb,
    hN''_vs_tmp, hN''_δ⟩
private theorem prop9_step_case2b2 {ω V E B:ℝ} (hE : |E| ≤ B)
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {q N:ℕ} (ht : ScaleThresholds B V κ γ q)
    {a₁:ℤ} {q₁ Ntmp:ℕ} (hq_le_q₁ : q ≤ q₁) (hNtmp1 : 1 ≤ Ntmp)
    (hcop₁ : Int.gcd a₁ q₁ = 1) (happ₁_sq : |ω - (a₁:ℝ) / q₁| < 1/((q₁:ℝ)^2))
    (hNtmp_lo : 200*C0bound B V * (q₁:ℝ) / κ^2 ≤ (Ntmp:ℝ))
    (hNtmp_hi : (Ntmp:ℝ) ≤ exp ((q₁:ℝ) / 9))
    (hLtmp_lb : (11/20:ℝ) * γ ≤ Lavg ω V E Ntmp)
    (hδ_tmp_Eq : Lavg ω V E Ntmp - Lavg ω V E (2*Ntmp) ≤
      (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400))
    (hdrift_tmp : |Lavg ω V E Ntmp - Lavg ω V E N| ≤
      2*(Lavg ω V E N - Lavg ω V E (2*N)) +
        (1/30:ℝ) * exp (-(κ * (q:ℝ)) / 6400))
    {a':ℤ} {q':ℕ} (hcop' : Int.gcd a' q' = 1)
    (happ'_sq : |ω - (a':ℝ) / q'| < 1/((q':ℝ)^2))
    (hq'_lb : 2/(3*(q₁:ℝ) * |ω - (a₁:ℝ) / (q₁:ℝ)|) ≤ (q':ℝ))
    (hq'_ub : (q':ℝ) ≤ 3 / |ω - (a₁:ℝ) / (q₁:ℝ)|)
    (h10q₁_le_q' : 20*(q₁:ℝ) ≤ (q':ℝ))
    (hδ_pos : 0 < |ω - (a₁:ℝ) / (q₁:ℝ)|)
    (hδ_mod : exp (3*(q₁:ℝ)) < 1 / |ω - (a₁:ℝ) / (q₁:ℝ)|) :
    Prop9Next ω V E B κ q N := by
  set C₀ : ℝ := C0bound B V
  set Eq : ℝ := exp (-(κ * (q:ℝ)) / 6400)
  set δ : ℝ := |ω - (a₁:ℝ) / (q₁:ℝ)|
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have ht₁ : ScaleThresholds B V κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
  have hκq₁_ge : 1000 ≤ κ * (q₁:ℝ) := by nlinarith only [hκ0, hκ1, ht₁.hqκ]
  have hq₁_ge : 1000 ≤ (q₁:ℝ) := by nlinarith only [hκ0, hκ1, hκq₁_ge]
  have hq₁_le_q' : q₁ ≤ q' :=
    (Nat.cast_le (α := ℝ)).mp (by linarith only [h10q₁_le_q', hq₁_ge])
  have h2q_le_q' : 2*q ≤ q' := by
    have h1 : (q:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast hq_le_q₁
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith only [h1, h10q₁_le_q', hq₁_ge])
  have ht' : ScaleThresholds B V κ γ q' := ht₁.mono hκ0 hκ1 hq₁_le_q'
  have hEq₁_le_Eq : exp (-(κ * (q₁:ℝ)) / 6400) ≤ Eq :=
    Real.exp_le_exp.mpr (by
      have : (q:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast hq_le_q₁
      nlinarith only [hκ0, this])
  have herr_q₁ : 600*C₀ * exp (-(κ * (q₁:ℝ)) / 1600) ≤ γ / 16 := by
    have h1 := step_err_le_scale_err hκ0 hκ1 ht₁
    linarith only [h1, hEq₁_le_Eq, hEq_γ, hEq_pos]
  obtain ⟨Ndiv, N'', hNdiv1, hN''1, hN''_lo, hN''_ub_q', hNdiv_hi, hN''_lb, hLN''_lb,
      hN''_vs_tmp, hN''_δ⟩ :=
    prop9_step_case2b2_liouville hE hκ0 hκ1 hγ0 hκ_ub ht hq_le_q₁ hNtmp1 hcop₁ happ₁_sq
      hNtmp_lo hNtmp_hi hLtmp_lb hδ_tmp_Eq hq'_lb h10q₁_le_q' hδ_pos hδ_mod
  by_cases hN''_ge : 200*C₀ * (q':ℝ) / κ^2 ≤ (N'':ℝ)
  · have htri := abs_sub_le (Lavg ω V E N'') (Lavg ω V E Ntmp)
      (Lavg ω V E N)
    refine ⟨a', q', N'', h2q_le_q', hcop', happ'_sq, hN''_ge, hN''_ub_q', ?_, ?_⟩
    · linarith only [htri, hN''_vs_tmp, hdrift_tmp, hEq_pos]
    · linarith only [hN''_δ, hEq₁_le_Eq, hEq_pos]
  · set D₁ : ℕ := Nat.ceil (exp (κ * (q₁:ℝ) / 1600))
    have hD₁_ge : exp (κ * (q₁:ℝ) / 1600) ≤ (D₁:ℝ) := Nat.le_ceil _
    have hD₁_le : (D₁:ℝ) ≤ 2*exp (κ * (q₁:ℝ) / 1600) := by
      have h1 : (1:ℝ) ≤ exp (κ * (q₁:ℝ) / 1600) := Real.one_le_exp (by positivity)
      have h2 : (D₁:ℝ) ≤ exp (κ * (q₁:ℝ) / 1600) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      linarith only [h1, h2]
    have hD₁2 : 2 ≤ D₁ := by
      have hgt : (1:ℝ) < exp (κ * (q₁:ℝ) / 1600) :=
        Real.one_lt_exp_iff.mpr (by linarith only [hκq₁_ge])
      have h2 : 1 < D₁ := by exact_mod_cast (lt_of_lt_of_le hgt hD₁_ge)
      omega
    have hD₁_small_q' : (D₁:ℝ) ≤ exp ((q':ℝ) / 20) := by
      have h2e : (2:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
      calc (D₁:ℝ) ≤ 2*exp (κ * (q₁:ℝ) / 1600) := hD₁_le
        _ ≤ exp 1*exp (κ * (q₁:ℝ) / 1600) := by gcongr
        _ = exp (1 + κ * (q₁:ℝ) / 1600) := (Real.exp_add _ _).symm
        _ ≤ exp ((q':ℝ) / 20) :=
            Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge, h10q₁_le_q'])
    have hNdiv_pos : (0:ℝ) < (Ndiv:ℝ) := by exact_mod_cast (by omega : 0 < Ndiv)
    let R₂ : ℕ := Nat.ceil (1600/κ)
    have hR₂_1 : 1 ≤ R₂ := by
      have : (1:ℝ) ≤ 1600/κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
      exact_mod_cast (this.trans (Nat.le_ceil _))
    have hR₂_ub : (R₂:ℝ) ≤ 20000/κ + 2 := by
      have h1 : (R₂:ℝ) ≤ 1600/κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : 0 ≤ 18400/κ := by positivity
      have h3 : 1600/κ + 18400/κ = 20000/κ := by ring
      linarith only [h1, h2, h3]
    have hreach₂ : 200*C₀ * (q':ℝ) / κ^2 ≤ ((D₁^R₂ * N'':ℕ):ℝ) := by
      have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (C0bound_ge_quarter B V)
      have hDR : exp (q₁:ℝ) ≤ (D₁:ℝ)^R₂ := by
        have h1 : exp ((R₂:ℝ) * (κ * (q₁:ℝ) / 1600)) ≤ (D₁:ℝ)^R₂ := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by positivity) hD₁_ge R₂
        have h2 : (q₁:ℝ) ≤ (R₂:ℝ) * (κ * (q₁:ℝ) / 1600) := by
          have hRge : 1600/κ ≤ (R₂:ℝ) := Nat.le_ceil _
          have hmul := mul_le_mul_of_nonneg_right hRge (by positivity : 0 ≤ κ * (q₁:ℝ) / 1600)
          have hcancel : 1600/κ * (κ * (q₁:ℝ) / 1600) = (q₁:ℝ) := by field_simp [hκ0.ne']
          linarith only [hmul, hcancel]
        exact (Real.exp_le_exp.mpr h2).trans h1
      have hratio : 200*C₀ * (q':ℝ) / κ^2 ≤
          exp (q₁:ℝ) *
            (exp (-(κ * (q₁:ℝ)) / 800) / (200*C₀ * (Ndiv:ℝ) * δ)) := by
        have h1 : 200*C₀ * (q':ℝ) / κ^2 ≤ 600*C₀ / (κ^2*δ) := by
          have h := mul_le_mul_of_nonneg_left hq'_ub (by positivity : 0 ≤ 200*C₀ / κ^2)
          have hrew1 : 200*C₀ / κ^2*(q':ℝ) = 200*C₀ * (q':ℝ) / κ^2 := by ring
          have hrew2 : 200*C₀ / κ^2*(3/δ) = 600*C₀ / (κ^2*δ) := by ring
          linarith only [h, hrew1, hrew2]
        refine h1.trans ?_
        rw [show exp (q₁:ℝ) *
            (exp (-(κ * (q₁:ℝ)) / 800) / (200*C₀ * (Ndiv:ℝ) * δ)) =
            (exp (q₁:ℝ) * exp (-(κ * (q₁:ℝ)) / 800)) /
              (200*C₀ * (Ndiv:ℝ) * δ) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq_coeff : (120000:ℝ) * C₀^2/κ^2 ≤ exp (κ * (q₁:ℝ) / 1600) := by
          have h1' : (120000:ℝ) * C₀^2/κ^2 ≤ ((10:ℝ)^9*C₀ / κ)^2 := by
            have hrew1 : (120000:ℝ) * C₀^2/κ^2 = 120000*(C₀ / κ)^2 := by ring
            have hrew2 : ((10:ℝ)^9*C₀ / κ)^2 = (10:ℝ)^18*(C₀ / κ)^2 := by ring
            rw [hrew1, hrew2]; nlinarith only [sq_nonneg (C₀ / κ)]
          have h2' : ((10:ℝ)^9*C₀ / κ)^2 ≤ (exp (κ * (q₁:ℝ) / 3200))^2 :=
            pow_le_pow_left₀ (by positivity) ht₁.hq_exp 2
          rw [← Real.exp_nat_mul] at h2'
          have harg : (2:ℕ) * (κ * (q₁:ℝ) / 3200) = κ * (q₁:ℝ) / 1600 := by push_cast; ring
          rw [harg] at h2'
          exact h1'.trans h2'
        have hbig : 120000*C₀^2/κ^2*(Ndiv:ℝ) ≤
            exp (q₁:ℝ) * exp (-(κ * (q₁:ℝ)) / 800) := by
          calc 120000*C₀^2/κ^2*(Ndiv:ℝ)
              ≤ exp (κ * (q₁:ℝ) / 1600) * exp ((q₁:ℝ) / 4) :=
                mul_le_mul hsq_coeff hNdiv_hi (by positivity) (by positivity)
            _ = exp (κ * (q₁:ℝ) / 1600 + (q₁:ℝ) / 4) := (Real.exp_add _ _).symm
            _ ≤ exp ((q₁:ℝ) + -(κ * (q₁:ℝ)) / 800) :=
                Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq₁_ge])
            _ = exp (q₁:ℝ) * exp (-(κ * (q₁:ℝ)) / 800) := Real.exp_add _ _
        have hmul := mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ κ^2*δ)
        have hrewL : 120000*C₀^2/κ^2*(Ndiv:ℝ) * (κ^2*δ) =
            600*C₀ * (200*C₀ * (Ndiv:ℝ) * δ) := by field_simp [hκ0.ne']; ring
        linarith only [hmul, hrewL]
      push_cast
      exact hratio.trans (mul_le_mul hDR hN''_lb (by positivity) (by positivity))
    obtain ⟨r₂, hr₂1, hr₂_le, hN'_lo, hr₂_min⟩ := exists_min_pow_ge hD₁2 hN''1 hreach₂ hR₂_1
    have hr₂_ub : (r₂:ℝ) ≤ 20000/κ + 2 :=
      (by exact_mod_cast hr₂_le : (r₂:ℝ) ≤ (R₂:ℝ)).trans hR₂_ub
    have hit₂ := iterated_err_le_scale_err hκ0 hκ1 ht₁ hr₂_ub
    have hLN_av₂ : γ / 2 + 2*(Lavg ω V E N'' - Lavg ω V E (2*N'')) +
        1400*(r₂:ℝ) * C₀ * exp (-(κ * (q₁:ℝ)) / 1600) ≤
          Lavg ω V E N'' := by
      linarith only [hLN''_lb, hN''_δ, hit₂, hEq₁_le_Eq, hEq_γ, hEq_pos, hγ0]
    obtain ⟨hdrift₂, hδ_next₂⟩ := avalanche_iterated hE hcop₁ happ₁_sq hκ0 hκ1 hγ0 ht₁.hqκ
      hκ_ub herr_q₁ hr₂1 hN''_lo (by linarith only [hN''_δ, hEq₁_le_Eq, hEq_γ, hEq_pos])
      hLN_av₂
    have hN'_hi : ((D₁^r₂ * N'':ℕ):ℝ) ≤ exp ((q':ℝ) / 10) := by
      rcases hr₂_min with rfl | hprev_lt
      · rw [pow_one, Nat.cast_mul]
        have hN''_lt : (N'':ℝ) ≤ exp ((q':ℝ) / 20) :=
          (lt_of_not_ge hN''_ge).le.trans ht'.hq_lin
        calc (D₁:ℝ) * (N'':ℝ) ≤ exp ((q':ℝ) / 20) * exp ((q':ℝ) / 20) :=
              mul_le_mul hD₁_small_q' hN''_lt (by positivity) (by positivity)
          _ = exp ((q':ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
      · have hsplit : ((D₁^r₂ * N'':ℕ):ℝ) =
            (D₁:ℝ) * ((D₁^(r₂ - 1) * N'':ℕ):ℝ) := by
          have : D₁^r₂ * N'' = D₁ * (D₁^(r₂ - 1) * N'') := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr₂1]
          rw [this, Nat.cast_mul]
        rw [hsplit]
        calc (D₁:ℝ) * ((D₁^(r₂ - 1) * N'':ℕ):ℝ)
            ≤ exp ((q':ℝ) / 20) * exp ((q':ℝ) / 20) :=
              mul_le_mul hD₁_small_q' (hprev_lt.le.trans ht'.hq_lin)
                (by positivity) (by positivity)
          _ = exp ((q':ℝ) / 10) := by rw [← Real.exp_add]; congr 1; ring
    have htri1 := abs_sub_le (Lavg ω V E (D₁^r₂ * N''))
      (Lavg ω V E N'') (Lavg ω V E N)
    have htri2 := abs_sub_le (Lavg ω V E N'')
      (Lavg ω V E Ntmp) (Lavg ω V E N)
    have hstep₁ := step_err_le_scale_err hκ0 hκ1 ht₁
    refine ⟨a', q', D₁^r₂ * N'', h2q_le_q', hcop', happ'_sq, hN'_lo, hN'_hi, ?_, ?_⟩
    · linarith only [htri1, htri2, hdrift₂, hit₂, hN''_δ, hN''_vs_tmp, hdrift_tmp,
        hEq₁_le_Eq, hEq_pos]
    · linarith only [hδ_next₂, hstep₁, hEq₁_le_Eq, hEq_pos]
private theorem prop9_step {ω V E B:ℝ} (hE : |E| ≤ B)
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {a:ℤ} {q N:ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a:ℝ) / q| < 1/((q:ℝ)^2))
    (ht : ScaleThresholds B V κ γ q)
    (hN_lo : 200*C0bound B V * (q:ℝ) / κ^2 ≤ (N:ℝ))
    (hN_hi : (N:ℝ) ≤ exp ((q:ℝ) / 10))
    (hLN_lb : (5/8:ℝ) * γ ≤ Lavg ω V E N)
    (hδ_ub : Lavg ω V E N - Lavg ω V E (2*N) ≤ γ / 32) :
    |lyapunovExponent ω V E - Lavg ω V E N| ≤
      2*(Lavg ω V E N - Lavg ω V E (2*N)) +
        (1/5:ℝ) * exp (-(κ * (q:ℝ)) / 6400) ∨
    Prop9Next ω V E B κ q N := by
  set C₀ : ℝ := C0bound B V
  set Eq : ℝ := exp (-(κ * (q:ℝ)) / 6400)
  set δ0 : ℝ := Lavg ω V E N - Lavg ω V E (2*N)
  have hC₀_ge : 1/4 ≤ C₀ := C0bound_ge_quarter B V
  have hκq_ge : 1000 ≤ κ * (q:ℝ) := by nlinarith only [hκ0, hκ1, ht.hqκ]
  have hq_ge : 1000 ≤ (q:ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hqpos : (0:ℝ) < (q:ℝ) := by linarith only [hq_ge]
  have hEq_pos : 0 < Eq := Real.exp_pos _
  have hEq_γ : Eq ≤ γ / 16 := ht.hq_small.trans (min_le_right _ _)
  have hN1 : 1 ≤ N := by
    have h1 : (1:ℝ) ≤ (N:ℝ) := by
      have : 1 ≤ 200*C₀ * (q:ℝ) / κ^2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN_lo]
    exact_mod_cast h1
  have herr_q : 600*C₀ * exp (-(κ * (q:ℝ)) / 1600) ≤ γ / 16 := by
    have h1 := step_err_le_scale_err hκ0 hκ1 ht
    linarith only [h1, hEq_γ, hEq_pos]
  let Q : ℕ := Nat.floor (exp (10*(q:ℝ)))
  have hQ_ge_half : exp (10*(q:ℝ)) / 2 ≤ (Q:ℝ) := by
    have h1 : (2:ℝ) ≤ exp (10*(q:ℝ)) := by
      have := Real.add_one_le_exp (10*(q:ℝ)); linarith only [this, hq_ge]
    have h2 : exp (10*(q:ℝ)) - 1 < (Q:ℝ) := by
      have := Nat.lt_floor_add_one (exp (10*(q:ℝ))); linarith only [this]
    linarith only [h1, h2]
  have hQ_le : (Q:ℝ) ≤ exp (10*(q:ℝ)) := Nat.floor_le (by positivity)
  have hQ1 : 1 ≤ Q := by
    have h1 : (1:ℝ) ≤ (Q:ℝ) := by
      have := Real.add_one_le_exp (10*(q:ℝ)); linarith only [this, hq_ge, hQ_ge_half]
    exact_mod_cast h1
  obtain ⟨a₁, q₁, hq₁_1, hq₁_leQ, hcop₁, happ₁⟩ := exists_coprime_rat_approx ω hQ1
  have hq₁_pos : (0:ℝ) < (q₁:ℝ) := by exact_mod_cast (by omega : 0 < q₁)
  have happ₁_exp : |ω - (a₁:ℝ) / (q₁:ℝ)| < 2/((q₁:ℝ) * exp (10*(q:ℝ))) := by
    calc |ω - (a₁:ℝ) / (q₁:ℝ)| < 1/((q₁:ℝ) * (Q:ℝ)) := happ₁
      _ ≤ 1/((q₁:ℝ) * (exp (10*(q:ℝ)) / 2)) := by gcongr
      _ = 2/((q₁:ℝ) * exp (10*(q:ℝ))) := by ring
  have happ₁_sq : |ω - (a₁:ℝ) / (q₁:ℝ)| < 1/((q₁:ℝ)^2) := by
    calc |ω - (a₁:ℝ) / (q₁:ℝ)| < 1/((q₁:ℝ) * (Q:ℝ)) := happ₁
      _ ≤ 1/((q₁:ℝ) * (q₁:ℝ)) := by gcongr
      _ = 1/((q₁:ℝ)^2) := by ring
  have hq₁_exp : (q₁:ℝ) ≤ exp (10*(q:ℝ)) :=
    (by exact_mod_cast hq₁_leQ : (q₁:ℝ) ≤ (Q:ℝ)).trans hQ_le
  have hq_le_q₁ : q ≤ q₁ := by
    by_contra hlt; push Not at hlt
    have hne : (a₁:ℝ) / (q₁:ℝ) ≠ (a:ℝ) / (q:ℝ) := by
      intro heq
      have hmulZ : a₁ * (q:ℤ) = a * (q₁:ℤ) := by
        have h1 : (a₁:ℝ) * (q:ℝ) = (a:ℝ) * (q₁:ℝ) :=
          (div_eq_div_iff hq₁_pos.ne' hqpos.ne').mp heq
        exact_mod_cast h1
      have hdvd : (q:ℤ) ∣ (q₁:ℤ) := by
        have hcopZ : IsCoprime (q:ℤ) a :=
          (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hcop)).symm
        exact hcopZ.dvd_of_dvd_mul_left ⟨a₁, by linarith only [hmulZ]⟩
      have hle : q ≤ q₁ := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hdvd)
      omega
    have hsep : 1/((q₁:ℝ) * (q:ℝ)) ≤ |(a₁:ℝ) / (q₁:ℝ) - (a:ℝ) / (q:ℝ)| := by
      have hnum_ne : a₁ * (q:ℤ) - a * (q₁:ℤ) ≠ 0 := by
        intro h0; apply hne
        have h1 : (a₁:ℝ) * (q:ℝ) = (a:ℝ) * (q₁:ℝ) := by
          exact_mod_cast sub_eq_zero.mp h0
        field_simp [hq₁_pos.ne', hqpos.ne']; linarith only [h1]
      have hnum_ge : (1:ℝ) ≤ |((a₁ * (q:ℤ) - a * (q₁:ℤ):ℤ):ℝ)| := by
        exact_mod_cast Int.one_le_abs hnum_ne
      have hrew : (a₁:ℝ) / (q₁:ℝ) - (a:ℝ) / (q:ℝ) =
          ((a₁ * (q:ℤ) - a * (q₁:ℤ):ℤ):ℝ) / ((q₁:ℝ) * (q:ℝ)) := by
        push_cast; field_simp [hq₁_pos.ne', hqpos.ne']
      rw [hrew, abs_div, abs_of_pos (mul_pos hq₁_pos hqpos)]
      exact div_le_div_of_nonneg_right hnum_ge (mul_pos hq₁_pos hqpos).le
    have htri : |(a₁:ℝ) / (q₁:ℝ) - (a:ℝ) / (q:ℝ)| ≤
        |ω - (a₁:ℝ) / (q₁:ℝ)| + |ω - (a:ℝ) / (q:ℝ)| := by
      have h := abs_sub_le ((a₁:ℝ) / (q₁:ℝ)) ω ((a:ℝ) / (q:ℝ))
      rw [abs_sub_comm ((a₁:ℝ) / (q₁:ℝ)) ω] at h
      exact h
    have hlt_sum : 1/((q₁:ℝ) * (q:ℝ)) <
        2/((q₁:ℝ) * exp (10*(q:ℝ))) + 1/((q:ℝ)^2) := by
      linarith only [hsep, htri, happ₁_exp, happ]
    have hmul := mul_lt_mul_of_pos_left hlt_sum (mul_pos hq₁_pos hqpos)
    have hsimp1 : (q₁:ℝ) * (q:ℝ) * (1/((q₁:ℝ) * (q:ℝ))) = 1 := by
      field_simp [hq₁_pos.ne', hqpos.ne']
    have hsimp2 : (q₁:ℝ) * (q:ℝ) *
        (2/((q₁:ℝ) * exp (10*(q:ℝ))) + 1/(q:ℝ)^2) =
        2*(q:ℝ) / exp (10*(q:ℝ)) + (q₁:ℝ) / (q:ℝ) := by
      field_simp [hq₁_pos.ne', hqpos.ne', (Real.exp_pos (10*(q:ℝ))).ne']
    rw [hsimp1, hsimp2] at hmul
    have hq₁_le : (q₁:ℝ) ≤ (q:ℝ) - 1 := by
      have h' : ((q₁ + 1:ℕ):ℝ) ≤ (q:ℝ) := by exact_mod_cast (hlt : q₁ + 1 ≤ q)
      push_cast at h'; linarith only [h']
    have hfrac1 : (q₁:ℝ) / (q:ℝ) ≤ 1 - 1/(q:ℝ) := by
      rw [show 1 - 1/(q:ℝ) = ((q:ℝ) - 1) / (q:ℝ) by field_simp [hqpos.ne']]
      exact div_le_div_of_nonneg_right hq₁_le hqpos.le
    have hfrac2 : 2*(q:ℝ) / exp (10*(q:ℝ)) ≤ 1/(q:ℝ) := by
      rw [div_le_div_iff₀ (Real.exp_pos _) hqpos]
      have hsq : 1 + 10*(q:ℝ) + (10*(q:ℝ))^2/2 ≤ exp (10*(q:ℝ)) := by
        have h := Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ 10*(q:ℝ)) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith only [h]
      nlinarith only [hsq, hq_ge]
    linarith only [hmul, hfrac1, hfrac2]
  by_cases hcase1 : exp (q:ℝ) < (q₁:ℝ)
  · exact Or.inr (prop9_step_case1 hE hκ0 hκ1 hγ0 hκ_ub hcop happ ht hN_lo hN_hi hLN_lb hδ_ub
      hq_le_q₁ hq₁_exp hcop₁ happ₁_sq hcase1)
  · push Not at hcase1
    have ht₁ : ScaleThresholds B V κ γ q₁ := ht.mono hκ0 hκ1 hq_le_q₁
    set D : ℕ := Nat.ceil (exp (κ * (q:ℝ) / 1600))
    have hD_ge_exp : exp (κ * (q:ℝ) / 1600) ≤ (D:ℝ) := Nat.le_ceil _
    have hD_le_exp : (D:ℝ) ≤ 2*exp (κ * (q:ℝ) / 1600) := by
      have h1 : (1:ℝ) ≤ exp (κ * (q:ℝ) / 1600) := Real.one_le_exp (by positivity)
      have h2 : (D:ℝ) ≤ exp (κ * (q:ℝ) / 1600) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      linarith only [h1, h2]
    have hD2 : 2 ≤ D := by
      have hgt : (1:ℝ) < exp (κ * (q:ℝ) / 1600) :=
        Real.one_lt_exp_iff.mpr (by linarith only [hκq_ge])
      have h2 : 1 < D := by exact_mod_cast (lt_of_lt_of_le hgt hD_ge_exp)
      omega
    let Rtmp : ℕ := Nat.ceil (1600/κ)
    have hRtmp_1 : 1 ≤ Rtmp := by
      have : (1:ℝ) ≤ 1600/κ := by rw [le_div_iff₀ hκ0]; linarith only [hκ0, hκ1]
      exact_mod_cast (this.trans (Nat.le_ceil _))
    have hRtmp_ub : (Rtmp:ℝ) ≤ 20000/κ + 2 := by
      have h1 : (Rtmp:ℝ) ≤ 1600/κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : 0 ≤ 18400/κ := by positivity
      have h3 : 1600/κ + 18400/κ = 20000/κ := by ring
      linarith only [h1, h2, h3]
    have hreach_tmp : 200*C₀ * (q₁:ℝ) / κ^2 ≤ ((D^Rtmp * N:ℕ):ℝ) := by
      have hDR : exp (q:ℝ) ≤ (D:ℝ)^Rtmp := by
        have h1 : exp ((Rtmp:ℝ) * (κ * (q:ℝ) / 1600)) ≤ (D:ℝ)^Rtmp := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by positivity) hD_ge_exp Rtmp
        have h2 : (q:ℝ) ≤ (Rtmp:ℝ) * (κ * (q:ℝ) / 1600) := by
          have hRge : 1600/κ ≤ (Rtmp:ℝ) := Nat.le_ceil _
          have hmul := mul_le_mul_of_nonneg_right hRge (by positivity : 0 ≤ κ * (q:ℝ) / 1600)
          have hcancel : 1600/κ * (κ * (q:ℝ) / 1600) = (q:ℝ) := by field_simp [hκ0.ne']
          linarith only [hmul, hcancel]
        exact (Real.exp_le_exp.mpr h2).trans h1
      push_cast
      have h1 : (q₁:ℝ) ≤ (D:ℝ)^Rtmp * (q:ℝ) := by
        have hq1 : (1:ℝ) ≤ (q:ℝ) := by linarith only [hq_ge]
        calc (q₁:ℝ) ≤ exp (q:ℝ) := hcase1
          _ ≤ (D:ℝ)^Rtmp := hDR
          _ = (D:ℝ)^Rtmp * 1 := (mul_one _).symm
          _ ≤ (D:ℝ)^Rtmp * (q:ℝ) := by gcongr
      calc 200*C₀ * (q₁:ℝ) / κ^2
          ≤ (D:ℝ)^Rtmp * (200*C₀ * (q:ℝ) / κ^2) := by
            have hrew : (D:ℝ)^Rtmp * (200*C₀ * (q:ℝ) / κ^2) =
                200*C₀ * ((D:ℝ)^Rtmp * (q:ℝ)) / κ^2 := by ring
            rw [hrew]; gcongr
        _ ≤ (D:ℝ)^Rtmp * (N:ℝ) := by gcongr
    obtain ⟨r₀, hr₀1, hr₀_le, hNtmp_lo, hr₀_min⟩ := exists_min_pow_ge hD2 hN1 hreach_tmp hRtmp_1
    set Ntmp : ℕ := D^r₀ * N
    have hNtmp1 : 1 ≤ Ntmp := Nat.mul_pos (pow_pos (by omega) _) hN1
    have hr₀_ub : (r₀:ℝ) ≤ 20000/κ + 2 :=
      (by exact_mod_cast hr₀_le : (r₀:ℝ) ≤ (Rtmp:ℝ)).trans hRtmp_ub
    have hit_tmp := iterated_err_le_scale_err hκ0 hκ1 ht hr₀_ub
    have hLN_av_tmp : γ / 2 + 2*δ0 +
        1400*(r₀:ℝ) * C₀ * exp (-(κ * (q:ℝ)) / 1600) ≤ Lavg ω V E N := by
      linarith only [hLN_lb, hδ_ub, hit_tmp, hEq_γ, hEq_pos]
    obtain ⟨hdrift_tmp0, hδ_tmp⟩ := avalanche_iterated hE hcop happ hκ0 hκ1 hγ0 ht.hqκ hκ_ub
      herr_q hr₀1 hN_lo (by linarith only [hδ_ub, hγ0]) hLN_av_tmp
    have hdrift_tmp : |Lavg ω V E Ntmp - Lavg ω V E N| ≤
        2*δ0 + (1/30:ℝ) * Eq := by linarith only [hdrift_tmp0, hit_tmp]
    have hδ_tmp_Eq : Lavg ω V E Ntmp - Lavg ω V E (2*Ntmp) ≤
        (1/100:ℝ) * Eq := by
      have hs := step_err_le_scale_err hκ0 hκ1 ht
      linarith only [hδ_tmp, hs]
    have hLtmp_lb : (11/20:ℝ) * γ ≤ Lavg ω V E Ntmp := by
      have habs := (abs_le.mp hdrift_tmp).1
      linarith only [hLN_lb, hδ_ub, hEq_γ, hEq_pos, habs]
    have hNtmp_hi : (Ntmp:ℝ) ≤ exp ((q₁:ℝ) / 9) := by
      have hq_le_q₁R : (q:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast hq_le_q₁
      have hD_ub : (D:ℝ) ≤ exp ((q:ℝ) / 90) := by
        have h2e : (2:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
        calc (D:ℝ) ≤ 2*exp (κ * (q:ℝ) / 1600) := hD_le_exp
          _ ≤ exp 1*exp (κ * (q:ℝ) / 1600) := by gcongr
          _ = exp (1 + κ * (q:ℝ) / 1600) := (Real.exp_add _ _).symm
          _ ≤ exp ((q:ℝ) / 90) := Real.exp_le_exp.mpr (by nlinarith only [hκ0, hκ1, hq_ge])
      rcases hr₀_min with hr1 | hprev_lt
      · dsimp only [Ntmp]; rw [hr1, pow_one, Nat.cast_mul]
        calc (D:ℝ) * (N:ℝ) ≤ exp ((q:ℝ) / 90) * exp ((q:ℝ) / 10) :=
              mul_le_mul hD_ub hN_hi (by positivity) (by positivity)
          _ = exp ((q:ℝ) / 9) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ exp ((q₁:ℝ) / 9) := Real.exp_le_exp.mpr (by linarith only [hq_le_q₁R])
      · have hsplit : (Ntmp:ℝ) = (D:ℝ) * ((D^(r₀ - 1) * N:ℕ):ℝ) := by
          have : Ntmp = D * (D^(r₀ - 1) * N) := by
            dsimp only [Ntmp]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr₀1]
          rw [this, Nat.cast_mul]
        rw [hsplit]
        calc (D:ℝ) * ((D^(r₀ - 1) * N:ℕ):ℝ)
            ≤ exp ((q:ℝ) / 90) * exp ((q₁:ℝ) / 20) :=
              mul_le_mul hD_ub (hprev_lt.le.trans ht₁.hq_lin) (by positivity) (by positivity)
          _ = exp ((q:ℝ) / 90 + (q₁:ℝ) / 20) := (Real.exp_add _ _).symm
          _ ≤ exp ((q₁:ℝ) / 9) := Real.exp_le_exp.mpr (by linarith only [hq_le_q₁R])
    set δ : ℝ := |ω - (a₁:ℝ) / (q₁:ℝ)|
    by_cases hδ_zero : δ = 0
    · exact Or.inl (prop9_step_case2a hE hκ0 hκ1 hγ0 hκ_ub ht hq_le_q₁ hNtmp1 hcop₁ happ₁_sq
        hNtmp_lo hLtmp_lb hδ_tmp_Eq hdrift_tmp hδ_zero)
    · right
      have hδ_pos : 0 < δ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hδ_zero)
      let Q' : ℕ := Nat.ceil (2/δ)
      have hQ'_ge : 2/δ ≤ (Q':ℝ) := Nat.le_ceil _
      have hδ_small : δ < 1 := happ₁_sq.trans_le (by
        rw [div_le_one (pow_pos hq₁_pos 2)]
        have : (1:ℝ) ≤ (q₁:ℝ) := by exact_mod_cast hq₁_1
        nlinarith only [this])
      have hQ'_le : (Q':ℝ) ≤ 3/δ := by
        have h1 : (Q':ℝ) ≤ 2/δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h1δ : (1:ℝ) ≤ 1/δ := (one_le_div hδ_pos).mpr hδ_small.le
        have hadd : 2/δ + 1/δ = 3/δ := by ring
        linarith only [h1, h1δ, hadd]
      have hQ'1 : 1 ≤ Q' := by
        have h1 : (1:ℝ) ≤ (Q':ℝ) := by
          have : (1:ℝ) ≤ 2/δ := by rw [le_div_iff₀ hδ_pos]; linarith only [hδ_small]
          linarith only [this, hQ'_ge]
        exact_mod_cast h1
      obtain ⟨a', q', hq'1, hq'_leQ', hcop', happ'⟩ := exists_coprime_rat_approx ω hQ'1
      have hq'_pos : (0:ℝ) < (q':ℝ) := by exact_mod_cast (by omega : 0 < q')
      have happ'_sq : |ω - (a':ℝ) / (q':ℝ)| < 1/((q':ℝ)^2) := by
        calc |ω - (a':ℝ) / (q':ℝ)| < 1/((q':ℝ) * (Q':ℝ)) := happ'
          _ ≤ 1/((q':ℝ) * (q':ℝ)) := by gcongr
          _ = 1/((q':ℝ)^2) := by ring
      have happ'_half : |ω - (a':ℝ) / (q':ℝ)| < δ / (2*(q':ℝ)) := by
        calc |ω - (a':ℝ) / (q':ℝ)| < 1/((q':ℝ) * (Q':ℝ)) := happ'
          _ ≤ 1/((q':ℝ) * (2/δ)) := by gcongr
          _ = δ / (2*(q':ℝ)) := by field_simp [hq'_pos.ne', hδ_pos.ne']
      have hq'1R : (1:ℝ) ≤ (q':ℝ) := by exact_mod_cast hq'1
      have hne' : (a':ℝ) / (q':ℝ) ≠ (a₁:ℝ) / (q₁:ℝ) := by
        intro heq
        have h1 : |ω - (a':ℝ) / (q':ℝ)| = δ := by rw [heq]
        have h2 : δ / (2*(q':ℝ)) ≤ δ / 2 :=
          div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by linarith only [hq'1R])
        linarith only [h1, happ'_half, h2, hδ_pos]
      have hq'_lb : 2/(3*(q₁:ℝ) * δ) ≤ (q':ℝ) := by
        have hsep : 1/((q':ℝ) * (q₁:ℝ)) ≤ |(a':ℝ) / (q':ℝ) - (a₁:ℝ) / (q₁:ℝ)| := by
          have hnum_ne : a' * (q₁:ℤ) - a₁ * (q':ℤ) ≠ 0 := by
            intro h0; apply hne'
            have : (a':ℝ) * (q₁:ℝ) = (a₁:ℝ) * (q':ℝ) := by
              exact_mod_cast sub_eq_zero.mp h0
            field_simp [hq'_pos.ne', hq₁_pos.ne']; linarith only [this]
          have hnum_ge : (1:ℝ) ≤ |((a' * (q₁:ℤ) - a₁ * (q':ℤ):ℤ):ℝ)| := by
            exact_mod_cast Int.one_le_abs hnum_ne
          have hrew : (a':ℝ) / (q':ℝ) - (a₁:ℝ) / (q₁:ℝ) =
              ((a' * (q₁:ℤ) - a₁ * (q':ℤ):ℤ):ℝ) / ((q':ℝ) * (q₁:ℝ)) := by
            push_cast; field_simp [hq'_pos.ne', hq₁_pos.ne']
          rw [hrew, abs_div, abs_of_pos (mul_pos hq'_pos hq₁_pos)]
          exact div_le_div_of_nonneg_right hnum_ge (mul_pos hq'_pos hq₁_pos).le
        have htri : |(a':ℝ) / (q':ℝ) - (a₁:ℝ) / (q₁:ℝ)| ≤
            |ω - (a':ℝ) / (q':ℝ)| + |ω - (a₁:ℝ) / (q₁:ℝ)| := by
          have h := abs_sub_le ((a':ℝ) / (q':ℝ)) ω ((a₁:ℝ) / (q₁:ℝ))
          rw [abs_sub_comm ((a':ℝ) / (q':ℝ)) ω] at h
          exact h
        have hhalf : δ / (2*(q':ℝ)) ≤ δ / 2 :=
          div_le_div_of_nonneg_left hδ_pos.le (by norm_num) (by linarith only [hq'1R])
        have hbound : 1/((q':ℝ) * (q₁:ℝ)) ≤ (3/2:ℝ) * δ := by
          linarith only [hsep, htri, happ'_half, hhalf]
        rw [div_le_iff₀ (by positivity)]
        have hmul := (div_le_iff₀ (mul_pos hq'_pos hq₁_pos)).mp hbound
        linarith only [hmul]
      have hq'_ub : (q':ℝ) ≤ 3/δ :=
        (by exact_mod_cast hq'_leQ' : (q':ℝ) ≤ (Q':ℝ)).trans hQ'_le
      have hq'_exp10 : exp (10*(q:ℝ)) / 3 < (q':ℝ) := by
        have h1 : (q₁:ℝ) * δ < 2/exp (10*(q:ℝ)) := by
          have h := mul_lt_mul_of_pos_left happ₁_exp hq₁_pos
          have hrew : (q₁:ℝ) * (2/((q₁:ℝ) * exp (10*(q:ℝ)))) =
              2/exp (10*(q:ℝ)) := by
            field_simp [hq₁_pos.ne', (Real.exp_pos _).ne']
          linarith only [h, hrew]
        have h2 : exp (10*(q:ℝ)) / 3 < 2/(3*(q₁:ℝ) * δ) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (10*(q:ℝ)))
          rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hmul
          linarith only [hmul]
        linarith only [h2, hq'_lb]
      have h10q₁_le_q' : 20*(q₁:ℝ) ≤ (q':ℝ) := by
        have hpow : (60:ℝ) * exp (q:ℝ) ≤ exp (10*(q:ℝ)) := by
          have h1 : (60:ℝ) ≤ exp (9*(q:ℝ)) := by
            have := Real.add_one_le_exp (9*(q:ℝ)); linarith only [this, hq_ge]
          calc (60:ℝ) * exp (q:ℝ) ≤ exp (9*(q:ℝ)) * exp (q:ℝ) := by gcongr
            _ = exp (10*(q:ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        linarith only [hcase1, hpow, hq'_exp10]
      by_cases hδ_mod : 1/δ ≤ exp (3*(q₁:ℝ))
      · exact prop9_step_case2b1 hE hκ0 hκ1 hγ0 hκ_ub ht hq_le_q₁ hNtmp1 hcop₁ happ₁_sq
          hNtmp_lo hNtmp_hi hLtmp_lb hδ_tmp_Eq hdrift_tmp hcop' happ'_sq hq'_ub h10q₁_le_q'
          hδ_pos hδ_mod
      · push Not at hδ_mod
        exact prop9_step_case2b2 hE hκ0 hκ1 hγ0 hκ_ub ht hq_le_q₁ hNtmp1 hcop₁ happ₁_sq
          hNtmp_lo hNtmp_hi hLtmp_lb hδ_tmp_Eq hdrift_tmp hcop' happ'_sq hq'_lb hq'_ub
          h10q₁_le_q' hδ_pos hδ_mod
private theorem lyapunov_approx_of_rat_approx {ω V E B:ℝ} (hE : |E| ≤ B)
    {κ γ:ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hγ0 : 0 < γ) (hκ_ub : κ ≤ γ / 40)
    {a₀:ℤ} {q₀ N₀:ℕ} (hcop₀ : Int.gcd a₀ q₀ = 1)
    (happ₀ : |ω - (a₀:ℝ) / q₀| < 1/((q₀:ℝ)^2))
    (ht₀ : ScaleThresholds B V κ γ q₀)
    (hN₀_lo : 200*C0bound B V * (q₀:ℝ) / κ^2 ≤ (N₀:ℝ))
    (hN₀_hi : (N₀:ℝ) ≤ exp ((q₀:ℝ) / 10))
    (hLN₀_lb : (3/4:ℝ) * γ ≤ Lavg ω V E N₀)
    (hδ₀_ub : Lavg ω V E N₀ - Lavg ω V E (2*N₀) ≤ γ / 32) :
    |lyapunovExponent ω V E - Lavg ω V E N₀| ≤
      2*(Lavg ω V E N₀ - Lavg ω V E (2*N₀)) +
        exp (-(κ * (q₀:ℝ)) / 6400) := by
  classical
  by_contra hfail
  push Not at hfail
  set C₀ : ℝ := C0bound B V
  set E0 : ℝ := exp (-(κ * (q₀:ℝ)) / 6400)
  set δ₀ : ℝ := Lavg ω V E N₀ - Lavg ω V E (2*N₀)
  have hC₀_ge : 1/4 ≤ C₀ := C0bound_ge_quarter B V
  have hκq₀_ge : 1000 ≤ κ * (q₀:ℝ) := by nlinarith only [hκ0, hκ1, ht₀.hqκ]
  have hq₀_ge : 1000 ≤ (q₀:ℝ) := by nlinarith only [hκ0, hκ1, hκq₀_ge]
  have hq₀1 : 1 ≤ q₀ := by
    have h1 : (1:ℝ) ≤ (q₀:ℝ) := by linarith only [hq₀_ge]
    exact_mod_cast h1
  have hE0_pos : 0 < E0 := Real.exp_pos _
  have hE0_half : E0 ≤ 1/2 := ht₀.hq_small.trans (min_le_left _ _)
  have hE0_γ : E0 ≤ γ / 16 := ht₀.hq_small.trans (min_le_right _ _)
  have hN₀1 : 1 ≤ N₀ := by
    have h1 : (1:ℝ) ≤ (N₀:ℝ) := by
      have : 1 ≤ 200*C₀ * (q₀:ℝ) / κ^2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq₀_ge, hκ0, hκ1]
      linarith only [this, hN₀_lo]
    exact_mod_cast h1
  have hδ₀_nn : 0 ≤ δ₀ := sub_nonneg.mpr (Lavg_two_mul_le ω V E hN₀1)
  have hEq_decay : ∀ (s q:ℕ), 2^s * q₀ ≤ q →
      exp (-(κ * (q:ℝ)) / 6400) ≤ E0*(1/2:ℝ)^s := by
    intro s q hq_pow
    have hs_le_pow_all : ∀ n:ℕ, n + 1 ≤ 2^n := fun n => by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ']; omega
    have hs_le_pow : s + 1 ≤ 2^s := hs_le_pow_all s
    have hmul_le : (s + 1) * q₀ ≤ q := (Nat.mul_le_mul_right q₀ hs_le_pow).trans hq_pow
    have hmulR : ((s + 1:ℕ):ℝ) * (q₀:ℝ) ≤ (q:ℝ) := by exact_mod_cast hmul_le
    calc exp (-(κ * (q:ℝ)) / 6400)
        ≤ exp (-(κ * (((s + 1:ℕ):ℝ) * (q₀:ℝ))) / 6400) :=
          Real.exp_le_exp.mpr (by nlinarith only [hκ0, hmulR])
      _ = exp (((s + 1:ℕ):ℝ) * (-(κ * (q₀:ℝ)) / 6400)) := by congr 1; ring
      _ = E0^(s + 1) := Real.exp_nat_mul _ (s + 1)
      _ = E0*E0^s := pow_succ' E0 s
      _ ≤ E0*(1/2:ℝ)^s := by gcongr
  let Valid (s:ℕ) (st : ℤ × ℕ × ℕ) : Prop :=
    2^s * q₀ ≤ st.2.1 ∧
    Int.gcd st.1 st.2.1 = 1 ∧
    |ω - (st.1:ℝ) / st.2.1| < 1/((st.2.1:ℝ)^2) ∧
    200*C₀ * (st.2.1:ℝ) / κ^2 ≤ (st.2.2:ℝ) ∧
    (st.2.2:ℝ) ≤ exp ((st.2.1:ℝ) / 10) ∧
    |Lavg ω V E st.2.2 - Lavg ω V E N₀| ≤
      2*δ₀ + (1/2:ℝ) * E0*(1 - (1/2:ℝ)^s) ∧
    (s = 0 ∨ Lavg ω V E st.2.2 - Lavg ω V E (2*st.2.2) ≤
      (1/100:ℝ) * E0*(1/2:ℝ)^(s - 1)) ∧
    (s = 0 → st.2.2 = N₀)
  have hbase : Valid 0 (a₀, q₀, N₀) := by
    refine ⟨by simp, hcop₀, happ₀, hN₀_lo, hN₀_hi, ?_, Or.inl rfl, fun _ => rfl⟩
    simp only [sub_self, abs_zero, pow_zero, mul_zero, add_zero]
    linarith only [hδ₀_nn]
  have hstep : ∀ (s:ℕ) (st : ℤ × ℕ × ℕ), Valid s st → ∃ st' : ℤ × ℕ × ℕ, Valid (s + 1) st' := by
    intro s ⟨a, q, N⟩ ⟨hq_pow, hcop, happ, hN_lo, hN_hi, hdrift, hδ_or, h0_eq⟩
    dsimp only at hq_pow hcop happ hN_lo hN_hi hdrift hδ_or h0_eq
    have hq₀_le_q : q₀ ≤ q := (Nat.le_mul_of_pos_left q₀ (pow_pos (by norm_num) s)).trans hq_pow
    have ht : ScaleThresholds B V κ γ q := ht₀.mono hκ0 hκ1 hq₀_le_q
    have hEq_le : exp (-(κ * (q:ℝ)) / 6400) ≤ E0*(1/2:ℝ)^s := hEq_decay s q hq_pow
    have hpow_nn : (0:ℝ) ≤ (1/2:ℝ)^s := by positivity
    have hpow_le1 : (1/2:ℝ)^s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hLN_lb : (5/8:ℝ) * γ ≤ Lavg ω V E N := by
      have habs := (abs_le.mp hdrift).1
      have h1 : (1/2:ℝ) * E0*(1 - (1/2:ℝ)^s) ≤ (1/2:ℝ) * E0 := by
        nlinarith only [hE0_pos, hpow_nn]
      linarith only [hLN₀_lb, hδ₀_ub, hE0_γ, h1, habs, hγ0]
    have hδ_ub : Lavg ω V E N - Lavg ω V E (2*N) ≤ γ / 32 := by
      rcases hδ_or with rfl | hδ_s
      · rw [h0_eq rfl]; exact hδ₀_ub
      · have hpow' : (1/2:ℝ)^(s - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith only [hδ_s, hE0_pos, hE0_γ, hpow']
    have hnext := prop9_step hE hκ0 hκ1 hγ0 hκ_ub hcop happ ht hN_lo hN_hi hLN_lb hδ_ub
    rcases hnext with hterm | ⟨a', q', N', h2q, hcop', happ', hN'_lo, hN'_hi, hstep_drift, hstep_δ⟩
    ·
      exfalso
      have htri := abs_sub_le (lyapunovExponent ω V E) (Lavg ω V E N)
        (Lavg ω V E N₀)
      rcases hδ_or with rfl | hδ_s
      · rw [h0_eq rfl] at hterm
        simp only [pow_zero, mul_one] at hEq_le
        linarith only [hfail, hterm, hEq_le, hE0_pos]
      · have hhs : 1 ≤ s := by
          by_contra hs0; push Not at hs0
          have hs_eq : s = 0 := by omega
          subst hs_eq
          have h1 := h0_eq rfl
          rw [h1] at hterm
          simp only [pow_zero, mul_one] at hEq_le
          linarith only [hfail, hterm, hEq_le, hE0_pos]
        have hpow_rel : (1/2:ℝ)^(s - 1) = 2*(1/2:ℝ)^s := by
          have : (1/2:ℝ)^s = (1/2:ℝ) * (1/2:ℝ)^(s - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hhs]
          linarith only [this]
        have hinc : 2*(Lavg ω V E N - Lavg ω V E (2*N)) +
            (1/5:ℝ) * exp (-(κ * (q:ℝ)) / 6400) ≤
            (1/4:ℝ) * E0*(1/2:ℝ)^s := by
          have h1 : 2*((1/100:ℝ) * E0*(1/2:ℝ)^(s - 1)) =
              (1/25:ℝ) * E0*(1/2:ℝ)^s := by rw [hpow_rel]; ring
          have hnn : 0 ≤ E0*(1/2:ℝ)^s := by positivity
          linarith only [hδ_s, h1, hEq_le, hnn]
        have htot : (1/2:ℝ) * E0*(1 - (1/2:ℝ)^s) +
            (1/4:ℝ) * E0*(1/2:ℝ)^s ≤ E0 := by
          have hnn : 0 ≤ E0*(1/2:ℝ)^s := by positivity
          nlinarith only [hE0_pos, hnn]
        linarith only [hfail, htri, hterm, hdrift, hinc, htot]
    ·
      refine ⟨(a', q', N'), ?_, hcop', happ', hN'_lo, hN'_hi, ?_, Or.inr ?_, fun h => by omega⟩
      · rw [pow_succ', mul_assoc]; exact (Nat.mul_le_mul_left 2 hq_pow).trans h2q
      · have htri := abs_sub_le (Lavg ω V E N') (Lavg ω V E N) (Lavg ω V E N₀)
        rcases hδ_or with rfl | hδ_s
        · rw [h0_eq rfl] at hstep_drift
          simp only [pow_zero, mul_one] at hEq_le ⊢
          linarith only [hstep_drift, hEq_le, hE0_pos]
        · by_cases hs0 : s = 0
          · subst hs0
            rw [h0_eq rfl] at hstep_drift
            simp only [pow_zero, mul_one] at hEq_le ⊢
            linarith only [hstep_drift, hEq_le, hE0_pos]
          · have hhs : 1 ≤ s := by omega
            have hpow_rel : (1/2:ℝ)^(s - 1) = 2*(1/2:ℝ)^s := by
              have : (1/2:ℝ)^s = (1/2:ℝ) * (1/2:ℝ)^(s - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hhs]
              linarith only [this]
            have hinc : 2*(Lavg ω V E N - Lavg ω V E (2*N)) +
                (1/5:ℝ) * exp (-(κ * (q:ℝ)) / 6400) ≤
                (1/4:ℝ) * E0*(1/2:ℝ)^s := by
              have h1 : 2*((1/100:ℝ) * E0*(1/2:ℝ)^(s - 1)) =
                  (1/25:ℝ) * E0*(1/2:ℝ)^s := by rw [hpow_rel]; ring
              have hnn : 0 ≤ E0*(1/2:ℝ)^s := by positivity
              linarith only [hδ_s, h1, hEq_le, hnn]
            have hstep_pow : (1/2:ℝ) * E0*(1 - (1/2:ℝ)^s) +
                (1/4:ℝ) * E0*(1/2:ℝ)^s =
                (1/2:ℝ) * E0*(1 - (1/2:ℝ)^(s + 1)) := by
              rw [pow_succ]; ring
            linarith only [htri, hstep_drift, hdrift, hinc, hstep_pow]
      · simp only [Nat.add_sub_cancel]
        have h1 : (1/100:ℝ) * exp (-(κ * (q:ℝ)) / 6400) ≤
            (1/100:ℝ) * (E0*(1/2:ℝ)^s) := by gcongr
        linarith only [hstep_δ, h1]
  let seq : ∀ s:ℕ, {st : ℤ × ℕ × ℕ // Valid s st} :=
    Nat.rec ⟨(a₀, q₀, N₀), hbase⟩ fun s ih =>
      ⟨Classical.choose (hstep s ih.1 ih.2), Classical.choose_spec (hstep s ih.1 ih.2)⟩
  have hN_tend : Tendsto (fun s : ℕ => (seq s).1.2.2) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun s hs => ?_⟩
    have hv := (seq s).2
    have h1 : 2^s * q₀ ≤ (seq s).1.2.1 := hv.1
    have h2 : ((seq s).1.2.1:ℝ) ≤ (seq s).1.2.2 := by
      have hlo := hv.2.2.2.1
      have hfac : (1:ℝ) ≤ 200*C₀ / κ^2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hκ0, hκ1]
      have hqnn : (0:ℝ) ≤ ((seq s).1.2.1:ℝ) := Nat.cast_nonneg _
      have hrew : 200*C₀ * ((seq s).1.2.1:ℝ) / κ^2 =
          (200*C₀ / κ^2) * ((seq s).1.2.1:ℝ) := by ring
      nlinarith only [hlo, hfac, hqnn, hrew]
    have h3 : (seq s).1.2.1 ≤ (seq s).1.2.2 := by exact_mod_cast h2
    have h4 : s < 2^s := Nat.lt_two_pow_self
    have h5 : 2^s ≤ 2^s * q₀ := Nat.le_mul_of_pos_right _ hq₀1
    omega
  have htend : Tendsto (fun s : ℕ => |Lavg ω V E (seq s).1.2.2 - Lavg ω V E N₀|)
      atTop (𝓝 |lyapunovExponent ω V E - Lavg ω V E N₀|) :=
    (((tendsto_lyapunovSum_div ω V E).comp hN_tend).sub_const _).abs
  have hle_lim : |lyapunovExponent ω V E - Lavg ω V E N₀| ≤ 2*δ₀ + E0 := by
    refine le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun s _ => ?_⟩)
    have hdrift := (seq s).2.2.2.2.2.2.1
    have hpow_nn : (0:ℝ) ≤ (1/2:ℝ)^s := by positivity
    have h1 : (1/2:ℝ) * E0*(1 - (1/2:ℝ)^s) ≤ E0 := by nlinarith only [hE0_pos, hpow_nn]
    linarith only [hdrift, h1]
  linarith only [hfail, hle_lim]
theorem exists_coprime_rat_approx_ge {ω₀:ℝ} (hω₀ : Irrational ω₀) (Q_min:ℕ) :
    ∃ (a:ℤ) (q:ℕ), Q_min ≤ q ∧ 1 ≤ q ∧ Int.gcd a q = 1 ∧
      |ω₀ - (a:ℝ) / q| < 1/((q:ℝ)^2) := by
  by_cases hQ1 : Q_min ≤ 1
  · obtain ⟨a, q, hq1, hqle, hcop, happ⟩ := exists_coprime_rat_approx ω₀ (Q := 1) le_rfl
    have hq_eq : q = 1 := by omega
    subst hq_eq
    refine ⟨a, 1, by omega, le_rfl, hcop, ?_⟩
    simpa using happ
  · push Not at hQ1
    have hne : (Finset.Ico 1 Q_min).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hQ1⟩⟩
    have hpos_each : ∀ q ∈ Finset.Ico 1 Q_min, 0 < distInt ((q:ℝ) * ω₀) := by
      intro q hq
      have hq_pos : 0 < q := (Finset.mem_Ico.mp hq).1
      refine lt_of_le_of_ne (distInt_nonneg _) ?_
      intro h0
      have heq : (q:ℝ) * ω₀ = (round ((q:ℝ) * ω₀):ℝ) :=
        sub_eq_zero.mp (abs_eq_zero.mp h0.symm)
      have hqR : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrat : ((((round ((q:ℝ) * ω₀) : ℚ) / (q : ℚ) : ℚ)):ℝ) = ω₀ := by
        push_cast; rw [div_eq_iff hqR, mul_comm ω₀ (q:ℝ)]; exact heq.symm
      exact hω₀ ⟨(round ((q:ℝ) * ω₀) : ℚ) / (q : ℚ), hrat⟩
    let S := (Finset.Ico 1 Q_min).image (fun q : ℕ => distInt ((q:ℝ) * ω₀))
    have hSne : S.Nonempty := hne.image (fun q : ℕ => distInt ((q:ℝ) * ω₀))
    set dmin : ℝ := S.min' hSne
    have hdmin_pos : 0 < dmin := by
      obtain ⟨q, hq, hqd⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
      dsimp only [dmin]; rw [← hqd]; exact hpos_each q hq
    let Q : ℕ := max Q_min (Nat.ceil (2/dmin))
    have hQ_ge1 : 1 ≤ Q := le_trans (by omega : 1 ≤ Q_min) (le_max_left _ _)
    obtain ⟨a, q, hq1, hqleQ, hcop, happ⟩ := exists_coprime_rat_approx ω₀ hQ_ge1
    have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hQpos : (0:ℝ) < (Q:ℝ) := by exact_mod_cast (by omega : 0 < Q)
    have hq_ge : Q_min ≤ q := by
      by_contra hlt; push Not at hlt
      have hmem : distInt ((q:ℝ) * ω₀) ∈ S :=
        Finset.mem_image.mpr ⟨q, Finset.mem_Ico.mpr ⟨hq1, hlt⟩, rfl⟩
      have hd_le : dmin ≤ distInt ((q:ℝ) * ω₀) := Finset.min'_le S _ hmem
      have hdist_lt : distInt ((q:ℝ) * ω₀) < 1/(Q:ℝ) := by
        have h1 : distInt ((q:ℝ) * ω₀) ≤ |(q:ℝ) * ω₀ - (a:ℝ)| :=
          distInt_le_abs_sub_int ((q:ℝ) * ω₀) a
        have h2 : |(q:ℝ) * ω₀ - (a:ℝ)| = (q:ℝ) * |ω₀ - (a:ℝ) / (q:ℝ)| := by
          rw [show (q:ℝ) * ω₀ - (a:ℝ) = (q:ℝ) * (ω₀ - (a:ℝ) / (q:ℝ)) by
            field_simp [hqpos.ne'], abs_mul, abs_of_pos hqpos]
        have h3 : (q:ℝ) * |ω₀ - (a:ℝ) / (q:ℝ)| < 1/(Q:ℝ) := by
          have h := mul_lt_mul_of_pos_left happ hqpos
          have hrew : (q:ℝ) * (1/((q:ℝ) * (Q:ℝ))) = 1/(Q:ℝ) := by
            field_simp [hqpos.ne', hQpos.ne']
          linarith only [h, hrew]
        linarith only [h1, h2, h3]
      have hQ_big : 2/dmin ≤ (Q:ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right Q_min (Nat.ceil (2/dmin)))
      have hinv_le : 1/(Q:ℝ) ≤ dmin / 2 := by
        rw [div_le_div_iff₀ hQpos (by norm_num)]
        have h := (div_le_iff₀ hdmin_pos).mp hQ_big
        linarith only [h]
      linarith only [hd_le, hdist_lt, hinv_le, hdmin_pos]
    have happ_sq : |ω₀ - (a:ℝ) / (q:ℝ)| < 1/((q:ℝ)^2) := by
      calc |ω₀ - (a:ℝ) / (q:ℝ)| < 1/((q:ℝ) * (Q:ℝ)) := happ
        _ ≤ 1/((q:ℝ) * (q:ℝ)) := by gcongr
        _ = 1/((q:ℝ)^2) := by ring
    exact ⟨a, q, hq_ge, hq1, hcop, happ_sq⟩
private theorem exists_lyapunov_cont_thresholds {Cmax κ γ ε:ℝ}
    (_hCmax : 0 < Cmax) (hκ0 : 0 < κ) (hγ0 : 0 < γ) (hε : 0 < ε) (N_conv:ℕ) :
    ∃ Q_min:ℕ, ∀ q:ℕ, Q_min ≤ q →
      20 ≤ q ∧
      1000 ≤ κ^2*(q:ℝ) ∧
      (N_conv:ℝ) ≤ 50*(q:ℝ) / κ^2 ∧
      (10:ℝ)^9*Cmax / κ ≤ exp (κ * (q:ℝ) / 3200) ∧
      200*Cmax * (q:ℝ) / κ^2 ≤ exp ((q:ℝ) / 20) ∧
      exp (-(κ * (q:ℝ)) / 6400) ≤ min (min (1/2) (γ / 16)) (ε / 4) := by
  have ht1 : Tendsto (fun q : ℕ => exp (κ * (q:ℝ) / 3200)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hκ0).atTop_div_const (by norm_num))
  have ht2 : Tendsto (fun q : ℕ => exp (-(κ * (q:ℝ)) / 6400)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun q : ℕ => -(κ * (q:ℝ)) / 6400) atTop atBot := by
      have hpos : Tendsto (fun q : ℕ => κ * (q:ℝ) / 6400) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop hκ0).atTop_div_const (by norm_num)
      exact (Filter.tendsto_neg_atTop_atBot.comp hpos).congr fun q => by
        simp [Function.comp, neg_div]
    exact Real.tendsto_exp_atBot.comp hneg
  obtain ⟨Qa, hQa⟩ :=
    Filter.eventually_atTop.mp (ht1.eventually_ge_atTop ((10:ℝ)^9*Cmax / κ))
  have hmin_pos : 0 < min (min (1/2) (γ / 16)) (ε / 4) :=
    lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  obtain ⟨Qb, hQb⟩ := Filter.eventually_atTop.mp (ht2.eventually (gt_mem_nhds hmin_pos))
  let Q2 : ℕ := Nat.ceil (160000*Cmax / κ^2)
  let Q3 : ℕ := Nat.ceil (1000/κ^2)
  let Q4 : ℕ := Nat.ceil ((N_conv:ℝ) * κ^2/50)
  refine ⟨max (max (max 20 Qa) (max Qb Q2)) (max Q3 Q4), fun q hq => ?_⟩
  have h20 : 20 ≤ q := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hq
  have hqa : Qa ≤ q := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hq
  have hqb : Qb ≤ q := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hq
  have hq2 : Q2 ≤ q := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hq
  have hq3 : Q3 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hq4 : Q4 ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  refine ⟨h20, ?_, ?_, hQa q hqa, ?_, (hQb q hqb).le⟩
  · have h1 : 1000/κ^2 ≤ (q:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq3)
    have h2 := (div_le_iff₀ (pow_pos hκ0 2)).mp h1
    linarith only [h2]
  · have h1 : (N_conv:ℝ) * κ^2/50 ≤ (q:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hq4)
    rw [le_div_iff₀ (pow_pos hκ0 2)]
    linarith only [h1]
  · have hq_ge : 160000*Cmax / κ^2 ≤ (q:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hq2)
    have hqnn : (0:ℝ) ≤ (q:ℝ) := Nat.cast_nonneg _
    have hsq : ((q:ℝ) / 20)^2/2 ≤ exp ((q:ℝ) / 20) := by
      have h3 := Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ (q:ℝ) / 20) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      linarith only [h3, hqnn]
    have hrew : ((q:ℝ) / 20)^2/2 = (q:ℝ) * (q:ℝ) / 800 := by ring
    have h1 : 200*Cmax * (q:ℝ) / κ^2 ≤ (q:ℝ) * (q:ℝ) / 800 := by
      have hmul := mul_le_mul_of_nonneg_right hq_ge hqnn
      have hrew2 : 160000*Cmax / κ^2*(q:ℝ) =
          800*(200*Cmax * (q:ℝ) / κ^2) := by ring
      linarith only [hmul, hrew2]
    linarith only [h1, hrew, hsq]
private theorem C0bound_mono_coupling {B V Λ:ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hc : |V| ≤ Λ) : C0bound B V ≤ C0bound B Λ := by
  unfold C0bound
  rw [abs_of_nonneg hΛ]
  exact Real.log_le_log (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt (by nlinarith only [hc, hB, abs_nonneg V]))
private theorem lyapunov_joint_point_bound {ω₀ V₀ E₀ ω V E ε κ η:ℝ}
    (hL₀_pos : 0 < lyapunovExponent ω₀ V₀ E₀) (hε : 0 < ε)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hκ_ub : κ ≤ lyapunovExponent ω₀ V₀ E₀ / 40)
    (hη_ε : η ≤ ε / 16) (hη_γ : η ≤ lyapunovExponent ω₀ V₀ E₀ / 128)
    {a₀:ℤ} {q₀ N₀:ℕ} (hcop₀ : Int.gcd a₀ q₀ = 1)
    (happ_ω : |ω - (a₀:ℝ) / q₀| < 1/((q₀:ℝ)^2))
    (hE_B : |E| ≤ |E₀| + 1) (hc_Λ : |V| ≤ |V₀| + 1)
    (hq₀_κ : 1000 ≤ κ^2*(q₀:ℝ))
    (hq₀_exp : (10:ℝ)^9*C0bound (|E₀| + 1) (|V₀| + 1) / κ ≤
      exp (κ * (q₀:ℝ) / 3200))
    (hq₀_lin : 200*C0bound (|E₀| + 1) (|V₀| + 1) * (q₀:ℝ) / κ^2 ≤
      exp ((q₀:ℝ) / 20))
    (hq₀_small : exp (-(κ * (q₀:ℝ)) / 6400) ≤
      min (min (1/2) (lyapunovExponent ω₀ V₀ E₀ / 16)) (ε / 4))
    (hN₀_ge : 200*C0bound (|E₀| + 1) (|V₀| + 1) * (q₀:ℝ) / κ^2 ≤ (N₀:ℝ))
    (hN₀_hi : (N₀:ℝ) ≤ exp ((q₀:ℝ) / 10))
    (hLN₀_lo0 : lyapunovExponent ω₀ V₀ E₀ ≤ Lavg ω₀ V₀ E₀ N₀)
    (hLN₀_hi0 : Lavg ω₀ V₀ E₀ N₀ < lyapunovExponent ω₀ V₀ E₀ + η)
    (hL2N₀_lo0 : lyapunovExponent ω₀ V₀ E₀ ≤ Lavg ω₀ V₀ E₀ (2*N₀))
    (hL1_close : |Lavg ω V E N₀ - Lavg ω₀ V₀ E₀ N₀| < η)
    (hL2_close : |Lavg ω V E (2*N₀) - Lavg ω₀ V₀ E₀ (2*N₀)| < η) :
    |lyapunovExponent ω V E - lyapunovExponent ω₀ V₀ E₀| < ε := by
  have hC₀_le : C0bound (|E₀| + 1) V ≤ C0bound (|E₀| + 1) (|V₀| + 1) :=
    C0bound_mono_coupling (by positivity) (by positivity) hc_Λ
  have ht_c : ScaleThresholds (|E₀| + 1) V κ (lyapunovExponent ω₀ V₀ E₀) q₀ := by
    refine ⟨hq₀_κ, ?_, ?_, hq₀_small.trans (min_le_left _ _)⟩
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀_le (by positivity))
        hκ0.le).trans hq₀_exp
    · exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀_le (by norm_num))
          (Nat.cast_nonneg q₀)) (pow_nonneg hκ0.le 2)).trans hq₀_lin
  have hN₀_lo_c : 200*C0bound (|E₀| + 1) V * (q₀:ℝ) / κ^2 ≤ (N₀:ℝ) :=
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀_le (by norm_num))
        (Nat.cast_nonneg q₀)) (pow_nonneg hκ0.le 2)).trans hN₀_ge
  have hLN₀_lb_c : (3/4:ℝ) * lyapunovExponent ω₀ V₀ E₀ ≤ Lavg ω V E N₀ := by
    have h1 := (abs_lt.mp hL1_close).1
    linarith only [hLN₀_lo0, h1, hη_γ, hL₀_pos]
  have hδ₀_small : Lavg ω V E N₀ - Lavg ω V E (2*N₀) < 3*η := by
    have h1 := (abs_lt.mp hL1_close).2
    have h2 := (abs_lt.mp hL2_close).1
    linarith only [h1, h2, hLN₀_hi0, hL2N₀_lo0]
  have hδ₀_ub_c : Lavg ω V E N₀ - Lavg ω V E (2*N₀) ≤
      lyapunovExponent ω₀ V₀ E₀ / 32 := by
    linarith only [hδ₀_small, hη_γ, hL₀_pos]
  have hprop9 := lyapunov_approx_of_rat_approx hE_B hκ0 hκ1 hL₀_pos hκ_ub hcop₀ happ_ω ht_c
    hN₀_lo_c hN₀_hi hLN₀_lb_c hδ₀_ub_c
  have hE0_ε : exp (-(κ * (q₀:ℝ)) / 6400) ≤ ε / 4 := hq₀_small.trans (min_le_right _ _)
  have htri1 := abs_sub_le (lyapunovExponent ω V E) (Lavg ω V E N₀)
    (lyapunovExponent ω₀ V₀ E₀)
  have htri2 := abs_sub_le (Lavg ω V E N₀) (Lavg ω₀ V₀ E₀ N₀)
    (lyapunovExponent ω₀ V₀ E₀)
  have hbase_close : |Lavg ω₀ V₀ E₀ N₀ - lyapunovExponent ω₀ V₀ E₀| < η := by
    rw [abs_of_nonneg (by linarith only [hLN₀_lo0])]; linarith only [hLN₀_hi0]
  linarith only [htri1, htri2, hprop9, hδ₀_small, hE0_ε, hL1_close, hbase_close, hη_ε, hε]
private theorem exists_lyapunov_cont_scale {ω₀ V₀ E₀ ε κ η:ℝ}
    (hω₀ : Irrational ω₀) (hL₀_pos : 0 < lyapunovExponent ω₀ V₀ E₀)
    (hε : 0 < ε) (hκ0 : 0 < κ) (hη_pos : 0 < η) :
    ∃ (a₀:ℤ) (q₀ N₀:ℕ),
      Int.gcd a₀ q₀ = 1 ∧
      |ω₀ - (a₀:ℝ) / q₀| < 1/((q₀:ℝ)^2) ∧
      1000 ≤ κ^2*(q₀:ℝ) ∧
      (10:ℝ)^9*C0bound (|E₀| + 1) (|V₀| + 1) / κ ≤
        exp (κ * (q₀:ℝ) / 3200) ∧
      200*C0bound (|E₀| + 1) (|V₀| + 1) * (q₀:ℝ) / κ^2 ≤
        exp ((q₀:ℝ) / 20) ∧
      exp (-(κ * (q₀:ℝ)) / 6400) ≤
        min (min (1/2) (lyapunovExponent ω₀ V₀ E₀ / 16)) (ε / 4) ∧
      200*C0bound (|E₀| + 1) (|V₀| + 1) * (q₀:ℝ) / κ^2 ≤ (N₀:ℝ) ∧
      (N₀:ℝ) ≤ exp ((q₀:ℝ) / 10) ∧
      lyapunovExponent ω₀ V₀ E₀ ≤ Lavg ω₀ V₀ E₀ N₀ ∧
      Lavg ω₀ V₀ E₀ N₀ < lyapunovExponent ω₀ V₀ E₀ + η ∧
      lyapunovExponent ω₀ V₀ E₀ ≤ Lavg ω₀ V₀ E₀ (2*N₀) := by
  have hCmax_ge : 1/4 ≤ C0bound (|E₀| + 1) (|V₀| + 1) := C0bound_ge_quarter _ _
  have hCmax_pos : 0 < C0bound (|E₀| + 1) (|V₀| + 1) := by linarith only [hCmax_ge]
  obtain ⟨N_conv0, hN_conv0⟩ :=
    Metric.tendsto_atTop.mp (tendsto_lyapunovSum_div ω₀ V₀ E₀) η hη_pos
  have hN_conv : ∀ N:ℕ, max 1 N_conv0 ≤ N →
      lyapunovExponent ω₀ V₀ E₀ ≤ Lavg ω₀ V₀ E₀ N ∧
        Lavg ω₀ V₀ E₀ N < lyapunovExponent ω₀ V₀ E₀ + η := by
    intro N hN
    have h1 : N ≠ 0 := by omega
    have hlo := lyapunovExponent_le_div ω₀ V₀ E₀ h1
    have hd := hN_conv0 N (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq] at hd
    exact ⟨hlo, by linarith only [(abs_lt.mp hd).2]⟩
  obtain ⟨Q_min, hQ_min⟩ :=
    exists_lyapunov_cont_thresholds hCmax_pos hκ0 hL₀_pos hε (max 1 N_conv0)
  obtain ⟨a₀, q₀, hq₀_ge_min, _, hcop₀, happ₀⟩ := exists_coprime_rat_approx_ge hω₀ Q_min
  obtain ⟨hq₀_20, hq₀_κ, hq₀_Nconv, hq₀_exp, hq₀_lin, hq₀_small⟩ := hQ_min q₀ hq₀_ge_min
  let N₀ : ℕ := Nat.ceil (200*C0bound (|E₀| + 1) (|V₀| + 1) * (q₀:ℝ) / κ^2)
  have hN₀_ge : 200*C0bound (|E₀| + 1) (|V₀| + 1) * (q₀:ℝ) / κ^2 ≤ (N₀:ℝ) :=
    Nat.le_ceil _
  have hN₀_ge_conv : max 1 N_conv0 ≤ N₀ := by
    have h1 : 50*(q₀:ℝ) / κ^2 ≤
        200*C0bound (|E₀| + 1) (|V₀| + 1) * (q₀:ℝ) / κ^2 := by
      gcongr; linarith only [hCmax_ge]
    exact_mod_cast (hq₀_Nconv.trans (h1.trans hN₀_ge))
  have hN₀_hi : (N₀:ℝ) ≤ exp ((q₀:ℝ) / 10) := by
    have h1 : (N₀:ℝ) ≤ 200*C0bound (|E₀| + 1) (|V₀| + 1) * (q₀:ℝ) / κ^2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hq20R : (20:ℝ) ≤ (q₀:ℝ) := by exact_mod_cast hq₀_20
    have he1 : (2:ℝ) ≤ exp ((q₀:ℝ) / 20) := by
      have := Real.add_one_le_exp ((q₀:ℝ) / 20); linarith only [this, hq20R]
    have hsq : exp ((q₀:ℝ) / 10) =
        exp ((q₀:ℝ) / 20) * exp ((q₀:ℝ) / 20) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith only [h1, hq₀_lin, he1, hsq]
  obtain ⟨hLN₀_lo0, hLN₀_hi0⟩ := hN_conv N₀ hN₀_ge_conv
  obtain ⟨hL2N₀_lo0, _⟩ := hN_conv (2*N₀) (by omega)
  exact ⟨a₀, q₀, N₀, hcop₀, happ₀, hq₀_κ, hq₀_exp, hq₀_lin, hq₀_small, hN₀_ge, hN₀_hi,
    hLN₀_lo0, hLN₀_hi0, hL2N₀_lo0⟩
theorem continuousAt_lyapunovExponent_joint_of_irrational
    {ω₀:ℝ} (hω₀ : Irrational ω₀) (V₀ E₀:ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => lyapunovExponent p.1 p.2.1 p.2.2) (ω₀, V₀, E₀) := by
  have hL₀_nn : 0 ≤ lyapunovExponent ω₀ V₀ E₀ :=
    lyapunovExponent_nonneg_short ω₀ V₀ E₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le hL₀_nn with hL₀_zero | hL₀_pos
  · have husc := upperSemicontinuous_lyapunovExponent_joint (ω₀, V₀, E₀) ε
      (by change lyapunovExponent ω₀ V₀ E₀ < ε; rw [← hL₀_zero]; exact hε)
    rw [Metric.eventually_nhds_iff] at husc
    obtain ⟨δ, hδ, hball⟩ := husc
    refine ⟨δ, hδ, fun p hp => ?_⟩
    have hlt : lyapunovExponent p.1 p.2.1 p.2.2 < ε := hball hp
    have hnn : 0 ≤ lyapunovExponent p.1 p.2.1 p.2.2 :=
      lyapunovExponent_nonneg_short p.1 p.2.1 p.2.2
    rw [Real.dist_eq]
    change |lyapunovExponent p.1 p.2.1 p.2.2 - lyapunovExponent ω₀ V₀ E₀| < ε
    rw [← hL₀_zero, sub_zero, abs_of_nonneg hnn]
    exact hlt
  obtain ⟨κ, hκ0, hκ1, hκ_ub⟩ :
      ∃ κ:ℝ, 0 < κ ∧ κ < 1 ∧ κ ≤ lyapunovExponent ω₀ V₀ E₀ / 40 :=
    ⟨min (1/2) (lyapunovExponent ω₀ V₀ E₀ / 40),
      lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num), min_le_right _ _⟩
  obtain ⟨η, hη_pos, hη_ε, hη_γ⟩ :
      ∃ η:ℝ, 0 < η ∧ η ≤ ε / 16 ∧ η ≤ lyapunovExponent ω₀ V₀ E₀ / 128 :=
    ⟨min (ε / 16) (lyapunovExponent ω₀ V₀ E₀ / 128),
      lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨a₀, q₀, N₀, hcop₀, happ₀, hq₀_κ, hq₀_exp, hq₀_lin, hq₀_small, hN₀_ge, hN₀_hi,
      hLN₀_lo0, hLN₀_hi0, hL2N₀_lo0⟩ :=
    exists_lyapunov_cont_scale hω₀ hL₀_pos hε hκ0 hη_pos
  have hcont_N₀ : Continuous fun p : ℝ × ℝ × ℝ => Lavg p.1 p.2.1 p.2.2 N₀ :=
    (continuous_lyapunovSum_joint N₀).div_const _
  have hcont_2N₀ : Continuous fun p : ℝ × ℝ × ℝ => Lavg p.1 p.2.1 p.2.2 (2*N₀) :=
    (continuous_lyapunovSum_joint (2*N₀)).div_const _
  obtain ⟨δ1, hδ1, hball1⟩ :=
    Metric.continuousAt_iff.mp (hcont_N₀.continuousAt (x := (ω₀, V₀, E₀))) η hη_pos
  obtain ⟨δ2, hδ2, hball2⟩ :=
    Metric.continuousAt_iff.mp (hcont_2N₀.continuousAt (x := (ω₀, V₀, E₀))) η hη_pos
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_gap, hδ_1, hδ_2⟩ :
      ∃ δ:ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ 1/((q₀:ℝ)^2) - |ω₀ - (a₀:ℝ) / (q₀:ℝ)| ∧
        δ ≤ δ1 ∧ δ ≤ δ2 :=
    ⟨min (min 1 (1/((q₀:ℝ)^2) - |ω₀ - (a₀:ℝ) / (q₀:ℝ)|)) (min δ1 δ2),
      lt_min (lt_min one_pos (sub_pos.mpr happ₀)) (lt_min hδ1 hδ2),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, hδ_pos, fun p hp => ?_⟩
  rcases p with ⟨ω, V, E⟩
  have hdist_ω : |ω - ω₀| < δ := by
    have h1 : dist ω ω₀ ≤ dist (ω, V, E) (ω₀, V₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at h1; linarith only [h1, hp]
  have hdist_c : |V - V₀| < δ := by
    have h1 : dist (V, E) (V₀, E₀) ≤ dist (ω, V, E) (ω₀, V₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have h2 : dist V V₀ ≤ dist (V, E) (V₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq] at h2; linarith only [h1, h2, hp]
  have hdist_E : |E - E₀| < δ := by
    have h1 : dist (V, E) (V₀, E₀) ≤ dist (ω, V, E) (ω₀, V₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    have h2 : dist E E₀ ≤ dist (V, E) (V₀, E₀) := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    rw [Real.dist_eq] at h2; linarith only [h1, h2, hp]
  have hE_B : |E| ≤ |E₀| + 1 := by
    have htri : |E| ≤ |E - E₀| + |E₀| := by simpa using abs_add_le (E - E₀) E₀
    linarith only [htri, hdist_E, hδ_le1]
  have hc_Λ : |V| ≤ |V₀| + 1 := by
    have htri : |V| ≤ |V - V₀| + |V₀| := by
      simpa using abs_add_le (V - V₀) V₀
    linarith only [htri, hdist_c, hδ_le1]
  have happ_ω : |ω - (a₀:ℝ) / (q₀:ℝ)| < 1/((q₀:ℝ)^2) := by
    have htri := abs_sub_le ω ω₀ ((a₀:ℝ) / (q₀:ℝ))
    linarith only [htri, hdist_ω, hδ_gap]
  have hL1_close : |Lavg ω V E N₀ - Lavg ω₀ V₀ E₀ N₀| < η := by
    have h := hball1 (lt_of_lt_of_le hp hδ_1); rwa [Real.dist_eq] at h
  have hL2_close : |Lavg ω V E (2*N₀) - Lavg ω₀ V₀ E₀ (2*N₀)| < η := by
    have h := hball2 (lt_of_lt_of_le hp hδ_2); rwa [Real.dist_eq] at h
  rw [Real.dist_eq]
  exact lyapunov_joint_point_bound hL₀_pos hε hκ0 hκ1 hκ_ub hη_ε hη_γ
    hcop₀ happ_ω hE_B hc_Λ hq₀_κ hq₀_exp hq₀_lin hq₀_small hN₀_ge hN₀_hi
    hLN₀_lo0 hLN₀_hi0 hL2N₀_lo0 hL1_close hL2_close
end Continuity
end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont
end

-- RationalBound
section
namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open Filter MeasureTheory Topology
open scoped Matrix.Norms.Frobenius

theorem norm_pow_le_of_trace_le_six {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hd : M.det = 1) (ht : |M.trace| ≤ 6) (n:ℕ) :
    ‖M^n‖ ≤ 2 * ‖M‖ * 7^n := by
  have hp : ∀ j:ℕ, ‖M^j‖ ≤ 2 * ‖M‖ * 7^j ∧
      ‖M^(j + 1)‖ ≤ 2 * ‖M‖ * 7^(j + 1) := by
    intro j
    induction j with
    | zero =>
      have hu := one_le_norm_of_det_eq_one hd
      refine ⟨?_, ?_⟩
      · rw [pow_zero, pow_zero, mul_one, norm_fin_two_eq]
        norm_num
        exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
      · norm_num
        linarith
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have recM : M^(j + 1 + 1) = M.trace • M^(j + 1) - M^j := by
        have h1 : M^(j + 1 + 1) = M^j * M^2 := pow_add M j 2
        rw [h1, cayley_hamilton_of_det_eq_one hd, mul_sub, Matrix.mul_smul, mul_one, pow_succ]
      change ‖M^(j + 1 + 1)‖ ≤ 2 * ‖M‖ * 7^(j + 1 + 1)
      rw [recM]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      refine (add_le_add (mul_le_mul ht ih.2 (norm_nonneg _) (by norm_num)) ih.1).trans ?_
      rw [pow_succ _ (j + 1), pow_succ _ j]
      linarith [show 0 ≤ ‖M‖ * 7^j by positivity]
  exact (hp n).1

theorem lyapunovExponent_rat_le_of_trace_le_six (p:ℤ) {q:ℕ} (hq : 1 ≤ q)
    (V E:ℝ)
    (htr : ∀ x:ℝ, |(almostMathieuCocycle ((p:ℝ) / q) V x E q).trace| ≤ 6) :
    lyapunovExponent ((p:ℝ) / q) V E ≤ Real.log 7/q := by
  let a : ℝ := p / (q:ℝ)
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  have hb (m:ℕ) : lyapunovSum a V E (m * q) ≤
      lyapunovSum a V E q + (Real.log 2 + (m:ℝ) * Real.log 7) := by
    let C := Real.log 2 + (m:ℝ) * Real.log 7
    have hc := intervalIntegrable_log_norm_almostMathieuCocycle a V E q 0 1
    have heq : lyapunovSum a V E q + C =
        ∫ x in (0:ℝ)..1, Real.log ‖almostMathieuCocycle a V x E q‖ + C := by
      rw [intervalIntegral.integral_add hc intervalIntegrable_const, intervalIntegral.integral_const]
      simp [lyapunovSum]
    rw [show Real.log 2 + (m:ℝ) * Real.log 7 = C from rfl, heq]
    unfold lyapunovSum
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_log_norm_almostMathieuCocycle _ _ _ _ _ _) (hc.add intervalIntegrable_const) ?_
    intro x _
    have hM := one_le_norm_almostMathieuCocycle a V x E q
    have hp := zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle a V x E (m * q))
    have hn : ‖almostMathieuCocycle a V x E (m * q)‖ ≤
        2 * ‖almostMathieuCocycle a V x E q‖ * 7^m := by
      rw [show a = (p:ℝ) / q from rfl, almostMathieuCocycle_mul_rat p hq]
      exact norm_pow_le_of_trace_le_six (det_almostMathieuCocycle _ _ _ _ _) (htr x) _
    refine (Real.log_le_log hp hn).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    dsimp [C]
    linarith
  change lyapunovExponent a V E ≤ Real.log 7/q
  rw [le_div_iff₀ hqr]
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((lyapunovSum a V E q + Real.log 2) /
    (lyapunovExponent a V E * q - Real.log 7))
  have h1 := (div_lt_iff₀ (sub_pos.mpr h)).mp
    (hn.trans (Nat.cast_lt.mpr (Nat.lt_succ_self n)))
  have h2 := (le_div_iff₀ (by positivity : 0 < (((n + 1) * q:ℕ):ℝ))).mp
    (lyapunovExponent_le_div a V E (N := (n + 1) * q) (by positivity))
  have h3 := hb (n + 1)
  push_cast at h1 h2 h3
  linarith

theorem lyapunovExponent_zero_of_rat_trace_approx (a E:ℝ) (ha : Irrational a)
    (h : ∀ δ:ℝ, 0 < δ → ∀ N:ℕ, ∃ p:ℤ, ∃ q:ℕ, ∃ w:ℝ, N < q ∧
      |(p:ℝ) / q - a| < δ ∧ |w - E| < δ ∧
      ∀ x:ℝ, |(almostMathieuCocycle ((p:ℝ) / q) 1 x w q).trace| ≤ 6) :
    lyapunovExponent a 1 E = 0 := by
  refine le_antisymm ?_ (lyapunovExponent_nonneg_short _ _ _)
  by_contra! hL
  have he : 0 < lyapunovExponent a 1 E / 2 := by positivity
  have hcont := MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont.continuousAt_lyapunovExponent_joint_of_irrational ha 1 E
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hcont _ he
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 7/(lyapunovExponent a 1 E / 2))
  obtain ⟨p, q, w, hq, hp, hw, ht⟩ := h δ hδ N
  have hq0 : 0 < q := Nat.zero_le N |>.trans_lt hq
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq0
  have hd : dist ((p:ℝ) / q, (1:ℝ), w) (a, 1, E) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq, sub_self, abs_zero]
    exact max_lt hp (max_lt hδ hw)
  have hnear : |lyapunovExponent ((p:ℝ) / q) 1 w - lyapunovExponent a 1 E| <
      lyapunovExponent a 1 E / 2 := by
    simpa only [Real.dist_eq] using hb hd
  have hsmall : Real.log 7/(q:ℝ) < lyapunovExponent a 1 E / 2 := by
    rw [div_lt_iff₀ hqR, mul_comm]
    exact (div_lt_iff₀ he).mp (hN.trans (Nat.cast_lt.mpr hq))
  have hu := (lyapunovExponent_rat_le_of_trace_le_six p hq0 1 w ht).trans_lt hsmall
  linarith only [(abs_lt.mp hnear).1, hu]

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
end

-- Conjugacy
section
open Filter
open scoped Matrix.Norms.L2Operator Topology


namespace FluxProof

open OMA.S_mo_390971

/-- The transfer matrix for the critical almost Mathieu operator. -/
noncomputable def amoMatrix (energy x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![energy - 2 * Real.cos (2 * Real.pi * x), -1; 1, 0]

noncomputable def amoProduct (angle energy x : ℝ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => amoMatrix energy (x + (n : ℝ) * angle) *
      amoProduct angle energy x n

noncomputable def amoMean (angle energy : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * (∫ x in (0 : ℝ)..1, Real.log ‖amoProduct angle energy x n‖)

private noncomputable def change (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![l, l; 0, 1]

private noncomputable def undo (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / l, -1; 0, 1]

private lemma change_undo (l : ℝ) (hl : 0 < l) : change l * undo l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [change, undo, Matrix.mul_apply, Fin.sum_univ_two, hl.ne']

private lemma undo_change (l : ℝ) (hl : 0 < l) : undo l * change l = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [change, undo, Matrix.mul_apply, Fin.sum_univ_two, hl.ne']

private lemma intertwine (l x : ℝ) (hl : 0 < l) :
    cocycleMatrix l x * change l = change l * amoMatrix (1 / l ^ 2 - 2) x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [change, cocycleMatrix, amoMatrix, Matrix.mul_apply, Fin.sum_univ_two, hl.ne'] <;>
    field_simp <;> ring

private lemma intertwine_prod (a l x : ℝ) (hl : 0 < l) (n : ℕ) :
    cocycleProduct a l x n * change l = change l * amoProduct a (1 / l ^ 2 - 2) x n := by
  induction n with
  | zero => simp [cocycleProduct, amoProduct]
  | succ n ih =>
    rw [cocycleProduct, amoProduct, mul_assoc, ih, ← mul_assoc, intertwine _ _ hl, mul_assoc]

lemma det_amoProduct (a E x : ℝ) (n : ℕ) : (amoProduct a E x n).det = 1 := by
  induction n with
  | zero => simp [amoProduct]
  | succ n ih =>
    rw [amoProduct, Matrix.det_mul, ih]
    simp [amoMatrix, Matrix.det_fin_two]

lemma amoProduct_ne_zero (a E x : ℝ) (n : ℕ) : amoProduct a E x n ≠ 0 := by
  intro h
  have hd := det_amoProduct a E x n
  rw [h, Matrix.det_zero] at hd
  exact zero_ne_one hd

lemma continuous_amoMatrix (E : ℝ) : Continuous (amoMatrix E) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [amoMatrix] <;> fun_prop

lemma continuous_amoProduct (a E : ℝ) (n : ℕ) :
    Continuous (fun x => amoProduct a E x n) := by
  induction n with
  | zero => simp only [amoProduct]
            exact continuous_const
  | succ n ih =>
    simp only [amoProduct]
    exact ((continuous_amoMatrix E).comp (continuous_id'.add continuous_const)).mul ih

private lemma changed_prod (a l x : ℝ) (hl : 0 < l) (n : ℕ) :
    cocycleProduct a l x n = change l * amoProduct a (1 / l ^ 2 - 2) x n * undo l := by
  rw [← intertwine_prod _ _ _ hl, mul_assoc, change_undo _ hl, mul_one]

private lemma undone_prod (a l x : ℝ) (hl : 0 < l) (n : ℕ) :
    amoProduct a (1 / l ^ 2 - 2) x n = undo l * cocycleProduct a l x n * change l := by
  rw [mul_assoc, intertwine_prod _ _ _ hl, ← mul_assoc, undo_change _ hl, one_mul]

private lemma cocycleProduct_ne_zero (a l x : ℝ) (hl : 0 < l) (n : ℕ) :
    cocycleProduct a l x n ≠ 0 := by
  intro he
  apply amoProduct_ne_zero a (1 / l ^ 2 - 2) x n
  rw [undone_prod _ _ _ hl, he, mul_zero, zero_mul]

private lemma log_norm_transfer {A B C D : Matrix (Fin 2) (Fin 2) ℝ}
    (h : A = C * B * D) (hA : A ≠ 0) (hB : B ≠ 0) :
    Real.log ‖A‖ - Real.log ‖B‖ ≤ Real.log (1 + ‖C‖ * ‖D‖) := by
  have hK : 0 < 1 + ‖C‖ * ‖D‖ := by positivity
  have hle : ‖A‖ ≤ (1 + ‖C‖ * ‖D‖) * ‖B‖ :=
    calc
      ‖A‖ = ‖C * B * D‖ := by rw [h]
      _ ≤ ‖C * B‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ ‖C‖ * ‖B‖ * ‖D‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = (‖C‖ * ‖D‖) * ‖B‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have hlog := Real.log_le_log (norm_pos_iff.mpr hA) hle
  rw [Real.log_mul hK.ne' (norm_ne_zero_iff.mpr hB)] at hlog
  exact sub_le_iff_le_add.mpr hlog

private lemma log_norm_bound (a l x : ℝ) (hl : 0 < l) (n : ℕ) :
    ‖Real.log ‖cocycleProduct a l x n‖ - Real.log ‖amoProduct a (1 / l ^ 2 - 2) x n‖‖ ≤
      Real.log (1 + ‖change l‖ * ‖undo l‖) := by
  have ha := cocycleProduct_ne_zero a l x hl n
  have hb := amoProduct_ne_zero a (1 / l ^ 2 - 2) x n
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hle := log_norm_transfer (undone_prod a l x hl n) hb ha
    rw [mul_comm ‖undo l‖] at hle
    linarith
  · exact log_norm_transfer (changed_prod a l x hl n) ha hb

private lemma mean_bound (a l : ℝ) (hl : 0 < l) (n : ℕ) :
    ‖meanLogNorm a l n - amoMean a (1 / l ^ 2 - 2) n‖ ≤
      (1 / (n : ℝ)) * Real.log (1 + ‖change l‖ * ‖undo l‖) := by
  have hB := continuous_amoProduct a (1 / l ^ 2 - 2) n
  have hA : Continuous (fun x => cocycleProduct a l x n) := by
    simp only [changed_prod a l _ hl]
    exact (continuous_const.mul hB).mul continuous_const
  have hiA := (hA.norm.log (fun x => norm_ne_zero_iff.mpr
    (cocycleProduct_ne_zero a l x hl n))).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hiB := (hB.norm.log (fun x => norm_ne_zero_iff.mpr
    (amoProduct_ne_zero a (1 / l ^ 2 - 2) x n))).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  unfold meanLogNorm amoMean
  rw [← mul_sub, ← intervalIntegral.integral_sub hiA hiB, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun x => Real.log ‖cocycleProduct a l x n‖ -
        Real.log ‖amoProduct a (1 / l ^ 2 - 2) x n‖)
      (fun x _ => log_norm_bound a l x hl n)

/-- A constant change of basis changes the normalized logarithmic mean by O(1/n). -/
lemma conjugate_limit (a l : ℝ) (hl : 0 < l)
    (h : Tendsto (amoMean a (1 / l ^ 2 - 2)) atTop (𝓝 0)) :
    Tendsto (OMA.S_mo_390971.meanLogNorm a l) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => meanLogNorm a l n - amoMean a (1 / l ^ 2 - 2) n)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (mean_bound a l hl) ?_
    simpa only [zero_mul] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (Real.log (1 + ‖change l‖ * ‖undo l‖))
  simpa only [sub_add_cancel, zero_add] using hd.add h

end FluxProof
end

-- AtlasBridge
section
open Filter
open scoped Topology

namespace FluxProof

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

/-- At critical coupling the transfer products coincide, including the order
of multiplication and the origin of the phase. -/
lemma amoProduct_eq (a E x : ℝ) (n : ℕ) :
    amoProduct a E x n = almostMathieuCocycle a 1 x E n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [amoProduct, almostMathieuCocycle_succ, ih]
    simp [amoMatrix, almostMathieuTransferMatrix, almostMathieuPotential]

section Frobenius
open scoped Matrix.Norms.Frobenius

private noncomputable def frob (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ‖M‖

private lemma frob_cont : Continuous frob := continuous_id.norm

private lemma frob_smul (M : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    frob (t • M) = |t| * frob M := norm_smul _ _

private lemma frob_ne {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M ≠ 0) :
    frob M ≠ 0 := norm_ne_zero_iff.mpr h

private lemma sum_eq (a E : ℝ) (n : ℕ) :
    lyapunovSum a 1 E n = ∫ x in (0 : ℝ)..1, Real.log (frob (amoProduct a E x n)) := by
  simp only [lyapunovSum, amoProduct_eq, frob]

end Frobenius

open scoped Matrix.Norms.L2Operator

/-- On the operator unit sphere the logarithm of the Frobenius norm is
continuous. Normalization therefore bounds the logarithmic discrepancy on
all nonzero matrices by a single constant. -/
private lemma log_comp :
    ∃ C : ℝ, ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M ≠ 0 →
      ‖Real.log ‖M‖ - Real.log (frob M)‖ ≤ C := by
  have hlog : ContinuousOn (fun M => Real.log (frob M)) (Metric.sphere 0 1) := by
    apply frob_cont.continuousOn.log
    intro M hM
    apply frob_ne
    exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hM).trans_ne one_ne_zero)
  obtain ⟨C, hC⟩ := (isCompact_sphere 0 1).bddAbove_image hlog.norm
  refine ⟨C, fun M hM => ?_⟩
  have hN : ‖M‖⁻¹ • M ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hM)]
  have hb : ‖Real.log (frob (‖M‖⁻¹ • M))‖ ≤ C := hC ⟨_, hN, rfl⟩
  rw [frob_smul, abs_inv, abs_of_nonneg (norm_nonneg _), ← div_eq_inv_mul,
    Real.log_div (frob_ne hM) (norm_ne_zero_iff.mpr hM), norm_sub_rev] at hb
  exact hb

/-- The mean in the operator norm has the same limit as the Atlas mean
in the Frobenius norm. -/
lemma amoMean_limit (a E : ℝ) :
    Tendsto (amoMean a E) atTop (𝓝 (lyapunovExponent a 1 E)) := by
  obtain ⟨C, hC⟩ := log_comp
  have hd : Tendsto (fun n : ℕ => amoMean a E n - lyapunovSum a 1 E n / n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (f := fun n : ℕ => ‖amoMean a E n - lyapunovSum a 1 E n / n‖)
      (g := fun n => (1 / (n : ℝ)) * C) (fun _ => norm_nonneg _) ?_ ?_
    · intro n
      have hp := continuous_amoProduct a E n
      have hiA := (hp.norm.log (fun x => norm_ne_zero_iff.mpr
        (amoProduct_ne_zero a E x n))).intervalIntegrable (μ := MeasureTheory.volume) 0 1
      have hiB := ((frob_cont.comp hp).log (fun x => frob_ne
        (amoProduct_ne_zero a E x n))).intervalIntegrable (μ := MeasureTheory.volume) 0 1
      simp only [Function.comp_apply] at hiB
      rw [div_eq_inv_mul, ← one_div, amoMean, sum_eq, ← mul_sub,
        ← intervalIntegral.integral_sub hiA hiB, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [sub_zero, abs_one, mul_one] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (f := fun x => Real.log ‖amoProduct a E x n‖ - Real.log (frob (amoProduct a E x n)))
          (fun x _ => hC _ (amoProduct_ne_zero a E x n))
    · simpa only [zero_mul] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C
  simpa only [sub_add_cancel, zero_add] using hd.add (tendsto_lyapunovSum_div a 1 E)

lemma amoMean_zero (a E : ℝ) (h : lyapunovExponent a 1 E = 0) :
    Tendsto (amoMean a E) atTop (𝓝 0) := by
  simpa only [h] using amoMean_limit a E

end FluxProof
end

-- Bridge
section
open Filter
open scoped Topology

namespace FluxProof

open OMA.S_mo_390971

/-- Spectral energies approaching -2 from above give arbitrarily large positive
couplings with vanishing limiting exponent. -/
theorem refute (spec : ℝ → Set ℝ) (a : ℝ) (ha : Irrational a)
    (acc : ∀ ε : ℝ, 0 < ε → ∃ E ∈ spec a, -2 < E ∧ E < -2 + ε)
    (zero : ∀ E ∈ spec a, Tendsto (amoMean a E) atTop (𝓝 0)) :
    ¬ (∀ angle : ℝ, Irrational angle →
      ∃ threshold : ℝ, 0 < threshold ∧ ∀ coupling > threshold,
        ∃ exponent : ℝ, 0 < exponent ∧
          Tendsto (meanLogNorm angle coupling) atTop (𝓝 exponent)) := by
  intro h
  obtain ⟨r, hr, hlarge⟩ := h a ha
  obtain ⟨E, hE, hlow, hupp⟩ := acc (1 / r ^ 2) (by positivity)
  have hpos : 0 < E + 2 := by linarith
  let d := Real.sqrt (E + 2)
  have hd : 0 < d := Real.sqrt_pos.mpr hpos
  have hsmall : d < 1 / r := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / r)]
    apply Real.sqrt_lt_sqrt hpos.le
    rw [div_pow, one_pow]
    linarith
  have hcoupling : r < 1 / d := by
    apply (lt_div_iff₀ hd).mpr
    rw [mul_comm]
    exact (lt_div_iff₀ hr).mp hsmall
  have henergy : 1 / (1 / d) ^ 2 - 2 = E := by
    rw [div_pow, one_pow, one_div_one_div, show d ^ 2 = E + 2 from Real.sq_sqrt hpos.le]
    ring
  obtain ⟨L, hL, hlim⟩ := hlarge (1 / d) hcoupling
  have hz := conjugate_limit a (1 / d) (by positivity) (by rw [henergy]; exact zero E hE)
  exact hL.ne' (tendsto_nhds_unique hlim hz)

end FluxProof
end

-- Chambers
section
namespace FluxProof

open Polynomial

noncomputable def disc (r : ℚ) (E : ℝ) :=
  (amoProduct (r : ℝ) E 0 r.den).trace + 2

namespace Chambers

noncomputable section

abbrev PMat := Matrix (Fin 2) (Fin 2) ℂ[X]

/-- Multiplying the transfer matrix by the phase variable clears its inverse. -/
def step (ζ E : ℂ) (k : ℕ) : PMat :=
  !![C (-(ζ^k)) * X^2 + C E * X + C (-(ζ⁻¹^k)), -X; X, 0]

def prod (ζ E : ℂ) : ℕ → PMat
  | 0 => 1
  | k + 1 => step ζ E k * prod ζ E k

def tr (ζ E : ℂ) (q : ℕ) := (prod ζ E q).trace

lemma step_degree (ζ E : ℂ) (k : ℕ) (i j : Fin 2) : (step ζ E k i j).natDegree ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp [step]
  compute_degree

lemma prod_degree (ζ E : ℂ) (k : ℕ) (i j : Fin 2) :
    (prod ζ E k i j).natDegree ≤ 2*k := by
  induction k generalizing i j with
  | zero => simp [prod, Matrix.one_apply]; split <;> simp
  | succ k ih =>
    rw [prod, Matrix.mul_apply, Fin.sum_univ_two, show 2*(k+1) = 2 + 2*k by omega]
    exact natDegree_add_le_of_degree_le
      (natDegree_mul_le.trans (Nat.add_le_add (step_degree _ _ _ _ _) (ih _ _)))
      (natDegree_mul_le.trans (Nat.add_le_add (step_degree _ _ _ _ _) (ih _ _)))

lemma tr_degree (ζ E : ℂ) (k : ℕ) : (tr ζ E k).natDegree ≤ 2*k := by
  simp only [tr, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
  exact natDegree_add_le_of_degree_le (prod_degree _ _ _ _ _) (prod_degree _ _ _ _ _)

/-- Extract the constant coefficient for t = 0 or the highest possible one for t = 1. -/
lemma endpoint_mul {A B : PMat} {a b : ℕ}
    (hA : ∀ i j, (A i j).natDegree ≤ a) (hB : ∀ i j, (B i j).natDegree ≤ b)
    (t : ℕ) (ht : t = 0 ∨ t = 1) :
    (A * B).map (fun f => f.coeff (t * (a+b))) =
    A.map (fun f => f.coeff (t*a)) * B.map (fun f => f.coeff (t*b)) := by
  ext i j
  rcases ht with rfl | rfl
  · simp [Matrix.mul_apply, Fin.sum_univ_two, coeff_zero_eq_eval_zero]
  · simp only [one_mul, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, coeff_add]
    rw [coeff_mul_add_eq_of_natDegree_le (hA _ _) (hB _ _),
        coeff_mul_add_eq_of_natDegree_le (hA _ _) (hB _ _)]

lemma step_endpoint (ζ E : ℂ) (k t : ℕ) (ht : t = 0 ∨ t = 1) :
    (step ζ E k).map (fun f => f.coeff (t*2)) =
    !![-((if t = 0 then ζ⁻¹ else ζ)^k), 0; 0, 0] := by
  ext i j
  rcases ht with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
    simp [step, coeff_X_pow, coeff_X, coeff_C, -map_pow]

lemma prod_endpoint (ζ E : ℂ) {k : ℕ} (hk : 0 < k) (t : ℕ) (ht : t = 0 ∨ t = 1) :
    (prod ζ E k).map (fun f => f.coeff (t*(2*k))) =
    !![∏ i ∈ Finset.range k, -((if t = 0 then ζ⁻¹ else ζ)^i), 0; 0, 0] := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prod, show 2*(k+1) = 2 + 2*k by omega,
      endpoint_mul (step_degree _ _ _) (prod_degree _ _ _) t ht,
      step_endpoint _ _ _ _ ht, Finset.prod_range_succ]
    by_cases h : k = 0
    · subst k
      rw [prod, Matrix.map_one _ (by simp) (by simp), mul_one]
      simp
    · rw [ih (Nat.pos_of_ne_zero h)]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma neg_prod {ζ : ℂ} {q : ℕ} (hq : 0 < q) (hζ : IsPrimitiveRoot ζ q) :
    (∏ i ∈ Finset.range q, -(ζ^i)) = -1 := by
  have h := X_pow_sub_C_eq_prod hζ hq (one_pow q)
  simpa [eval_prod, zero_pow hq.ne'] using (congrArg (eval 0) h).symm

lemma tr_endpoint {ζ : ℂ} (E : ℂ) {q : ℕ} (hq : 0 < q) (hζ : IsPrimitiveRoot ζ q)
    (t : ℕ) (ht : t = 0 ∨ t = 1) : (tr ζ E q).coeff (t*(2*q)) = -1 := by
  have h := congrArg Matrix.trace (prod_endpoint ζ E hq t ht)
  have hroot : IsPrimitiveRoot (if t = 0 then ζ⁻¹ else ζ) q := by
    split
    · exact hζ.inv
    · exact hζ
  rw [neg_prod hq hroot] at h
  simpa [tr, Matrix.trace, Fin.sum_univ_two] using h

lemma step_shift {ζ : ℂ} (hζ : ζ ≠ 0) (E : ℂ) (k : ℕ) :
    (step ζ E k).map (compRingHom (C ζ * X)) = C ζ • step ζ E (k+1) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [step, pow_succ, mul_comp, add_comp]
  have hi : C ζ * C ζ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hζ, map_one]
  linear_combination C ((ζ ^ k)⁻¹) * hi

lemma prod_shift {ζ : ℂ} (hζ : ζ ≠ 0) (E : ℂ) (k : ℕ) :
    (prod ζ E k).map (compRingHom (C ζ * X)) * step ζ E 0 =
    (C ζ)^k • prod ζ E (k+1) := by
  induction k with
  | zero =>
    rw [prod, prod, prod, Matrix.map_one _ (map_zero _) (map_one _)]
    simp
  | succ k ih =>
    rw [prod, Matrix.map_mul, mul_assoc, ih, step_shift hζ,
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ', ← prod]

/-- Rotating the phase cyclically permutes the factors after a full period. -/
lemma tr_shift {ζ : ℂ} (E : ℂ) {q : ℕ} (hq : 0 < q) (hζ : IsPrimitiveRoot ζ q) :
    (tr ζ E q).comp (C ζ * X) = tr ζ E q := by
  cases q with
  | zero => omega
  | succ k =>
    have hlast : step ζ E (k+1) = step ζ E 0 := by
      simp [step, hζ.pow_eq_one, inv_pow]
    change compRingHom (C ζ * X) (prod ζ E (k+1)).trace = (prod ζ E (k+1)).trace
    rw [AddMonoidHom.map_trace, prod, Matrix.map_mul, step_shift (hζ.ne_zero hq.ne'),
      hlast, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_mul_comm,
      prod_shift (hζ.ne_zero hq.ne'), Matrix.trace_smul, smul_smul, ← pow_succ',
      ← map_pow, hζ.pow_eq_one, map_one, one_smul, prod]

/-- Rotation invariance restricts nonzero coefficients to multiples of q. -/
lemma tr_formula {ζ : ℂ} (E : ℂ) {q : ℕ} (hq : 0 < q) (hζ : IsPrimitiveRoot ζ q) :
    tr ζ E q = C ((tr ζ E q).coeff q) * X^q - 1 - X^(2*q) := by
  have h0 : (tr ζ E q).coeff 0 = -1 := by
    simpa using tr_endpoint E hq hζ 0 (Or.inl rfl)
  have h2 : (tr ζ E q).coeff (2*q) = -1 := by
    simpa using tr_endpoint E hq hζ 1 (Or.inr rfl)
  ext n
  by_cases hn : n = 0
  · subst n
    simp [h0, coeff_X_pow, hq.ne', Ne.symm hq.ne', coeff_one]
  by_cases hn1 : n = q
  · subst n
    simp [coeff_X_pow, coeff_one, hn, show q ≠ 2*q by omega]
  by_cases hn2 : n = 2*q
  · subst n
    simp [h2, coeff_X_pow, coeff_one, hn, hn1]
  have hn0 : (tr ζ E q).coeff n = 0 := by
    by_contra h
    have he := congrArg (fun p : ℂ[X] => p.coeff n) (tr_shift E hq hζ)
    simp only [comp_C_mul_X_coeff] at he
    have hp : ζ ^ n = 1 := mul_left_cancel₀ h (he.trans (mul_one _).symm)
    obtain ⟨k, rfl⟩ := (hζ.pow_eq_one_iff_dvd n).mp hp
    have hle := (le_natDegree_of_ne_zero h).trans (tr_degree ζ E q)
    have hk : k ≤ 2 := Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hle) hq
    interval_cases k <;> simp_all [mul_comm]
  simp [hn0, coeff_X_pow, coeff_one, hn, hn1, hn2]

def phase (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma phase_ne_zero (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _

lemma phase_cos (x : ℝ) :
    ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) = phase x + (phase x)⁻¹ := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
  unfold phase Complex.cos
  rw [← Complex.exp_neg, neg_mul]
  ring1

lemma phase_add (x a : ℝ) (n : ℕ) :
    phase (x + n * a) = phase x * (phase a)^n := by
  unfold phase
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring1

lemma phase_pow (x : ℝ) (n : ℕ) : phase (n * x) = (phase x)^n := by
  simpa [show phase 0 = 1 by simp [phase]] using phase_add 0 x n

lemma eval_step (a E x : ℝ) (k : ℕ) :
    (step (phase a) E k).map (evalRingHom (phase x)) =
    phase x • (amoMatrix E (x + k * a)).map Complex.ofRealHom := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step, amoMatrix, evalRingHom]
  have hc := phase_cos (x + k * a)
  rw [phase_add] at hc
  push_cast at hc
  rw [hc]
  field_simp [phase_ne_zero]
  ring1

lemma eval_prod (a E x : ℝ) (q : ℕ) :
    (prod (phase a) E q).map (evalRingHom (phase x)) =
    (phase x)^q • (amoProduct a E x q).map Complex.ofRealHom := by
  induction q with
  | zero =>
    rw [prod, amoProduct, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _), pow_zero, one_smul]
  | succ q ih =>
    rw [prod, Matrix.map_mul, eval_step, ih, amoProduct, Matrix.map_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

lemma eval_tr (a E x : ℝ) (q : ℕ) :
    (tr (phase a) E q).eval (phase x) =
    (phase x)^q * ((amoProduct a E x q).trace : ℂ) := by
  change evalRingHom (phase x) (prod (phase a) E q).trace =
    (phase x)^q * Complex.ofRealHom (amoProduct a E x q).trace
  rw [AddMonoidHom.map_trace, eval_prod, Matrix.trace_smul, AddMonoidHom.map_trace,
    smul_eq_mul]

lemma eval_formula (r : ℚ) (E x : ℝ) :
    ((amoProduct (r : ℝ) E x r.den).trace : ℂ) =
      (tr (phase (r : ℝ)) E r.den).coeff r.den -
      ((2 * Real.cos (2 * Real.pi * (r.den : ℝ) * x) : ℝ) : ℂ) := by
  have hζ : IsPrimitiveRoot (phase (r : ℝ)) r.den := by
    convert Complex.isPrimitiveRoot_exp_rat r using 1
    unfold phase
    congr 1
    push_cast
    ring1
  have h := congrArg (eval (phase x)) (tr_formula E r.den_pos hζ)
  rw [eval_tr, eval_sub, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one,
    eval_pow, eval_X, mul_comm 2 r.den, pow_mul] at h
  rw [mul_assoc (2 * Real.pi) (r.den : ℝ) x, phase_cos, phase_pow]
  apply mul_left_cancel₀ (pow_ne_zero r.den (phase_ne_zero x))
  rw [h, mul_sub, mul_add, mul_inv_cancel₀ (pow_ne_zero r.den (phase_ne_zero x))]
  ring1

end

end Chambers

/-- Chambers' trace formula for the critical almost Mathieu transfer matrix. -/
theorem chambers (r : ℚ) (E x : ℝ) :
    (amoProduct (r : ℝ) E x r.den).trace =
      disc r E - 2 * Real.cos (2 * Real.pi * (r.den : ℝ) * x) := by
  apply Complex.ofReal_injective
  unfold disc
  rw [Complex.ofReal_sub, Complex.ofReal_add, Chambers.eval_formula r E x,
    Chambers.eval_formula r E 0]
  simp

end FluxProof
end

-- Edge
section
namespace FluxProof

open Polynomial

private noncomputable def rootPhase (r : ℚ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))

private lemma rootPhase_pow (r : ℚ) : rootPhase r ^ r.den = 1 := by
  unfold rootPhase
  rw [← Complex.exp_nat_mul]
  have hden : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  convert Complex.exp_int_mul_two_pi_mul_I r.num using 2
  rw [Rat.cast_def]
  field_simp

private lemma phase_sum (r : ℚ) (j : ℕ) :
    rootPhase r ^ j + (rootPhase r ^ (r.den - 1)) ^ j =
      2 * (Real.cos (2 * Real.pi * (j * (r : ℝ))) : ℂ) := by
  have hroot : rootPhase r ≠ 0 := Complex.exp_ne_zero _
  rw [pow_sub₀ _ hroot r.den_pos, rootPhase_pow, pow_one, one_mul, inv_pow,
    rootPhase, ← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_cos]
  push_cast
  rw [Complex.cos, neg_mul,
    show (j : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ)) =
      2 * Real.pi * (j * (r : ℂ)) * Complex.I by ring]
  ring

private noncomputable def edgeStep (q j : ℕ) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![-2 - (X ^ j + (X ^ (q - 1)) ^ j), -1; 1, 0]

private noncomputable def edgeProduct (q : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ[X]
  | 0 => 1
  | n + 1 => edgeStep q n * edgeProduct q n

private lemma edgeStep_eval (r : ℚ) (j : ℕ) :
    (edgeStep r.den j).map (aeval (R := ℤ) (rootPhase r)) =
      (amoMatrix (-2) (0 + j * (r : ℝ))).map Complex.ofRealHom := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [edgeStep, amoMatrix, phase_sum, map_ofNat, Complex.ofRealHom_eq_coe]

private lemma edgeProduct_eval (r : ℚ) (n : ℕ) :
    (edgeProduct r.den n).map (aeval (R := ℤ) (rootPhase r)) =
      (amoProduct (r : ℝ) (-2) 0 n).map Complex.ofRealHom := by
  induction n with
  | zero =>
    rw [edgeProduct, amoProduct, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  | succ n ih =>
    rw [edgeProduct, amoProduct, Matrix.map_mul, Matrix.map_mul, ih, edgeStep_eval]

private lemma edgeTrace_eval (r : ℚ) :
    aeval (rootPhase r) ((edgeProduct r.den r.den).trace + 2) = (disc r (-2) : ℂ) := by
  have h := edgeProduct_eval r r.den
  have h0 := congrArg (fun M => M 0 0) h
  have h1 := congrArg (fun M => M 1 1) h
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe] at h0 h1
  simp [disc, Matrix.trace_fin_two, map_ofNat, h0, h1]

/-- At energy -2, reaching the discriminant boundary is a polynomial
condition in the root of unity, with coefficients depending only on the denominator. -/
theorem edgeCriterion :
    ∃ P : ℕ → ℤ[X], ∀ r : ℚ, (|disc r (-2)| = 4 ∨ disc r (-2) = 0) ↔
      aeval (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) (P r.den) = 0 := by
  refine ⟨fun q => (((edgeProduct q q).trace + 2) ^ 2 - 16) * ((edgeProduct q q).trace + 2), fun r => ?_⟩
  change (|disc r (-2)| = 4 ∨ disc r (-2) = 0) ↔ aeval (rootPhase r) _ = 0
  rw [map_mul, mul_eq_zero, map_sub, map_pow, edgeTrace_eval, map_ofNat, sub_eq_zero,
    show (16 : ℂ) = 4 ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg, abs_eq (by norm_num)]
  norm_cast

theorem disc_zero : |disc 0 (-2)| < 4 ∧ disc 0 (-2) ≠ 0 := by
  have h : disc 0 (-2) = -2 := by
    unfold disc
    rw [show (0 : ℚ).den = 1 by rfl]
    norm_num [amoProduct, amoMatrix, Matrix.trace_fin_two]
  rw [h]
  norm_num

theorem disc_quarter : 4 < |disc (1 / 4) (-2)| := by
  have hc1 : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hc2 : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  have hc3 : Real.cos (2 * Real.pi * (3 / 4)) = 0 := by
    rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have h : disc (1 / 4) (-2) = -12 := by
    unfold disc
    rw [show (1 / 4 : ℚ).den = 4 by norm_num]
    norm_num [amoProduct, amoMatrix, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, hc1, hc2, hc3]
  rw [h]
  norm_num

end FluxProof
end

-- Coprime
section
namespace FluxProof

private theorem coprime_small_offset {p q d : ℕ} (hd : p.Coprime d)
    (he : q = d + 4 * p ∨ 4 * p = d + q) : p.Coprime q := by
  rcases he with h | h
  · rw [h, Nat.coprime_add_mul_right_right]
    exact hd
  · have hq := Nat.gcd_dvd_right p q
    have hp := Nat.gcd_dvd_left p q
    have hsum : p.gcd q ∣ d + q := h ▸ dvd_mul_of_dvd_right hp 4
    have hsub : p.gcd q ∣ d := (Nat.dvd_add_left hq).mp hsum
    have hdiv := Nat.dvd_gcd hp hsub
    rw [hd.gcd_eq_one] at hdiv
    exact Nat.dvd_one.mp hdiv

/-- A reduced fraction with prescribed denominator and error at most 2/q. -/
private theorem quarter_numer (q : ℕ) :
    ∃ p : ℕ, p.Coprime q ∧ 4 * p ≤ q + 8 ∧ q ≤ 4 * p + 8 := by
  let k := q / 8
  have hk : k = q / 8 := rfl
  have h2 : (2 * k + 1).Coprime 2 := Nat.coprime_two_right.mpr ⟨k, rfl⟩
  have h4 : (2 * k + 1).Coprime 4 := h2.pow_right 2
  have h8 : (2 * k + 3).Coprime 8 :=
    (Nat.coprime_two_right.mpr (show Odd (2 * k + 3) from ⟨k+1, by omega⟩)).pow_right 3
  have hm := Nat.mod_lt q (show 0 < 8 by decide)
  interval_cases h : q % 8
  · exact ⟨_, coprime_small_offset h4 (by omega), by omega, by omega⟩
  · exact ⟨2*k, coprime_small_offset (Nat.coprime_one_right _) (by omega), by omega, by omega⟩
  · exact ⟨_, coprime_small_offset h2 (by omega), by omega, by omega⟩
  · exact ⟨2*k+1, coprime_small_offset (Nat.coprime_one_right _) (by omega), by omega, by omega⟩
  · exact ⟨_, coprime_small_offset h8 (by omega), by omega, by omega⟩
  · exact ⟨2*k+1, coprime_small_offset (Nat.coprime_one_right _) (by omega), by omega, by omega⟩
  · exact ⟨_, coprime_small_offset h2 (by omega), by omega, by omega⟩
  · exact ⟨2*k+2, coprime_small_offset (Nat.coprime_one_right _) (by omega), by omega, by omega⟩

theorem near_quarter (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      ∃ p : ℕ, p.Coprime q ∧ |(p : ℝ) / q - 1 / 4| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun q hq => ?_⟩
  have hq' : 2 / ε < (q : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hq)
  have hpos : 0 < (q : ℝ) := lt_trans (by positivity) hq'
  have hlarge := (div_lt_iff₀ hε).mp hq'
  obtain ⟨p, hcop, hu, hl⟩ := quarter_numer q
  have hu' : 4 * (p : ℝ) ≤ q + 8 := by exact_mod_cast hu
  have hl' : (q : ℝ) ≤ 4 * (p : ℝ) + 8 := by exact_mod_cast hl
  refine ⟨p, hcop, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> field_simp <;> linarith

theorem no_edge_near_zero (edge : ℚ → Prop)
    (hinv : ∀ r s : ℚ, r.den = s.den → edge r → edge s)
    (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ r : ℚ, |(r : ℝ) - 1 / 4| < ε → ¬ edge r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℚ, 0 < (r : ℝ) → (r : ℝ) < δ → ¬ edge r := by
  obtain ⟨N, hN⟩ := near_quarter ε hε
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun r hr hδ he => ?_⟩
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hn : (1 : ℝ) ≤ (r.num : ℝ) := by
    have hn' := Rat.num_pos.mpr (show 0 < r by exact_mod_cast hr)
    exact_mod_cast (show (1 : ℤ) ≤ r.num by omega)
  have hbound : (N : ℝ) + 1 < r.den := by
    rw [Rat.cast_def, div_lt_div_iff₀ hd (by positivity)] at hδ
    nlinarith
  have hNr : N ≤ r.den := by
    exact_mod_cast (show (N : ℝ) ≤ r.den by linarith)
  obtain ⟨p, hcop, hp⟩ := hN r.den hNr
  have hden : ((p : ℚ) / r.den).den = r.den := by
    have h := Rat.den_div_eq_of_coprime (a := (p : ℤ)) (b := (r.den : ℤ))
      (by exact_mod_cast r.den_pos) (by simpa using hcop)
    rw [Int.cast_natCast, Int.cast_natCast] at h
    exact Int.ofNat_injective h
  exact hgap ((p : ℚ) / r.den) (by simpa using hp) (hinv r _ hden.symm he)

end FluxProof
end

-- Cyclotomic
section
namespace FluxProof

open Polynomial

/-- The reduced denominator determines the minimal polynomial of a rational phase. -/
theorem phase_zero_iff (P : ℤ[X]) {r s : ℚ} (h : r.den = s.den) :
    aeval (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) P = 0 ↔
    aeval (Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) P = 0 := by
  have hr := Complex.isPrimitiveRoot_exp_rat r
  have hs := Complex.isPrimitiveRoot_exp_rat s
  rw [minpoly.isIntegrallyClosed_dvd_iff (hr.isIntegral r.den_pos),
      minpoly.isIntegrallyClosed_dvd_iff (hs.isIntegral s.den_pos),
      ← cyclotomic_eq_minpoly hr r.den_pos, ← cyclotomic_eq_minpoly hs s.den_pos, h]

/-- The same test allows rational coefficients. -/
theorem phase_zero_iff_rat (P : ℚ[X]) {r s : ℚ} (h : r.den = s.den) :
    aeval (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) P = 0 ↔
    aeval (Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))) P = 0 := by
  rw [← minpoly.dvd_iff, ← minpoly.dvd_iff,
      ← cyclotomic_eq_minpoly_rat (Complex.isPrimitiveRoot_exp_rat r) r.den_pos,
      ← cyclotomic_eq_minpoly_rat (Complex.isPrimitiveRoot_exp_rat s) s.den_pos, h]

/-- This form plugs into the denominator invariance hypothesis of
`no_edge_near_zero`. The polynomial can depend on the denominator. -/
theorem edge_invariant_of_polynomial (edge : ℚ → Prop) (P : ℕ → ℤ[X])
    (hP : ∀ r : ℚ, edge r ↔
      aeval (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) (P r.den) = 0) :
    ∀ r s : ℚ, r.den = s.den → edge r → edge s := by
  intro r s h hr
  apply (hP s).mpr
  rw [← h]
  exact (phase_zero_iff (P r.den) h).mp ((hP r).mp hr)

end FluxProof
end

-- Partition
section
/-! A countable partition argument for the flux dependence of a spectral gap. -/

open Set Filter Topology

namespace FluxProof

section ClosedPartition

variable {ι : Type} (C : ι → Set ℝ) {lo hi : ℝ}

private def Split (lo hi : ℝ) (s : ℝ × ℝ) : Prop :=
  lo ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ hi ∧ ∀ j, s.1 ∈ C j → s.2 ∉ C j

private lemma refineSplit
    (cl : ∀ i, IsClosed (C i))
    (cover : ∀ x ∈ Icc lo hi, ∃ i, x ∈ C i)
    (uniq : ∀ x ∈ Icc lo hi, ∀ i j, x ∈ C i → x ∈ C j → i = j)
    (s : {s // Split C lo hi s}) (i : ι) :
    ∃ t : {s // Split C lo hi s},
      Icc t.val.1 t.val.2 ⊆ Icc s.val.1 s.val.2 ∧
      ∀ x ∈ Icc t.val.1 t.val.2, x ∉ C i := by
  classical
  obtain ⟨⟨a,b⟩, la, ab, bh, sep⟩ := s
  change lo ≤ a at la
  change a < b at ab
  change b ≤ hi at bh
  change ∀ j, a ∈ C j → b ∉ C j at sep
  have sub : Icc a b ⊆ Icc lo hi := Icc_subset_Icc la bh
  by_cases ne : (Icc a b ∩ C i).Nonempty
  · have hc : IsCompact (Icc a b ∩ C i) := isCompact_Icc.inter_right (cl i)
    by_cases ha : a ∈ C i
    · have hb := sep i ha
      obtain ⟨j, hj⟩ := cover b (sub (right_mem_Icc.mpr ab.le))
      obtain ⟨c,hc'⟩ := hc.exists_isGreatest ne
      have cb : c < b := lt_of_le_of_ne hc'.1.1.2 (by
        intro e
        exact hb (e ▸ hc'.1.2))
      have ex : ∃ z ∈ Ioc c b, z ∉ C j := by
        by_contra! h
        have hz : c ∈ closure (Ioc c b) := by
          rw [closure_Ioc cb.ne]
          exact left_mem_Icc.mpr cb.le
        have cj := (cl j).closure_subset (closure_mono (show Ioc c b ⊆ C j from h) hz)
        have ij := uniq c (sub hc'.1.1) i j hc'.1.2 cj
        exact hb (ij.symm ▸ hj)
      obtain ⟨z, hz, zj⟩ := ex
      have az := hc'.1.1.1.trans hz.1.le
      have zb : z < b := lt_of_le_of_ne hz.2 (by intro e; exact zj (e.symm ▸ hj))
      refine ⟨⟨(z,b), la.trans az, zb, bh, ?_⟩, Icc_subset_Icc az le_rfl, ?_⟩
      · intro k zk bk
        have kj := uniq b (sub (right_mem_Icc.mpr ab.le)) k j bk hj
        exact zj (kj ▸ zk)
      · intro x hx xi
        exact (hz.1.trans_le hx.1).not_ge (hc'.2 ⟨⟨az.trans hx.1, hx.2⟩,xi⟩)
    · obtain ⟨j,hj⟩ := cover a (sub (left_mem_Icc.mpr ab.le))
      obtain ⟨c,hc'⟩ := hc.exists_isLeast ne
      have ac : a < c := lt_of_le_of_ne hc'.1.1.1 (by
        intro e
        exact ha (e.symm ▸ hc'.1.2))
      have ex : ∃ z ∈ Ico a c, z ∉ C j := by
        by_contra! h
        have hz : c ∈ closure (Ico a c) := by
          rw [closure_Ico ac.ne]
          exact right_mem_Icc.mpr ac.le
        have cj := (cl j).closure_subset (closure_mono (show Ico a c ⊆ C j from h) hz)
        have ij := uniq c (sub hc'.1.1) i j hc'.1.2 cj
        exact ha (ij.symm ▸ hj)
      obtain ⟨z,hz,zj⟩ := ex
      have zb := hz.2.le.trans hc'.1.1.2
      have az : a < z := lt_of_le_of_ne hz.1 (by intro e; exact zj (e ▸ hj))
      refine ⟨⟨(a,z), la, az, zb.trans bh, ?_⟩, Icc_subset_Icc le_rfl zb, ?_⟩
      · intro k ak zk
        have kj := uniq a (sub (left_mem_Icc.mpr ab.le)) k j ak hj
        exact zj (kj ▸ zk)
      · intro x hx xi
        exact (hx.2.trans_lt hz.2).not_ge (hc'.2 ⟨⟨hx.1, hx.2.trans zb⟩,xi⟩)
  · exact ⟨⟨(a,b),la,ab,bh,sep⟩,Subset.rfl,fun x hx xi => ne ⟨x,hx,xi⟩⟩

/-- A real interval cannot be split into countably many disjoint closed parts. -/
theorem samePiece [Countable ι] [Nonempty ι] (lt : lo < hi)
    (cl : ∀ i, IsClosed (C i))
    (cover : ∀ x ∈ Icc lo hi, ∃ i, x ∈ C i)
    (uniq : ∀ x ∈ Icc lo hi, ∀ i j, x ∈ C i → x ∈ C j → i = j) :
    ∃ i, lo ∈ C i ∧ hi ∈ C i := by
  classical
  by_contra! sep
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  choose step sub avoid using refineSplit C cl cover uniq
  let f : ℕ → {s // Split C lo hi s} :=
    Nat.rec ⟨(lo,hi),le_rfl,lt,le_rfl,sep⟩ (fun n a => step a (e n))
  let S := fun n => Icc (f n).val.1 (f n).val.2
  have down : ∀ n, S (n+1) ⊆ S n := fun n => sub (f n) (e n)
  have ne : ∀ n, (S n).Nonempty := fun n => nonempty_Icc.mpr (f n).property.2.1.le
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S down ne isCompact_Icc (fun _ => isClosed_Icc)
  obtain ⟨i,hi'⟩ := cover x (show x ∈ S 0 from mem_iInter.mp hx 0)
  obtain ⟨n,rfl⟩ := he i
  exact avoid (f n) (e n) x (mem_iInter.mp hx (n+1)) hi'

end ClosedPartition
end FluxProof
end

-- Grid
section
namespace FluxProof

open Set Filter Topology

/-- Every sufficiently fine grid has two consecutive points in the given interval. -/
private theorem consecutive_grid {a b : ℝ} (hab : a < b) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → 0 < q ∧
      ∃ p : ℤ, a < (p : ℝ) / q ∧ ((p + 1 : ℤ) : ℝ) / q < b := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (b - a))
  refine ⟨N, fun q hq => ?_⟩
  have hd := sub_pos.mpr hab
  have hl : 2 / (b - a) < (q : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hq)
  have hpos : 0 < (q : ℝ) := lt_trans (by positivity) hl
  have hw := (div_lt_iff₀ hd).mp hl
  refine ⟨by exact_mod_cast hpos, ⌊a * q⌋ + 1, (lt_div_iff₀ hpos).mpr ?_,
    (div_lt_iff₀ hpos).mpr ?_⟩
  · push_cast
    exact Int.lt_floor_add_one _
  · push_cast
    linarith [Int.floor_le (a * q)]

/-- Integer grid values force the intercept of an integral-slope line to be integral.
We use two consecutive denominators in the same interval. -/
theorem integer_intercept {a b c : ℝ} (hab : a < b) (m : ℤ)
    (hg : ∀ (p : ℤ) (q : ℕ), 0 < q → (p : ℝ) / q ∈ Ioo a b →
      ∃ k : ℤ, (q : ℝ) * (m * ((p : ℝ) / q) + c) = (k : ℝ)) :
    ∃ n : ℤ, c = (n : ℝ) := by
  obtain ⟨N, hN⟩ := consecutive_grid hab
  have hden (q : ℕ) (hq : N ≤ q) : ∃ k : ℤ, (q : ℝ) * c = (k : ℝ) := by
    obtain ⟨hq0, p, hp, hp'⟩ := hN q hq
    have hpos : 0 < (q : ℝ) := by exact_mod_cast hq0
    have hlt : (p : ℝ) / q < ((p + 1 : ℤ) : ℝ) / q :=
      (div_lt_div_iff_of_pos_right hpos).mpr (by push_cast; linarith)
    obtain ⟨k, hk⟩ := hg p q hq0 ⟨hp, hlt.trans hp'⟩
    refine ⟨k - m * p, ?_⟩
    rw [Int.cast_sub, Int.cast_mul, ← hk]
    field_simp
    ring
  obtain ⟨k, hk⟩ := hden N le_rfl
  obtain ⟨l, hl⟩ := hden (N + 1) (by omega)
  refine ⟨l - k, ?_⟩
  rw [Int.cast_sub, ← hl, ← hk]
  push_cast
  ring

end FluxProof
end

-- Labels
section
open Set Filter Topology Polynomial

namespace FluxProof

abbrev Label := ℤ × ℤ

noncomputable def value (l : Label) (x : ℝ) := (l.1 : ℝ) * x + (l.2 : ℝ)

lemma unique_label {x : ℝ} (hx : Irrational x) {l r : Label} (h : value l x = value r x) :
    l = r := by
  unfold value at h
  have he : l.1 = r.1 := by
    by_contra ne
    have hd : (l.1 : ℝ) - (r.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
    apply hx
    refine ⟨((r.2 : ℚ) - l.2) / ((l.1 : ℚ) - r.1), ?_⟩
    push_cast
    apply (div_eq_iff hd).mpr
    linarith
  rw [he] at h
  exact Prod.ext he (by exact_mod_cast add_left_cancel h)

def labelSet (f : ℝ → ℝ) (l : Label) : Set ℝ :=
  closure {x | Irrational x ∧ f x = value l x}

lemma eq_of_mem {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} {l : Label}
    (h : x ∈ labelSet f l) : f x = value l x := by
  have hv : Continuous (value l) := by unfold value; fun_prop
  exact (closure_minimal (s := {y | Irrational y ∧ f y = value l y})
    (fun _ hy => hy.2) (isClosed_eq hf hv)) h

lemma unique_local {f : ℝ → ℝ} {l k : Label} {x : ℝ}
    (hl : x ∈ labelSet f l) (hk : ∀ᶠ y in 𝓝 x, f y = value k y) : l = k := by
  obtain ⟨y, ⟨hy, eq⟩, hky⟩ :=
    ((mem_closure_iff_frequently.mp hl).and_eventually hk).exists
  exact unique_label hy (eq.symm.trans hky)

noncomputable def piece (f : ℝ → ℝ) : Label ⊕ ℚ → Set ℝ
  | .inl l => labelSet f l
  | .inr q => {x | x = (q : ℝ) ∧ ¬ ∃ l, (q : ℝ) ∈ labelSet f l}

lemma piece_closed (f : ℝ → ℝ) (i : Label ⊕ ℚ) : IsClosed (piece f i) := by
  rcases i with l | q
  · exact isClosed_closure
  · by_cases h : ∃ l, (q : ℝ) ∈ labelSet f l
    · simp [piece, h]
    · simp [piece, h]

lemma rat_scaled {f : ℝ → ℝ} (hf : Continuous f) {q : ℚ} {l : Label}
    (h : (q : ℝ) ∈ labelSet f l) : ∃ k : ℤ, (q.den : ℝ) * f q = (k : ℝ) := by
  refine ⟨l.1 * q.num + q.den * l.2, ?_⟩
  rw [eq_of_mem hf h, value]
  push_cast
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  conv_lhs => arg 2; lhs; rhs; rw [Rat.cast_def]
  field_simp

/-- A crossing at a rational point with integer scaled height must be locally
affine. This forces a point with no integer label at every small scale. -/
theorem unlabeled {f : ℝ → ℝ} (hf : Continuous f) (hz : ∀ n : ℤ, f 0 ≠ n)
    {d : ℝ} (hd : 0 < d)
    (rat : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < d →
      (∃ k : ℤ, (q.den : ℝ) * f q = (k : ℝ)) →
      ∃ l : Label, ∀ᶠ y in 𝓝 (q : ℝ), f y = value l y) :
    ∃ x : ℝ, 0 < x ∧ x < d ∧ Irrational x ∧ ∀ l, f x ≠ value l x := by
  classical
  have h0 : ∀ l, (0 : ℝ) ∉ labelSet f l := by
    intro l h
    exact hz l.2 (by simpa [value] using eq_of_mem hf h)
  have half : 0 < d / 2 := by linarith
  by_contra! hn
  have cover : ∀ x ∈ Icc 0 (d / 2), ∃ i, x ∈ piece f i := by
    intro x hx
    by_cases hit : ∃ l, x ∈ labelSet f l
    · obtain ⟨l, h⟩ := hit
      exact ⟨.inl l, h⟩
    by_cases hx' : Irrational x
    · have xp : 0 < x := lt_of_le_of_ne hx.1 (by intro h; subst x; simp at hx')
      obtain ⟨l, hl⟩ := hn x xp (hx.2.trans_lt (by linarith)) hx'
      exact (hit ⟨l, subset_closure ⟨hx', hl⟩⟩).elim
    · obtain ⟨q,rfl⟩ := not_not.mp (show ¬ ¬ x ∈ range (Rat.cast : ℚ → ℝ) from hx')
      exact ⟨.inr q, rfl, hit⟩
  have uniq : ∀ x ∈ Icc 0 (d / 2), ∀ i j, x ∈ piece f i → x ∈ piece f j → i = j := by
    intro x hx i j hi hj
    rcases i with l | p <;> rcases j with r | q
    · apply congrArg Sum.inl
      change x ∈ labelSet f l at hi
      change x ∈ labelSet f r at hj
      by_cases ira : Irrational x
      · exact unique_label ira ((eq_of_mem hf hi).symm.trans (eq_of_mem hf hj))
      obtain ⟨q,rfl⟩ := not_not.mp (show ¬ ¬ x ∈ range (Rat.cast : ℚ → ℝ) from ira)
      have qp := lt_of_le_of_ne hx.1 (by intro h; exact h0 l (h.symm ▸ hi))
      obtain ⟨k, hk⟩ := rat q qp (hx.2.trans_lt (by linarith)) (rat_scaled hf hi)
      exact (unique_local hi hk).trans (unique_local hj hk).symm
    · obtain ⟨rfl, miss⟩ := hj
      exact (miss ⟨l,hi⟩).elim
    · obtain ⟨rfl, miss⟩ := hi
      exact (miss ⟨r,hj⟩).elim
    · exact congrArg Sum.inr (Rat.cast_injective (hi.1.symm.trans hj.1))
  obtain ⟨i, hi, hj⟩ := samePiece (piece f) half (piece_closed f) cover uniq
  rcases i with l | q
  · exact h0 l hi
  · exact half.ne (hi.1.trans hj.1.symm)

end FluxProof
end

-- Bands
section
open Set Filter Topology Polynomial

namespace FluxProof

def graph (D : ℚ → ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r : ℚ, z.1 = (r : ℝ) ∧ |D r z.2| ≤ 4}

def bands (D : ℚ → ℝ → ℝ) (a : ℝ) : Set ℝ :=
  {E | (a,E) ∈ closure (graph D)}

lemma large_den {a : ℝ} (ha : Irrational a) (N : ℕ) :
    ∀ᶠ b : ℝ in 𝓝 a, ∀ r : ℚ, b = (r : ℝ) → N < r.den := by
  have hall : ∀ᶠ b in 𝓝 a, ∀ n ∈ Finset.Icc 1 N,
      (n : ℝ) * b ∉ range (Int.cast : ℤ → ℝ) := by
    apply (Finset.eventually_all _).mpr
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by
      have := (Finset.mem_Icc.mp hn).1
      omega)
    have no : (n : ℝ) * a ∉ range (Int.cast : ℤ → ℝ) := by
      rintro ⟨k,h⟩
      apply ha
      refine ⟨(k : ℚ) / n, ?_⟩
      push_cast
      exact (div_eq_iff hn').mpr (h.trans (mul_comm _ _))
    exact (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (Real.isOpen_compl_range_intCast.mem_nhds no)
  filter_upwards [hall] with b hb r eq
  by_contra! h
  apply hb r.den (Finset.mem_Icc.mpr ⟨r.den_pos, h⟩)
  refine ⟨r.num, ?_⟩
  have ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [eq, Rat.cast_def, mul_div_cancel₀ _ ne]

lemma approximants {D : ℚ → ℝ → ℝ} {a E : ℝ} (ha : Irrational a) (he : E ∈ bands D a)
    {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ r : ℚ, ∃ w : ℝ, N < r.den ∧ |(r : ℝ) - a| < δ ∧ |w - E| < δ ∧ |D r w| ≤ 4 := by
  have close : ∀ᶠ z : ℝ × ℝ in 𝓝 (a,E),
      |z.1 - a| < δ ∧ |z.2 - E| < δ ∧ ∀ r : ℚ, z.1 = (r : ℝ) → N < r.den := by
    have h1 := (continuous_fst.tendsto (a,E)).eventually (large_den ha N)
    filter_upwards [h1, Metric.ball_mem_nhds (a,E) hδ] with z hz hz'
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hz'
    exact ⟨hz'.1,hz'.2,hz⟩
  obtain ⟨z, ⟨r,hr,hw⟩,h1,h2,h3⟩ :=
    ((mem_closure_iff_frequently.mp he).and_eventually close).exists
  exact ⟨r,z.2,h3 _ hr,hr ▸ h1,h2,hw⟩

/-- Gap properties of the averaged angular displacement. -/
structure Counting (D : ℚ → ℝ → ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (F (-2))
  interior : ∀ r : ℚ, |D r (-2)| < 4 → D r (-2) ≠ 0 → ∀ k : ℤ,
    (r.den : ℝ) * F (-2) r ≠ (k : ℝ)
  out : ∀ r : ℚ, 4 < |D r (-2)| → (-2 : ℝ) ∉ bands D r
  stable : ∀ r : ℚ, 4 < |D r (-2)| →
    ∃ l : Label, ∀ᶠ y in 𝓝 (r : ℝ), F (-2) y = value l y
  flat : ∀ a t : ℝ, -2 < t → (∀ E ∈ Ioc (-2) t, E ∉ bands D a) → F (-2) a = F t a
  labeled : ∀ a t : ℝ, t ∉ bands D a → ∃ l : Label, F t a = value l a

variable {D : ℚ → ℝ → ℝ} {F : ℝ → ℝ → ℝ}

theorem fixed_frequency (h : Counting D F)
    (hzero : |D 0 (-2)| < 4) (hnz : D 0 (-2) ≠ 0) (hquarter : 4 < |D (1/4) (-2)|)
    (P : ℕ → ℤ[X]) (hP : ∀ r : ℚ, (|D r (-2)| = 4 ∨ D r (-2) = 0) ↔
      aeval (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) (P r.den) = 0)
    (bound : ℝ) (hb : 0 < bound) :
    ∃ a : ℝ, 0 < a ∧ a < bound ∧ Irrational a ∧
      ∀ ε : ℝ, 0 < ε → ∃ E ∈ bands D a, -2 < E ∧ E < -2 + ε := by
  have gap : ((1/4 : ℝ),(-2 : ℝ)) ∉ closure (graph D) := by
    simpa [bands] using h.out (1/4) hquarter
  obtain ⟨ε,hε,hgap⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ gap
  have avoids : ∀ r : ℚ, |(r : ℝ) - 1/4| < ε → ¬ (|D r (-2)| = 4 ∨ D r (-2) = 0) := by
    intro r hr eq
    have ball : ((r : ℝ),(-2 : ℝ)) ∈ Metric.ball ((1/4 : ℝ),(-2 : ℝ)) ε := by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, hε] using hr
    apply hgap ball
    apply subset_closure
    refine ⟨r,rfl,?_⟩
    rcases eq with eq | eq
    · exact eq.le
    · simp [eq]
  obtain ⟨d,hd,cut⟩ := no_edge_near_zero _ (edge_invariant_of_polynomial _ P hP) ε hε avoids
  have nz : ∀ n : ℤ, F (-2) 0 ≠ (n : ℝ) := by
    intro n
    simpa using h.interior 0 hzero hnz n
  have rat : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < min d bound →
      (∃ k : ℤ, (q.den : ℝ) * F (-2) q = (k : ℝ)) →
      ∃ l : Label, ∀ᶠ y in 𝓝 (q : ℝ), F (-2) y = value l y := by
    rintro r hr hr' ⟨k,hk⟩
    have outside : 4 < |D r (-2)| := by
      rcases lt_trichotomy |D r (-2)| 4 with ht|ht|ht
      · exact (h.interior r ht (fun eq => cut r hr (lt_min_iff.mp hr').1 (.inr eq)) k hk).elim
      · exact (cut r hr (lt_min_iff.mp hr').1 (.inl ht)).elim
      · exact ht
    exact h.stable r outside
  obtain ⟨a,ha,ha',irr,no⟩ := unlabeled h.cont nz (lt_min hd hb) rat
  refine ⟨a,ha,(lt_min_iff.mp ha').2,irr,?_⟩
  intro e he
  by_contra miss
  let t := -2 + e/2
  have gt : -2 < t := by unfold t; linarith
  have free : ∀ E ∈ Ioc (-2) t, E ∉ bands D a := by
    intro E hE h'
    exact miss ⟨E,h',hE.1,hE.2.trans_lt (by unfold t; linarith)⟩
  obtain ⟨l,hl⟩ := h.labeled a t (free t (right_mem_Ioc.mpr gt))
  exact no l ((h.flat a t gt free).trans hl)

end FluxProof
end

-- Step
section
namespace FluxProof

open Real

/-- The image of the unit vector, expressed in coordinates relative to
its rotation by a quarter turn. This avoids a discontinuity in the argument. -/
private noncomputable def relative (T u : ℝ) : ℂ :=
  ⟨1 - T * cos (π * u) * sin (π * u), -T * cos (π * u) ^ 2⟩

private lemma relative_slit (T u : ℝ) : relative T u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : T = 0
  · left
    simp [relative, h]
  by_cases hc : cos (π * u) = 0
  · left
    simp [relative, hc]
  right
  exact mul_ne_zero (neg_ne_zero.mpr h) (pow_ne_zero _ hc)

private lemma relative_cont : Continuous (fun z : ℝ × ℝ => relative z.1 z.2) := by
  have h : ∀ T u, relative T u =
      ((1 - T * cos (π * u) * sin (π * u) : ℝ) : ℂ) +
      ((-T * cos (π * u) ^ 2 : ℝ) : ℂ) * Complex.I := by
    intro T u
    exact (Complex.re_add_im (relative T u)).symm
  simp only [h]
  fun_prop

private noncomputable def rawStep (T u : ℝ) : ℝ :=
  u + 1 / 2 + (relative T u).arg / π

private lemma raw_cont : Continuous (fun z : ℝ × ℝ => rawStep z.1 z.2) := by
  have hc : Continuous (fun z : ℝ × ℝ => (relative z.1 z.2).arg) :=
    Complex.continuousOn_arg.comp_continuous relative_cont (fun z => relative_slit z.1 z.2)
  unfold rawStep
  exact (continuous_snd.add continuous_const).add (hc.div_const π)

private lemma raw_add_one (T u : ℝ) : rawStep T (u + 1) = rawStep T u + 1 := by
  have h : relative T (u + 1) = relative T u := by
    apply Complex.ext <;> simp [relative, mul_add, Real.sin_add_pi, Real.cos_add_pi]
  unfold rawStep
  rw [h]
  ring

private lemma raw_vec (T u : ℝ) :
    ∃ d : ℝ, 0 < d ∧
      T * cos (π * u) - sin (π * u) = d * cos (π * rawStep T u) ∧
      cos (π * u) = d * sin (π * rawStep T u) := by
  refine ⟨‖relative T u‖, norm_pos_iff.mpr (Complex.slitPlane_ne_zero (relative_slit T u)), ?_⟩
  have h : π * rawStep T u = π * u + π / 2 + (relative T u).arg := by
    unfold rawStep
    field_simp
  rw [h, Real.sin_add, Real.cos_add, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  have hc := Complex.norm_mul_cos_arg (relative T u)
  have hs := Complex.norm_mul_sin_arg (relative T u)
  change ‖relative T u‖ * cos (relative T u).arg = 1 - T * cos (π * u) * sin (π * u) at hc
  change ‖relative T u‖ * sin (relative T u).arg = -T * cos (π * u) ^ 2 at hs
  constructor
  · linear_combination sin (π * u) * hc + cos (π * u) * hs -
      T * cos (π * u) * Real.sin_sq_add_cos_sq (π * u)
  · linear_combination -cos (π * u) * hc + sin (π * u) * hs

private lemma raw_det (T S u v : ℝ) :
    ∃ d : ℝ, 0 < d ∧ d * sin (π * (rawStep T u - rawStep S v)) =
      (S - T) * cos (π * u) * cos (π * v) + sin (π * (u - v)) := by
  obtain ⟨d, hd, hc, hs⟩ := raw_vec T u
  obtain ⟨e, he, hc', hs'⟩ := raw_vec S v
  refine ⟨d * e, mul_pos hd he, ?_⟩
  rw [mul_sub, Real.sin_sub, mul_sub π, Real.sin_sub]
  calc
    _ = (d * sin (π * rawStep T u)) * (e * cos (π * rawStep S v)) -
        (d * cos (π * rawStep T u)) * (e * sin (π * rawStep S v)) := by ring
    _ = _ := by rw [← hs, ← hc', ← hc, ← hs']; ring

private lemma raw_inj (T : ℝ) : Function.Injective (rawStep T) := by
  intro u v huv
  obtain ⟨d, _, hdet⟩ := raw_det T T u v
  have hs : sin (π * (u - v)) = 0 := by
    simpa only [huv, sub_self, mul_zero, Real.sin_zero, zero_mul, zero_add, eq_comm] using hdet
  have h : relative T u = relative T v := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hs with hc | hc <;>
      apply Complex.ext <;>
      simp [relative, show π * u = π * (u - v) + π * v by ring, Real.cos_add, Real.sin_add, hs, hc]
  unfold rawStep at huv
  rw [h] at huv
  linarith

private lemma raw_mono (T : ℝ) : Monotone (rawStep T) := by
  have hc : Continuous (rawStep T) := raw_cont.comp (continuous_const.prodMk continuous_id)
  rcases hc.strictMono_of_inj (raw_inj T) with h | h
  · exact h.monotone
  · have h' := h (show (0 : ℝ) < 0 + 1 by norm_num)
    rw [raw_add_one] at h'
    linarith

/-- A continuous choice of projective lift for the transfer matrix with
top row (T, -1) and bottom row (1, 0). One turn represents an angle of π. -/
noncomputable def stepLift (T : ℝ) : CircleDeg1Lift where
  toFun := rawStep T
  monotone' := raw_mono T
  map_add_one' := raw_add_one T

theorem step_cont : Continuous (fun z : ℝ × ℝ => stepLift z.1 z.2) := raw_cont

theorem step_vec (T u : ℝ) :
    ∃ d : ℝ, 0 < d ∧
      T * Real.cos (Real.pi * u) - Real.sin (Real.pi * u) =
        d * Real.cos (Real.pi * stepLift T u) ∧
      Real.cos (Real.pi * u) = d * Real.sin (Real.pi * stepLift T u) :=
  raw_vec T u

theorem step_anti (u : ℝ) : Antitone (fun T => stepLift T u) := by
  intro S T hST
  change rawStep T u ≤ rawStep S u
  by_contra! h
  let f : ℝ → ℝ := fun t => rawStep t u - rawStep S u
  have hf : Continuous f :=
    (raw_cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const
  have hpos : 0 < f T := sub_pos.mpr h
  let y := min (f T) (1 / 2)
  have hy : 0 < y := lt_min hpos (by norm_num)
  have hlt : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hS : f S = 0 := sub_self _
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hST hf.continuousOn
    (show y ∈ Set.Icc (f S) (f T) from ⟨hS ▸ hy.le, min_le_left _ _⟩)
  obtain ⟨d, hd, hdet⟩ := raw_det t S u u
  change rawStep t u - rawStep S u = y at hty
  rw [hty, sub_self, mul_zero, Real.sin_zero, add_zero, mul_assoc, ← sq] at hdet
  have hs : 0 < sin (π * y) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy)
    (mul_lt_of_lt_one_right Real.pi_pos hlt)
  exact (mul_pos hd hs).not_ge (hdet.trans_le
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (sq_nonneg _)))

end FluxProof
end

-- Drift
section
open Filter MeasureTheory Topology

namespace FluxProof
noncomputable section

def phaseIter (B : ℝ → CircleDeg1Lift) (a x : ℝ) : ℕ → CircleDeg1Lift
  | 0 => 1
  | n+1 => B (x + (n:ℝ)*a) * phaseIter B a x n

def drift (B : ℝ → CircleDeg1Lift) (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, phaseIter B a x n 0

def rot (B : ℝ → CircleDeg1Lift) (a : ℝ) : ℝ :=
  sSup ((fun n : ℕ => (drift B a n - 1) / n) '' Set.Ici 1)

variable {B : ℝ → CircleDeg1Lift}

lemma phaseIter_add (B : ℝ → CircleDeg1Lift) (a x : ℝ) (m n : ℕ) :
    phaseIter B a x (m+n) = phaseIter B a (x+m*a) n * phaseIter B a x m := by
  induction n with
  | zero => simp [phaseIter]
  | succ n ih =>
    rw [← add_assoc, phaseIter, ih, phaseIter, mul_assoc, Nat.cast_add, add_mul, add_assoc]

lemma phaseIter_periodic (hp : Function.Periodic B 1) (a : ℝ) (n : ℕ) :
    Function.Periodic (fun x => phaseIter B a x n) 1 := by
  intro x
  induction n with
  | zero => rfl
  | succ n ih => simp only [phaseIter, ih, add_right_comm x 1, hp _]

lemma continuous_phaseIter (hc : Continuous fun z : ℝ × ℝ => B z.1 z.2) (a : ℝ) (n : ℕ) :
    Continuous fun z : ℝ × ℝ => phaseIter B a z.1 n z.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    exact hc.comp ((continuous_fst.add continuous_const).prodMk ih)

private lemma contI (hc : Continuous fun z : ℝ × ℝ => B z.1 z.2) (a : ℝ) (n : ℕ) :
    Continuous fun x => phaseIter B a x n 0 :=
  (continuous_phaseIter hc a n).comp (continuous_id.prodMk continuous_const)

lemma drift_add (hp : Function.Periodic B 1) (hc : Continuous fun z : ℝ × ℝ => B z.1 z.2)
    (a : ℝ) (m n : ℕ) : |drift B a (m+n) - (drift B a n + drift B a m)| ≤ 1 := by
  have hs : (∫ x in (0:ℝ)..1, phaseIter B a (x+m*a) n 0) = drift B a n := by
    have h : Function.Periodic (fun x => phaseIter B a x n 0) 1 := fun x =>
      congrArg (fun f : CircleDeg1Lift => f 0) (phaseIter_periodic hp a n x)
    rw [intervalIntegral.integral_comp_add_right (fun x => phaseIter B a x n 0), zero_add,
      drift, add_comm 1]
    simpa using h.intervalIntegral_add_eq (m*a) 0
  have hi : IntervalIntegrable (fun x => phaseIter B a (x+m*a) n 0) volume 0 1 :=
    ((contI hc a n).comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have hj := (contI hc a m).intervalIntegrable (μ := volume) 0 1
  have hk := (contI hc a (m+n)).intervalIntegrable (μ := volume) 0 1
  rw [← hs, drift, drift, ← intervalIntegral.integral_add hi hj,
    ← intervalIntegral.integral_sub hk (hi.add hj), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  intro x _
  rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm, phaseIter_add]
  exact (CircleDeg1Lift.dist_map_map_zero_lt _ _).le

lemma drift_estimate (hp : Function.Periodic B 1) (hc : Continuous fun z : ℝ × ℝ => B z.1 z.2)
    (a : ℝ) (n : ℕ) : |drift B a n - n * rot B a| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [drift, phaseIter]
  have bound (k m : ℕ) : |drift B a (k*m) - k*drift B a m| ≤ k := by
    induction k with
    | zero => simp [drift, phaseIter]
    | succ k ih =>
      rw [Nat.succ_mul, Nat.cast_succ, abs_le]
      have h := abs_le.mp (drift_add hp hc a (k*m) m)
      rw [abs_le] at ih
      constructor <;> linarith
  let s := (fun k : ℕ => (drift B a k - 1) / k) '' Set.Ici 1
  have hu : (drift B a n + 1) / n ∈ upperBounds s := by
    rintro _ ⟨k,hk,rfl⟩
    have hk' : 0 < k := hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := (abs_le.mp (bound n k)).1
    rw [Nat.mul_comm] at h
    linarith [(abs_le.mp (bound k n)).2]
  have hmem : (drift B a n - 1) / n ∈ s := ⟨n, Nat.pos_of_ne_zero hn, rfl⟩
  have h1 := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (le_csSup ⟨_,hu⟩ hmem)
  have h2 := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp (csSup_le ⟨_,hmem⟩ hu)
  change |drift B a n - n * sSup s| ≤ 1
  rw [abs_le]
  constructor <;> linarith

private lemma approx_uniform {X : Type*} {F : ℕ → X → ℝ} {f : X → ℝ}
    (h : ∀ n x, |F n x - n * f x| ≤ 1) :
    TendstoUniformly (fun n x => F n x / n) f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)] with n hn hn'
  intro x
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  refine lt_of_le_of_lt ?_ hn'
  rw [dist_comm, Real.dist_eq, div_sub' hnR.ne', abs_div, abs_of_pos hnR]
  exact div_le_div_of_nonneg_right (h n x) hnR.le

lemma continuous_rot (B : ℝ → ℝ → CircleDeg1Lift) (hp : ∀ E, Function.Periodic (B E) 1)
    (hc : Continuous fun z : ℝ × ℝ × ℝ => B z.1 z.2.1 z.2.2) :
    Continuous fun z : ℝ × ℝ => rot (B z.2) z.1 := by
  have h (E : ℝ) : Continuous fun z : ℝ × ℝ => B E z.1 z.2 :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hlim := approx_uniform (F := fun n (z : ℝ × ℝ) => drift (B z.2) z.1 n)
    (f := fun z : ℝ × ℝ => rot (B z.2) z.1) (fun n z => drift_estimate (hp z.2) (h z.2) z.1 n)
  apply hlim.continuous
  refine (Eventually.of_forall fun n => Continuous.div_const ?_ _).frequently
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : ℝ × ℝ) (x : ℝ) => phaseIter (B z.2) z.1 x n 0)
  change Continuous fun p : (ℝ × ℝ) × ℝ => phaseIter (B p.1.2) p.1.1 p.2 n 0
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact hc.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_snd.add (continuous_const.mul (continuous_fst.comp continuous_fst))).prodMk ih))

lemma phaseIter_pow (hp : Function.Periodic B 1) (p : ℤ) {q : ℕ} (hq : 0 < q)
    (x : ℝ) (m : ℕ) :
    phaseIter B (p / (q : ℝ)) x (m*q) = phaseIter B (p / (q : ℝ)) x q ^ m := by
  induction m with
  | zero => simp [phaseIter]
  | succ m ih =>
    rw [Nat.succ_mul, phaseIter_add, ih, pow_succ']
    have heq : ((m*q : ℕ) : ℝ) * (p / (q:ℝ)) = ((m*p : ℤ) : ℝ) * 1 := by
      push_cast
      field_simp
    rw [heq]
    exact congrArg (· * phaseIter B ((p:ℝ) / q) x q ^ m)
      ((phaseIter_periodic hp ((p:ℝ) / q) q).int_mul (m*p) x)

lemma rot_rat (hp : Function.Periodic B 1) (hc : Continuous fun z : ℝ × ℝ => B z.1 z.2)
    (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (q:ℝ) * rot B ((p:ℝ) / q) =
      ∫ x in (0:ℝ)..1, (phaseIter B ((p:ℝ) / q) x q).translationNumber := by
  let a := (p:ℝ) / q
  have hlim := approx_uniform (F := fun n x => phaseIter B a x (n*q) 0)
    (f := fun x => (phaseIter B a x q).translationNumber) (by
      intro n x
      rw [← Real.dist_eq, show a = (p:ℝ) / q from rfl, phaseIter_pow hp p hq]
      exact CircleDeg1Lift.dist_pow_map_zero_mul_translationNumber_le _ _)
  have hi := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ := volume) (a := 0) (b := 1)
    (Eventually.of_forall fun n => ((contI hc a (n*q)).div_const _).continuousOn)
    (hlim.tendstoUniformlyOn)
  simp only [intervalIntegral.integral_div] at hi
  have hl := approx_uniform (F := fun n (_ : Unit) => drift B a (n*q))
    (f := fun _ => (q:ℝ) * rot B a) (by
      intro n _
      simpa only [Nat.cast_mul, mul_assoc] using drift_estimate hp hc a (n*q))
  exact tendsto_nhds_unique (hl.tendsto_at ()) hi

lemma continuous_trans {X : Type*} [TopologicalSpace X] {G : X → CircleDeg1Lift}
    (hc : Continuous fun z : X × ℝ => G z.1 z.2) :
    Continuous fun z => (G z).translationNumber := by
  have hlim := approx_uniform (F := fun n x => (G x ^ n) 0)
    (f := fun x => (G x).translationNumber) (by
      intro n x
      rw [← Real.dist_eq]
      exact CircleDeg1Lift.dist_pow_map_zero_mul_translationNumber_le _ _)
  apply hlim.continuous
  refine (Eventually.of_forall fun n => Continuous.div_const ?_ _).frequently
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [pow_succ']
    exact hc.comp (continuous_id.prodMk ih)

theorem period_trans (hp : Function.Periodic B 1) (r : ℚ) :
    Function.Periodic (fun x => (phaseIter B (r:ℝ) x r.den).translationNumber)
      (1 / (r.den : ℝ)) := by
  let T := fun x => (phaseIter B (r:ℝ) x r.den).translationNumber
  have h1 : Function.Periodic T 1 := fun x =>
    congrArg CircleDeg1Lift.translationNumber (phaseIter_periodic hp (r:ℝ) r.den x)
  have hr : Function.Periodic T (r:ℝ) := by
    intro x
    apply Eq.symm
    apply CircleDeg1Lift.translationNumber_eq_of_semiconjBy (f := B x)
    have hq : (r.den:ℝ) * (r:ℝ) = (r.num:ℝ) := by
      rw [Rat.cast_def, mul_div_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
    have hx : B (x + (r.num:ℝ)) = B x := by simpa using hp.int_mul r.num x
    have h := phaseIter_add B (r:ℝ) x 1 r.den
    rw [Nat.add_comm, phaseIter, hq, hx] at h
    simpa [phaseIter, SemiconjBy] using h
  have cop : IsCoprime r.num (r.den:ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by simp [Int.gcd_def, r.reduced.gcd_eq_one])
  obtain ⟨u,v,h⟩ := cop
  have heq : 1 / (r.den:ℝ) = (u:ℝ)*r + (v:ℝ)*1 := by
    have h' : (u:ℝ)*r.num + (v:ℝ)*r.den = 1 := by exact_mod_cast h
    have hne : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    rw [Rat.cast_def]
    field_simp
    linarith
  rw [heq]
  exact (hr.int_mul u).add_period (h1.int_mul v)

end
end FluxProof
end

-- Trap
section
namespace FluxProof
noncomputable section

def Trap (B : ℝ → CircleDeg1Lift) (a : ℝ) (q : ℕ) (u : ℝ → ℝ) (k : ℤ) : Prop :=
  (∀ x, phaseIter B a x q (u x) > u (x + q*a) + k ∧
    phaseIter B a x q (u x + 1/2) < u (x + q*a) + 1/2 + k) ∨
  (∀ x, phaseIter B a x q (u x) < u (x + q*a) + k ∧
    phaseIter B a x q (u x + 1/2) > u (x + q*a) + 1/2 + k)

variable {B : ℝ → CircleDeg1Lift} {u : ℝ → ℝ} {a : ℝ} {m k : ℤ} {q : ℕ}

private lemma repeat_bounds (s t : ℝ)
    (h : ∀ x, u (x + q*a) + s + k < phaseIter B a x q (u x + s) ∧
      phaseIter B a x q (u x + t) < u (x + q*a) + t + k)
    (x : ℝ) {n : ℕ} (hn : 0 < n) :
    u (x + ↑(n*q)*a) + s + ↑((n : ℤ)*k) < phaseIter B a x (n*q) (u x + s) ∧
    phaseIter B a x (n*q) (u x + t) < u (x + ↑(n*q)*a) + t + ↑((n : ℤ)*k) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h x
  | succ n hn ih =>
    let y := x + ↑(n*q)*a
    let f := phaseIter B a y q
    have l := f.mono ih.1.le
    have r := f.mono ih.2.le
    rw [CircleDeg1Lift.map_add_int] at l r
    rw [Nat.succ_mul, phaseIter_add, Nat.cast_add, add_mul, ← add_assoc,
      CircleDeg1Lift.mul_apply, CircleDeg1Lift.mul_apply]
    change f (phaseIter B a x (n*q) (u x + s)) > u (y + q*a) + s + ↑(((n+1 : ℕ):ℤ)*k) ∧
      f (phaseIter B a x (n*q) (u x + t)) < u (y + q*a) + t + ↑(((n+1 : ℕ):ℤ)*k)
    have h' : u (y + q*a) + s + k < f (u y + s) ∧ f (u y + t) < u (y + q*a) + t + k := h y
    change f (u y + s) + ↑((n:ℤ)*k) ≤ _ at l
    change _ ≤ f (u y + t) + ↑((n:ℤ)*k) at r
    push_cast at l r ⊢
    constructor <;> linarith only [l,r,h'.1,h'.2]

variable {r : ℚ}

private lemma rat_bounds (hp : Function.Periodic B 1)
    (hu : ∀ x, u (x+1) = u x + m) (s t : ℝ)
    (h : ∀ x, u (x + q*(r:ℝ)) + s + k < phaseIter B (r:ℝ) x q (u x + s) ∧
      phaseIter B (r:ℝ) x q (u x + t) < u (x + q*(r:ℝ)) + t + k) (x : ℝ) :
    let T := phaseIter B (r:ℝ) x r.den
    let c : ℤ := q*m*r.num + k*r.den
    u x + s + c < (T ^ q) (u x + s) ∧ (T ^ q) (u x + t) < u x + t + c := by
  have he : Function.Periodic (fun z => u z - m*z) 1 := by
    intro z
    dsimp
    rw [hu]
    ring
  have hs : u (x + ↑(r.den*q)*(r:ℝ)) = u x + (m:ℝ)*(q*r.num) := by
    have h1 := he.int_mul ((q:ℤ)*r.num) x
    push_cast at h1
    rw [mul_one] at h1
    have hr : ↑(r.den*q)*(r:ℝ) = (q:ℝ)*r.num := by
      have hne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
      rw [Nat.cast_mul, Rat.cast_def]
      field_simp
    rw [hr]
    linarith
  have hpow : phaseIter B (r:ℝ) x (r.den*q) = phaseIter B (r:ℝ) x r.den ^ q := by
    rw [Nat.mul_comm, Rat.cast_def, phaseIter_pow hp r.num r.den_pos]
  have hl := repeat_bounds s t h x r.den_pos
  rw [hs, hpow] at hl
  dsimp
  push_cast at hl ⊢
  constructor <;> linarith only [hl.1,hl.2]

theorem Trap.cross (ht : Trap B (r:ℝ) q u k) (hp : Function.Periodic B 1)
    (hu : ∀ x, u (x+1) = u x + m) (x : ℝ) :
    let T := phaseIter B (r:ℝ) x r.den
    let c : ℤ := q*m*r.num + k*r.den
    ((T ^ q) (u x) > u x + c ∧ (T ^ q) (u x + 1/2) < u x + 1/2 + c) ∨
    ((T ^ q) (u x) < u x + c ∧ (T ^ q) (u x + 1/2) > u x + 1/2 + c) := by
  rcases ht with h|h
  · left
    simpa only [add_zero] using rat_bounds (q := q) (r := r) (k := k) hp hu 0 (1/2)
      (by simpa only [add_zero] using h) x
  · right
    have g := rat_bounds (q := q) (r := r) (k := k) hp hu (1/2) 0
      (fun y => by simpa only [add_zero] using (h y).symm) x
    simpa only [add_zero] using g.symm

theorem Trap.trans_eq (ht : Trap B (r:ℝ) q u k) (hp : Function.Periodic B 1)
    (hu : ∀ x, u (x+1) = u x + m) (hq : 0 < q) (x : ℝ) :
    (phaseIter B (r:ℝ) x r.den).translationNumber = ((q*m*r.num+k*r.den : ℤ) : ℝ) / q := by
  rw [eq_div_iff (by positivity : (q:ℝ) ≠ 0), mul_comm,
    ← CircleDeg1Lift.translationNumber_pow]
  let F := phaseIter B (r:ℝ) x r.den ^ q
  rcases ht.cross hp hu x with h|h
  · exact le_antisymm (F.translationNumber_le_of_le_add_int h.2.le)
      (F.le_translationNumber_of_add_int_le h.1.le)
  · exact le_antisymm (F.translationNumber_le_of_le_add_int h.1.le)
      (F.le_translationNumber_of_add_int_le h.2.le)

theorem Trap.rot_eq (ht : Trap B (r:ℝ) q u k) (hp : Function.Periodic B 1)
    (hc : Continuous fun z : ℝ × ℝ => B z.1 z.2)
    (hu : ∀ x, u (x+1) = u x + m) (hq : 0 < q) :
    rot B r = m*(r:ℝ) + (k:ℝ)/q := by
  have hs := rot_rat hp hc r.num r.den_pos
  rw [← Rat.cast_def] at hs
  simp only [ht.trans_eq hp hu hq, intervalIntegral.integral_const, sub_zero, one_smul] at hs
  have hne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  apply mul_left_cancel₀ hne
  rw [hs, Rat.cast_def]
  push_cast
  field_simp

end
end FluxProof
end

-- Angular
section
open Filter Set Topology MeasureTheory

namespace FluxProof
noncomputable section

def steps (t x : ℝ) : CircleDeg1Lift := stepLift (t - 2 * Real.cos (2 * Real.pi * x))

def countAt (t a : ℝ) : ℝ := rot (steps t) a

theorem stepPeriodic (t : ℝ) : Function.Periodic (steps t) 1 := by
  intro x
  simp only [steps, mul_add, mul_one, Real.cos_add_two_pi]

theorem stepsCont : Continuous fun z : ℝ × ℝ × ℝ => steps z.1 z.2.1 z.2.2 :=
  step_cont.comp (f := fun z : ℝ × ℝ × ℝ =>
    (z.1 - 2 * Real.cos (2 * Real.pi * z.2.1), z.2.2)) (by fun_prop)

theorem stepsC (t : ℝ) : Continuous fun z : ℝ × ℝ => steps t z.1 z.2 :=
  stepsCont.comp (continuous_const.prodMk continuous_id)

theorem countCont : Continuous fun z : ℝ × ℝ => countAt z.2 z.1 :=
  continuous_rot steps stepPeriodic stepsCont

theorem countAngle (t : ℝ) : Continuous (countAt t) :=
  countCont.comp (f := fun a : ℝ => (a,t)) (by fun_prop)

theorem countEnergy (a : ℝ) : Continuous fun t => countAt t a :=
  countCont.comp (f := fun t : ℝ => (a,t)) (by fun_prop)

theorem iterCont {X : Type*} [TopologicalSpace X] {a t x u : X → ℝ}
    (ha : Continuous a) (ht : Continuous t) (hx : Continuous x) (hu : Continuous u) (n : ℕ) :
    Continuous fun z => phaseIter (steps (t z)) (a z) (x z) n (u z) := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    exact stepsCont.comp (ht.prodMk ((hx.add (continuous_const.mul ha)).prodMk ih))

private lemma compareSteps (a b t s x : ℝ) (n : ℕ)
    (h : 4 * Real.pi * n * |a-b| ≤ s - t) :
    phaseIter (steps s) a x n 0 ≤ phaseIter (steps t) b x n 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h' : 4 * Real.pi * n * |a-b| ≤ s - t := by
      push_cast at h
      nlinarith [show 0 ≤ Real.pi * |a-b| by positivity]
    rw [phaseIter, phaseIter, CircleDeg1Lift.mul_apply, CircleDeg1Lift.mul_apply]
    refine le_trans ((steps s _).monotone (ih h')) (step_anti _ ?_)
    have ub := Real.abs_cos_sub_cos_le (2*Real.pi*(x+n*a)) (2*Real.pi*(x+n*b))
    rw [show 2*Real.pi*(x+n*a)-2*Real.pi*(x+n*b) = 2*Real.pi*n*(a-b) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*n)] at ub
    linarith [(abs_le.mp ub).2]

theorem compareCounts (a b t s : ℝ) (n : ℕ)
    (h : 4 * Real.pi * n * |a-b| ≤ s - t) :
    n * countAt s a ≤ n * countAt t b + 2 := by
  have le : drift (steps s) a n ≤ drift (steps t) b n := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (iterCont continuous_const continuous_const continuous_id continuous_const n).intervalIntegrable 0 1
    · exact (iterCont continuous_const continuous_const continuous_id continuous_const n).intervalIntegrable 0 1
    · exact fun x _ => compareSteps a b t s x n h
  unfold countAt
  linarith [(abs_le.mp (drift_estimate (stepPeriodic s) (stepsC s) a n)).1,
    (abs_le.mp (drift_estimate (stepPeriodic t) (stepsC t) b n)).2]

end
end FluxProof
end

-- Slope
section
open Filter Set Topology

namespace FluxProof

/-- An open rational gap carries a single line, also when energy varies. -/
def Stable (D : ℚ → ℝ → ℝ) : Prop :=
  ∀ r : ℚ, ∀ t : ℝ, 4 < |D r t| →
    ∃ l : Label, ∀ᶠ z : ℝ × ℝ in 𝓝 ((r : ℝ),t), countAt z.2 z.1 = value l z.1

private lemma plateau {D : ℚ → ℝ → ℝ} (s : Stable D) (r : ℚ) (t : ℝ)
    (h : 4 < |D r t|) : ∀ᶠ y in 𝓝 t, countAt y r = countAt t r := by
  obtain ⟨l,hl⟩ := s r t h
  filter_upwards [((continuous_const.prodMk continuous_id :
    Continuous fun y : ℝ => ((r : ℝ),y)).tendsto t).eventually hl] with x hx
  exact hx.trans hl.self_of_nhds.symm

private lemma flat_on {I : Set ℝ} (hI : IsPreconnected I) {f : ℝ → ℝ}
    (h : ∀ t ∈ I, ∀ᶠ y in 𝓝 t, f y = f t) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f x = f y := by
  let _ : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  have hc : IsLocallyConstant (fun t : I => f t) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    exact (continuous_subtype_val.tendsto t).eventually (h t t.property)
  exact hc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨y,hy⟩

lemma rational_limits {a : ℝ} {S : Set ℝ} (hc : IsClosed S)
    (h : ∀ᶠ b : ℝ in 𝓝 a, ∀ r : ℚ, b = (r : ℝ) → b ∈ S) : a ∈ S := by
  by_contra hn
  obtain ⟨r,h1,h2⟩ := Rat.denseRange_cast.mem_nhds (inter_mem h (hc.isOpen_compl.mem_nhds hn))
  exact h2 (h1 r rfl)

private lemma gap_rect {D : ℚ → ℝ → ℝ} {a t : ℝ} (ht : t ∉ bands D a) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℚ, |(r : ℝ)-a| < d →
      ∀ y ∈ Ioo (t-d) (t+d), 4 < |D r y| := by
  obtain ⟨d,hd,hb⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ ht
  refine ⟨d,hd,fun r hr y hy => ?_⟩
  by_contra! le
  apply hb (a := ((r : ℝ),y)) _ (subset_closure ⟨r,rfl,le⟩)
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
  exact ⟨hr, abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

theorem gap_flat {D : ℚ → ℝ → ℝ} (s : Stable D) (a t : ℝ) (gt : -2 < t)
    (h : ∀ E ∈ Ioc (-2) t, E ∉ bands D a) : countAt (-2) a = countAt t a := by
  have eq : ∀ u ∈ Ioc (-2) t, ∀ᶠ y in 𝓝 u, countAt y a = countAt u a := by
    intro u hu
    obtain ⟨d,hd,hb⟩ := gap_rect (h u hu)
    have h0 : u ∈ Ioo (u-d) (u+d) := ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with y hy
    apply rational_limits (a := a) (isClosed_eq (countAngle y) (countAngle u))
    filter_upwards [Metric.ball_mem_nhds a hd] with b hb' r hr
    subst b
    rw [Metric.mem_ball, Real.dist_eq] at hb'
    exact flat_on (f := fun v => countAt v r) isPreconnected_Ioo
      (fun v hv => plateau s r v (hb r hb' v hv)) hy h0
  have hs : Ioc (-2) t ⊆ {u | countAt u a = countAt t a} :=
    fun u hu => flat_on isPreconnected_Ioc eq hu (right_mem_Ioc.mpr gt)
  have he := closure_minimal hs (isClosed_eq (countEnergy a) continuous_const)
  rw [closure_Ioc gt.ne] at he
  exact he (left_mem_Icc.mpr gt.le)

/-- Compare a rational plateau with angles c/n away for the first n steps.
The resulting integer slopes stay bounded throughout a gap rectangle. -/
lemma slope_bound {a t c : ℝ} (hc : 0 < c)
    (same : countAt (t + 4 * Real.pi * c) a = countAt t a)
    {l : Label} (hl : ∀ᶠ b in 𝓝 a, countAt t b = value l b) :
    |(l.1 : ℝ)| ≤ 2 / c := by
  have go (y : ℝ) (hy : |y| = c) : -2 ≤ l.1 * y := by
    have hlim : Tendsto (fun n : ℕ => a + y / (n : ℝ)) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add
        (tendsto_const_nhds (x := y) |>.div_atTop tendsto_natCast_atTop_atTop)
    obtain ⟨n,hn,hb⟩ := ((eventually_gt_atTop (0:ℕ)).and (hlim.eventually hl)).exists
    have hp : 0 < (n : ℝ) := by exact_mod_cast hn
    have cmp := compareCounts a (a + y / n) t (t + 4*Real.pi*c) n (by
      rw [show a - (a + y / n) = -(y / n) by ring, abs_neg, abs_div, hy, abs_of_pos hp]
      field_simp
      linarith)
    rw [same, hb, hl.self_of_nhds, value, value] at cmp
    field_simp at cmp
    nlinarith
  rw [abs_le, ← neg_div]
  exact ⟨(div_le_iff₀ hc).mpr (go c (abs_of_pos hc)),
    (le_div_iff₀ hc).mpr (by linarith [go (-c) (by simp [abs_of_pos hc])])⟩

theorem gap_labeled {D : ℚ → ℝ → ℝ} (s : Stable D) (a t : ℝ) (ht : t ∉ bands D a) :
    ∃ l : Label, countAt t a = value l a := by
  obtain ⟨d,hd,hb⟩ := gap_rect ht
  let c := d / (8 * Real.pi)
  have hc : 0 < c := by unfold c; positivity
  have he : 4 * Real.pi * c = d / 2 := by
    unfold c
    field_simp
    ring
  obtain ⟨N,hN⟩ := exists_int_gt (2 / c)
  let V := fun m : ℤ => {b : ℝ | countAt t b - m * b ∈ range (Int.cast : ℤ → ℝ)}
  have hV : ∀ m, IsClosed (V m) := fun m =>
    Real.isClosed_range_intCast.preimage ((countAngle t).sub (continuous_const.mul continuous_id))
  have hall : a ∈ ⋃ m ∈ Icc (-N) N, V m := by
    apply rational_limits ((finite_Icc (-N) N).isClosed_biUnion (fun m _ => hV m))
    filter_upwards [Metric.ball_mem_nhds a hd] with b hbr r hr
    subst b
    rw [Metric.mem_ball, Real.dist_eq] at hbr
    have h0 : t ∈ Ioo (t-d) (t+d) := ⟨by linarith,by linarith⟩
    have hs := flat_on (f := fun y => countAt y r) isPreconnected_Ioo
      (fun v hv => plateau s r v (hb r hbr v hv))
      (x := t + 4*Real.pi*c) (by rw [he]; constructor <;> linarith) h0
    obtain ⟨l,hl⟩ := s r t (hb r hbr t h0)
    have ha : ∀ᶠ b in 𝓝 (r : ℝ), countAt t b = value l b :=
      ((continuous_id.prodMk continuous_const :
        Continuous fun y : ℝ => (y,t)).tendsto (r : ℝ)).eventually hl
    have hn := abs_lt.mp (lt_of_le_of_lt (slope_bound hc hs ha) hN)
    have hmem : l.1 ∈ Icc (-N) N :=
      ⟨by exact_mod_cast hn.1.le, by exact_mod_cast hn.2.le⟩
    refine mem_iUnion₂.mpr ⟨l.1,hmem,l.2,?_⟩
    rw [ha.self_of_nhds, value]
    ring
  obtain ⟨m,_,n,hn⟩ := mem_iUnion₂.mp hall
  exact ⟨(m,n),by simp [value]; linarith⟩

end FluxProof
end

-- Interior
section
namespace FluxProof

private lemma dist_from_center {x y c : ℝ} (h : y ∈ Set.uIcc c x) :
    |y - c| ≤ |x - c| := by
  rcases Set.mem_uIcc.mp h with ⟨hy, hx⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
    linarith

/-- If a periodic continuous function is nonintegral at the center and its
nonintegral set in the centered period is an interval, no integer can lie
strictly between the center value and any other value. -/
private lemma no_crossing {g : ℝ → ℝ} {p c : ℝ} (hp : 0 < p) (hg : Function.Periodic g p)
    (hc : Continuous g)
    (harc : ∀ x : ℝ, |x - c| ≤ p / 2 → (¬ ∃ n : ℤ, g x = n) →
      ∀ y ∈ Set.uIcc c x, ¬ ∃ n : ℤ, g y = n)
    (k : ℤ) (t : ℝ) :
    ¬ ((g c < k ∧ (k : ℝ) < g t) ∨ (g t < k ∧ (k : ℝ) < g c)) := by
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hp t (c - p / 2)
  let x := t - n • p
  have hx : |x - c| ≤ p / 2 := by
    unfold x
    exact abs_le.mpr ⟨by linarith [hn.1], by linarith [hn.2]⟩
  have hxt : g x = g t := hg.sub_zsmul_eq n
  rw [← hxt]
  intro h
  obtain ⟨z, hz, h1, h2⟩ : ∃ z : ℝ, Irrational z ∧
      z ∈ Set.uIcc (g c) (g x) ∧ (k : ℝ) ∈ Set.uIcc (g c) z := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨z, hz, hl, hr⟩ := exists_irrational_btwn h2
      exact ⟨z, hz, Set.mem_uIcc.mpr (.inl ⟨(h1.trans hl).le, hr.le⟩),
        Set.mem_uIcc.mpr (.inl ⟨h1.le, hl.le⟩)⟩
    · obtain ⟨z, hz, hl, hr⟩ := exists_irrational_btwn h1
      exact ⟨z, hz, Set.mem_uIcc.mpr (.inr ⟨hl.le, (hr.trans h2).le⟩),
        Set.mem_uIcc.mpr (.inr ⟨hr.le, h2.le⟩)⟩
  obtain ⟨y, hy, hyz⟩ := intermediate_value_uIcc hc.continuousOn h1
  rw [← hyz] at h2
  obtain ⟨w, hw, hwk⟩ := intermediate_value_uIcc hc.continuousOn h2
  have hirr : ¬ ∃ j : ℤ, g y = (j : ℝ) := by
    rintro ⟨j, hj⟩
    exact hz.ne_int j (hyz.symm.trans hj)
  exact harc y ((dist_from_center hy).trans hx) hirr w hw ⟨k, hwk⟩

/-- Interior of a rational band excludes an integral mean. The nonintegral
arc is centered at zero or at a half-period according to the sign of D. -/
theorem interior_mean {q : ℕ} (hq : 0 < q) {D : ℝ} (hd : |D| < 4) (hn : D ≠ 0)
    {g : ℝ → ℝ} (hc : Continuous g) (hp : Function.Periodic g (1 / (q : ℝ)))
    (hint : ∀ x, (∃ k : ℤ, g x = (k : ℝ)) ↔
      2 ≤ |D - 2 * Real.cos (2 * Real.pi * (q : ℝ) * x)|) :
    ∀ k : ℤ, (∫ x in (0 : ℝ)..1, g x) ≠ (k : ℝ) := by
  let p := 1 / (q : ℝ)
  let b := 2 * Real.pi * (q : ℝ)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : 0 < p := by unfold p; positivity
  have hp1 : p ≤ 1 := by simpa [p] using one_div_le_one_div_of_le zero_lt_one hq1
  have hb : 0 < b := by unfold b; positivity
  have hbp : b * (p / 2) = Real.pi := by
    unfold b p
    field_simp
  obtain ⟨c, hcm, heq⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ,
      |D - 2 * Real.cos (b * x)| = |abs D - 2 * Real.cos (b * (x - c))| := by
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · refine ⟨p / 2, ⟨by linarith, by linarith⟩, fun x => ?_⟩
      have hcos : Real.cos (b * x) = -Real.cos (b * (x - p / 2)) := by
        rw [← Real.cos_add_pi, mul_sub, hbp, sub_add_cancel]
      rw [hcos, abs_of_neg hneg, ← abs_neg (D - _)]
      congr 1
      ring
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun x => by rw [abs_of_pos hpos, sub_zero]⟩
  have hnon (x : ℝ) : (¬ ∃ n : ℤ, g x = n) ↔
      |D| - 2 * Real.cos (b * (x - c)) < 2 := by
    rw [hint, heq, not_le, abs_lt]
    exact and_iff_right (by linarith [abs_pos.mpr hn, Real.cos_le_one (b * (x - c))])
  have harc : ∀ x : ℝ, |x - c| ≤ p / 2 → (¬ ∃ n : ℤ, g x = n) →
      ∀ y ∈ Set.uIcc c x, ¬ ∃ n : ℤ, g y = n := by
    intro x hx hnx y hy
    apply (hnon y).mpr
    have hcos : Real.cos (b * (x - c)) ≤ Real.cos (b * (y - c)) := by
      rw [← Real.cos_abs, ← Real.cos_abs (b * (y - c))]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      · rw [abs_mul, abs_of_pos hb]
        exact (mul_le_mul_of_nonneg_left hx hb.le).trans_eq hbp
      · rw [abs_mul b (y - c), abs_mul b (x - c), abs_of_pos hb]
        exact mul_le_mul_of_nonneg_left (dist_from_center hy) hb.le
    linarith [(hnon x).mp hnx]
  have hnc : ¬ ∃ n : ℤ, g c = n := by
    apply (hnon c).mpr
    rw [sub_self, mul_zero, Real.cos_zero]
    linarith
  intro k
  have hno := no_crossing hp0 hp hc harc k
  have hk : g c ≠ k := fun h => hnc ⟨k, h⟩
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle (x : ℝ) : g x ≤ (k : ℝ) := le_of_not_gt (fun h => hno x (.inl ⟨hlt, h⟩))
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hc.continuousOn (continuousOn_const (c := (k : ℝ)))
      (fun x _ => hle x) ⟨c, hcm, hlt⟩
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h.ne
  · have hle (x : ℝ) : (k : ℝ) ≤ g x := le_of_not_gt (fun h => hno x (.inr ⟨h, hgt⟩))
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (continuousOn_const (c := (k : ℝ))) hc.continuousOn
      (fun x _ => hle x) ⟨c, hcm, hgt⟩
    simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h.ne'

end FluxProof
end

-- Hyperbolic
section
namespace FluxProof

noncomputable def cross (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : ℝ :=
  Real.cos (Real.pi*t) * (A 1 0 * Real.cos (Real.pi*t) + A 1 1 * Real.sin (Real.pi*t)) -
  Real.sin (Real.pi*t) * (A 0 0 * Real.cos (Real.pi*t) + A 0 1 * Real.sin (Real.pi*t))

lemma two_cross (A : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    2 * cross A t = A 1 0 - A 0 1 +
      ((A 1 0 + A 0 1) * Real.cos (2 * Real.pi * t) +
        (A 1 1 - A 0 0) * Real.sin (2 * Real.pi * t)) := by
  rw [cross, mul_assoc 2 Real.pi t, Real.cos_two_mul', Real.sin_two_mul]
  linear_combination (A 1 0 - A 0 1) * Real.sin_sq_add_cos_sq (Real.pi * t)

/-- The change of a continuous argument over one period is a fixed multiple of 2π. -/
private theorem periodic_lift (v : ℝ → ℂ) (hc : Continuous v)
    (hp : Function.Periodic v 1) (hne : ∀ x, v x ≠ 0) :
    ∃ f : ℝ → ℂ, ∃ m : ℤ, Continuous f ∧ (∀ x, Complex.exp (f x) = v x) ∧
      ∀ x, (f (x+1)).im = (f x).im + (m : ℝ) * (2 * Real.pi) := by
  obtain ⟨f, ⟨_, hf⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨v, hc⟩ : C(ℝ, ℂ)) (a₀ := 0) (Complex.exp_log (hne 0)) (fun x => hne x)
  have hfe (x : ℝ) : Complex.exp (f x) = v x := congrFun hf x
  let d (x : ℝ) := f (x+1) - f x
  have hdc : Continuous d := by unfold d; fun_prop
  have hde (x : ℝ) : Complex.exp (d x) = 1 := by
    unfold d
    rw [Complex.exp_sub, hfe, hfe, hp x, div_self (hne x)]
  have hconst (x : ℝ) : d x = d 0 := by
    apply Complex.isCoveringMap_exp.const_of_comp hdc _ x 0
    intro y z
    exact Subtype.ext ((hde y).trans (hde z).symm)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hde 0)
  refine ⟨f, m, f.continuous, hfe, fun x => ?_⟩
  have hh := congrArg Complex.im ((hconst x).trans hm)
  simp [d] at hh
  linarith

/-- The oscillating part of twice the cross product dominates its constant term. -/
private theorem hyper_gap (A : Matrix (Fin 2) (Fin 2) ℝ) (hd : A.det = 1)
    (ht : 2 < |A.trace|) :
    (A 1 0 - A 0 1)^2 < (A 1 0 + A 0 1)^2 + (A 1 1 - A 0 0)^2 := by
  have hh : 2^2 < A.trace^2 := by
    simpa using (pow_lt_pow_left₀ ht (by norm_num) (show 2 ≠ 0 by decide))
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hh
  nlinarith

/-- The maximizing direction and its perpendicular give opposite strict signs. -/
theorem hyper_directions (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (hc : Continuous M)
    (hp : Function.Periodic M 1) (hd : ∀ x, (M x).det = 1) (ht : ∀ x, 2 < |(M x).trace|) :
    ∃ u : ℝ → ℝ, ∃ m : ℤ, Continuous u ∧ (∀ x, u (x+1) = u x + m) ∧
      (∀ x, 0 < cross (M x) (u x)) ∧ (∀ x, cross (M x) (u x + 1/2) < 0) := by
  let v (x : ℝ) : ℂ := ⟨M x 1 0 + M x 0 1, M x 1 1 - M x 0 0⟩
  have hv : Continuous v := by
    have hv' : v = fun x => (((M x 1 0 + M x 0 1 : ℝ) : ℂ) +
        ((M x 1 1 - M x 0 0 : ℝ) : ℂ) * Complex.I) := by
      funext x
      exact (Complex.re_add_im (v x)).symm
    rw [hv']
    fun_prop
  have hvp : Function.Periodic v 1 := fun x => by unfold v; rw [hp x]
  have hgap (x : ℝ) : (M x 1 0 - M x 0 1)^2 < (v x).re^2 + (v x).im^2 :=
    hyper_gap _ (hd x) (ht x)
  have hn (x : ℝ) : v x ≠ 0 := by
    intro h
    have hg := hgap x
    simp [h] at hg
    exact (sq_nonneg _).not_gt hg
  obtain ⟨f, m, hfc, hfe, hfp⟩ := periodic_lift v hv hvp hn
  let u (x : ℝ) := (f x).im / (2 * Real.pi)
  have hu (x : ℝ) : 2 * Real.pi * u x = (f x).im := by
    unfold u
    field_simp
  have hdot (x : ℝ) :
      (M x 1 0 + M x 0 1) * Real.cos (2 * Real.pi * u x) +
        (M x 1 1 - M x 0 0) * Real.sin (2 * Real.pi * u x) = Real.exp (f x).re := by
    change (v x).re * _ + (v x).im * _ = _
    rw [← hfe x, Complex.exp_re, Complex.exp_im, hu]
    linear_combination Real.exp (f x).re * Real.sin_sq_add_cos_sq (f x).im
  have hbound (x : ℝ) : |M x 1 0 - M x 0 1| < Real.exp (f x).re := by
    have hg := hgap x
    rw [← hfe x, Complex.exp_re, Complex.exp_im] at hg
    rw [← sq_lt_sq₀ (abs_nonneg _) (Real.exp_pos _).le, sq_abs]
    apply hg.trans_eq
    linear_combination (Real.exp (f x).re)^2 * Real.sin_sq_add_cos_sq (f x).im
  refine ⟨u, m, by unfold u; fun_prop, ?_, ?_, ?_⟩
  · intro x
    unfold u
    rw [hfp]
    field_simp
  · intro x
    have h := two_cross (M x) (u x)
    rw [hdot] at h
    linarith [(abs_lt.mp (hbound x)).1]
  · intro x
    have h := two_cross (M x) (u x + 1/2)
    rw [show 2 * Real.pi * (u x + 1/2) = 2 * Real.pi * u x + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg] at h
    linarith [hdot x, (abs_lt.mp (hbound x)).2]

end FluxProof
end

-- Cross
section
namespace FluxProof

open Real

def Represents (A : Matrix (Fin 2) (Fin 2) ℝ) (T : CircleDeg1Lift) : Prop :=
  ∀ u : ℝ, ∃ d : ℝ, 0 < d ∧
    A 0 0 * Real.cos (Real.pi*u) + A 0 1 * Real.sin (Real.pi*u) =
      d * Real.cos (Real.pi * T u) ∧
    A 1 0 * Real.cos (Real.pi*u) + A 1 1 * Real.sin (Real.pi*u) =
      d * Real.sin (Real.pi * T u)

variable {A B : Matrix (Fin 2) (Fin 2) ℝ} {T S : CircleDeg1Lift}

theorem Represents.one : Represents 1 1 := by
  intro u
  exact ⟨1, one_pos, by simp⟩

theorem Represents.mul (h : Represents A T) (g : Represents B S) :
    Represents (A * B) (T * S) := by
  intro u
  obtain ⟨d, hd, hd₀, hd₁⟩ := g u
  obtain ⟨e, he, he₀, he₁⟩ := h (S u)
  refine ⟨d * e, mul_pos hd he, ?_, ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, CircleDeg1Lift.mul_apply]
  · linear_combination A 0 0 * hd₀ + A 0 1 * hd₁ + d * he₀
  · linear_combination A 1 0 * hd₀ + A 1 1 * hd₁ + d * he₁

theorem Represents.pow (h : Represents A T) (n : ℕ) : Represents (A^n) (T^n) := by
  induction n with
  | zero => simpa using Represents.one
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem Represents.cross_eq (h : Represents A T) (u : ℝ) :
    ∃ d : ℝ, 0 < d ∧ cross A u = d * sin (π * (T u - u)) := by
  obtain ⟨d, hd, hc, hs⟩ := h u
  refine ⟨d, hd, ?_⟩
  rw [cross, hs, hc, mul_sub, Real.sin_sub]
  ring

private lemma trace_gap (hd : A.det = 1) :
    (A 1 0 + A 0 1)^2 + (A 1 1 - A 0 0)^2 - (A 1 0 - A 0 1)^2 = A.trace^2 - 4 := by
  rw [Matrix.det_fin_two] at hd
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  linear_combination -4 * hd

/-- The product at two perpendicular directions measures the trace gap,
up to a nonnegative square. -/
private lemma cross_pair (hd : A.det = 1) (u : ℝ) :
    4 * cross A u * cross A (u + 1/2) =
      ((A 1 0 + A 0 1) * sin (2 * π * u) -
        (A 1 1 - A 0 0) * cos (2 * π * u))^2 - (A.trace^2 - 4) := by
  have h := two_cross A u
  have h' := two_cross A (u + 1/2)
  rw [show 2 * π * (u + 1/2) = 2 * π * u + π by ring,
      Real.cos_add_pi, Real.sin_add_pi] at h'
  rw [show 4 * cross A u * cross A (u + 1/2) =
    (2 * cross A u) * (2 * cross A (u + 1/2)) by ring, h, h', ← trace_gap hd]
  linear_combination -((A 1 0 + A 0 1)^2 + (A 1 1 - A 0 0)^2) *
    Real.sin_sq_add_cos_sq (2 * π * u)

private lemma exists_zero_cross (hd : A.det = 1) (ht : 2 ≤ |A.trace|) :
    ∃ u, cross A u = 0 := by
  let z : ℂ := ⟨A 1 0 + A 0 1, A 1 1 - A 0 0⟩
  let u := z.arg / (2 * π)
  have hu : 2 * π * u = z.arg := by unfold u; field_simp
  have hz : ‖z‖ ^ 2 = (A 1 0 + A 0 1)^2 + (A 1 1 - A 0 0)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [z, sq]
  have hb : |A 1 0 - A 0 1| ≤ ‖z‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hz]
    have ht' := pow_le_pow_left₀ (by norm_num) ht 2
    rw [sq_abs] at ht'
    linarith [trace_gap hd]
  have hx : (A 1 0 + A 0 1) * cos z.arg + (A 1 1 - A 0 0) * sin z.arg = ‖z‖ := by
    change z.re * _ + z.im * _ = _
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
    linear_combination ‖z‖ * Real.sin_sq_add_cos_sq z.arg
  have h := two_cross A u
  have h' := two_cross A (u + 1/2)
  rw [hu, hx] at h
  rw [show 2 * π * (u + 1/2) = 2 * π * u + π by ring, hu,
      Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg, ← neg_add, hx] at h'
  have hf : Continuous (cross A) := by unfold cross; fun_prop
  obtain ⟨x, _, hzero⟩ := intermediate_value_Icc' (show u ≤ u + 1/2 by linarith)
    hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (cross A (u + 1/2)) (cross A u) from
      ⟨by linarith [(abs_le.mp hb).2], by linarith [(abs_le.mp hb).1]⟩)
  exact ⟨x, hzero⟩

theorem Represents.int_iff (h : Represents A T) (hd : A.det = 1) (hc : Continuous T) :
    (∃ k : ℤ, T.translationNumber = (k : ℝ)) ↔ 2 ≤ |A.trace| := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨u, hu⟩ := (T.translationNumber_eq_int_iff hc).mp hk
    obtain ⟨d, _, hd'⟩ := h.cross_eq u
    rw [hu, add_sub_cancel_left, mul_comm π, Real.sin_int_mul_pi, mul_zero] at hd'
    have hp := cross_pair hd u
    rw [hd', mul_zero, zero_mul] at hp
    rw [← sq_le_sq₀ (by norm_num) (abs_nonneg _), sq_abs]
    nlinarith [sq_nonneg ((A 1 0 + A 0 1) * sin (2 * π * u) -
      (A 1 1 - A 0 0) * cos (2 * π * u))]
  · intro ht
    obtain ⟨u, hu⟩ := exists_zero_cross hd ht
    obtain ⟨d, hd', he⟩ := h.cross_eq u
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp
      ((mul_eq_zero.mp (he.symm.trans hu)).resolve_left hd'.ne')
    refine ⟨k, T.translationNumber_of_eq_add_int (x := u) ?_⟩
    rw [mul_comm] at hk
    linarith [mul_left_cancel₀ Real.pi_ne_zero hk]

private lemma sin_opposed {a b : ℝ} {k : ℤ} (ha : k < a) (hb : b < k)
    (hab : a < b + 1) : sin (π * a) * sin (π * b) < 0 := by
  have ha' : 0 < sin (π * (a - k)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr ha))
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
  have hb' : 0 < sin (π * (k - b)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr hb))
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
  have ha'' : sin (π * a) = (-1 : ℝ)^k * sin (π * (a - k)) := by
    rw [← Real.sin_add_int_mul_pi]
    congr 1
    ring
  have hb'' : sin (π * b) = -((-1 : ℝ)^k * sin (π * (k - b))) := by
    rw [← Real.sin_int_mul_pi_sub]
    congr 1
    ring
  rw [ha'', hb'', mul_neg, mul_mul_mul_comm]
  exact neg_neg_of_pos (mul_pos (by rw [← sq]; exact sq_pos_of_ne_zero (by positivity))
    (mul_pos ha' hb'))

theorem Represents.strict (h : Represents A T) (hd : A.det = 1) (u : ℝ) (k : ℤ)
    (hs : (u + k < T u ∧ T (u+1/2) < u+1/2+k) ∨
      (T u < u+k ∧ u+1/2+k < T (u+1/2))) : 2 < |A.trace| := by
  have h1 := T.mono (show u ≤ u + 1/2 by linarith)
  have h2 := T.mono (show u + 1/2 ≤ u + 1 by linarith)
  rw [T.map_add_one] at h2
  have hneg : sin (π * (T u - u)) * sin (π * (T (u+1/2) - (u+1/2))) < 0 := by
    rcases hs with hs | hs
    · exact sin_opposed (k := k) (by linarith) (by linarith) (by linarith)
    · rw [mul_comm]
      exact sin_opposed (k := k) (by linarith) (by linarith) (by linarith)
  obtain ⟨d, hd', he⟩ := h.cross_eq u
  obtain ⟨e, he', he''⟩ := h.cross_eq (u+1/2)
  have hn : cross A u * cross A (u+1/2) < 0 := by
    rw [he, he'', mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_pos hd' he') hneg
  have hp := cross_pair hd u
  rw [mul_assoc] at hp
  rw [← sq_lt_sq₀ (by norm_num) (abs_nonneg _), sq_abs]
  linarith [sq_nonneg ((A 1 0 + A 0 1) * sin (2 * π * u) -
    (A 1 1 - A 0 0) * cos (2 * π * u))]

lemma trace_pow_parabolic (hd : A.det = 1) (ht : |A.trace| = 2) (n : ℕ) :
    |(A^n).trace| = 2 := by
  have hc : A^2 = A.trace • A - 1 := by
    rw [Matrix.det_fin_two] at hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two] <;> nlinarith
  let s := A.trace / 2
  have hs : |s| = 1 := by unfold s; rw [abs_div, ht]; norm_num
  have hs2 : s^2 = 1 := by rw [← sq_abs, hs, one_pow]
  have hpow (j : ℕ) : (A^j).trace = 2 * s^j ∧ (A^(j+1)).trace = 2 * s^(j+1) := by
    induction j with
    | zero =>
      simp [Matrix.trace, Fin.sum_univ_two, s]
      ring
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [show j.succ + 1 = j + 2 by omega, pow_add A, hc, mul_sub, Matrix.mul_smul,
        mul_one, ← pow_succ, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, ih.2,
        ih.1, pow_add s j 2, hs2, pow_succ s, show A.trace = 2 * s by unfold s; ring]
      linear_combination 4 * s^j * hs2
  rw [(hpow n).1, abs_mul, abs_pow, hs, one_pow, mul_one]
  norm_num

end FluxProof
end

-- Products
section
namespace FluxProof

theorem represents_amo (a t x : ℝ) (n : ℕ) :
    Represents (amoProduct a t x n) (phaseIter (steps t) a x n) := by
  induction n with
  | zero => exact Represents.one
  | succ n ih =>
    rw [amoProduct, phaseIter]
    refine Represents.mul ?_ ih
    intro u
    simpa [amoMatrix, steps, sub_eq_add_neg] using
      step_vec (t - 2 * Real.cos (2 * Real.pi * (x + n * a))) u

theorem count_interior (r : ℚ) (h : |disc r (-2)| < 4) (hn : disc r (-2) ≠ 0) :
    ∀ k : ℤ, (r.den : ℝ) * countAt (-2) r ≠ (k : ℝ) := by
  have hr := rot_rat (stepPeriodic (-2)) (stepsC (-2)) r.num r.den_pos
  rw [← Rat.cast_def] at hr
  unfold countAt
  rw [hr]
  have hc := continuous_phaseIter (stepsC (-2)) (r : ℝ) r.den
  refine interior_mean r.den_pos h hn ?_ (period_trans (stepPeriodic (-2)) r) ?_
  · exact continuous_trans (G := fun x => phaseIter (steps (-2)) (r : ℝ) x r.den) hc
  · intro x
    rw [← chambers]
    exact (represents_amo (r : ℝ) (-2) x r.den).int_iff
      (det_amoProduct _ _ _ _) (hc.comp (continuous_const.prodMk continuous_id))

theorem parabolic_phase (r : ℚ) (t : ℝ) (ht : |disc r t| ≤ 4) :
    ∃ x : ℝ, |(amoProduct (r : ℝ) t x r.den).trace| = 2 := by
  obtain ⟨y, hl, hu, he⟩ : ∃ y : ℝ, -1 ≤ y ∧ y ≤ 1 ∧ |disc r t - 2 * y| = 2 := by
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    rcases le_total 0 (disc r t) with hp | hn
    · refine ⟨(disc r t - 2) / 2, by linarith, by linarith, ?_⟩
      rw [abs_eq (by norm_num)]
      left
      ring
    · refine ⟨(disc r t + 2) / 2, by linarith, by linarith, ?_⟩
      rw [abs_eq (by norm_num)]
      right
      ring
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  refine ⟨Real.arccos y / (2 * Real.pi * r.den), ?_⟩
  rw [chambers, mul_div_cancel₀ _ (by positivity), Real.cos_arccos hl hu]
  exact he

end FluxProof
end

-- OpenTrap
section
open Set Filter Topology

namespace FluxProof

set_option maxHeartbeats 600000 in
theorem trap_open (q : ℕ) (u : ℝ → ℝ) (m k : ℤ)
    (hu : ∀ x, u (x+1) = u x + m) (hc : Continuous u) (a t : ℝ)
    (h : Trap (steps t) a q u k) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (a,t), Trap (steps z.2) z.1 q u k := by
  let D (s : ℝ) (z : ℝ × ℝ) (x : ℝ) :=
    phaseIter (steps z.2) z.1 x q (u x + s) - (u (x + q*z.1) + s + k)
  have hd (s : ℝ) : Continuous (fun p : (ℝ × ℝ) × ℝ => D s p.1 p.2) := by
    unfold D
    apply Continuous.sub
    · exact iterCont (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst)
        continuous_snd ((hc.comp continuous_snd).add continuous_const) q
    · fun_prop
  have hp (s : ℝ) (z : ℝ × ℝ) : Function.Periodic (D s z) 1 := by
    intro x
    have e : phaseIter (steps z.2) z.1 (x+1) q = phaseIter (steps z.2) z.1 x q :=
      phaseIter_periodic (stepPeriodic z.2) z.1 q x
    unfold D
    rw [e, hu, add_right_comm (u x) (m:ℝ), CircleDeg1Lift.map_add_int,
      add_right_comm x 1, hu]
    ring
  have side (s b : ℝ) (hs : ∀ x, 0 < D s (a,t) x ∧ D b (a,t) x < 0) :
      ∀ᶠ z : ℝ × ℝ in 𝓝 (a,t), ∀ x, 0 < D s z x ∧ D b z x < 0 := by
    have ho : IsOpen {p : (ℝ × ℝ) × ℝ | 0 < D s p.1 p.2 ∧ D b p.1 p.2 < 0} :=
      (isOpen_lt continuous_const (hd s)).inter (isOpen_lt (hd b) continuous_const)
    obtain ⟨U,V,oU,_,hU,hV,hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (a,t)))
      (isCompact_Icc (a := (0:ℝ)) (b := 1)) ho (by
        rintro ⟨z,x⟩ ⟨(rfl : z = (a,t)), _⟩
        exact hs x)
    filter_upwards [oU.mem_nhds (singleton_subset_iff.mp hU)] with z hz x
    have h1 (c : ℝ) : D c z (Int.fract x) = D c z x := by
      simpa only [Int.fract, mul_one] using (hp c z).sub_int_mul_eq (x := x) ⌊x⌋
    rw [← h1 s, ← h1 b]
    have hx : Int.fract x ∈ V := hV ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    exact @hUV (z, Int.fract x) ⟨hz, hx⟩
  rcases h with h|h
  · filter_upwards [side 0 (1/2) (by simpa only [D, add_zero, sub_pos, sub_neg] using h)] with z hz
    exact Or.inl (by simpa only [D, add_zero, sub_pos, sub_neg] using hz)
  · filter_upwards [side (1/2) 0 (fun x => by
      simpa only [D, add_zero, sub_pos, sub_neg] using (h x).symm)] with z hz
    exact Or.inr (fun x => by simpa only [D, add_zero, sub_pos, sub_neg] using (hz x).symm)

end FluxProof
end

-- HyperTrap
section
namespace FluxProof

open Real

/-- A continuous displacement avoiding integers stays on the same side of each integer. -/
private lemma fixed_side (f : ℝ → ℝ) (hc : Continuous f)
    (hs : ∀ x, sin (π * f x) ≠ 0) (k : ℤ) :
    (∀ x, f x < k) ∨ (∀ x, k < f x) := by
  by_cases h : ∀ x, f x < k
  · exact Or.inl h
  push Not at h
  obtain ⟨x, hx⟩ := h
  right
  intro y
  by_contra! hy
  obtain ⟨z, hz⟩ := intermediate_value_univ y x hc
    (show (k : ℝ) ∈ Set.Icc (f y) (f x) from ⟨hy, hx⟩)
  exact hs z (by rw [hz, mul_comm, Real.sin_int_mul_pi])

private lemma single_integer (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hpos : ∀ x, 0 < sin (π * f x)) (hneg : ∀ x, sin (π * g x) < 0) :
    ∃ k : ℤ, (∀ x, k < f x ∧ g x < k) ∨ (∀ x, f x < k ∧ k < g x) := by
  have hc : Continuous (fun y => sin (π * y)) := by fun_prop
  obtain ⟨t, ht, hzero⟩ := intermediate_value_uIcc (a := g 0) (b := f 0)
    hc.continuousOn (Set.mem_uIcc_of_le (hneg 0).le (hpos 0).le)
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hzero
  rw [mul_comm] at hk
  have ht' : (k : ℝ) = t := mul_left_cancel₀ Real.pi_ne_zero hk
  subst t
  refine ⟨k, ?_⟩
  rcases fixed_side f hf (fun x => (hpos x).ne') k with hfl | hfr <;>
    rcases fixed_side g hg (fun x => (hneg x).ne) k with hgl | hgr
  · rcases Set.mem_uIcc.mp ht with h | h <;> linarith [hfl 0, hgl 0]
  · exact Or.inr (fun x => ⟨hfl x, hgr x⟩)
  · exact Or.inl (fun x => ⟨hfr x, hgl x⟩)
  · rcases Set.mem_uIcc.mp ht with h | h <;> linarith [hfr 0, hgr 0]

private lemma period_prod (a t : ℝ) (n : ℕ) :
    Function.Periodic (fun x => amoProduct a t x n) 1 := by
  intro x
  induction n with
  | zero => simp [amoProduct]
  | succ n ih =>
    change amoProduct a t (x+1) n = amoProduct a t x n at ih
    change amoProduct a t (x+1) (n+1) = amoProduct a t x (n+1)
    rw [amoProduct, amoProduct, ih, add_right_comm x 1]
    simp only [amoMatrix, mul_add, mul_one, Real.cos_add_two_pi]

private lemma shift_num (r : ℚ) (u : ℝ → ℝ) (m : ℤ)
    (hu : ∀ x, u (x+1) = u x + m) (x : ℝ) :
    u (x + r.den*(r:ℝ)) = u x + (m : ℝ) * r.num := by
  have hp : Function.Periodic (fun y => u y - (m : ℝ) * y) 1 := by
    intro y
    dsimp
    rw [hu]
    ring
  have hn : (r.den : ℝ) * r = (r.num : ℝ) := by
    have hne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    rw [Rat.cast_def]
    field_simp
  have h := hp.int_mul r.num x
  simp only [mul_one] at h
  rw [hn]
  linarith

/-- The two perpendicular directions straddle a common integer at every phase.
The winding of the direction over the numerator removes the shift in the trap. -/
theorem hyper_trap (r : ℚ) (t : ℝ) (ht : 4 < |disc r t|) :
    ∃ (u : ℝ → ℝ) (m k : ℤ), (∀ x, u (x+1)=u x+m) ∧ Continuous u ∧
      Trap (steps t) (r:ℝ) r.den u k := by
  have htrace (x : ℝ) : 2 < |(amoProduct r t x r.den).trace| := by
    rw [chambers]
    rcases lt_abs.mp ht with h | h
    · exact lt_abs.mpr (Or.inl (by linarith [Real.cos_le_one (2 * π * r.den * x)]))
    · exact lt_abs.mpr (Or.inr (by linarith [Real.neg_one_le_cos (2 * π * r.den * x)]))
  obtain ⟨u, m, hc, hp, h₁, h₂⟩ := hyper_directions _
    (continuous_amoProduct r t r.den) (period_prod r t r.den)
    (fun x => det_amoProduct r t x r.den) htrace
  let f (x : ℝ) := phaseIter (steps t) r x r.den (u x) - u x
  let g (x : ℝ) := phaseIter (steps t) r x r.den (u x + 1/2) - (u x + 1/2)
  have hf : Continuous f :=
    (iterCont continuous_const continuous_const continuous_id hc r.den).sub hc
  have hg : Continuous g :=
    (iterCont continuous_const continuous_const continuous_id (hc.add continuous_const) r.den).sub
      (hc.add continuous_const)
  have hpos (x : ℝ) : 0 < sin (π * f x) := by
    obtain ⟨d, hd, he⟩ := (represents_amo r t x r.den).cross_eq (u x)
    exact pos_of_mul_pos_right ((h₁ x).trans_eq he) hd.le
  have hneg (x : ℝ) : sin (π * g x) < 0 := by
    obtain ⟨d, hd, he⟩ := (represents_amo r t x r.den).cross_eq (u x + 1/2)
    exact neg_of_mul_neg_right (he.symm.trans_lt (h₂ x)) hd.le
  obtain ⟨k, hk⟩ := single_integer f g hf hg hpos hneg
  refine ⟨u, m, k - m*r.num, hp, hc, ?_⟩
  rcases hk with h | h
  · left
    intro x
    rw [shift_num r u m hp]
    push_cast
    have hs := h x
    unfold f g at hs
    constructor <;> linarith only [hs.1, hs.2]
  · right
    intro x
    rw [shift_num r u m hp]
    push_cast
    have hs := h x
    unfold f g at hs
    constructor <;> linarith only [hs.1, hs.2]

end FluxProof
end

-- Stability
section
open Set Filter Topology

namespace FluxProof

theorem trap_gap {u : ℝ → ℝ} {m k : ℤ} {q : ℕ} (hu : ∀ x, u (x+1)=u x+m)
    {r : ℚ} {t : ℝ} (ht : Trap (steps t) (r:ℝ) q u k) :
    4 < |disc r t| := by
  by_contra! le
  obtain ⟨x,hx⟩ := parabolic_phase r t le
  have hd := det_amoProduct (r:ℝ) t x r.den
  have hq := ((represents_amo (r:ℝ) t x r.den).pow q).strict
    (by rw [Matrix.det_pow, hd, one_pow]) (u x) _ (ht.cross (stepPeriodic t) hu x)
  exact hq.ne (trace_pow_parabolic hd hx q).symm

theorem trap_disjoint {u : ℝ → ℝ} {m k : ℤ} {q : ℕ} (hu : ∀ x, u (x+1)=u x+m)
    (hc : Continuous u) {a t : ℝ} (h : Trap (steps t) a q u k) :
    t ∉ bands disc a := by
  intro H
  obtain ⟨⟨b,v⟩,⟨r,hr,le⟩,ht⟩ :=
    ((mem_closure_iff_frequently.mp H).and_eventually (trap_open q u m k hu hc a t h)).exists
  change b = (r:ℝ) at hr
  subst b
  exact (trap_gap hu (r := r) (t := v) ht).not_ge le

private theorem trap_grid {u : ℝ → ℝ} {m k : ℤ} {q : ℕ} (hu : ∀ x, u (x+1)=u x+m)
    (hq : 0 < q) {r : ℚ} {t : ℝ} (ht : Trap (steps t) (r:ℝ) q u k) :
    ∃ j : ℤ, r.den * ((m:ℝ)*r + (k:ℝ)/q) = (j:ℝ) := by
  have le : 2 ≤ |(amoProduct (r:ℝ) t 0 r.den).trace| := by
    have hg := trap_gap hu ht
    rw [chambers]
    have hb := Real.abs_cos_le_one (2 * Real.pi * (r.den:ℝ) * 0)
    rcases lt_abs.mp hg with h|h
    · exact le_abs.mpr (Or.inl (by linarith [(abs_le.mp hb).2]))
    · exact le_abs.mpr (Or.inr (by linarith [(abs_le.mp hb).1]))
  have ct : Continuous (phaseIter (steps t) (r:ℝ) 0 r.den) :=
    iterCont continuous_const continuous_const continuous_const continuous_id _
  obtain ⟨j,hj⟩ := ((represents_amo (r:ℝ) t 0 r.den).int_iff
    (det_amoProduct _ _ _ _) ct).mpr le
  rw [ht.trans_eq (stepPeriodic t) hu hq] at hj
  refine ⟨j,?_⟩
  have hd : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [← hj, Rat.cast_def]
  push_cast
  field_simp


theorem trap_line {u : ℝ → ℝ} {m k : ℤ} {q : ℕ} (hu : ∀ x, u (x+1)=u x+m)
    (hc : Continuous u) (hq : 0 < q) {a t : ℝ} (h : Trap (steps t) a q u k) :
    ∃ l : Label, ∀ᶠ z : ℝ × ℝ in 𝓝 (a,t), countAt z.2 z.1 = value l z.1 := by
  have ho := trap_open q u m k hu hc a t h
  obtain ⟨v,w,hvw,hs⟩ := (((continuous_id.prodMk continuous_const :
      Continuous fun x : ℝ => (x,t)).tendsto a).eventually ho).exists_Ioo_subset
  have grid : ∀ p : ℤ, ∀ n : ℕ, 0 < n → (p:ℝ) / n ∈ Ioo v w →
      ∃ j : ℤ, (n:ℝ) * (m * ((p:ℝ) / n) + (k:ℝ)/q) = (j:ℝ) := by
    intro p n _ hp
    let r := Rat.divInt p (n:ℤ)
    have hr : (r:ℝ) = (p:ℝ) / n := by rw [show r = Rat.divInt p n from rfl, Rat.cast_divInt, Int.cast_natCast]
    rw [← hr] at hp ⊢
    obtain ⟨j,hj⟩ := trap_grid hu hq (r := r) (t := t) (hs hp)
    obtain ⟨d,hd⟩ := Rat.den_dvd p (n:ℤ)
    have he : (n:ℝ) = (r.den:ℝ) * (d:ℝ) := by exact_mod_cast hd
    refine ⟨d*j,?_⟩
    rw [he,Int.cast_mul,← hj]
    ring
  obtain ⟨n,hn⟩ := integer_intercept (hvw.1.trans hvw.2) m grid
  refine ⟨(m,n),?_⟩
  filter_upwards [ho.eventually_nhds] with z hz
  apply rational_limits (a := z.1) (isClosed_eq (countAngle z.2)
    (show Continuous (value (m,n)) by unfold value; fun_prop))
  have ha : Tendsto (fun x : ℝ => (x,z.2)) (𝓝 z.1) (𝓝 z) :=
    (continuous_id.prodMk continuous_const).tendsto z.1
  filter_upwards [ha.eventually hz] with b hb r hr
  subst b
  change Trap (steps z.2) (r:ℝ) q u k at hb
  change rot (steps z.2) r = (m:ℝ) * r + n
  rw [← hn]
  exact hb.rot_eq (stepPeriodic _) (stepsC _) hu hq

end FluxProof
end

-- Negative
section
open Set Filter Topology

namespace FluxProof

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

theorem stable_disc : Stable disc := by
  intro r t ht
  obtain ⟨u,m,k,hu,hc,h⟩ := hyper_trap r t ht
  exact trap_line hu hc r.den_pos h

theorem count_properties : Counting disc countAt where
  cont := countAngle _
  interior := count_interior
  out := by
    intro r ht
    obtain ⟨u,m,k,hu,hc,h⟩ := hyper_trap r (-2) ht
    exact trap_disjoint hu hc h
  stable := by
    intro r ht
    obtain ⟨l,hl⟩ := stable_disc r (-2) ht
    exact ⟨l, ((continuous_id.prodMk continuous_const :
      Continuous fun x : ℝ => (x,(-2 : ℝ))).tendsto (r:ℝ)).eventually hl⟩
  flat := gap_flat stable_disc
  labeled := gap_labeled stable_disc

theorem band_zero (a : ℝ) (ha : Irrational a) (E : ℝ) (hE : E ∈ bands disc a) :
    Tendsto (amoMean a E) atTop (𝓝 0) := by
  apply amoMean_zero
  apply lyapunovExponent_zero_of_rat_trace_approx a E ha
  intro δ hδ N
  obtain ⟨r,w,hN,hr,hw,hd⟩ := approximants ha hE hδ N
  refine ⟨r.num,r.den,w,hN,?_,hw,?_⟩
  · rwa [← Rat.cast_def]
  intro x
  rw [← Rat.cast_def, ← amoProduct_eq, chambers]
  have hc := Real.abs_cos_le_one (2 * Real.pi * (r.den:ℝ) * x)
  rw [abs_le] at hd hc ⊢
  constructor <;> linarith

theorem counterexamples (b : ℝ) (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ Irrational a ∧
      ∀ ε : ℝ, 0 < ε → ∃ E ∈ bands disc a, -2 < E ∧ E < -2 + ε := by
  obtain ⟨P,hP⟩ := edgeCriterion
  exact fixed_frequency count_properties disc_zero.1 disc_zero.2 disc_quarter P hP b hb

open OMA.S_mo_390971

theorem negative : ¬ (∀ angle : ℝ, Irrational angle →
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ coupling > threshold,
      ∃ exponent : ℝ, 0 < exponent ∧
        Tendsto (meanLogNorm angle coupling) atTop (𝓝 exponent)) := by
  obtain ⟨a,_,_,ha,acc⟩ := counterexamples 1 one_pos
  exact refute (bands disc) a ha acc (band_zero a ha)

end FluxProof
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390971.main) := by
  exact FluxProof.negative
