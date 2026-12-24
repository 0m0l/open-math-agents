import OMAStatements.S_mo_403871
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.IntermediateValue

/-!
# Disproof: Perturbations of the d-bar-Neumann Laplacian need not be Fredholm

We refute the statement in dimension `n = 2` on the Euclidean unit ball `Omega = B^2` in `C^2`
using the smooth tangential Reeb first-order differential operator
`X = i ((x_0 d_1 - x_1 d_0) + (x_2 d_3 - x_3 d_2)) - 2` acting diagonally on `(0, 1)`-forms.

Along the `dbar`-exact Folland-Stein forms `u_m = dbar (g_{m, lambda}(|z|^2) z_0^m zbar_1)`,
where `g_{m, lambda}(t) = sum_{k >= 0} (-lambda)^k (m + 2)! / (k! (m + 2 + k)!) t^k`, the first
`dbar`-Neumann boundary condition becomes `B_m(lambda) := g'_{m, lambda}(1) + g_{m, lambda}(1) = 0`
and `L u_m = lambda u_m`, while `X u_m = -(m + 2) u_m`. We prove the exact boundary asymptotic
`lim_{m -> infty} m * B_m(m + 2 + eps) = -eps * exp(-1)` for `eps in [-1/2, 1/2]`, yielding an
orthonormal sequence of eigenforms `e_r` in `D(L)` with `(L + X) e_r = mu_r e_r` and
`|mu_r| <= 4^{-(r + 1)}`, together with tangential symmetry `<e_r, (L + X) u> = mu_r <e_r, u>` for
every `(u, (L + X) u)` in the graph of `L + X`. Consequently either `ker(L + X)` is
infinite-dimensional or `ran(L + X)` fails to be closed in `H_0`, so `L + X` is not Fredholm.
-/

namespace MO403871

open MeasureTheory Filter Topology Complex
open scoped Real ENNReal ComplexConjugate

open OMA.S_mo_403871

/-! ## Section 1: Coordinates, Wirtinger rules, and strong pseudoconvexity of the unit ball -/

private abbrev R4 : Type := Rn 2

private noncomputable def unitBall2 : Set R4 := Metric.ball (0 : R4) 1

private noncomputable def eBasis (α : Fin 4) : R4 := EuclideanSpace.single α (1 : ℝ)

private lemma coordRe_zero : coordRe 2 (0 : Fin 2) = (0 : Fin 4) := by
  ext; simp [coordRe]

private lemma coordIm_zero : coordIm 2 (0 : Fin 2) = (1 : Fin 4) := by
  ext; simp [coordIm]

private lemma coordRe_one : coordRe 2 (1 : Fin 2) = (2 : Fin 4) := by
  ext; simp [coordRe]

private lemma coordIm_one : coordIm 2 (1 : Fin 2) = (3 : Fin 4) := by
  ext; simp [coordIm]

private lemma pair02_eq (p : Pair02 2) : p.1.1 = 0 ∧ p.1.2 = 1 := by
  have ha := p.1.1.2
  have hb := p.1.2.2
  have hab : p.1.1.1 < p.1.2.1 := p.2
  exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩

private noncomputable def coordCLM (α : Fin 4) : R4 →L[ℝ] ℝ :=
  EuclideanSpace.proj α

private lemma coordCLM_apply (α : Fin 4) (x : R4) : coordCLM α x = x α := rfl

private lemma coordCLM_eBasis (α β : Fin 4) :
    coordCLM α (eBasis β) = if α = β then (1 : ℝ) else 0 := by
  simp [coordCLM, eBasis, PiLp.single_apply]

private noncomputable def coordC (α : Fin 4) : R4 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (coordCLM α)

private lemma coordC_apply (α : Fin 4) (x : R4) : coordC α x = (x α : ℂ) := rfl

private lemma contDiff_coord (α : Fin 4) {k : WithTop ℕ∞} : ContDiff ℝ k (fun x : R4 => x α) :=
  (coordCLM α).contDiff

private lemma contDiff_coordC (α : Fin 4) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : R4 => (x α : ℂ)) :=
  (coordC α).contDiff

private lemma realPartial_eq_of_hasFDerivAt {f : R4 → ℂ} {L : R4 →L[ℝ] ℂ} {x : R4}
    (hf : HasFDerivAt f L x) (α : Fin 4) :
    realPartial 2 f α x = L (eBasis α) := by
  simp [realPartial, hf.fderiv, eBasis]

private lemma realPartial_coordC (α β : Fin 4) (x : R4) :
    realPartial 2 (fun y : R4 => (y α : ℂ)) β x = if α = β then (1 : ℂ) else 0 := by
  have h : HasFDerivAt (fun y : R4 => (y α : ℂ)) (coordC α) x := (coordC α).hasFDerivAt
  rw [realPartial_eq_of_hasFDerivAt h]
  simp only [coordC, ContinuousLinearMap.comp_apply, coordCLM_eBasis, ofRealCLM_apply]
  split_ifs <;> simp

private lemma realPartial_const (c : ℂ) (α : Fin 4) (x : R4) :
    realPartial 2 (fun _ : R4 => c) α x = 0 := by
  rw [realPartial_eq_of_hasFDerivAt (hasFDerivAt_const c x)]
  simp

private lemma realPartial_add {f g : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin 4) :
    realPartial 2 (fun y => f y + g y) α x = realPartial 2 f α x + realPartial 2 g α x := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [realPartial_eq_of_hasFDerivAt h]
  simp [realPartial, eBasis]

private lemma realPartial_sub {f g : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin 4) :
    realPartial 2 (fun y => f y - g y) α x = realPartial 2 f α x - realPartial 2 g α x := by
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [realPartial_eq_of_hasFDerivAt h]
  simp [realPartial, eBasis]

private lemma realPartial_const_mul (c : ℂ) {f : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (α : Fin 4) :
    realPartial 2 (fun y => c * f y) α x = c * realPartial 2 f α x := by
  have h : HasFDerivAt (fun y => c • f y) (c • fderiv ℝ f x) x := hf.hasFDerivAt.const_smul c
  simpa [realPartial, eBasis] using congrArg (fun L : R4 →L[ℝ] ℂ => L (eBasis α)) h.fderiv

private lemma realPartial_mul {f g : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (α : Fin 4) :
    realPartial 2 (fun y => f y * g y) α x =
      realPartial 2 f α x * g x + f x * realPartial 2 g α x := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [realPartial_eq_of_hasFDerivAt h]
  simp only [add_apply, smul_apply, smul_eq_mul,
    realPartial, eBasis]
  ring

private lemma realPartial_pow {f : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (m : ℕ) (α : Fin 4) :
    realPartial 2 (fun y => f y ^ m) α x =
      (m : ℂ) * f x ^ (m - 1) * realPartial 2 f α x := by
  induction m with
  | zero => simp [realPartial_const]
  | succ k ih =>
    simp only [pow_succ, Nat.add_sub_cancel]
    have hfk : DifferentiableAt ℝ (fun y => f y ^ k) x := hf.pow k
    rw [realPartial_mul hfk hf, ih]
    cases k with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hpow : f x ^ (r + 1) = f x ^ r * f x := pow_succ (f x) r
      rw [hpow]
      ring

private lemma realPartial_conj {f : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (α : Fin 4) :
    realPartial 2 (fun y => conj (f y)) α x = conj (realPartial 2 f α x) := by
  have h : HasFDerivAt (fun y => conj (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt
  rw [realPartial_eq_of_hasFDerivAt h]
  simp [realPartial, eBasis]

private lemma realPartial_ofReal {f : R4 → ℝ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (α : Fin 4) :
    realPartial 2 (fun y => (f y : ℂ)) α x = ((fderiv ℝ f x (eBasis α) : ℝ) : ℂ) := by
  have h : HasFDerivAt (fun y => (f y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  rw [realPartial_eq_of_hasFDerivAt h]
  simp

private lemma wirtingerZ_add {f g : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    wirtingerZ 2 (fun y => f y + g y) j x = wirtingerZ 2 f j x + wirtingerZ 2 g j x := by
  simp only [wirtingerZ, realPartial_add hf hg]
  ring

private lemma wirtingerZBar_add {f g : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    wirtingerZBar 2 (fun y => f y + g y) j x = wirtingerZBar 2 f j x + wirtingerZBar 2 g j x := by
  simp only [wirtingerZBar, realPartial_add hf hg]
  ring

private lemma wirtingerZ_mul {f g : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    wirtingerZ 2 (fun y => f y * g y) j x =
      wirtingerZ 2 f j x * g x + f x * wirtingerZ 2 g j x := by
  simp only [wirtingerZ, realPartial_mul hf hg]
  ring

private lemma wirtingerZBar_mul {f g : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 2) :
    wirtingerZBar 2 (fun y => f y * g y) j x =
      wirtingerZBar 2 f j x * g x + f x * wirtingerZBar 2 g j x := by
  simp only [wirtingerZBar, realPartial_mul hf hg]
  ring

private lemma wirtingerZ_const (c : ℂ) (j : Fin 2) (x : R4) :
    wirtingerZ 2 (fun _ : R4 => c) j x = 0 := by
  simp [wirtingerZ, realPartial_const]

private lemma wirtingerZBar_const (c : ℂ) (j : Fin 2) (x : R4) :
    wirtingerZBar 2 (fun _ : R4 => c) j x = 0 := by
  simp [wirtingerZBar, realPartial_const]

private lemma wirtingerZ_pow {f : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (m : ℕ) (j : Fin 2) :
    wirtingerZ 2 (fun y => f y ^ m) j x =
      (m : ℂ) * f x ^ (m - 1) * wirtingerZ 2 f j x := by
  simp only [wirtingerZ, realPartial_pow hf m]
  ring

private lemma wirtingerZBar_pow {f : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (m : ℕ) (j : Fin 2) :
    wirtingerZBar 2 (fun y => f y ^ m) j x =
      (m : ℂ) * f x ^ (m - 1) * wirtingerZBar 2 f j x := by
  simp only [wirtingerZBar, realPartial_pow hf m]
  ring

private lemma conj_wirtingerZBar {f : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (j : Fin 2) :
    conj (wirtingerZBar 2 f j x) = wirtingerZ 2 (fun y => conj (f y)) j x := by
  simp only [wirtingerZBar, wirtingerZ, realPartial_conj hf, map_mul, map_add, map_inv₀,
    map_ofNat, conj_I]
  ring

/-- The `j`-th complex coordinate `z_j(x) = x_(2j) + i x_(2j+1)` on `R^4`. -/
private noncomputable def zCoord (j : Fin 2) (x : R4) : ℂ :=
  (x (coordRe 2 j) : ℂ) + I * (x (coordIm 2 j) : ℂ)

/-- The `j`-th conjugate coordinate `zbar_j(x) = x_(2j) - i x_(2j+1)` on `R^4`. -/
private noncomputable def zBarCoord (j : Fin 2) (x : R4) : ℂ :=
  (x (coordRe 2 j) : ℂ) - I * (x (coordIm 2 j) : ℂ)

private lemma conj_zCoord (j : Fin 2) (x : R4) : conj (zCoord j x) = zBarCoord j x := by
  simp [zCoord, zBarCoord, sub_eq_add_neg]

private lemma contDiff_zCoord (j : Fin 2) {k : WithTop ℕ∞} : ContDiff ℝ k (zCoord j) :=
  (contDiff_coordC (coordRe 2 j)).add (contDiff_const.mul (contDiff_coordC (coordIm 2 j)))

private lemma contDiff_zBarCoord (j : Fin 2) {k : WithTop ℕ∞} : ContDiff ℝ k (zBarCoord j) :=
  (contDiff_coordC (coordRe 2 j)).sub (contDiff_const.mul (contDiff_coordC (coordIm 2 j)))

private lemma diffAt_zCoord (j : Fin 2) (x : R4) : DifferentiableAt ℝ (zCoord j) x :=
  ((contDiff_zCoord j (k := (⊤ : ℕ∞))).differentiable (by simp)).differentiableAt

private lemma diffAt_zBarCoord (j : Fin 2) (x : R4) : DifferentiableAt ℝ (zBarCoord j) x :=
  ((contDiff_zBarCoord j (k := (⊤ : ℕ∞))).differentiable (by simp)).differentiableAt

private lemma coordRe_ne_coordIm (j k : Fin 2) : coordRe 2 j ≠ coordIm 2 k := by
  intro h
  have hv : 2 * j.1 = 2 * k.1 + 1 := congrArg Fin.val h
  omega

private lemma coordRe_inj {j k : Fin 2} : coordRe 2 j = coordRe 2 k ↔ j = k := by
  constructor
  · intro h
    have hv : 2 * j.1 = 2 * k.1 := congrArg Fin.val h
    ext; omega
  · rintro rfl; rfl

private lemma coordIm_inj {j k : Fin 2} : coordIm 2 j = coordIm 2 k ↔ j = k := by
  constructor
  · intro h
    have hv : 2 * j.1 + 1 = 2 * k.1 + 1 := congrArg Fin.val h
    ext; omega
  · rintro rfl; rfl

private lemma wirtingerZ_zCoord (k j : Fin 2) (x : R4) :
    wirtingerZ 2 (zCoord k) j x = if k = j then 1 else 0 := by
  have hd1 : DifferentiableAt ℝ (fun y : R4 => (y (coordRe 2 k) : ℂ)) x :=
    (coordC (coordRe 2 k)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y : R4 => (y (coordIm 2 k) : ℂ)) x :=
    (coordC (coordIm 2 k)).differentiableAt
  have hd2I : DifferentiableAt ℝ (fun y : R4 => I * (y (coordIm 2 k) : ℂ)) x := hd2.const_mul I
  unfold zCoord wirtingerZ
  rw [realPartial_add hd1 hd2I, realPartial_add hd1 hd2I,
    realPartial_const_mul I hd2, realPartial_const_mul I hd2,
    realPartial_coordC, realPartial_coordC, realPartial_coordC, realPartial_coordC]
  rw [if_neg (coordRe_ne_coordIm k j), if_neg (coordRe_ne_coordIm j k).symm,
    if_congr coordRe_inj rfl rfl, if_congr coordIm_inj rfl rfl]
  split_ifs
  · norm_num [I_sq]
  · ring

private lemma wirtingerZBar_zCoord (k j : Fin 2) (x : R4) :
    wirtingerZBar 2 (zCoord k) j x = 0 := by
  have hd1 : DifferentiableAt ℝ (fun y : R4 => (y (coordRe 2 k) : ℂ)) x :=
    (coordC (coordRe 2 k)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y : R4 => (y (coordIm 2 k) : ℂ)) x :=
    (coordC (coordIm 2 k)).differentiableAt
  have hd2I : DifferentiableAt ℝ (fun y : R4 => I * (y (coordIm 2 k) : ℂ)) x := hd2.const_mul I
  unfold zCoord wirtingerZBar
  rw [realPartial_add hd1 hd2I, realPartial_add hd1 hd2I,
    realPartial_const_mul I hd2, realPartial_const_mul I hd2,
    realPartial_coordC, realPartial_coordC, realPartial_coordC, realPartial_coordC]
  rw [if_neg (coordRe_ne_coordIm k j), if_neg (coordRe_ne_coordIm j k).symm,
    if_congr coordRe_inj rfl rfl, if_congr coordIm_inj rfl rfl]
  split_ifs
  · norm_num [I_sq]
  · ring

private lemma wirtingerZ_zBarCoord (k j : Fin 2) (x : R4) :
    wirtingerZ 2 (zBarCoord k) j x = 0 := by
  have hd1 : DifferentiableAt ℝ (fun y : R4 => (y (coordRe 2 k) : ℂ)) x :=
    (coordC (coordRe 2 k)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y : R4 => (y (coordIm 2 k) : ℂ)) x :=
    (coordC (coordIm 2 k)).differentiableAt
  have hd2I : DifferentiableAt ℝ (fun y : R4 => I * (y (coordIm 2 k) : ℂ)) x := hd2.const_mul I
  unfold zBarCoord wirtingerZ
  rw [realPartial_sub hd1 hd2I, realPartial_sub hd1 hd2I,
    realPartial_const_mul I hd2, realPartial_const_mul I hd2,
    realPartial_coordC, realPartial_coordC, realPartial_coordC, realPartial_coordC]
  rw [if_neg (coordRe_ne_coordIm k j), if_neg (coordRe_ne_coordIm j k).symm,
    if_congr coordRe_inj rfl rfl, if_congr coordIm_inj rfl rfl]
  split_ifs
  · norm_num [I_sq]
  · ring

private lemma wirtingerZBar_zBarCoord (k j : Fin 2) (x : R4) :
    wirtingerZBar 2 (zBarCoord k) j x = if k = j then 1 else 0 := by
  have hd1 : DifferentiableAt ℝ (fun y : R4 => (y (coordRe 2 k) : ℂ)) x :=
    (coordC (coordRe 2 k)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun y : R4 => (y (coordIm 2 k) : ℂ)) x :=
    (coordC (coordIm 2 k)).differentiableAt
  have hd2I : DifferentiableAt ℝ (fun y : R4 => I * (y (coordIm 2 k) : ℂ)) x := hd2.const_mul I
  unfold zBarCoord wirtingerZBar
  rw [realPartial_sub hd1 hd2I, realPartial_sub hd1 hd2I,
    realPartial_const_mul I hd2, realPartial_const_mul I hd2,
    realPartial_coordC, realPartial_coordC, realPartial_coordC, realPartial_coordC]
  rw [if_neg (coordRe_ne_coordIm k j), if_neg (coordRe_ne_coordIm j k).symm,
    if_congr coordRe_inj rfl rfl, if_congr coordIm_inj rfl rfl]
  split_ifs
  · norm_num [I_sq]
  · ring

/-- Squared Euclidean norm `t(x) = ||x||^2 = sum_alpha x_alpha^2` on `R^4`. -/
private noncomputable def normSqR4 (x : R4) : ℝ := ‖x‖ ^ 2

private lemma normSqR4_eq_sum (x : R4) : normSqR4 x = ∑ α : Fin 4, x α ^ 2 := by
  simp [normSqR4, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private lemma normSqR4_eq_zCoord (x : R4) :
    (normSqR4 x : ℂ) = zCoord 0 x * zBarCoord 0 x + zCoord 1 x * zBarCoord 1 x := by
  rw [normSqR4_eq_sum, Fin.sum_univ_four]
  simp only [zCoord, zBarCoord, coordRe_zero, coordIm_zero, coordRe_one, coordIm_one,
    Complex.ofReal_add, Complex.ofReal_pow]
  ring_nf
  simp [I_sq]

private lemma contDiff_normSqR4 {k : WithTop ℕ∞} : ContDiff ℝ k normSqR4 :=
  contDiff_norm_sq ℝ

private lemma hasFDerivAt_normSqR4 (x : R4) :
    HasFDerivAt normSqR4 ((2 : ℝ) • innerSL ℝ x) x := by
  have h : HasFDerivAt normSqR4 ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have heq : ((2 : ℕ) • innerSL ℝ x) = ((2 : ℝ) • innerSL ℝ x) := by ext y; simp [two_smul]
  rwa [heq] at h

private lemma fderiv_normSqR4_eBasis (x : R4) (α : Fin 4) :
    fderiv ℝ normSqR4 x (eBasis α) = 2 * x α := by
  rw [(hasFDerivAt_normSqR4 x).fderiv]
  simp [eBasis, EuclideanSpace.inner_single_right]

private lemma realPartial_comp_normSqR4 {G : ℝ → ℝ} {x : R4}
    (hG : DifferentiableAt ℝ G (normSqR4 x)) (α : Fin 4) :
    realPartial 2 (fun y => (G (normSqR4 y) : ℂ)) α x =
      ((2 * x α * deriv G (normSqR4 x) : ℝ) : ℂ) := by
  have hcomp : HasFDerivAt (fun y => G (normSqR4 y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv G (normSqR4 x))).comp
        ((2 : ℝ) • innerSL ℝ x)) x :=
    hG.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_normSqR4 x)
  rw [realPartial_ofReal hcomp.differentiableAt, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, ← (hasFDerivAt_normSqR4 x).fderiv, fderiv_normSqR4_eBasis,
    smul_eq_mul]

private lemma wirtingerZ_comp_normSqR4 {G : ℝ → ℝ} {x : R4}
    (hG : DifferentiableAt ℝ G (normSqR4 x)) (j : Fin 2) :
    wirtingerZ 2 (fun y => (G (normSqR4 y) : ℂ)) j x =
      ((deriv G (normSqR4 x) : ℝ) : ℂ) * zBarCoord j x := by
  simp only [wirtingerZ, realPartial_comp_normSqR4 hG, zBarCoord, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

private lemma wirtingerZBar_comp_normSqR4 {G : ℝ → ℝ} {x : R4}
    (hG : DifferentiableAt ℝ G (normSqR4 x)) (j : Fin 2) :
    wirtingerZBar 2 (fun y => (G (normSqR4 y) : ℂ)) j x =
      ((deriv G (normSqR4 x) : ℝ) : ℂ) * zCoord j x := by
  simp only [wirtingerZBar, realPartial_comp_normSqR4 hG, zCoord, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

/-- The Euclidean unit ball `B^2` in `C^2` is a smooth bounded strongly pseudoconvex domain. -/
private theorem unitBall2_isStronglyPseudoconvex :
    IsSmoothBoundedStronglyPseudoconvexDomain 2 unitBall2 := by
  refine ⟨Metric.isOpen_ball, (convex_ball (0 : R4) 1).isConnected (Metric.nonempty_ball.2
    zero_lt_one), Metric.isBounded_ball, fun x => normSqR4 x - 1,
    contDiff_normSqR4.sub contDiff_const, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [unitBall2, Metric.mem_ball, dist_zero_right, Set.mem_ofPred, normSqR4, sub_neg]
    constructor
    · intro hx; nlinarith [norm_nonneg x]
    · intro hx; nlinarith [norm_nonneg x]
  · unfold unitBall2
    rw [frontier_ball (0 : R4) (one_ne_zero : (1 : ℝ) ≠ 0)]
    ext x
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_ofPred, normSqR4, sub_eq_zero]
    constructor
    · intro hx; rw [hx, one_pow]
    · intro hx; nlinarith [norm_nonneg x]
  · unfold unitBall2
    rw [frontier_ball (0 : R4) (one_ne_zero : (1 : ℝ) ≠ 0)]
    intro x hx hfd
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hfx : HasFDerivAt (fun y : R4 => normSqR4 y - 1) ((2 : ℝ) • innerSL ℝ x) x :=
      (hasFDerivAt_normSqR4 x).sub_const (1 : ℝ)
    have hval : fderiv ℝ (fun y : R4 => normSqR4 y - 1) x x = 2 := by
      rw [hfx.fderiv]
      simp [hx1]
    rw [hfd, zero_apply] at hval
    norm_num at hval
  · intro x _ w hw _
    have hzbar : ∀ k : Fin 2,
        wirtingerZBar 2 (fun y : R4 => ((normSqR4 y - 1 : ℝ) : ℂ)) k = zCoord k := by
      intro k; ext y
      have hG : HasDerivAt (fun t : ℝ => t - 1) 1 (normSqR4 y) := by
        simpa using (hasDerivAt_id (normSqR4 y)).sub_const (1 : ℝ)
      have hw1 :=
        wirtingerZBar_comp_normSqR4 (G := fun t : ℝ => t - 1) hG.differentiableAt k (x := y)
      simpa [hG.deriv] using hw1
    have hsum : (∑ j : Fin 2, ∑ k : Fin 2,
        wirtingerZ 2 (wirtingerZBar 2 (fun y : R4 => ((normSqR4 y - 1 : ℝ) : ℂ)) k) j x *
          w j * conj (w k)).re = ∑ j : Fin 2, Complex.normSq (w j) := by
      simp_rw [hzbar, wirtingerZ_zCoord]
      simp [Fin.sum_univ_two, Complex.mul_conj]
    rw [hsum]
    have hex : ∃ j : Fin 2, w j ≠ 0 := Function.ne_iff.mp hw
    rcases hex with ⟨j, hj⟩
    exact Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (w i))
      ⟨j, Finset.mem_univ j, Complex.normSq_pos.mpr hj⟩

/-! ## Section 2: Bessel-type radial entire series and first-eigenvalue asymptotics -/

private noncomputable def besselCoeff (m : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  (-lam) ^ k * (Nat.factorial (m + 2) : ℝ) /
    ((Nat.factorial k : ℝ) * (Nat.factorial (m + 2 + k) : ℝ))

private lemma besselCoeff_zero (m : ℕ) (lam : ℝ) : besselCoeff m lam 0 = 1 := by
  simp only [besselCoeff, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, add_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma abs_besselCoeff_le (m : ℕ) (lam : ℝ) (k : ℕ) :
    |besselCoeff m lam k| ≤ |lam| ^ k / (Nat.factorial k : ℝ) := by
  have hfac_le : (Nat.factorial (m + 2) : ℝ) ≤ (Nat.factorial (m + 2 + k) : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right _ _))
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m + 2 + k) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hrat : (Nat.factorial (m + 2) : ℝ) / (Nat.factorial (m + 2 + k) : ℝ) ≤ 1 :=
    (div_le_one hfac_pos).mpr hfac_le
  rw [besselCoeff, abs_div, abs_mul, abs_pow, abs_neg,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos (m + 2)) : (0 : ℝ) < _),
    abs_of_pos (mul_pos hk_pos hfac_pos)]
  have heq : |lam| ^ k * (Nat.factorial (m + 2) : ℝ) /
      ((Nat.factorial k : ℝ) * (Nat.factorial (m + 2 + k) : ℝ)) =
      (|lam| ^ k / (Nat.factorial k : ℝ)) *
        ((Nat.factorial (m + 2) : ℝ) / (Nat.factorial (m + 2 + k) : ℝ)) := by ring
  rw [heq]
  exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (abs_nonneg _) _) hk_pos.le) hrat

private lemma descFactorial_mul_factorial_cancel (k p : ℕ) :
    (Nat.descFactorial (k + p) p : ℝ) / (Nat.factorial (k + p) : ℝ) =
      1 / (Nat.factorial k : ℝ) := by
  have hnat : Nat.factorial k * Nat.descFactorial (k + p) p = Nat.factorial (k + p) := by
    simpa [Nat.add_sub_cancel] using Nat.factorial_mul_descFactorial (Nat.le_add_left p k)
  have hcast : (Nat.factorial k : ℝ) * (Nat.descFactorial (k + p) p : ℝ) =
      (Nat.factorial (k + p) : ℝ) := by exact_mod_cast hnat
  have hk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkp : (Nat.factorial (k + p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_div_iff hkp hk, ← hcast]
  ring

private lemma abs_besselDerivTerm_le (m p : ℕ) (lam t : ℝ) {R : ℝ} (ht : |t| ≤ R)
    (k : ℕ) :
    |(Nat.descFactorial (k + p) p : ℝ) * besselCoeff m lam (k + p) * t ^ k| ≤
      |lam| ^ p * ((|lam| * R) ^ k / (Nat.factorial k : ℝ)) := by
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  have hbc := abs_besselCoeff_le m lam (k + p)
  have htp : |t| ^ k ≤ R ^ k := pow_le_pow_left₀ (abs_nonneg t) ht k
  calc (Nat.descFactorial (k + p) p : ℝ) * |besselCoeff m lam (k + p)| * |t| ^ k
      ≤ (Nat.descFactorial (k + p) p : ℝ) * (|lam| ^ (k + p) / (Nat.factorial (k + p) : ℝ)) *
          R ^ k := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hbc (Nat.cast_nonneg _)) htp
          (pow_nonneg (abs_nonneg _) _)
        exact mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
    _ = |lam| ^ (k + p) * ((Nat.descFactorial (k + p) p : ℝ) / (Nat.factorial (k + p) : ℝ)) *
          R ^ k := by ring
    _ = |lam| ^ p * ((|lam| * R) ^ k / (Nat.factorial k : ℝ)) := by
        rw [descFactorial_mul_factorial_cancel, pow_add, mul_pow]
        ring

private lemma summable_besselSeries (m p : ℕ) (lam t : ℝ) :
    Summable (fun k : ℕ =>
      (Nat.descFactorial (k + p) p : ℝ) * besselCoeff m lam (k + p) * t ^ k) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|lam| * |t|)).mul_left (|lam| ^ p)) fun k => ?_
  simpa [Real.norm_eq_abs] using abs_besselDerivTerm_le m p lam t le_rfl k

/-- The `p`-th derivative power series of the radial Bessel function `g_{m, lam}`. -/
private noncomputable def besselSeries (m p : ℕ) (lam t : ℝ) : ℝ :=
  ∑' k : ℕ, (Nat.descFactorial (k + p) p : ℝ) * besselCoeff m lam (k + p) * t ^ k

/-- The radial entire function `g_{m, lam}(t) = sum_{k >= 0} c_k(m, lam) t^k`. -/
private noncomputable def besselG (m : ℕ) (lam t : ℝ) : ℝ := besselSeries m 0 lam t

private lemma besselG_eq_tsum (m : ℕ) (lam t : ℝ) :
    besselG m lam t = ∑' k : ℕ, besselCoeff m lam k * t ^ k := by
  simp [besselG, besselSeries]

private lemma besselG_zero (m : ℕ) (lam : ℝ) : besselG m lam 0 = 1 := by
  have hs : Summable (fun k : ℕ => besselCoeff m lam k * (0 : ℝ) ^ k) := by
    simpa using summable_besselSeries m 0 lam 0
  rw [besselG_eq_tsum, hs.tsum_eq_zero_add]
  simp [besselCoeff_zero]

private lemma hasDerivAt_besselSeries (m p : ℕ) (lam t : ℝ) :
    HasDerivAt (besselSeries m p lam) (besselSeries m (p + 1) lam t) t := by
  let term : ℕ → ℝ → ℝ := fun k s =>
    (Nat.descFactorial (k + p) p : ℝ) * besselCoeff m lam (k + p) * s ^ k
  let dterm : ℕ → ℝ → ℝ := fun k s =>
    match k with
    | 0 => 0
    | r + 1 => (Nat.descFactorial (r + (p + 1)) (p + 1) : ℝ) *
        besselCoeff m lam (r + (p + 1)) * s ^ r
  have hder : ∀ k s, HasDerivAt (term k) (dterm k s) s := by
    intro k s
    cases k with
    | zero =>
      dsimp [term, dterm]
      simpa using hasDerivAt_const s ((Nat.descFactorial p p : ℝ) * besselCoeff m lam p)
    | succ r =>
      dsimp [term, dterm]
      have hp : HasDerivAt (fun u : ℝ => u ^ (r + 1)) (((r + 1 : ℕ) : ℝ) * s ^ r) s := by
        simpa using hasDerivAt_pow (r + 1) s
      have hm := hp.const_mul ((Nat.descFactorial (r + 1 + p) p : ℝ) *
        besselCoeff m lam (r + 1 + p))
      have hsub : r + (p + 1) - p = r + 1 := by omega
      have hidx : r + 1 + p = r + (p + 1) := by omega
      refine hm.congr_deriv ?_
      rw [hidx, hsub]
      push_cast; ring
  let R : ℝ := |t| + 1
  let bound : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | r + 1 => |lam| ^ (p + 1) * ((|lam| * R) ^ r / (Nat.factorial r : ℝ))
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial (|lam| * R)).mul_left (|lam| ^ (p + 1))
  have hbound : ∀ k s, s ∈ Metric.ball t 1 → ‖dterm k s‖ ≤ bound k := by
    intro k s hs
    have hsR : |s| ≤ R := by
      have h1 : |s - t| < 1 := by simpa [Real.dist_eq] using hs
      linarith [abs_sub_abs_le_abs_sub s t]
    cases k with
    | zero => simp [dterm, bound]
    | succ r =>
      simpa [dterm, bound, Real.norm_eq_abs] using
        abs_besselDerivTerm_le m (p + 1) lam s hsR r
  have hmain : HasDerivAt (fun s => ∑' k, term k s) (∑' k, dterm k t) t :=
    hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
      (convex_ball t 1).isPreconnected (fun k s _ => hder k s) hbound (Metric.mem_ball_self
        zero_lt_one) (summable_besselSeries m p lam t) (Metric.mem_ball_self zero_lt_one)
  have hdsum : (∑' k, dterm k t) = besselSeries m (p + 1) lam t := by
    have hds : Summable (fun k => dterm k t) := by
      rw [← summable_nat_add_iff 1]
      exact summable_besselSeries m (p + 1) lam t
    rw [hds.tsum_eq_zero_add]
    simp [dterm, besselSeries]
  rw [hdsum] at hmain
  exact hmain

private lemma deriv_besselSeries (m p : ℕ) (lam : ℝ) :
    deriv (besselSeries m p lam) = besselSeries m (p + 1) lam :=
  funext fun t => (hasDerivAt_besselSeries m p lam t).deriv

private lemma contDiff_nat_besselSeries (m : ℕ) (lam : ℝ) :
    ∀ q p : ℕ, ContDiff ℝ q (besselSeries m p lam)
  | 0, p => contDiff_zero.mpr
      (show Differentiable ℝ (besselSeries m p lam) from
        fun t => (hasDerivAt_besselSeries m p lam t).differentiableAt).continuous
  | q + 1, p => (contDiff_succ_iff_deriv (n := (q : ℕ∞))).mpr
      ⟨fun t => (hasDerivAt_besselSeries m p lam t).differentiableAt, by simp,
        by rw [deriv_besselSeries]; exact contDiff_nat_besselSeries m lam q (p + 1)⟩

private lemma contDiff_besselG (m : ℕ) (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (besselG m lam) :=
  contDiff_infty.mpr fun q => contDiff_nat_besselSeries m lam q 0

private lemma deriv_besselG_eq (m : ℕ) (lam : ℝ) :
    deriv (besselG m lam) = besselSeries m 1 lam :=
  deriv_besselSeries m 0 lam

private lemma contDiff_deriv_besselG (m : ℕ) (lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv (besselG m lam)) := by
  rw [deriv_besselG_eq]
  exact contDiff_infty.mpr fun q => contDiff_nat_besselSeries m lam q 1

private lemma besselCoeff_recurrence (m : ℕ) (lam : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * ((m : ℝ) + 3 + (k : ℝ)) * besselCoeff m lam (k + 1) =
      -lam * besselCoeff m lam k := by
  simp only [besselCoeff, pow_succ]
  have h1 : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2 : (Nat.factorial (m + 2 + (k + 1)) : ℝ) =
      ((m : ℝ) + 3 + (k : ℝ)) * (Nat.factorial (m + 2 + k) : ℝ) := by
    have heq : m + 2 + (k + 1) = (m + 2 + k) + 1 := by omega
    rw [heq, Nat.factorial_succ]; push_cast; ring
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hm3 : ((m : ℝ) + 3 + (k : ℝ)) ≠ 0 := by positivity
  have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm : (Nat.factorial (m + 2 + k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [h1, h2]
  field_simp

/-- Exact Bessel-type radial ODE `t g''(t) + (m + 3) g'(t) = -lam g(t)`. -/
private lemma besselG_ode (m : ℕ) (lam t : ℝ) :
    t * deriv (deriv (besselG m lam)) t + ((m : ℝ) + 3) * deriv (besselG m lam) t =
      -lam * besselG m lam t := by
  have hd1 : deriv (besselG m lam) = besselSeries m 1 lam := deriv_besselSeries m 0 lam
  have hd2 : deriv (deriv (besselG m lam)) = besselSeries m 2 lam := by
    rw [hd1]; exact deriv_besselSeries m 1 lam
  rw [hd2, hd1, besselG]
  have hs0 := summable_besselSeries m 0 lam t
  have hs1 := summable_besselSeries m 1 lam t
  have hs2 := summable_besselSeries m 2 lam t
  let f2 : ℕ → ℝ := fun k =>
    (k : ℝ) * ((k : ℝ) + 1) * besselCoeff m lam (k + 1) * t ^ k
  have hf2_eq : ∀ k : ℕ, f2 (k + 1) =
      t * ((Nat.descFactorial (k + 2) 2 : ℝ) * besselCoeff m lam (k + 2) * t ^ k) := by
    intro k
    have hd : Nat.descFactorial (k + 2) 2 = (k + 2) * (k + 1) := by
      simp [Nat.descFactorial_succ]; ring
    simp only [f2, hd, pow_succ]
    push_cast
    ring
  have hf2_sum : Summable f2 := by
    rw [← summable_nat_add_iff 1]
    exact (hs2.mul_left t).congr fun k => (hf2_eq k).symm
  have ht2 : t * besselSeries m 2 lam t = ∑' k, f2 k := by
    rw [hf2_sum.tsum_eq_zero_add]
    simp only [f2, Nat.cast_zero, zero_mul, zero_add]
    rw [besselSeries, ← tsum_mul_left]
    exact tsum_congr fun k => (hf2_eq k).symm
  have hm1 : ((m : ℝ) + 3) * besselSeries m 1 lam t =
      ∑' k : ℕ, ((m : ℝ) + 3) * (((k : ℝ) + 1) * besselCoeff m lam (k + 1) * t ^ k) := by
    rw [besselSeries, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp
  rw [ht2, hm1, ← hf2_sum.tsum_add ((hs1.mul_left ((m : ℝ) + 3)).congr fun k => by
    simp)]
  rw [besselSeries, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hrec := besselCoeff_recurrence m lam k
  dsimp only [f2]
  simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, add_zero]
  calc (k : ℝ) * ((k : ℝ) + 1) * besselCoeff m lam (k + 1) * t ^ k +
        ((m : ℝ) + 3) * (((k : ℝ) + 1) * besselCoeff m lam (k + 1) * t ^ k)
      = (((k : ℝ) + 1) * ((m : ℝ) + 3 + (k : ℝ)) * besselCoeff m lam (k + 1)) * t ^ k := by ring
    _ = -lam * (besselCoeff m lam k * t ^ k) := by rw [hrec]; ring

/-- Boundary functional `B_m(lam) = g'_{m, lam}(1) + g_{m, lam}(1)`. -/
private noncomputable def besselBC (m : ℕ) (lam : ℝ) : ℝ :=
  deriv (besselG m lam) 1 + besselG m lam 1

private lemma summable_besselBC (m : ℕ) (lam : ℝ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * besselCoeff m lam k) := by
  have hs0 : Summable (fun k : ℕ => besselCoeff m lam k) := by
    simpa using summable_besselSeries m 0 lam 1
  have hs1 : Summable (fun k : ℕ => (k : ℝ) * besselCoeff m lam k) := by
    rw [← summable_nat_add_iff 1]
    simpa using summable_besselSeries m 1 lam 1
  exact (hs1.add hs0).congr fun k => by ring

private lemma besselBC_eq_tsum (m : ℕ) (lam : ℝ) :
    besselBC m lam = ∑' k : ℕ, ((k : ℝ) + 1) * besselCoeff m lam k := by
  rw [besselBC, deriv_besselG_eq, besselG]
  have hs0 : Summable (fun k : ℕ => besselCoeff m lam k) := by
    simpa using summable_besselSeries m 0 lam 1
  have hs1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * besselCoeff m lam (k + 1)) := by
    simpa using summable_besselSeries m 1 lam 1
  have hbc := summable_besselBC m lam
  have hg1 : besselSeries m 0 lam 1 =
      besselCoeff m lam 0 + ∑' k : ℕ, besselCoeff m lam (k + 1) := by
    simpa [besselSeries] using hs0.tsum_eq_zero_add
  have hdg1 : besselSeries m 1 lam 1 =
      ∑' k : ℕ, ((k : ℝ) + 1) * besselCoeff m lam (k + 1) := by
    simp [besselSeries]
  rw [hbc.tsum_eq_zero_add, hg1, hdg1]
  have hadd : (∑' k : ℕ, ((k : ℝ) + 1) * besselCoeff m lam (k + 1)) +
      (∑' k : ℕ, besselCoeff m lam (k + 1)) =
      ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) * besselCoeff m lam (k + 1) := by
    rw [← hs1.tsum_add (summable_nat_add_iff 1 |>.mpr hs0)]
    refine tsum_congr fun k => ?_
    push_cast; ring
  simp only [Nat.cast_zero, zero_add, one_mul]
  linarith

private lemma summable_poly_mul_pow_div_fact (R : ℝ) (d : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ d * (|R| ^ k / (Nat.factorial k : ℝ))) := by
  induction d with
  | zero => simpa using Real.summable_pow_div_factorial |R|
  | succ r ih =>
    rw [← summable_nat_add_iff 1]
    refine Summable.of_norm_bounded (ih.mul_left (2 ^ (r + 1) * |R|)) fun k => ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfk : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hstep : (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) := by push_cast; linarith
    have hpow : (((k + 1 : ℕ) : ℝ) + 1) ^ (r + 1) ≤
        2 ^ (r + 1) * ((k : ℝ) + 1) ^ (r + 1) := by
      calc (((k + 1 : ℕ) : ℝ) + 1) ^ (r + 1)
          ≤ (2 * ((k : ℝ) + 1)) ^ (r + 1) := pow_le_pow_left₀ (by positivity) hstep _
        _ = 2 ^ (r + 1) * ((k : ℝ) + 1) ^ (r + 1) := mul_pow _ _ _
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hnn : 0 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ (r + 1) *
        (|R| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc (((k + 1 : ℕ) : ℝ) + 1) ^ (r + 1) * (|R| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
        ≤ (2 ^ (r + 1) * ((k : ℝ) + 1) ^ (r + 1)) *
            (|R| ^ (k + 1) / (((k : ℝ) + 1) * (Nat.factorial k : ℝ))) := by
          rw [← hfac]
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2 ^ (r + 1) * |R|) * (((k : ℝ) + 1) ^ r * (|R| ^ k / (Nat.factorial k : ℝ))) := by
          rw [pow_succ ((k : ℝ) + 1) r, pow_succ |R| k]
          field_simp

private lemma continuous_besselBC (m : ℕ) : Continuous (besselBC m) := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  let R : ℝ := |lam₀| + 1
  have hsum : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 1 * (|R| ^ k / (Nat.factorial k : ℝ))) :=
    summable_poly_mul_pow_div_fact R 1
  have hcont : ContinuousOn (fun lam => ∑' k : ℕ, ((k : ℝ) + 1) * besselCoeff m lam k)
      (Metric.ball lam₀ 1) := by
    refine continuousOn_tsum (fun k => ?_) hsum fun k lam hlam => ?_
    · unfold besselCoeff
      fun_prop
    · have hlR : |lam| ≤ |R| := by
        have h1 : |lam - lam₀| < 1 := by simpa [Real.dist_eq] using hlam
        have h2 : |lam| ≤ R := by linarith [abs_sub_abs_le_abs_sub lam lam₀]
        exact h2.trans (le_abs_self R)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), pow_one]
      exact mul_le_mul_of_nonneg_left
        ((abs_besselCoeff_le m lam k).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hlR k)
            (Nat.cast_nonneg _))) (by positivity)
  have hfun : besselBC m = fun lam => ∑' k : ℕ, ((k : ℝ) + 1) * besselCoeff m lam k :=
    funext (besselBC_eq_tsum m)
  rw [hfun]
  exact hcont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

private lemma besselCoeff_eq_alt_prod (m : ℕ) (lam : ℝ) (k : ℕ) :
    besselCoeff m lam k =
      ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) *
        ∏ j ∈ Finset.range k, (lam / ((m : ℝ) + 3 + (j : ℝ))) := by
  induction k with
  | zero => simp [besselCoeff_zero]
  | succ r ih =>
    have hrec := besselCoeff_recurrence m lam r
    have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
    have hm3 : ((m : ℝ) + 3 + (r : ℝ)) ≠ 0 := by positivity
    have hfk : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hbc : besselCoeff m lam (r + 1) =
        (-lam / (((r : ℝ) + 1) * ((m : ℝ) + 3 + (r : ℝ)))) * besselCoeff m lam r := by
      field_simp; linarith
    have hfac : (Nat.factorial (r + 1) : ℝ) = ((r : ℝ) + 1) * (Nat.factorial r : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hbc, ih, Finset.prod_range_succ, pow_succ (-1 : ℝ), hfac]
    field_simp

private lemma one_sub_prod_le_sum {k : ℕ} (a : ℕ → ℝ)
    (ha0 : ∀ j ∈ Finset.range k, 0 ≤ a j) (ha1 : ∀ j ∈ Finset.range k, a j ≤ 1) :
    0 ≤ 1 - ∏ j ∈ Finset.range k, a j ∧
      1 - ∏ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k, (1 - a j) := by
  induction k with
  | zero => simp
  | succ r ih =>
    have ha0' : ∀ j ∈ Finset.range r, 0 ≤ a j :=
      fun j hj => ha0 j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have ha1' : ∀ j ∈ Finset.range r, a j ≤ 1 :=
      fun j hj => ha1 j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    obtain ⟨h0, hle⟩ := ih ha0' ha1'
    have har0 : 0 ≤ a r := ha0 r (Finset.mem_range.mpr (Nat.lt_succ_self r))
    have har1 : a r ≤ 1 := ha1 r (Finset.mem_range.mpr (Nat.lt_succ_self r))
    have hp0 : 0 ≤ ∏ j ∈ Finset.range r, a j := Finset.prod_nonneg ha0'
    have hp1 : ∏ j ∈ Finset.range r, a j ≤ 1 := by linarith
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    refine ⟨?_, ?_⟩
    · nlinarith
    · have hid : 1 - (∏ j ∈ Finset.range r, a j) * a r =
          (1 - ∏ j ∈ Finset.range r, a j) * a r + (1 - a r) := by ring
      rw [hid]
      have hmul : (1 - ∏ j ∈ Finset.range r, a j) * a r ≤ 1 - ∏ j ∈ Finset.range r, a j :=
        mul_le_of_le_one_right h0 har1
      linarith

private lemma tendsto_scaled_one_sub_prod (ε : ℝ) (k : ℕ) :
    Tendsto (fun m : ℕ =>
      (m : ℝ) * (1 - ∏ j ∈ Finset.range k, (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ)))))
      atTop (𝓝 (∑ j ∈ Finset.range k, ((j : ℝ) + 1 - ε))) := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hid : ∀ m : ℕ,
        (m : ℝ) * (1 - ∏ j ∈ Finset.range (r + 1),
          (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ)))) =
        ((m : ℝ) * (1 - ∏ j ∈ Finset.range r,
          (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ))))) *
            (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (r : ℝ))) +
        ((r : ℝ) + 1 - ε) * ((m : ℝ) / ((m : ℝ) + 3 + (r : ℝ))) := by
      intro m
      have hden : ((m : ℝ) + 3 + (r : ℝ)) ≠ 0 := by positivity
      rw [Finset.prod_range_succ]
      have hsub : 1 - ((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (r : ℝ)) =
          ((r : ℝ) + 1 - ε) / ((m : ℝ) + 3 + (r : ℝ)) := by field_simp; ring
      calc (m : ℝ) * (1 - (∏ j ∈ Finset.range r,
              (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ)))) *
              (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (r : ℝ))))
          = ((m : ℝ) * (1 - ∏ j ∈ Finset.range r,
              (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ))))) *
              (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (r : ℝ))) +
            (m : ℝ) * (1 - ((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (r : ℝ))) := by ring
        _ = _ := by rw [hsub]; ring
    have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrat : ∀ c : ℝ, Tendsto (fun m : ℕ => ((m : ℝ) + c) / ((m : ℝ) + 3 + (r : ℝ)))
        atTop (𝓝 1) := by
      intro c
      have hnum : Tendsto (fun m : ℕ => 1 + c * (m : ℝ)⁻¹) atTop (𝓝 (1 + c * 0)) :=
        tendsto_const_nhds.add (hinv.const_mul c)
      have hden : Tendsto (fun m : ℕ => 1 + (3 + (r : ℝ)) * (m : ℝ)⁻¹) atTop
          (𝓝 (1 + (3 + (r : ℝ)) * 0)) :=
        tendsto_const_nhds.add (hinv.const_mul (3 + (r : ℝ)))
      have hq : Tendsto (fun m : ℕ =>
          (1 + c * (m : ℝ)⁻¹) / (1 + (3 + (r : ℝ)) * (m : ℝ)⁻¹)) atTop (𝓝 1) := by
        have h10 : (1 : ℝ) + (3 + (r : ℝ)) * 0 ≠ 0 := by norm_num
        have hd : Tendsto (fun m : ℕ =>
            (1 + c * (m : ℝ)⁻¹) / (1 + (3 + (r : ℝ)) * (m : ℝ)⁻¹))
            atTop (𝓝 ((1 + c * 0) / (1 + (3 + (r : ℝ)) * 0))) := hnum.div hden h10
        simpa using hd
      refine hq.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hd0 : ((m : ℝ) + 3 + (r : ℝ)) ≠ 0 := by positivity
      have hd1 : 1 + (3 + (r : ℝ)) * (m : ℝ)⁻¹ ≠ 0 := by positivity
      field_simp
      ring
    have h1 := ih.mul (hrat (2 + ε))
    have h2 : Tendsto (fun m : ℕ => ((r : ℝ) + 1 - ε) * ((m : ℝ) / ((m : ℝ) + 3 + (r : ℝ))))
        atTop (𝓝 (((r : ℝ) + 1 - ε) * 1)) := by
      simpa using (hrat 0).const_mul ((r : ℝ) + 1 - ε)
    rw [Finset.sum_range_succ, funext hid]
    have hsum := h1.add h2
    simp only [mul_one, ← add_assoc] at hsum
    exact hsum

private lemma tsum_descFact_alt_exp (d : ℕ) :
    (∑' k : ℕ, (Nat.descFactorial k d : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) =
      (-1 : ℝ) ^ d * Real.exp (-1) := by
  have hexp : (∑' k : ℕ, (-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) = Real.exp (-1) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hsum : Summable (fun k : ℕ =>
      (Nat.descFactorial k d : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
    rw [← summable_nat_add_iff d]
    refine ((Real.summable_pow_div_factorial (-1)).mul_left ((-1 : ℝ) ^ d)).congr fun k => ?_
    have hc := descFactorial_mul_factorial_cancel k d
    rw [pow_add]
    calc (-1 : ℝ) ^ d * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ d) * (1 / (Nat.factorial k : ℝ)) := by ring
      _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ d) *
            ((Nat.descFactorial (k + d) d : ℝ) / (Nat.factorial (k + d) : ℝ)) := by rw [← hc]
      _ = (Nat.descFactorial (k + d) d : ℝ) *
            (((-1 : ℝ) ^ k * (-1 : ℝ) ^ d) / (Nat.factorial (k + d) : ℝ)) := by ring
  rw [← hsum.sum_add_tsum_nat_add d]
  have hzero : (∑ k ∈ Finset.range d,
      (Nat.descFactorial k d : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)]
    simp
  rw [hzero, zero_add, ← hexp, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hc := descFactorial_mul_factorial_cancel k d
  rw [pow_add]
  calc (Nat.descFactorial (k + d) d : ℝ) *
        (((-1 : ℝ) ^ k * (-1 : ℝ) ^ d) / (Nat.factorial (k + d) : ℝ))
      = ((-1 : ℝ) ^ d * (-1 : ℝ) ^ k) *
          ((Nat.descFactorial (k + d) d : ℝ) / (Nat.factorial (k + d) : ℝ)) := by ring
    _ = (-1 : ℝ) ^ d * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) := by rw [hc]; ring

private lemma tsum_kp1_alt :
    (∑' k : ℕ, ((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) = 0 := by
  have hs0 : Summable (fun k : ℕ =>
      (Nat.descFactorial k 0 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
    simpa using (Real.summable_pow_div_factorial (1 : ℝ)).of_norm_bounded_eventually (by
      filter_upwards with k; simp)
  have hs1 : Summable (fun k : ℕ =>
      (Nat.descFactorial k 1 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
    refine Summable.of_norm_bounded (summable_poly_mul_pow_div_fact 1 1) fun k => ?_
    simp only [Nat.descFactorial_one, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
      abs_one, one_pow, Nat.abs_cast, pow_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hcongr : (fun k : ℕ => ((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) =
      fun k : ℕ => (Nat.descFactorial k 1 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
        (Nat.descFactorial k 0 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
    ext k; simp; ring
  rw [hcongr, hs1.tsum_add hs0, tsum_descFact_alt_exp 1, tsum_descFact_alt_exp 0]
  ring

private lemma descFact_cast_two (k : ℕ) :
    (Nat.descFactorial k 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ r =>
    simp [Nat.descFactorial_succ]; ring

private lemma descFact_cast_three (k : ℕ) :
    (Nat.descFactorial k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  cases k with
  | zero => simp
  | succ r =>
    cases r with
    | zero => simp
    | succ s =>
      simp [Nat.descFactorial_succ]; ring

private lemma summable_descFact_alt (d : ℕ) :
    Summable (fun k : ℕ =>
      (Nat.descFactorial k d : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
  refine Summable.of_norm_bounded (summable_poly_mul_pow_div_fact 1 d) fun k => ?_
  have hdle : (Nat.descFactorial k d : ℝ) ≤ ((k : ℝ) + 1) ^ d := by
    have hnat : Nat.descFactorial k d ≤ (k + 1) ^ d :=
      (Nat.descFactorial_le_pow k d).trans (Nat.pow_le_pow_left (Nat.le_succ k) d)
    exact_mod_cast hnat
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_right hdle (by positivity)

private lemma tsum_k_kp1_alt :
    (∑' k : ℕ, (k : ℝ) * ((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) =
      -Real.exp (-1) := by
  have h2 := summable_descFact_alt 2
  have h1 := (summable_descFact_alt 1).mul_left 2
  have heq : (fun k : ℕ => (k : ℝ) * ((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) =
      fun k : ℕ => (Nat.descFactorial k 2 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
        2 * ((Nat.descFactorial k 1 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
    ext k; rw [descFact_cast_two]; simp; ring
  rw [heq, h2.tsum_add h1, tsum_mul_left, tsum_descFact_alt_exp 2, tsum_descFact_alt_exp 1]
  ring

private lemma tsum_k_kp1_sq_alt :
    (∑' k : ℕ, (k : ℝ) * ((k : ℝ) + 1) ^ 2 * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) = 0 := by
  have h3 := summable_descFact_alt 3
  have h2 := (summable_descFact_alt 2).mul_left 5
  have h1 := (summable_descFact_alt 1).mul_left 4
  have heq : (fun k : ℕ =>
      (k : ℝ) * ((k : ℝ) + 1) ^ 2 * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) =
      fun k : ℕ => ((Nat.descFactorial k 3 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) +
        5 * ((Nat.descFactorial k 2 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)))) +
        4 * ((Nat.descFactorial k 1 : ℝ) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
    ext k; rw [descFact_cast_three, descFact_cast_two]; simp; ring
  rw [heq, (h3.add h2).tsum_add h1, h3.tsum_add h2, tsum_mul_left, tsum_mul_left,
    tsum_descFact_alt_exp 3, tsum_descFact_alt_exp 2, tsum_descFact_alt_exp 1]
  ring

private lemma sum_range_linear (ε : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((j : ℝ) + 1 - ε)) =
      (k : ℝ) * ((k : ℝ) + 1) / 2 - ε * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Exact first-order asymptotic `lim_{m -> infty} m * B_m(m + 2 + eps) = -eps * exp(-1)` for
`eps in [-1/2, 1/2]`. -/
private theorem tendsto_besselBC_near_shift {ε : ℝ} (hε1 : -(1 / 2 : ℝ) ≤ ε)
    (hε2 : ε ≤ 1 / 2) :
    Tendsto (fun m : ℕ => (m : ℝ) * besselBC m ((m : ℝ) + 2 + ε))
      atTop (𝓝 (-ε * Real.exp (-1))) := by
  let F : ℕ → ℕ → ℝ := fun m k =>
    -((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) *
      ((m : ℝ) * (1 - ∏ j ∈ Finset.range k, (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ)))))
  let G : ℕ → ℝ := fun k =>
    -((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) *
      ((k : ℝ) * ((k : ℝ) + 1) / 2 - ε * (k : ℝ))
  let bound : ℕ → ℝ := fun k =>
    2 * (((k : ℝ) + 1) ^ 3 * (|(1 : ℝ)| ^ k / (Nat.factorial k : ℝ)))
  have hrew : ∀ m : ℕ, (m : ℝ) * besselBC m ((m : ℝ) + 2 + ε) = ∑' k, F m k := by
    intro m
    have hs1 := (summable_besselBC m ((m : ℝ) + 2 + ε)).mul_left (m : ℝ)
    have hs0 : Summable (fun k : ℕ =>
        (m : ℝ) * (((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)))) := by
      refine (Summable.of_norm_bounded (summable_poly_mul_pow_div_fact 1 1) fun k => ?_).mul_left
        (m : ℝ)
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        Nat.abs_cast, pow_one, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      exact le_rfl
    have hzero : (∑' k : ℕ,
        (m : ℝ) * (((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)))) = 0 := by
      rw [tsum_mul_left, tsum_kp1_alt, mul_zero]
    have hdiff : ∀ k : ℕ,
        (m : ℝ) * (((k : ℝ) + 1) * besselCoeff m ((m : ℝ) + 2 + ε) k) -
          (m : ℝ) * (((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) = F m k := by
      intro k
      simp only [F, besselCoeff_eq_alt_prod]
      ring
    calc (m : ℝ) * besselBC m ((m : ℝ) + 2 + ε)
        = (∑' k : ℕ, (m : ℝ) * (((k : ℝ) + 1) * besselCoeff m ((m : ℝ) + 2 + ε) k)) -
            (∑' k : ℕ, (m : ℝ) * (((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)))) := by
          rw [besselBC_eq_tsum, tsum_mul_left, hzero, sub_zero]
      _ = ∑' k : ℕ, F m k := by
          rw [← hs1.tsum_sub hs0]
          exact tsum_congr hdiff
  have hlim_k : ∀ k : ℕ, Tendsto (fun m => F m k) atTop (𝓝 (G k)) := by
    intro k
    have ht := (tendsto_scaled_one_sub_prod ε k).const_mul
      (-((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)))
    rw [sum_range_linear] at ht
    exact ht
  have hdom : ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, ‖F m k‖ ≤ bound k := by
    filter_upwards with m k
    have ha0 : ∀ j ∈ Finset.range k,
        0 ≤ ((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ)) := by
      intro j _; apply div_nonneg <;> linarith [Nat.cast_nonneg (α := ℝ) m,
        Nat.cast_nonneg (α := ℝ) j]
    have ha1 : ∀ j ∈ Finset.range k,
        ((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ)) ≤ 1 := by
      intro j _
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨hp0, hple⟩ := one_sub_prod_le_sum _ ha0 ha1
    have hmp : (m : ℝ) * (1 - ∏ j ∈ Finset.range k,
        (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ)))) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
      calc (m : ℝ) * (1 - ∏ j ∈ Finset.range k,
              (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ))))
          ≤ (m : ℝ) * ∑ j ∈ Finset.range k,
              (1 - ((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ))) :=
            mul_le_mul_of_nonneg_left hple (Nat.cast_nonneg m)
        _ = ∑ j ∈ Finset.range k,
              ((m : ℝ) / ((m : ℝ) + 3 + (j : ℝ))) * ((j : ℝ) + 1 - ε) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hd : ((m : ℝ) + 3 + (j : ℝ)) ≠ 0 := by positivity
            field_simp; ring
        _ ≤ ∑ j ∈ Finset.range k, ((k : ℝ) + 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjk : (j : ℝ) ≤ (k : ℝ) :=
              Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hj))
            have hmr : (m : ℝ) / ((m : ℝ) + 3 + (j : ℝ)) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
            have hjpos : 0 ≤ (j : ℝ) + 1 - ε := by linarith [Nat.cast_nonneg (α := ℝ) j]
            calc ((m : ℝ) / ((m : ℝ) + 3 + (j : ℝ))) * ((j : ℝ) + 1 - ε)
                ≤ 1 * ((j : ℝ) + 1 - ε) := mul_le_mul_of_nonneg_right hmr hjpos
              _ ≤ (k : ℝ) + 2 := by linarith
        _ = (k : ℝ) * ((k : ℝ) + 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hnn : 0 ≤ (m : ℝ) * (1 - ∏ j ∈ Finset.range k,
        (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ)))) := mul_nonneg (Nat.cast_nonneg m) hp0
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1abs : |(1 : ℝ)| = 1 := abs_one
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos hkpos, abs_div, abs_pow, abs_neg,
      h1abs, one_pow, Nat.abs_cast, abs_of_nonneg hnn]
    calc ((k : ℝ) + 1) * (1 / (Nat.factorial k : ℝ)) *
          ((m : ℝ) * (1 - ∏ j ∈ Finset.range k,
            (((m : ℝ) + 2 + ε) / ((m : ℝ) + 3 + (j : ℝ)))))
        ≤ ((k : ℝ) + 1) * (1 / (Nat.factorial k : ℝ)) * (2 * ((k : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hmp (by positivity)
      _ = 2 * (((k : ℝ) + 1) ^ 3 * (1 / (Nat.factorial k : ℝ))) := by ring
  have htsum : Tendsto (fun m => ∑' k, F m k) atTop (𝓝 (∑' k, G k)) :=
    tendsto_tsum_of_dominated_convergence ((summable_poly_mul_pow_div_fact 1 3).mul_left 2)
      hlim_k hdom
  have hGsum : (∑' k, G k) = -ε * Real.exp (-1) := by
    have hsA0 : Summable (fun k : ℕ =>
        (k : ℝ) * ((k : ℝ) + 1) ^ 2 * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
      refine Summable.of_norm_bounded (summable_poly_mul_pow_div_fact 1 3) fun k => ?_
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1abs : |(1 : ℝ)| = 1 := abs_one
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_pow,
        abs_of_pos hkpos, abs_div, abs_pow, abs_neg, h1abs, one_pow, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [sq_nonneg ((k : ℝ) + 1)]
    have hsA := hsA0.mul_left (-(1 / 2 : ℝ))
    have hsB0 : Summable (fun k : ℕ =>
        (k : ℝ) * ((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
      refine Summable.of_norm_bounded (summable_poly_mul_pow_div_fact 1 2) fun k => ?_
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1abs : |(1 : ℝ)| = 1 := abs_one
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
        abs_of_pos hkpos, abs_div, abs_pow, abs_neg, h1abs, one_pow, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsB := hsB0.mul_left ε
    have hGeq : G = fun k : ℕ =>
        (-(1 / 2 : ℝ)) * ((k : ℝ) * ((k : ℝ) + 1) ^ 2 *
          ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) +
        ε * ((k : ℝ) * ((k : ℝ) + 1) * ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
      ext k; dsimp only [G]; ring
    rw [hGeq, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left, tsum_k_kp1_sq_alt, tsum_k_kp1_alt]
    ring
  rw [hGsum] at htsum
  exact htsum.congr fun m => (hrew m).symm

/-- By continuity and IVT, for any `delta in (0, 1/2]` and threshold `M`, there exist `m >= M` and
`lam` with `B_m(lam) = 0` and `|lam - (m + 2)| <= delta`. -/
private lemma exists_besselBC_root (M : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (m : ℕ) (lam : ℝ), M ≤ m ∧ besselBC m lam = 0 ∧ |lam - ((m : ℝ) + 2)| ≤ δ := by
  have hpos_lim : 0 < δ * Real.exp (-1) := mul_pos hδ0 (Real.exp_pos _)
  have hneg_lim : -δ * Real.exp (-1) < 0 := by linarith
  have ht_lo : Tendsto (fun m : ℕ => (m : ℝ) * besselBC m ((m : ℝ) + 2 + (-δ)))
      atTop (𝓝 (δ * Real.exp (-1))) := by
    simpa using tendsto_besselBC_near_shift (ε := -δ) (by linarith) (by linarith)
  have ht_hi : Tendsto (fun m : ℕ => (m : ℝ) * besselBC m ((m : ℝ) + 2 + δ))
      atTop (𝓝 (-δ * Real.exp (-1))) :=
    tendsto_besselBC_near_shift (ε := δ) (by linarith) hδ1
  have hev_lo := (tendsto_order.mp ht_lo).1 0 hpos_lim
  have hev_hi := (tendsto_order.mp ht_hi).2 0 hneg_lim
  have hev : ∀ᶠ m : ℕ in atTop,
      M + 1 ≤ m ∧ 0 < (m : ℝ) * besselBC m ((m : ℝ) + 2 + (-δ)) ∧
        (m : ℝ) * besselBC m ((m : ℝ) + 2 + δ) < 0 :=
    (Filter.eventually_ge_atTop (M + 1)).and (hev_lo.and hev_hi)
  rcases hev.exists with ⟨m, hmM, hlo, hhi⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hblo : 0 < besselBC m ((m : ℝ) + 2 - δ) := by
    have : 0 < (m : ℝ) * besselBC m ((m : ℝ) + 2 - δ) := by
      simpa [sub_eq_add_neg] using hlo
    exact (mul_pos_iff_of_pos_left hm_pos).mp this
  have hbhi : besselBC m ((m : ℝ) + 2 + δ) < 0 := by
    by_contra hge
    have : 0 ≤ (m : ℝ) * besselBC m ((m : ℝ) + 2 + δ) :=
      mul_nonneg hm_pos.le (not_lt.mp hge)
    linarith
  have hab : (m : ℝ) + 2 - δ ≤ (m : ℝ) + 2 + δ := by linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (besselBC m ((m : ℝ) + 2 + δ))
      (besselBC m ((m : ℝ) + 2 - δ)) := ⟨hbhi.le, hblo.le⟩
  obtain ⟨lam, hlamIcc, hroot⟩ := intermediate_value_Icc' hab
    (continuous_besselBC m).continuousOn hmem
  refine ⟨m, lam, by omega, hroot, abs_le.mpr ⟨by linarith [hlamIcc.1], by linarith [hlamIcc.2]⟩⟩

/-- Strictly increasing sequence of angular degrees `m_r` and eigenvalues `lam_r` with
`B_(m_r)(lam_r) = 0` and `|lam_r - (m_r + 2)| <= (1/4)^(r + 1)`. -/
private noncomputable def modePair : ℕ → ℕ × ℝ
  | 0 =>
      let h := exists_besselBC_root 1 (δ := (1 / 4 : ℝ) ^ 1) (by norm_num) (by norm_num)
      (Classical.choose h, Classical.choose (Classical.choose_spec h))
  | r + 1 =>
      let prev := modePair r
      let h := exists_besselBC_root (prev.1 + 1) (δ := (1 / 4 : ℝ) ^ (r + 2))
        (by positivity)
        (calc (1 / 4 : ℝ) ^ (r + 2) ≤ (1 / 4 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ ≤ 1 / 2 := by norm_num)
      (Classical.choose h, Classical.choose (Classical.choose_spec h))

private noncomputable def modeDeg (r : ℕ) : ℕ := (modePair r).1

private noncomputable def modeEig (r : ℕ) : ℝ := (modePair r).2

private noncomputable def modeShift (r : ℕ) : ℝ := modeEig r - ((modeDeg r : ℝ) + 2)

private lemma modePair_spec (r : ℕ) :
    besselBC (modeDeg r) (modeEig r) = 0 ∧ |modeShift r| ≤ (1 / 4 : ℝ) ^ (r + 1) := by
  cases r with
  | zero =>
    let h := exists_besselBC_root 1 (δ := (1 / 4 : ℝ) ^ 1) (by norm_num) (by norm_num)
    have hs := Classical.choose_spec (Classical.choose_spec h)
    exact ⟨hs.2.1, hs.2.2⟩
  | succ k =>
    let h := exists_besselBC_root ((modePair k).1 + 1) (δ := (1 / 4 : ℝ) ^ (k + 2))
      (by positivity)
      (calc (1 / 4 : ℝ) ^ (k + 2) ≤ (1 / 4 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ 1 / 2 := by norm_num)
    have hs := Classical.choose_spec (Classical.choose_spec h)
    exact ⟨hs.2.1, hs.2.2⟩

private lemma modeDeg_strictMono : StrictMono modeDeg := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  let h := exists_besselBC_root ((modePair k).1 + 1) (δ := (1 / 4 : ℝ) ^ (k + 2))
    (by positivity)
    (calc (1 / 4 : ℝ) ^ (k + 2) ≤ (1 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 1 / 2 := by norm_num)
  have hs := Classical.choose_spec (Classical.choose_spec h)
  exact Nat.lt_of_succ_le hs.1

/-! ## Section 3: Smooth Folland-Stein `(0, 1)`-forms, `L^2` embedding, and orthonormality -/

/-- Smooth scalar potential `f_{m, lam}(x) = g_{m, lam}(||x||^2) z_0^m zbar_1`. -/
private noncomputable def potFn (m : ℕ) (lam : ℝ) (x : R4) : ℂ :=
  (besselG m lam (normSqR4 x) : ℂ) * zCoord 0 x ^ m * zBarCoord 1 x

/-- Component `0` of `u_{m, lam} = dbar f_{m, lam}`: `g'(||x||^2) z_0^(m+1) zbar_1`. -/
private noncomputable def eigComp0 (m : ℕ) (lam : ℝ) (x : R4) : ℂ :=
  ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ) * zCoord 0 x ^ (m + 1) * zBarCoord 1 x

/-- Component `1` of `u_{m, lam} = dbar f_{m, lam}`:
`(g'(||x||^2) z_1 zbar_1 + g(||x||^2)) z_0^m`. -/
private noncomputable def eigComp1 (m : ℕ) (lam : ℝ) (x : R4) : ℂ :=
  (((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ) * (zCoord 1 x * zBarCoord 1 x) +
    (besselG m lam (normSqR4 x) : ℂ)) * zCoord 0 x ^ m

private noncomputable def eigComp (m : ℕ) (lam : ℝ) (j : Fin 2) (x : R4) : ℂ :=
  if j = 0 then eigComp0 m lam x else eigComp1 m lam x

/-- Smooth `(0, 1)`-form `u_{m, lam} : R^4 -> Form01 2`. -/
private noncomputable def eigForm (m : ℕ) (lam : ℝ) (x : R4) : Form01 2 :=
  WithLp.equiv 2 (Fin 2 → ℂ) |>.symm fun j => eigComp m lam j x

private lemma eigForm_apply (m : ℕ) (lam : ℝ) (x : R4) (j : Fin 2) :
    eigForm m lam x j = eigComp m lam j x := rfl

private lemma contDiff_ofReal_comp {f : R4 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private lemma contDiff_potFn (m : ℕ) (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (potFn m lam) :=
  ((contDiff_ofReal_comp ((contDiff_besselG m lam).comp contDiff_normSqR4)).mul
    ((contDiff_zCoord 0).pow m)).mul (contDiff_zBarCoord 1)

private lemma contDiff_eigComp0 (m : ℕ) (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (eigComp0 m lam) :=
  ((contDiff_ofReal_comp ((contDiff_deriv_besselG m lam).comp contDiff_normSqR4)).mul
    ((contDiff_zCoord 0).pow (m + 1))).mul (contDiff_zBarCoord 1)

private lemma contDiff_eigComp1 (m : ℕ) (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (eigComp1 m lam) :=
  (((contDiff_ofReal_comp ((contDiff_deriv_besselG m lam).comp contDiff_normSqR4)).mul
    ((contDiff_zCoord 1).mul (contDiff_zBarCoord 1))).add
    (contDiff_ofReal_comp ((contDiff_besselG m lam).comp contDiff_normSqR4))).mul
    ((contDiff_zCoord 0).pow m)

private lemma contDiff_eigComp (m : ℕ) (lam : ℝ) (j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (eigComp m lam j) := by
  fin_cases j
  · exact contDiff_eigComp0 m lam
  · exact contDiff_eigComp1 m lam

private lemma continuous_eigForm (m : ℕ) (lam : ℝ) : Continuous (eigForm m lam) :=
  (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℂ).comp
    (continuous_pi fun j => (contDiff_eigComp m lam j).continuous)

/-- Pointwise identity `dbar_0 (potFn m lam) = eigForm m lam`. -/
private lemma wirtingerZBar_potFn (m : ℕ) (lam : ℝ) (j : Fin 2) (x : R4) :
    wirtingerZBar 2 (potFn m lam) j x = eigComp m lam j x := by
  have hg : DifferentiableAt ℝ (besselG m lam) (normSqR4 x) :=
    (hasDerivAt_besselSeries m 0 lam (normSqR4 x)).differentiableAt
  have hgc : DifferentiableAt ℝ (fun y : R4 => (besselG m lam (normSqR4 y) : ℂ)) x :=
    ((contDiff_ofReal_comp ((contDiff_besselG m lam).comp contDiff_normSqR4)).differentiable
      (by simp)).differentiableAt
  have hz0m : DifferentiableAt ℝ (fun y : R4 => zCoord 0 y ^ m) x := (diffAt_zCoord 0 x).pow m
  have hzb1 : DifferentiableAt ℝ (zBarCoord 1) x := diffAt_zBarCoord 1 x
  unfold potFn
  rw [wirtingerZBar_mul (show DifferentiableAt ℝ (fun y => _ * _) x from hgc.mul hz0m) hzb1,
    wirtingerZBar_mul hgc hz0m,
    wirtingerZBar_comp_normSqR4 hg, wirtingerZBar_pow (diffAt_zCoord 0 x) m,
    wirtingerZBar_zCoord, wirtingerZBar_zBarCoord]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, one_ne_zero, ↓reduceIte, eigComp, eigComp0, pow_succ]
    ring
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero, eigComp, eigComp1]
    ring

/-- Pointwise `dbar`-closedness `d_(zbar_0) u_1 - d_(zbar_1) u_0 = 0`. -/
private lemma eigComp_dbar_closed (m : ℕ) (lam : ℝ) (x : R4) :
    wirtingerZBar 2 (eigComp1 m lam) 0 x - wirtingerZBar 2 (eigComp0 m lam) 1 x = 0 := by
  have hg : DifferentiableAt ℝ (besselG m lam) (normSqR4 x) :=
    (hasDerivAt_besselSeries m 0 lam (normSqR4 x)).differentiableAt
  have hdg : DifferentiableAt ℝ (deriv (besselG m lam)) (normSqR4 x) := by
    rw [deriv_besselG_eq]
    exact (hasDerivAt_besselSeries m 1 lam (normSqR4 x)).differentiableAt
  have hgc : DifferentiableAt ℝ (fun y : R4 => (besselG m lam (normSqR4 y) : ℂ)) x :=
    ((contDiff_ofReal_comp ((contDiff_besselG m lam).comp contDiff_normSqR4)).differentiable
      (by simp)).differentiableAt
  have hdgc : DifferentiableAt ℝ (fun y : R4 => ((deriv (besselG m lam) (normSqR4 y) : ℝ) : ℂ)) x :=
    ((contDiff_ofReal_comp ((contDiff_deriv_besselG m lam).comp contDiff_normSqR4)).differentiable
      (by simp)).differentiableAt
  have hz0 : DifferentiableAt ℝ (zCoord 0) x := diffAt_zCoord 0 x
  have hz1 : DifferentiableAt ℝ (zCoord 1) x := diffAt_zCoord 1 x
  have hzb1 : DifferentiableAt ℝ (zBarCoord 1) x := diffAt_zBarCoord 1 x
  have h1 : wirtingerZBar 2 (eigComp1 m lam) 0 x =
      (((deriv (deriv (besselG m lam)) (normSqR4 x) : ℝ) : ℂ) * (zCoord 1 x * zBarCoord 1 x) +
        ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ)) * zCoord 0 x ^ (m + 1) := by
    unfold eigComp1
    rw [wirtingerZBar_mul
        (show DifferentiableAt ℝ (fun y => _ * (_ * _) + _) x from
          (hdgc.mul (hz1.mul hzb1)).add hgc)
        (show DifferentiableAt ℝ (fun y => _ ^ m) x from hz0.pow m),
      wirtingerZBar_add
        (show DifferentiableAt ℝ (fun y => _ * (_ * _)) x from hdgc.mul (hz1.mul hzb1)) hgc,
      wirtingerZBar_mul hdgc (show DifferentiableAt ℝ (fun y => _ * _) x from hz1.mul hzb1),
      wirtingerZBar_mul hz1 hzb1,
      wirtingerZBar_comp_normSqR4 hdg, wirtingerZBar_comp_normSqR4 hg,
      wirtingerZBar_pow hz0 m, wirtingerZBar_zCoord, wirtingerZBar_zCoord,
      wirtingerZBar_zBarCoord]
    simp only [if_false, one_ne_zero, mul_zero, zero_mul, add_zero]
    rw [pow_succ (zCoord 0 x) m]; ring
  have h0 : wirtingerZBar 2 (eigComp0 m lam) 1 x =
      (((deriv (deriv (besselG m lam)) (normSqR4 x) : ℝ) : ℂ) * (zCoord 1 x * zBarCoord 1 x) +
        ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ)) * zCoord 0 x ^ (m + 1) := by
    unfold eigComp0
    rw [wirtingerZBar_mul
        (show DifferentiableAt ℝ (fun y => _ * _ ^ (m + 1)) x from hdgc.mul (hz0.pow (m + 1)))
        hzb1,
      wirtingerZBar_mul hdgc
        (show DifferentiableAt ℝ (fun y => _ ^ (m + 1)) x from hz0.pow (m + 1)),
      wirtingerZBar_comp_normSqR4 hdg,
      wirtingerZBar_pow hz0 (m + 1), wirtingerZBar_zCoord, wirtingerZBar_zBarCoord]
    simp; ring
  rw [h1, h0, sub_self]

/-- Pointwise interior divergence `-d_(z_0) u_0 - d_(z_1) u_1 = lam * potFn m lam`. -/
private lemma eigComp_formal_adj (m : ℕ) (lam : ℝ) (x : R4) :
    -(wirtingerZ 2 (eigComp0 m lam) 0 x + wirtingerZ 2 (eigComp1 m lam) 1 x) =
      (lam : ℂ) * potFn m lam x := by
  have hg : DifferentiableAt ℝ (besselG m lam) (normSqR4 x) :=
    (hasDerivAt_besselSeries m 0 lam (normSqR4 x)).differentiableAt
  have hdg : DifferentiableAt ℝ (deriv (besselG m lam)) (normSqR4 x) := by
    rw [deriv_besselG_eq]
    exact (hasDerivAt_besselSeries m 1 lam (normSqR4 x)).differentiableAt
  have hgc : DifferentiableAt ℝ (fun y : R4 => (besselG m lam (normSqR4 y) : ℂ)) x :=
    ((contDiff_ofReal_comp ((contDiff_besselG m lam).comp contDiff_normSqR4)).differentiable
      (by simp)).differentiableAt
  have hdgc : DifferentiableAt ℝ (fun y : R4 => ((deriv (besselG m lam) (normSqR4 y) : ℝ) : ℂ)) x :=
    ((contDiff_ofReal_comp ((contDiff_deriv_besselG m lam).comp contDiff_normSqR4)).differentiable
      (by simp)).differentiableAt
  have hz0 : DifferentiableAt ℝ (zCoord 0) x := diffAt_zCoord 0 x
  have hz1 : DifferentiableAt ℝ (zCoord 1) x := diffAt_zCoord 1 x
  have hzb1 : DifferentiableAt ℝ (zBarCoord 1) x := diffAt_zBarCoord 1 x
  have h0 : wirtingerZ 2 (eigComp0 m lam) 0 x =
      (((deriv (deriv (besselG m lam)) (normSqR4 x) : ℝ) : ℂ) * (zCoord 0 x * zBarCoord 0 x) +
        ((m : ℂ) + 1) * ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ)) *
        zCoord 0 x ^ m * zBarCoord 1 x := by
    unfold eigComp0
    rw [wirtingerZ_mul
        (show DifferentiableAt ℝ (fun y => _ * _ ^ (m + 1)) x from hdgc.mul (hz0.pow (m + 1)))
        hzb1,
      wirtingerZ_mul hdgc
        (show DifferentiableAt ℝ (fun y => _ ^ (m + 1)) x from hz0.pow (m + 1)),
      wirtingerZ_comp_normSqR4 hdg,
      wirtingerZ_pow hz0 (m + 1), wirtingerZ_zCoord, wirtingerZ_zBarCoord]
    simp only [↓reduceIte, mul_one, mul_zero, add_zero, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]
    rw [pow_succ (zCoord 0 x) m]; ring
  have h1 : wirtingerZ 2 (eigComp1 m lam) 1 x =
      (((deriv (deriv (besselG m lam)) (normSqR4 x) : ℝ) : ℂ) * (zCoord 1 x * zBarCoord 1 x) +
        2 * ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ)) *
        zCoord 0 x ^ m * zBarCoord 1 x := by
    unfold eigComp1
    rw [wirtingerZ_mul
        (show DifferentiableAt ℝ (fun y => _ * (_ * _) + _) x from
          (hdgc.mul (hz1.mul hzb1)).add hgc)
        (show DifferentiableAt ℝ (fun y => _ ^ m) x from hz0.pow m),
      wirtingerZ_add
        (show DifferentiableAt ℝ (fun y => _ * (_ * _)) x from hdgc.mul (hz1.mul hzb1)) hgc,
      wirtingerZ_mul hdgc (show DifferentiableAt ℝ (fun y => _ * _) x from hz1.mul hzb1),
      wirtingerZ_mul hz1 hzb1,
      wirtingerZ_comp_normSqR4 hdg, wirtingerZ_comp_normSqR4 hg,
      wirtingerZ_pow hz0 m, wirtingerZ_zCoord, wirtingerZ_zCoord, wirtingerZ_zBarCoord]
    simp; ring
  have hode : (normSqR4 x : ℂ) * ((deriv (deriv (besselG m lam)) (normSqR4 x) : ℝ) : ℂ) +
      ((m : ℂ) + 3) * ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ) =
      -(lam : ℂ) * (besselG m lam (normSqR4 x) : ℂ) := by
    exact_mod_cast besselG_ode m lam (normSqR4 x)
  rw [h0, h1]
  calc -((((deriv (deriv (besselG m lam)) (normSqR4 x) : ℝ) : ℂ) * (zCoord 0 x * zBarCoord 0 x) +
          ((m : ℂ) + 1) * ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ)) *
          zCoord 0 x ^ m * zBarCoord 1 x +
        (((deriv (deriv (besselG m lam)) (normSqR4 x) : ℝ) : ℂ) * (zCoord 1 x * zBarCoord 1 x) +
          2 * ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ)) *
          zCoord 0 x ^ m * zBarCoord 1 x)
      = -(((zCoord 0 x * zBarCoord 0 x + zCoord 1 x * zBarCoord 1 x) *
            ((deriv (deriv (besselG m lam)) (normSqR4 x) : ℝ) : ℂ) +
          ((m : ℂ) + 3) * ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ)) *
          zCoord 0 x ^ m * zBarCoord 1 x) := by ring
    _ = (lam : ℂ) * potFn m lam x := by
        rw [← normSqR4_eq_zCoord, hode]; unfold potFn; ring

/-- Radial normal component identity `zbar_0 u_0 + zbar_1 u_1 = (t g'(t) + g(t)) z_0^m zbar_1`. -/
private lemma eigComp_radial_normal (m : ℕ) (lam : ℝ) (x : R4) :
    zBarCoord 0 x * eigComp0 m lam x + zBarCoord 1 x * eigComp1 m lam x =
      (((normSqR4 x * deriv (besselG m lam) (normSqR4 x) +
        besselG m lam (normSqR4 x) : ℝ) : ℂ)) * zCoord 0 x ^ m * zBarCoord 1 x := by
  simp only [eigComp0, eigComp1, pow_succ, Complex.ofReal_add, Complex.ofReal_mul,
    normSqR4_eq_zCoord]
  ring

/-- Lipschitz vanishing of `t g'(t) + g(t)` at `t = 1` when `B_m(lam) = 0`. -/
private lemma exists_lip_radial_normal (m : ℕ) (lam : ℝ) (hbc : besselBC m lam = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ unitBall2,
      ‖zBarCoord 0 x * eigComp0 m lam x + zBarCoord 1 x * eigComp1 m lam x‖ ≤
        K * (1 - normSqR4 x) := by
  let ϕ : ℝ → ℝ := fun t => t * deriv (besselG m lam) t + besselG m lam t
  have hϕ_smooth : ContDiff ℝ (⊤ : ℕ∞) ϕ :=
    (contDiff_id.mul (contDiff_deriv_besselG m lam)).add (contDiff_besselG m lam)
  have hϕ1 : ϕ 1 = 0 := by simpa [ϕ, besselBC] using hbc
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) (f := deriv ϕ)
    (hϕ_smooth.continuous_deriv (by simp)).continuousOn
  let K' : ℝ := max K 0
  refine ⟨K', le_max_right K 0, fun x hx => ?_⟩
  have hx1 : ‖x‖ < 1 := by simpa [unitBall2, Metric.mem_ball, dist_zero_right] using hx
  have ht0 : 0 ≤ normSqR4 x := sq_nonneg ‖x‖
  have ht1 : normSqR4 x ≤ 1 := by dsimp [normSqR4]; nlinarith [norm_nonneg x]
  have hmvt : ‖ϕ 1 - ϕ (normSqR4 x)‖ ≤ K' * ‖(1 : ℝ) - normSqR4 x‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hϕ_smooth.differentiable (by simp)).differentiableAt)
      (fun s hs => (hK s hs).trans (le_max_left K 0)) (convex_Icc 0 1) ⟨ht0, ht1⟩
      ⟨zero_le_one, le_rfl⟩
  have hϕ_le : |ϕ (normSqR4 x)| ≤ K' * (1 - normSqR4 x) := by
    have h1 : |ϕ (normSqR4 x)| = ‖ϕ 1 - ϕ (normSqR4 x)‖ := by
      simp [hϕ1, Real.norm_eq_abs]
    have h2 : ‖(1 : ℝ) - normSqR4 x‖ = 1 - normSqR4 x := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rwa [h1, ← h2]
  have hz0 : ‖zCoord 0 x‖ ≤ 1 := by
    have hsq : Complex.normSq (zCoord 0 x) ≤ 1 := by
      have hsum := normSqR4_eq_sum x
      rw [Fin.sum_univ_four] at hsum
      simp only [zCoord, Complex.normSq_apply, coordRe_zero, coordIm_zero, add_re, ofReal_re,
        mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero, add_im, mul_im,
        one_mul]
      nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    have : ‖zCoord 0 x‖ ^ 2 ≤ 1 := by rwa [← Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (zCoord 0 x)]
  have hzb1 : ‖zBarCoord 1 x‖ ≤ 1 := by
    have hsq : Complex.normSq (zBarCoord 1 x) ≤ 1 := by
      have hsum := normSqR4_eq_sum x
      rw [Fin.sum_univ_four] at hsum
      simp only [zBarCoord, Complex.normSq_apply, coordRe_one, coordIm_one, sub_re, ofReal_re,
        mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero, sub_im, mul_im, one_mul,
        zero_sub]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have : ‖zBarCoord 1 x‖ ^ 2 ≤ 1 := by rwa [← Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (zBarCoord 1 x)]
  rw [eigComp_radial_normal, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  have hzm : ‖zCoord 0 x‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hz0
  calc |ϕ (normSqR4 x)| * ‖zCoord 0 x‖ ^ m * ‖zBarCoord 1 x‖
      ≤ |ϕ (normSqR4 x)| * 1 * 1 := by
        gcongr
    _ ≤ K' * (1 - normSqR4 x) := by simpa using hϕ_le

private lemma isFiniteMeasure_unitBall2 : IsFiniteMeasure (volume.restrict unitBall2) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩

private lemma memLp_unitBall2_of_continuous {E : Type*} [NormedAddCommGroup E] {f : R4 → E}
    (hf : Continuous f) : MemLp f 2 (volume.restrict unitBall2) := by
  have := isFiniteMeasure_unitBall2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
      hC x (Metric.ball_subset_closedBall hx))

private noncomputable def toH00 (f : R4 → ℂ) (hf : Continuous f) : H00 2 unitBall2 :=
  (memLp_unitBall2_of_continuous hf).toLp f

private noncomputable def toH01 (u : R4 → Form01 2) (hu : Continuous u) : H01 2 unitBall2 :=
  (memLp_unitBall2_of_continuous hu).toLp u

private noncomputable def potFnL2 (m : ℕ) (lam : ℝ) : H00 2 unitBall2 :=
  toH00 (potFn m lam) (contDiff_potFn m lam).continuous

private noncomputable def eigFormL2 (m : ℕ) (lam : ℝ) : H01 2 unitBall2 :=
  toH01 (eigForm m lam) (continuous_eigForm m lam)

private lemma coeFn_toH00 {f : R4 → ℂ} (hf : Continuous f) :
    ∀ᵐ x ∂(volume.restrict unitBall2), toH00 f hf x = f x :=
  (memLp_unitBall2_of_continuous hf).coeFn_toLp

private lemma coeFn_toH01 {u : R4 → Form01 2} (hu : Continuous u) :
    ∀ᵐ x ∂(volume.restrict unitBall2), toH01 u hu x = u x :=
  (memLp_unitBall2_of_continuous hu).coeFn_toLp

private lemma integrable_H00 (f : H00 2 unitBall2) :
    Integrable f (volume.restrict unitBall2) := by
  have := isFiniteMeasure_unitBall2
  exact (Lp.memLp f).integrable one_le_two

private lemma integrable_H01_comp (u : H01 2 unitBall2) (j : Fin 2) :
    Integrable (fun x => u x j) (volume.restrict unitBall2) := by
  have := isFiniteMeasure_unitBall2
  have hu : Integrable u (volume.restrict unitBall2) := (Lp.memLp u).integrable one_le_two
  exact (EuclideanSpace.proj (𝕜 := ℂ) j).integrable_comp hu

private lemma eigFormL2_ne_zero (m : ℕ) (lam : ℝ) : eigFormL2 m lam ≠ 0 := by
  intro h0
  have hcont_g : ContinuousAt (besselG m lam) 0 :=
    (contDiff_besselG m lam).continuous.continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (1 / 2 : ℝ) < besselG m lam t :=
    (tendsto_order.mp hcont_g.tendsto).1 (1 / 2) (by rw [besselG_zero]; norm_num)
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hδg⟩
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  have hr_lt1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr2_lt : r ^ 2 < δ := by
    have hr_le1 : r ≤ 1 := hr_lt1.le
    have hr_ltδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    nlinarith
  let x₀ : R4 := r • eBasis 0
  have hx₀_mem : x₀ ∈ unitBall2 := by
    simp only [unitBall2, Metric.mem_ball, dist_zero_right, x₀, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr_pos, eBasis, PiLp.norm_single, norm_one, mul_one]
    exact hr_lt1
  have hx₀_ne : eigForm m lam x₀ ≠ 0 := by
    intro hx
    have h1 : eigComp1 m lam x₀ = 0 := by
      have := congrArg (fun v : Form01 2 => v 1) hx
      simpa [eigForm_apply, eigComp] using this
    have hz1 : zCoord 1 x₀ = 0 := by
      simp [zCoord, x₀, eBasis, coordRe_one, coordIm_one]
    have hz0 : zCoord 0 x₀ = (r : ℂ) := by
      simp [zCoord, x₀, eBasis, coordRe_zero, coordIm_zero]
    have hnsq : normSqR4 x₀ = r ^ 2 := by
      simp [normSqR4, x₀, norm_smul, abs_of_pos hr_pos, eBasis]
    have hgpos : 0 < besselG m lam (r ^ 2) := by
      have : (1 / 2 : ℝ) < besselG m lam (r ^ 2) :=
        hδg (by simpa [Real.dist_eq, abs_of_pos (sq_pos_of_pos hr_pos)] using hr2_lt)
      linarith
    simp only [eigComp1, hz1, zero_mul, mul_zero, zero_add, hz0, hnsq] at h1
    have hreal : besselG m lam (r ^ 2) * r ^ m = 0 := by exact_mod_cast h1
    have : 0 < besselG m lam (r ^ 2) * r ^ m := mul_pos hgpos (pow_pos hr_pos m)
    linarith
  have hae : ∀ᵐ x ∂(volume.restrict unitBall2), eigForm m lam x = 0 := by
    have h0ae : ∀ᵐ x ∂(volume.restrict unitBall2), eigFormL2 m lam x = 0 := by
      rw [h0]; exact Lp.coeFn_zero (Form01 2) 2 (volume.restrict unitBall2)
    filter_upwards [coeFn_toH01 (continuous_eigForm m lam), h0ae] with x hx1 hx2
    exact hx1.symm.trans hx2
  have hopen : IsOpen {x : R4 | x ∈ unitBall2 ∧ eigForm m lam x ≠ 0} :=
    Metric.isOpen_ball.inter (isOpen_ne_fun (continuous_eigForm m lam) continuous_const)
  have hne : ({x : R4 | x ∈ unitBall2 ∧ eigForm m lam x ≠ 0}).Nonempty :=
    ⟨x₀, hx₀_mem, hx₀_ne⟩
  have hpos : 0 < volume {x : R4 | x ∈ unitBall2 ∧ eigForm m lam x ≠ 0} :=
    hopen.measure_pos volume hne
  have hsub : {x : R4 | x ∈ unitBall2 ∧ eigForm m lam x ≠ 0} ⊆ unitBall2 := fun _ h => h.1
  have hzero : volume.restrict unitBall2 {x : R4 | x ∈ unitBall2 ∧ eigForm m lam x ≠ 0} = 0 :=
    measure_mono_null (fun _ h => h.2) (ae_iff.mp hae)
  have hmb : MeasurableSet unitBall2 := measurableSet_ball
  rw [Measure.restrict_apply' hmb, Set.inter_eq_left.mpr hsub] at hzero
  exact hpos.ne' hzero

/-- Diagonal `U(1)` rotation `(z_0, z_1) |-> (e^(i theta) z_0, e^(i theta) z_1)` on `R^4`. -/
private noncomputable def rotFun (θ : ℝ) (x : R4) : R4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun α =>
    match α with
    | ⟨0, _⟩ => Real.cos θ * x 0 - Real.sin θ * x 1
    | ⟨1, _⟩ => Real.sin θ * x 0 + Real.cos θ * x 1
    | ⟨2, _⟩ => Real.cos θ * x 2 - Real.sin θ * x 3
    | ⟨3, _⟩ => Real.sin θ * x 2 + Real.cos θ * x 3

private lemma rotFun_norm_sq (θ : ℝ) (x : R4) : normSqR4 (rotFun θ x) = normSqR4 x := by
  have hcs := Real.cos_sq_add_sin_sq θ
  rw [normSqR4_eq_sum, normSqR4_eq_sum, Fin.sum_univ_four, Fin.sum_univ_four]
  change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
      (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 +
      (Real.cos θ * x 2 - Real.sin θ * x 3) ^ 2 +
      (Real.sin θ * x 2 + Real.cos θ * x 3) ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * hcs

private lemma rotFun_norm (θ : ℝ) (x : R4) : ‖rotFun θ x‖ = ‖x‖ := by
  have h := rotFun_norm_sq θ x
  dsimp [normSqR4] at h
  nlinarith [norm_nonneg (rotFun θ x), norm_nonneg x]

private lemma rotFun_inv (θ : ℝ) (x : R4) : rotFun (-θ) (rotFun θ x) = x := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext α
  fin_cases α
  · change Real.cos (-θ) * (Real.cos θ * x 0 - Real.sin θ * x 1) -
        Real.sin (-θ) * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 0
    rw [Real.cos_neg, Real.sin_neg]; linear_combination x 0 * hcs
  · change Real.sin (-θ) * (Real.cos θ * x 0 - Real.sin θ * x 1) +
        Real.cos (-θ) * (Real.sin θ * x 0 + Real.cos θ * x 1) = x 1
    rw [Real.cos_neg, Real.sin_neg]; linear_combination x 1 * hcs
  · change Real.cos (-θ) * (Real.cos θ * x 2 - Real.sin θ * x 3) -
        Real.sin (-θ) * (Real.sin θ * x 2 + Real.cos θ * x 3) = x 2
    rw [Real.cos_neg, Real.sin_neg]; linear_combination x 2 * hcs
  · change Real.sin (-θ) * (Real.cos θ * x 2 - Real.sin θ * x 3) +
        Real.cos (-θ) * (Real.sin θ * x 2 + Real.cos θ * x 3) = x 3
    rw [Real.cos_neg, Real.sin_neg]; linear_combination x 3 * hcs

private noncomputable def rotLIE (θ : ℝ) : R4 ≃ₗᵢ[ℝ] R4 where
  toFun := rotFun θ
  invFun := rotFun (-θ)
  map_add' x y := by
    ext α; fin_cases α <;> (dsimp [rotFun]; ring)
  map_smul' c x := by
    ext α; fin_cases α <;> (dsimp [rotFun]; ring)
  left_inv := rotFun_inv θ
  right_inv x := by simpa using rotFun_inv (-θ) x
  norm_map' := rotFun_norm θ

private lemma zCoord_rot (θ : ℝ) (j : Fin 2) (x : R4) :
    zCoord j (rotLIE θ x) = Complex.exp ((θ : ℂ) * I) * zCoord j x := by
  rw [Complex.exp_mul_I]
  fin_cases j
  · simp only [Fin.zero_eta, zCoord, coordRe_zero, coordIm_zero, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    change ((Real.cos θ * x 0 - Real.sin θ * x 1 : ℝ) : ℂ) +
        I * ((Real.sin θ * x 0 + Real.cos θ * x 1 : ℝ) : ℂ) = _
    push_cast; ring_nf; simp [I_sq]; ring
  · simp only [Fin.mk_one, zCoord, coordRe_one, coordIm_one,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    change ((Real.cos θ * x 2 - Real.sin θ * x 3 : ℝ) : ℂ) +
        I * ((Real.sin θ * x 2 + Real.cos θ * x 3 : ℝ) : ℂ) = _
    push_cast; ring_nf; simp [I_sq]; ring

private lemma zBarCoord_rot (θ : ℝ) (j : Fin 2) (x : R4) :
    zBarCoord j (rotLIE θ x) = Complex.exp (-((θ : ℂ) * I)) * zBarCoord j x := by
  rw [← conj_zCoord, zCoord_rot, map_mul, ← Complex.exp_conj]
  simp [conj_zCoord]

private lemma eigForm_rot (m : ℕ) (lam θ : ℝ) (x : R4) :
    eigForm m lam (rotLIE θ x) = Complex.exp ((m : ℂ) * ((θ : ℂ) * I)) • eigForm m lam x := by
  have hns : normSqR4 (rotLIE θ x) = normSqR4 x := rotFun_norm_sq θ x
  have hexp_cancel : Complex.exp ((θ : ℂ) * I) * Complex.exp (-((θ : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, eigForm_apply]
  fin_cases j
  · simp only [Fin.zero_eta, ↓reduceIte, eigComp, eigComp0, hns, zCoord_rot, zBarCoord_rot,
      mul_pow, pow_succ (Complex.exp ((θ : ℂ) * I)) m, ← Complex.exp_nat_mul]
    calc ((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ) *
          ((Complex.exp ((m : ℂ) * ((θ : ℂ) * I)) * Complex.exp ((θ : ℂ) * I)) *
            zCoord 0 x ^ (m + 1)) *
          (Complex.exp (-((θ : ℂ) * I)) * zBarCoord 1 x)
        = (Complex.exp ((θ : ℂ) * I) * Complex.exp (-((θ : ℂ) * I))) *
            (Complex.exp ((m : ℂ) * ((θ : ℂ) * I)) *
              (((deriv (besselG m lam) (normSqR4 x) : ℝ) : ℂ) * zCoord 0 x ^ (m + 1) *
                zBarCoord 1 x)) := by ring
      _ = _ := by rw [hexp_cancel, one_mul]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, eigComp, eigComp1, hns,
      zCoord_rot, zBarCoord_rot, mul_pow, ← Complex.exp_nat_mul]
    have hz11 : (Complex.exp ((θ : ℂ) * I) * zCoord 1 x) *
        (Complex.exp (-((θ : ℂ) * I)) * zBarCoord 1 x) = zCoord 1 x * zBarCoord 1 x := by
      calc (Complex.exp ((θ : ℂ) * I) * zCoord 1 x) *
            (Complex.exp (-((θ : ℂ) * I)) * zBarCoord 1 x)
          = (Complex.exp ((θ : ℂ) * I) * Complex.exp (-((θ : ℂ) * I))) *
              (zCoord 1 x * zBarCoord 1 x) := by ring
        _ = _ := by rw [hexp_cancel, one_mul]
    rw [hz11]; ring

/-- Distinct angular modes `eigFormL2 m_1 lam_1` and `eigFormL2 m_2 lam_2` are orthogonal. -/
private lemma inner_eigFormL2_eq_zero {m₁ m₂ : ℕ} (hm : m₁ ≠ m₂) (lam₁ lam₂ : ℝ) :
    inner ℂ (eigFormL2 m₁ lam₁) (eigFormL2 m₂ lam₂) = 0 := by
  have hinner : inner ℂ (eigFormL2 m₁ lam₁) (eigFormL2 m₂ lam₂) =
      ∫ x in unitBall2, inner ℂ (eigForm m₁ lam₁ x) (eigForm m₂ lam₂ x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toH01 (continuous_eigForm m₁ lam₁),
      coeFn_toH01 (continuous_eigForm m₂ lam₂)] with x hx1 hx2
    simp [eigFormL2, hx1, hx2]
  let θ : ℝ := Real.pi / ((m₂ : ℝ) - (m₁ : ℝ))
  have hmp : MeasurePreserving (rotLIE θ) (volume.restrict unitBall2)
      (volume.restrict unitBall2) := by
    have hpre : (rotLIE θ) ⁻¹' unitBall2 = unitBall2 := by
      ext x; simp [unitBall2, Metric.mem_ball, dist_zero_right]
    refine ⟨(rotLIE θ).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (rotLIE θ).continuous.measurable hs,
      Measure.restrict_apply ((rotLIE θ).continuous.measurable hs),
      Measure.restrict_apply hs]
    have hinter : (rotLIE θ) ⁻¹' s ∩ unitBall2 = (rotLIE θ) ⁻¹' (s ∩ unitBall2) := by
      rw [Set.preimage_inter, hpre]
    have hmb : MeasurableSet unitBall2 := measurableSet_ball
    rw [hinter, ← Measure.map_apply (rotLIE θ).continuous.measurable (hs.inter hmb),
      (rotLIE θ).measurePreserving.map_eq]
  have hrot : (∫ x in unitBall2, inner ℂ (eigForm m₁ lam₁ x) (eigForm m₂ lam₂ x)) =
      ∫ x in unitBall2, inner ℂ (eigForm m₁ lam₁ (rotLIE θ x))
        (eigForm m₂ lam₂ (rotLIE θ x)) :=
    (hmp.integral_comp (rotLIE θ).toHomeomorph.measurableEmbedding
      (fun x => inner ℂ (eigForm m₁ lam₁ x) (eigForm m₂ lam₂ x))).symm
  have hphase : ∀ x : R4,
      inner ℂ (eigForm m₁ lam₁ (rotLIE θ x)) (eigForm m₂ lam₂ (rotLIE θ x)) =
        -(inner ℂ (eigForm m₁ lam₁ x) (eigForm m₂ lam₂ x)) := by
    intro x
    rw [eigForm_rot, eigForm_rot, inner_smul_left, inner_smul_right, ← Complex.exp_conj]
    have hconj : conj ((m₁ : ℂ) * ((θ : ℂ) * I)) = -((m₁ : ℂ) * ((θ : ℂ) * I)) := by
      simp [conj_I]
    rw [hconj, ← mul_assoc, ← Complex.exp_add]
    have hdiffR : ((m₂ : ℝ) - (m₁ : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hm.symm)
    have hdiffC : ((m₂ : ℂ) - (m₁ : ℂ)) ≠ 0 := by exact_mod_cast hdiffR
    have harg : -((m₁ : ℂ) * ((θ : ℂ) * I)) + (m₂ : ℂ) * ((θ : ℂ) * I) =
        (Real.pi : ℂ) * I := by
      have hθ : (θ : ℂ) = (Real.pi : ℂ) / ((m₂ : ℂ) - (m₁ : ℂ)) := by simp [θ]
      rw [hθ]; field_simp; ring
    rw [harg, Complex.exp_pi_mul_I]
    ring
  have hself : inner ℂ (eigFormL2 m₁ lam₁) (eigFormL2 m₂ lam₂) =
      -inner ℂ (eigFormL2 m₁ lam₁) (eigFormL2 m₂ lam₂) := by
    have hneg : (∫ x in unitBall2, inner ℂ (eigForm m₁ lam₁ (rotLIE θ x))
        (eigForm m₂ lam₂ (rotLIE θ x))) =
        -∫ x in unitBall2, inner ℂ (eigForm m₁ lam₁ x) (eigForm m₂ lam₂ x) := by
      rw [← integral_neg]; exact congrArg (integral _) (funext hphase)
    rw [hinner]; exact hrot.trans hneg
  have h2 : (2 : ℂ) * inner ℂ (eigFormL2 m₁ lam₁) (eigFormL2 m₂ lam₂) = 0 := by
    linear_combination hself
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Orthonormal sequence of Folland-Stein eigenforms in `H_0 = L^2(B^2, Lambda^(0, 1))`. -/
private noncomputable def rawEig (r : ℕ) : H01 2 unitBall2 :=
  eigFormL2 (modeDeg r) (modeEig r)

private noncomputable def unitEig (r : ℕ) : H01 2 unitBall2 :=
  ((‖rawEig r‖⁻¹ : ℝ) : ℂ) • rawEig r

private lemma orthonormal_unitEig : Orthonormal ℂ unitEig := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [unitEig, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  by_cases hij : i = j
  · subst hij
    have hne : ‖rawEig i‖ ≠ 0 := norm_ne_zero_iff.mpr (eigFormL2_ne_zero _ _)
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K]
    have hcn : (‖rawEig i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
    simp only [Complex.ofReal_inv]
    field_simp; rfl
  · rw [if_neg hij]; unfold rawEig
    rw [inner_eigFormL2_eq_zero (modeDeg_strictMono.injective.ne hij)]
    simp

/-! ## Section 4: Integration by parts, mollifiers, and the dbar-Neumann eigenrelation -/

private lemma integral_realPartial_eq_zero {F : R4 → ℂ} (hF : ContDiff ℝ 1 F)
    (hsupp : HasCompactSupport F) (α : Fin 4) :
    (∫ x : R4, realPartial 2 F α x) = 0 := by
  have hpart_cont : Continuous (realPartial 2 F α) := by
    have hfd : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp hfd
  have hpart_supp : HasCompactSupport (realPartial 2 F α) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
    by_contra hnt
    have hzero : F =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem
      (isOpen_compl_iff.mpr (isClosed_tsupport F) |>.mem_nhds hnt)
      fun y hy => Function.notMem_support.mp fun hys => hy (subset_closure hys)
    have hfd0 : fderiv ℝ F x = 0 := by rw [hzero.fderiv_eq]; simp
    exact hx (by simp [realPartial, hfd0])
  have hint : Integrable (realPartial 2 F α) volume :=
    hpart_cont.integrable_of_hasCompactSupport hpart_supp
  rcases Metric.isBounded_iff_subset_closedBall (0 : R4) |>.mp hsupp.isBounded with ⟨R₀, hR₀⟩
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 0 < R := by positivity
  have hF_vanish : ∀ x : R4, R ≤ ‖x‖ → F x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : R4) R₀ := hR₀ (subset_tsupport F hne)
    have hle : ‖x‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have : R₀ < R := lt_of_le_of_lt (le_max_left R₀ 1) (lt_add_one _)
    linarith
  let e : (Fin 4 → ℝ) ≃ᵐ R4 := (PiLp.homeomorph 2 fun _ : Fin 4 => ℝ).symm.toMeasurableEquiv
  have hmpe : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin 4)
  let pEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) α).symm
  have hp : MeasurePreserving pEquiv (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) α).symm
  let G : R4 → ℂ := realPartial 2 F α
  have h1 : (∫ x : R4, G x) = ∫ v : Fin 4 → ℝ, G (e v) :=
    (hmpe.integral_comp e.measurableEmbedding G).symm
  have h2 : (∫ v : Fin 4 → ℝ, G (e v)) =
      ∫ q : ℝ × (Fin 3 → ℝ), G (e (α.insertNth q.1 q.2)) ∂(volume.prod volume) :=
    (hp.integral_comp pEquiv.measurableEmbedding (fun v => G (e v))).symm
  have hint_prod : Integrable (fun q : ℝ × (Fin 3 → ℝ) => G (e (α.insertNth q.1 q.2)))
      (volume.prod volume) := by
    have hint_v : Integrable (fun v : Fin 4 → ℝ => G (e v)) volume :=
      (hmpe.integrable_comp_emb e.measurableEmbedding).mpr hint
    exact (hp.integrable_comp_emb pEquiv.measurableEmbedding).mpr hint_v
  rw [h1, h2, MeasureTheory.integral_prod_symm _ hint_prod]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y : Fin 3 → ℝ => ?_)
  let γ : ℝ → R4 := fun t => (WithLp.equiv 2 (Fin 4 → ℝ)).symm (α.insertNth t y)
  have hγ_eq : ∀ t : ℝ, e (α.insertNth t y) = γ t := fun _ => rfl
  have hγ_lin : ∀ t : ℝ, γ t = γ 0 + t • eBasis α := by
    intro t; ext β
    by_cases hβα : β = α
    · subst hβα; simp [γ, eBasis]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hβα
      simp [γ, eBasis, Fin.succAbove_ne α i]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (eBasis α) t := by
    intro t
    have h0 : HasDerivAt (fun s : ℝ => γ 0 + s • eBasis α) (eBasis α) t := by
      simpa using ((hasDerivAt_id t).smul_const (eBasis α)).const_add (γ 0)
    exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall hγ_lin)
  have hFγ_deriv : ∀ t : ℝ, HasDerivAt (fun s => F (γ s)) (G (γ t)) t := by
    intro t
    have hdF : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
      (hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt
    exact hdF.comp_hasDerivAt t (hγ_deriv t)
  have hnorm_ge : ∀ t : ℝ, |t| ≤ ‖γ t‖ := by
    intro t
    have hcoord : |γ t α| ≤ ‖γ t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ t) α
    simpa [γ] using hcoord
  simp_rw [hγ_eq]
  have hGγ_cont : Continuous (fun t => G (γ t)) := by
    have hγc : Continuous γ := by
      rw [show γ = fun t : ℝ => γ 0 + t • eBasis α from funext hγ_lin]
      exact continuous_const.add (continuous_id.smul continuous_const)
    exact hpart_cont.comp hγc
  have hset : (∫ t : ℝ, G (γ t)) = ∫ t in Set.Ioc (-R) R, G (γ t) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have habs : R ≤ |t| := by
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · exact (le_of_lt h).trans (le_abs_self t)
    by_contra hne
    have hts : γ t ∈ tsupport F := by
      have hsub : tsupport G ⊆ tsupport F := by
        intro z hz
        by_contra hnt
        have hzero : F =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem
          (isOpen_compl_iff.mpr (isClosed_tsupport F) |>.mem_nhds hnt)
          fun w hw => Function.notMem_support.mp fun hws => hw (subset_closure hws)
        have hopen : IsOpen (tsupport F)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport F)
        have hG0 : ∀ w ∈ (tsupport F)ᶜ, G w = 0 := by
          intro w hw
          have hw0 : F =ᶠ[𝓝 w] 0 := Filter.eventually_of_mem (hopen.mem_nhds hw)
            fun u hu => Function.notMem_support.mp fun hus => hu (subset_closure hus)
          have hfd0 : fderiv ℝ F w = 0 := by rw [hw0.fderiv_eq]; simp
          simp [G, realPartial, hfd0]
        have hmem_compl : z ∈ (tsupport G)ᶜ := by
          intro hzg
          rw [tsupport, mem_closure_iff] at hzg
          obtain ⟨w, hw1, hw2⟩ := hzg (tsupport F)ᶜ hopen hnt
          exact hw2 (hG0 w hw1)
        exact hmem_compl hz
      exact hsub (subset_tsupport G hne)
    have hle : ‖γ t‖ ≤ R₀ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hts
    have hlt : R₀ < R := lt_of_le_of_lt (le_max_left R₀ 1) (lt_add_one _)
    linarith [hnorm_ge t]
  rw [hset, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFγ_deriv t)
      (hGγ_cont.intervalIntegrable (-R) R),
    hF_vanish (γ R) ((le_abs_self R).trans (hnorm_ge R)),
    hF_vanish (γ (-R)) ((show R ≤ |-R| by rw [abs_neg]; exact le_abs_self R).trans (hnorm_ge (-R))),
    sub_self]; rfl

private lemma tsupport_realPartial_subset {ψ : R4 → ℂ} (α : Fin 4) :
    tsupport (realPartial 2 ψ α) ⊆ tsupport ψ := by
  intro x hx
  by_contra hnt
  have hopen : IsOpen (tsupport ψ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport ψ)
  rw [tsupport, mem_closure_iff] at hx
  obtain ⟨w, hw1, hw2⟩ := hx (tsupport ψ)ᶜ hopen hnt
  have hw0 : ψ =ᶠ[𝓝 w] 0 := Filter.eventually_of_mem (hopen.mem_nhds hw1)
    fun u hu => Function.notMem_support.mp fun hus => hu (subset_closure hus)
  have hfd0 : fderiv ℝ ψ w = 0 := by rw [hw0.fderiv_eq]; simp
  exact hw2 (by simp [realPartial, hfd0])

private lemma ibp_realPartial_compactSupp {Ω : Set R4} {f ψ : R4 → ℂ}
    (hf : ContDiff ℝ 1 f) (hψ : IsSmoothCompactSupp 2 Ω ψ) (α : Fin 4) :
    (∫ x in Ω, realPartial 2 f α x * ψ x) = - ∫ x in Ω, f x * realPartial 2 ψ α x := by
  rcases hψ with ⟨hψ_sm, hψ_cp, hψ_sub⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ_sm.of_le (by simp)
  have hprod_sm : ContDiff ℝ 1 (fun x => f x * ψ x) := hf.mul hψ1
  have hprod_cp : HasCompactSupport (fun x => f x * ψ x) :=
    hψ_cp.mul_left
  have hzero := integral_realPartial_eq_zero hprod_sm hprod_cp α
  have hleib : (fun x => realPartial 2 (fun y => f y * ψ y) α x) =
      fun x => realPartial 2 f α x * ψ x + f x * realPartial 2 ψ α x := by
    ext x
    exact realPartial_mul (hf.differentiable one_ne_zero).differentiableAt
      (hψ1.differentiable one_ne_zero).differentiableAt α
  have hA_cont : Continuous (fun x => realPartial 2 f α x * ψ x) :=
    ((ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
      (hf.continuous_fderiv one_ne_zero)).mul hψ1.continuous
  have hB_cont : Continuous (fun x => f x * realPartial 2 ψ α x) :=
    hf.continuous.mul ((ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
      (hψ1.continuous_fderiv one_ne_zero))
  have hA_cp : HasCompactSupport (fun x => realPartial 2 f α x * ψ x) :=
    hψ_cp.mul_left
  have hB_cp : HasCompactSupport (fun x => f x * realPartial 2 ψ α x) :=
    (HasCompactSupport.of_support_subset_isCompact hψ_cp.isCompact
      ((subset_tsupport _).trans (tsupport_realPartial_subset α))).mul_left
  have hA_set : (∫ x in Ω, realPartial 2 f α x * ψ x) = ∫ x, realPartial 2 f α x * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : ψ x = 0 := Function.notMem_support.mp fun hs => hx (hψ_sub (subset_closure hs))
      simp [this]
  have hB_set : (∫ x in Ω, f x * realPartial 2 ψ α x) = ∫ x, f x * realPartial 2 ψ α x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : realPartial 2 ψ α x = 0 := Function.notMem_support.mp fun hs =>
        hx (hψ_sub (tsupport_realPartial_subset α (subset_closure hs)))
      simp [this]
  rw [hleib, integral_add (hA_cont.integrable_of_hasCompactSupport hA_cp)
    (hB_cont.integrable_of_hasCompactSupport hB_cp)] at hzero
  rw [hA_set, hB_set]
  exact eq_neg_of_add_eq_zero_left hzero

private lemma ibp_wirtingerZBar_compactSupp {Ω : Set R4} {f ψ : R4 → ℂ}
    (hf : ContDiff ℝ 1 f) (hψ : IsSmoothCompactSupp 2 Ω ψ) (j : Fin 2) :
    (∫ x in Ω, wirtingerZBar 2 f j x * ψ x) = - ∫ x in Ω, f x * wirtingerZBar 2 ψ j x := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by simp)
  have hint_p : ∀ α : Fin 4, Integrable (fun x => realPartial 2 f α x * ψ x)
      (volume.restrict Ω) := fun α =>
    ((((ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
      (hf.continuous_fderiv one_ne_zero)).mul hψ1.continuous).integrable_of_hasCompactSupport
      hψ.2.1.mul_left).integrableOn
  have hint_q : ∀ α : Fin 4, Integrable (fun x => f x * realPartial 2 ψ α x)
      (volume.restrict Ω) := fun α =>
    ((hf.continuous.mul ((ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
      (hψ1.continuous_fderiv one_ne_zero))).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact hψ.2.1.isCompact
        ((subset_tsupport _).trans (tsupport_realPartial_subset α))).mul_left)).integrableOn
  have hL : (fun x => wirtingerZBar 2 f j x * ψ x) = fun x =>
      (2 : ℂ)⁻¹ * (realPartial 2 f (coordRe 2 j) x * ψ x) +
        ((2 : ℂ)⁻¹ * I) * (realPartial 2 f (coordIm 2 j) x * ψ x) := by
    ext x; simp only [wirtingerZBar]; ring
  have hR : (fun x => f x * wirtingerZBar 2 ψ j x) = fun x =>
      (2 : ℂ)⁻¹ * (f x * realPartial 2 ψ (coordRe 2 j) x) +
        ((2 : ℂ)⁻¹ * I) * (f x * realPartial 2 ψ (coordIm 2 j) x) := by
    ext x; simp only [wirtingerZBar]; ring
  rw [hL, hR, integral_add ((hint_p _).const_mul _) ((hint_p _).const_mul _),
    integral_add ((hint_q _).const_mul _) ((hint_q _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    ibp_realPartial_compactSupp hf hψ (coordRe 2 j),
    ibp_realPartial_compactSupp hf hψ (coordIm 2 j)]
  ring

private lemma hasDBar0_potFn (m : ℕ) (lam : ℝ) :
    HasDBar0 2 unitBall2 (potFnL2 m lam) (eigFormL2 m lam) := by
  intro j ψ hψ
  have hL : (∫ x in unitBall2, eigFormL2 m lam x j * ψ x) =
      ∫ x in unitBall2, wirtingerZBar 2 (potFn m lam) j x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toH01 (continuous_eigForm m lam)] with x hx
    simp [eigFormL2, hx, eigForm_apply, wirtingerZBar_potFn]
  have hR : (∫ x in unitBall2, potFnL2 m lam x * wirtingerZBar 2 ψ j x) =
      ∫ x in unitBall2, potFn m lam x * wirtingerZBar 2 ψ j x := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toH00 (contDiff_potFn m lam).continuous] with x hx
    simp [potFnL2, hx]
  rw [hL, hR]
  exact ibp_wirtingerZBar_compactSupp ((contDiff_potFn m lam).of_le (by simp)) hψ j

private lemma hasDBar0_smul {c : ℂ} {f : H00 2 unitBall2} {u : H01 2 unitBall2}
    (h : HasDBar0 2 unitBall2 f u) : HasDBar0 2 unitBall2 (c • f) (c • u) := by
  intro j ψ hψ
  have hL : (∫ x in unitBall2, (c • u) x j * ψ x) = c * ∫ x in unitBall2, u x j * ψ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c u] with x hx
    simp [hx, mul_assoc]
  have hR : (∫ x in unitBall2, (c • f) x * wirtingerZBar 2 ψ j x) =
      c * ∫ x in unitBall2, f x * wirtingerZBar 2 ψ j x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp [hx, mul_assoc]
  rw [hL, hR, h j ψ hψ]
  ring

private lemma hasDBar1_eigForm (m : ℕ) (lam : ℝ) :
    HasDBar1 2 unitBall2 (eigFormL2 m lam) 0 := by
  intro p ψ hψ
  obtain ⟨hp0, hp1⟩ := pair02_eq p
  have hL : (∫ x in unitBall2, (0 : H02 2 unitBall2) x p * ψ x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Form02 2) 2 (volume.restrict unitBall2)] with x hx
    rw [hx]; simp
  have hR : (∫ x in unitBall2,
      (eigFormL2 m lam x p.1.2 * wirtingerZBar 2 ψ p.1.1 x -
        eigFormL2 m lam x p.1.1 * wirtingerZBar 2 ψ p.1.2 x)) =
      (∫ x in unitBall2, eigComp1 m lam x * wirtingerZBar 2 ψ 0 x) -
        (∫ x in unitBall2, eigComp0 m lam x * wirtingerZBar 2 ψ 1 x) := by
    have hcont_w : ∀ j : Fin 2, Continuous (wirtingerZBar 2 ψ j) := fun j => by
      unfold wirtingerZBar
      exact continuous_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp
          ((hψ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero)).add
        (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp
          ((hψ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero))))
    have hi1 : Integrable (fun x => eigComp1 m lam x * wirtingerZBar 2 ψ 0 x)
        (volume.restrict unitBall2) := by
      have := isFiniteMeasure_unitBall2
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
        ((contDiff_eigComp1 m lam).continuous.mul (hcont_w 0)).continuousOn
      exact Integrable.of_bound
        ((contDiff_eigComp1 m lam).continuous.mul (hcont_w 0)).aestronglyMeasurable C
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
          hC x (Metric.ball_subset_closedBall hx))
    have hi0 : Integrable (fun x => eigComp0 m lam x * wirtingerZBar 2 ψ 1 x)
        (volume.restrict unitBall2) := by
      have := isFiniteMeasure_unitBall2
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
        ((contDiff_eigComp0 m lam).continuous.mul (hcont_w 1)).continuousOn
      exact Integrable.of_bound
        ((contDiff_eigComp0 m lam).continuous.mul (hcont_w 1)).aestronglyMeasurable C
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
          hC x (Metric.ball_subset_closedBall hx))
    rw [← integral_sub hi1 hi0]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toH01 (continuous_eigForm m lam)] with x hx
    simp [hp0, hp1, eigFormL2, hx, eigForm_apply, eigComp]
  have hi1 := ibp_wirtingerZBar_compactSupp ((contDiff_eigComp1 m lam).of_le (by simp)) hψ 0
  have hi0 := ibp_wirtingerZBar_compactSupp ((contDiff_eigComp0 m lam).of_le (by simp)) hψ 1
  have h1' : -(∫ x in unitBall2, eigComp1 m lam x * wirtingerZBar 2 ψ 0 x) =
      ∫ x in unitBall2, wirtingerZBar 2 (eigComp1 m lam) 0 x * ψ x := hi1.symm
  have h0' : -(∫ x in unitBall2, eigComp0 m lam x * wirtingerZBar 2 ψ 1 x) =
      ∫ x in unitBall2, wirtingerZBar 2 (eigComp0 m lam) 1 x * ψ x := hi0.symm
  have hdiff : (∫ x in unitBall2, wirtingerZBar 2 (eigComp1 m lam) 0 x * ψ x) -
      (∫ x in unitBall2, wirtingerZBar 2 (eigComp0 m lam) 1 x * ψ x) = 0 := by
    have hA : Integrable (fun x => wirtingerZBar 2 (eigComp1 m lam) 0 x * ψ x)
        (volume.restrict unitBall2) :=
      (((show Continuous (wirtingerZBar 2 (eigComp1 m lam) 0) from by
          unfold wirtingerZBar
          have hfd := ((contDiff_eigComp1 m lam).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero
          exact continuous_const.mul
            (((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp hfd).add
              (continuous_const.mul
                ((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp hfd)))).mul
        hψ.1.continuous).integrable_of_hasCompactSupport
        hψ.2.1.mul_left).integrableOn
    have hB : Integrable (fun x => wirtingerZBar 2 (eigComp0 m lam) 1 x * ψ x)
        (volume.restrict unitBall2) :=
      (((show Continuous (wirtingerZBar 2 (eigComp0 m lam) 1) from by
          unfold wirtingerZBar
          have hfd := ((contDiff_eigComp0 m lam).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero
          exact continuous_const.mul
            (((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp hfd).add
              (continuous_const.mul
                ((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp hfd)))).mul
        hψ.1.continuous).integrable_of_hasCompactSupport
        hψ.2.1.mul_left).integrableOn
    rw [← integral_sub hA hB]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp; rw [← sub_mul, eigComp_dbar_closed, zero_mul]
  rw [hL, hR, neg_sub]
  linear_combination -hdiff - h1' + h0'

private lemma hasDBar1Adj_zero : HasDBar1Adj 2 unitBall2 0 0 := by
  intro u v _; simp

/-- Smooth radial cutoff `radCut eps x = smoothTransition ((1 - ||x||^2) / eps - 1)` compactly
supported inside `unitBall2` for every `eps in (0, 1/2)`. -/
private noncomputable def radCut (ε : ℝ) (x : R4) : ℝ :=
  Real.smoothTransition ((1 - normSqR4 x) / ε - 1)

private lemma contDiff_radCut (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radCut ε) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (((contDiff_const.sub contDiff_normSqR4).div_const ε).sub contDiff_const)

private lemma radCut_bounds (ε : ℝ) (x : R4) : 0 ≤ radCut ε x ∧ radCut ε x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma radCut_isSmoothCompactSupp {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1) :
    IsSmoothCompactSupp 2 unitBall2 (fun x => (radCut ε x : ℂ)) := by
  have hsub : tsupport (fun x => (radCut ε x : ℂ)) ⊆
      Metric.closedBall (0 : R4) (Real.sqrt (1 - ε)) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hx
    have hpos : 0 < (1 - normSqR4 x) / ε - 1 := by
      by_contra hle
      exact hx (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
    have h1 : 1 < (1 - normSqR4 x) / ε := by linarith
    have h2 : ε < 1 - normSqR4 x := by rwa [one_lt_div hε0] at h1
    have hsq : ‖x‖ ^ 2 ≤ 1 - ε := by dsimp [normSqR4] at h2; linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le hsq
  have hcb_sub : Metric.closedBall (0 : R4) (Real.sqrt (1 - ε)) ⊆ unitBall2 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [unitBall2, Metric.mem_ball, dist_zero_right]
    have hlt : Real.sqrt (1 - ε) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    exact hx.trans_lt hlt
  exact ⟨contDiff_ofReal_comp (contDiff_radCut ε),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (Real.sqrt (1 - ε)))
      ((subset_tsupport _).trans hsub),
    hsub.trans hcb_sub⟩

private lemma radCut_eq_one {ε : ℝ} (hε0 : 0 < ε) {x : R4} (hx : 2 * ε ≤ 1 - normSqR4 x) :
    radCut ε x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : 2 ≤ (1 - normSqR4 x) / ε := (le_div_iff₀ hε0).mpr hx
  linarith

private lemma deriv_smoothTransition_zero_of_outside {s : ℝ} (hs : s < 0 ∨ 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  rcases hs with h | h
  · have hev : Real.smoothTransition =ᶠ[𝓝 s] 0 :=
      Filter.eventually_of_mem (isOpen_lt continuous_id continuous_const |>.mem_nhds h)
        fun u hu => Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
    rw [hev.deriv_eq]; simp
  · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_lt continuous_const continuous_id |>.mem_nhds h)
        fun u hu => Real.smoothTransition.one_of_one_le (le_of_lt hu)
    rw [hev.deriv_eq]; simp

private lemma realPartial_radCut (ε : ℝ) (x : R4) (α : Fin 4) :
    realPartial 2 (fun y => (radCut ε y : ℂ)) α x =
      ((-(2 / ε) * deriv Real.smoothTransition ((1 - normSqR4 x) / ε - 1) * x α : ℝ) : ℂ) := by
  let G : ℝ → ℝ := fun t => Real.smoothTransition ((1 - t) / ε - 1)
  have hG : HasDerivAt G
      (deriv Real.smoothTransition ((1 - normSqR4 x) / ε - 1) * (-(1 / ε))) (normSqR4 x) := by
    have h1 : HasDerivAt (fun t : ℝ => (1 - t) / ε - 1) (-(1 / ε)) (normSqR4 x) := by
      have := (((hasDerivAt_const (normSqR4 x) (1 : ℝ)).sub
        (hasDerivAt_id (normSqR4 x))).div_const ε).sub_const (1 : ℝ)
      refine this.congr_deriv ?_; ring
    have h2 : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((1 - normSqR4 x) / ε - 1)) ((1 - normSqR4 x) / ε - 1) :=
      ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable
        one_ne_zero).differentiableAt.hasDerivAt
    exact h2.comp (normSqR4 x) h1
  have hrc : (fun y => (radCut ε y : ℂ)) = fun y => (G (normSqR4 y) : ℂ) := rfl
  rw [hrc, realPartial_comp_normSqR4 hG.differentiableAt, hG.deriv]
  push_cast; ring

/-- Smooth Green identity on `unitBall2` for `eigForm m lam` when `B_m(lam) = 0`: for any global
`C^1` function `F : R^4 -> C`, `<dbar F, u_{m, lam}> = <F, lam * f_{m, lam}>`. -/
private lemma smooth_ibp_eigForm (m : ℕ) (lam : ℝ) (hbc : besselBC m lam = 0)
    {F : R4 → ℂ} (hF : ContDiff ℝ 1 F) :
    (∫ x in unitBall2,
      (conj (wirtingerZBar 2 F 0 x) * eigComp0 m lam x +
        conj (wirtingerZBar 2 F 1 x) * eigComp1 m lam x)) =
      ∫ x in unitBall2, conj (F x) * ((lam : ℂ) * potFn m lam x) := by
  have := isFiniteMeasure_unitBall2
  let cF : R4 → ℂ := fun x => conj (F x)
  have hcF : ContDiff ℝ 1 cF := Complex.conjCLE.toContinuousLinearMap.contDiff.comp hF
  let W : Fin 4 → R4 → ℂ := fun α x =>
    match α with
    | ⟨0, _⟩ => (2 : ℂ)⁻¹ * (cF x * eigComp0 m lam x)
    | ⟨1, _⟩ => -(2 : ℂ)⁻¹ * I * (cF x * eigComp0 m lam x)
    | ⟨2, _⟩ => (2 : ℂ)⁻¹ * (cF x * eigComp1 m lam x)
    | ⟨3, _⟩ => -(2 : ℂ)⁻¹ * I * (cF x * eigComp1 m lam x)
  have hW_c1 : ∀ α : Fin 4, ContDiff ℝ 1 (W α) := by
    intro α
    fin_cases α
    · exact contDiff_const.mul (hcF.mul ((contDiff_eigComp0 m lam).of_le (by simp)))
    · exact contDiff_const.mul (hcF.mul ((contDiff_eigComp0 m lam).of_le (by simp)))
    · exact contDiff_const.mul (hcF.mul ((contDiff_eigComp1 m lam).of_le (by simp)))
    · exact contDiff_const.mul (hcF.mul ((contDiff_eigComp1 m lam).of_le (by simp)))
  have hdiv : ∀ x : R4, (∑ α : Fin 4, realPartial 2 (W α) α x) =
      (conj (wirtingerZBar 2 F 0 x) * eigComp0 m lam x +
        conj (wirtingerZBar 2 F 1 x) * eigComp1 m lam x) -
      conj (F x) * ((lam : ℂ) * potFn m lam x) := by
    intro x
    have hdF : DifferentiableAt ℝ F x := (hF.differentiable one_ne_zero).differentiableAt
    have hdcF : DifferentiableAt ℝ cF x := (hcF.differentiable one_ne_zero).differentiableAt
    have hdu0 : DifferentiableAt ℝ (eigComp0 m lam) x :=
      ((contDiff_eigComp0 m lam).differentiable (by simp)).differentiableAt
    have hdu1 : DifferentiableAt ℝ (eigComp1 m lam) x :=
      ((contDiff_eigComp1 m lam).differentiable (by simp)).differentiableAt
    rw [Fin.sum_univ_four, conj_wirtingerZBar hdF 0, conj_wirtingerZBar hdF 1,
      ← eigComp_formal_adj m lam x]
    change realPartial 2 (fun y => (2 : ℂ)⁻¹ * (cF y * eigComp0 m lam y)) 0 x +
        realPartial 2 (fun y => -(2 : ℂ)⁻¹ * I * (cF y * eigComp0 m lam y)) 1 x +
        realPartial 2 (fun y => (2 : ℂ)⁻¹ * (cF y * eigComp1 m lam y)) 2 x +
        realPartial 2 (fun y => -(2 : ℂ)⁻¹ * I * (cF y * eigComp1 m lam y)) 3 x = _
    have hFu0 : DifferentiableAt ℝ (fun y => cF y * eigComp0 m lam y) x := hdcF.mul hdu0
    have hFu1 : DifferentiableAt ℝ (fun y => cF y * eigComp1 m lam y) x := hdcF.mul hdu1
    rw [realPartial_const_mul _ hFu0, realPartial_const_mul _ hFu0,
      realPartial_const_mul _ hFu1, realPartial_const_mul _ hFu1,
      realPartial_mul hdcF hdu0, realPartial_mul hdcF hdu0,
      realPartial_mul hdcF hdu1, realPartial_mul hdcF hdu1]
    simp only [wirtingerZ, coordRe_zero, coordIm_zero, coordRe_one, coordIm_one, cF]
    ring
  have hrad : ∀ x : R4, (∑ α : Fin 4, (x α : ℂ) * W α x) =
      (2 : ℂ)⁻¹ * conj (F x) *
        (zBarCoord 0 x * eigComp0 m lam x + zBarCoord 1 x * eigComp1 m lam x) := by
    intro x
    rw [Fin.sum_univ_four]
    simp only [W, cF, zBarCoord, coordRe_zero, coordIm_zero, coordRe_one, coordIm_one]
    ring
  obtain ⟨K, hK0, hKlip⟩ := exists_lip_radial_normal m lam hbc
  obtain ⟨MF, hMF⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hMF0 : 0 ≤ max MF 0 := le_max_right MF 0
  let MF' : ℝ := max MF 0
  obtain ⟨MT, hMT⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).continuousOn
  let MT' : ℝ := max MT 0
  have hMT_all : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ MT' := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · have h := (hMT s hs).trans (le_max_left MT 0)
      rwa [Real.norm_eq_abs] at h
    · have hout : s < 0 ∨ 1 < s := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hs
        exact hs
      rw [deriv_smoothTransition_zero_of_outside hout, abs_zero]
      exact le_max_right MT 0
  let divFn : R4 → ℂ := fun x => ∑ α : Fin 4, realPartial 2 (W α) α x
  have hdiv_cont : Continuous divFn :=
    continuous_finsetSum _ fun α _ =>
      (ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
        ((hW_c1 α).continuous_fderiv one_ne_zero)
  obtain ⟨MD, hMD⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
    hdiv_cont.continuousOn
  let MD' : ℝ := max MD 0
  let epsSeq : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 4)
  have heps_pos : ∀ N, 0 < epsSeq N := fun N => by dsimp [epsSeq]; positivity
  have heps_lt1 : ∀ N, epsSeq N < 1 := fun N => by
    dsimp [epsSeq]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
  let bdrySeq : ℕ → R4 → ℂ := fun N x =>
    ∑ α : Fin 4, W α x * realPartial 2 (fun y => (radCut (epsSeq N) y : ℂ)) α x
  have hstep : ∀ N : ℕ,
      (∫ x in unitBall2, divFn x * (radCut (epsSeq N) x : ℂ)) =
        - ∫ x in unitBall2, bdrySeq N x := by
    intro N
    have hrc := radCut_isSmoothCompactSupp (heps_pos N) (heps_lt1 N)
    have hintL : ∀ α : Fin 4,
        Integrable (fun x => realPartial 2 (W α) α x * (radCut (epsSeq N) x : ℂ))
          (volume.restrict unitBall2) := fun α => by
      have hc : Continuous (fun x => realPartial 2 (W α) α x * (radCut (epsSeq N) x : ℂ)) :=
        ((ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
          ((hW_c1 α).continuous_fderiv one_ne_zero)).mul hrc.1.continuous
      exact (hc.integrable_of_hasCompactSupport
        hrc.2.1.mul_left).integrableOn
    have hintR : ∀ α : Fin 4,
        Integrable (fun x => W α x * realPartial 2 (fun y => (radCut (epsSeq N) y : ℂ)) α x)
          (volume.restrict unitBall2) := fun α => by
      have hc : Continuous
          (fun x => W α x * realPartial 2 (fun y => (radCut (epsSeq N) y : ℂ)) α x) :=
        (hW_c1 α).continuous.mul ((ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
          ((hrc.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero))
      exact (hc.integrable_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact hrc.2.1.isCompact
          ((subset_tsupport _).trans (tsupport_realPartial_subset α))).mul_left)).integrableOn
    have hL : (∫ x in unitBall2, divFn x * (radCut (epsSeq N) x : ℂ)) =
        ∑ α : Fin 4, ∫ x in unitBall2,
          realPartial 2 (W α) α x * (radCut (epsSeq N) x : ℂ) := by
      simp_rw [divFn, Finset.sum_mul]
      exact integral_finsetSum _ fun α _ => hintL α
    have hR : (∫ x in unitBall2, bdrySeq N x) =
        ∑ α : Fin 4, ∫ x in unitBall2,
          W α x * realPartial 2 (fun y => (radCut (epsSeq N) y : ℂ)) α x :=
      integral_finsetSum _ fun α _ => hintR α
    rw [hL, hR, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ => ibp_realPartial_compactSupp (hW_c1 α) hrc α
  have hL_lim : Tendsto (fun N => ∫ x in unitBall2, divFn x * (radCut (epsSeq N) x : ℂ))
      atTop (𝓝 (∫ x in unitBall2, divFn x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => MD')
      (fun N => (hdiv_cont.mul
        (contDiff_ofReal_comp (contDiff_radCut _)).continuous).aestronglyMeasurable)
      (integrable_const MD') (fun N => ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (radCut_bounds (epsSeq N) x).1]
      calc ‖divFn x‖ * radCut (epsSeq N) x
          ≤ ‖divFn x‖ * 1 := mul_le_mul_of_nonneg_left (radCut_bounds _ x).2 (norm_nonneg _)
        _ ≤ MD' := by
            rw [mul_one]
            exact (hMD x (Metric.ball_subset_closedBall hx)).trans (le_max_left MD 0)
    · refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
      have hpos : 0 < 1 - normSqR4 x := by
        have hx1 : ‖x‖ < 1 := by simpa [unitBall2, Metric.mem_ball, dist_zero_right] using hx
        dsimp [normSqR4]; nlinarith [norm_nonneg x]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (1 - normSqR4 x))
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      have h2e : 2 * epsSeq N ≤ 1 - normSqR4 x := by
        dsimp [epsSeq]
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have : 2 / (1 - normSqR4 x) < (N : ℝ) + 4 := by
          have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
          linarith
        have hmul := (div_lt_iff₀ hpos).mp this
        linarith
      rw [radCut_eq_one (heps_pos N) h2e, Complex.ofReal_one, mul_one]
  have hR_lim : Tendsto (fun N => ∫ x in unitBall2, bdrySeq N x) atTop (𝓝 0) := by
    have h0 : (0 : ℂ) = ∫ _ in unitBall2, (0 : ℂ) := by simp
    rw [h0]
    let B : ℝ := 2 * MT' * MF' * K
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun N => (continuous_finsetSum _ fun α _ =>
        (hW_c1 α).continuous.mul ((ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
          (((contDiff_ofReal_comp (contDiff_radCut (epsSeq N))).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv
            one_ne_zero))).aestronglyMeasurable)
      (integrable_const B) (fun N => ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
      have hbd : bdrySeq N x =
          ((-(2 / epsSeq N) *
            deriv Real.smoothTransition ((1 - normSqR4 x) / epsSeq N - 1) : ℝ) : ℂ) *
            ∑ α : Fin 4, (x α : ℂ) * W α x := by
        simp only [bdrySeq, realPartial_radCut, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast; ring
      rw [hbd, hrad, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      set s : ℝ := (1 - normSqR4 x) / epsSeq N - 1
      by_cases hs : 1 - normSqR4 x ≤ 2 * epsSeq N
      · have he0 : 0 < epsSeq N := heps_pos N
        have hF_le : ‖conj (F x)‖ ≤ MF' := by
          rw [RCLike.norm_conj]
          exact (hMF x (Metric.ball_subset_closedBall hx)).trans (le_max_left MF 0)
        have hrad_le : ‖(2 : ℂ)⁻¹ * conj (F x) *
            (zBarCoord 0 x * eigComp0 m lam x + zBarCoord 1 x * eigComp1 m lam x)‖ ≤
            (1 / 2 : ℝ) * MF' * (K * (2 * epsSeq N)) := by
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_ofNat]
          have h1 : (2 : ℝ)⁻¹ * ‖conj (F x)‖ ≤ (1 / 2 : ℝ) * MF' := by linarith
          have h2 : ‖zBarCoord 0 x * eigComp0 m lam x + zBarCoord 1 x * eigComp1 m lam x‖ ≤
              K * (2 * epsSeq N) :=
            (hKlip x hx).trans (mul_le_mul_of_nonneg_left hs hK0)
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        have hfac : |-(2 / epsSeq N) * deriv Real.smoothTransition s| ≤
            (2 / epsSeq N) * MT' := by
          rw [abs_mul, abs_neg, abs_of_pos (div_pos two_pos he0)]
          exact mul_le_mul_of_nonneg_left (hMT_all s) (by positivity)
        calc |-(2 / epsSeq N) * deriv Real.smoothTransition s| *
              ‖(2 : ℂ)⁻¹ * conj (F x) *
                (zBarCoord 0 x * eigComp0 m lam x + zBarCoord 1 x * eigComp1 m lam x)‖
            ≤ ((2 / epsSeq N) * MT') * ((1 / 2 : ℝ) * MF' * (K * (2 * epsSeq N))) :=
              mul_le_mul hfac hrad_le (norm_nonneg _) (mul_nonneg (by positivity)
                (le_max_right MT 0))
          _ = B := by dsimp [B]; have : epsSeq N ≠ 0 := he0.ne'; field_simp
      · push Not at hs
        have hs1 : 1 < s := by
          dsimp [s]
          have : 2 < (1 - normSqR4 x) / epsSeq N := (lt_div_iff₀ (heps_pos N)).mpr hs
          linarith
        rw [deriv_smoothTransition_zero_of_outside (Or.inr hs1), mul_zero, abs_zero, zero_mul]
        dsimp [B]
        exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (le_max_right MT 0)) hMF0) hK0
    · refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
      have hpos : 0 < 1 - normSqR4 x := by
        have hx1 : ‖x‖ < 1 := by simpa [unitBall2, Metric.mem_ball, dist_zero_right] using hx
        dsimp [normSqR4]; nlinarith [norm_nonneg x]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (1 - normSqR4 x))
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      have hs1 : 1 < (1 - normSqR4 x) / epsSeq N - 1 := by
        have h2e : 2 * epsSeq N < 1 - normSqR4 x := by
          dsimp [epsSeq]
          rw [mul_one_div, div_lt_iff₀ (by positivity)]
          have : 2 / (1 - normSqR4 x) < (N : ℝ) + 4 := by
            have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
            linarith
          have hmul := (div_lt_iff₀ hpos).mp this
          linarith
        have : 2 < (1 - normSqR4 x) / epsSeq N := (lt_div_iff₀ (heps_pos N)).mpr h2e
        linarith
      simp [bdrySeq, realPartial_radCut, deriv_smoothTransition_zero_of_outside (Or.inr hs1)]
  have hdiv_int : (∫ x in unitBall2, divFn x) = 0 :=
    tendsto_nhds_unique hL_lim (by simpa [hstep] using hR_lim.neg)
  have hint_lhs : Integrable (fun x =>
      conj (wirtingerZBar 2 F 0 x) * eigComp0 m lam x +
        conj (wirtingerZBar 2 F 1 x) * eigComp1 m lam x) (volume.restrict unitBall2) := by
    have hcw : ∀ j : Fin 2, Continuous (wirtingerZBar 2 F j) := fun j => by
      unfold wirtingerZBar
      have hfd := hF.continuous_fderiv one_ne_zero
      exact continuous_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp hfd).add
          (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp hfd)))
    have hc : Continuous (fun x =>
        conj (wirtingerZBar 2 F 0 x) * eigComp0 m lam x +
          conj (wirtingerZBar 2 F 1 x) * eigComp1 m lam x) :=
      ((continuous_conj.comp (hcw 0)).mul (contDiff_eigComp0 m lam).continuous).add
        ((continuous_conj.comp (hcw 1)).mul (contDiff_eigComp1 m lam).continuous)
    exact (memLp_unitBall2_of_continuous hc).integrable one_le_two
  have hint_rhs : Integrable (fun x => conj (F x) * ((lam : ℂ) * potFn m lam x))
      (volume.restrict unitBall2) :=
    (memLp_unitBall2_of_continuous
      ((continuous_conj.comp hF.continuous).mul
        (continuous_const.mul (contDiff_potFn m lam).continuous))).integrable one_le_two
  have hsub : (∫ x in unitBall2, divFn x) =
      (∫ x in unitBall2,
        (conj (wirtingerZBar 2 F 0 x) * eigComp0 m lam x +
          conj (wirtingerZBar 2 F 1 x) * eigComp1 m lam x)) -
      (∫ x in unitBall2, conj (F x) * ((lam : ℂ) * potFn m lam x)) := by
    rw [← integral_sub hint_lhs hint_rhs]
    exact integral_congr_ae (Filter.Eventually.of_forall hdiv)
  rw [hdiv_int] at hsub
  exact sub_eq_zero.mp hsub.symm

/-- Smooth, radial, nonnegative, unit-mass mollifier supported in `ball 0 1` on `R^4`. -/
private noncomputable def rawBump (x : R4) : ℝ :=
  Real.smoothTransition (1 - 2 * normSqR4 x)

private lemma contDiff_rawBump : ContDiff ℝ (⊤ : ℕ∞) rawBump :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_normSqR4))

private lemma rawBump_nonneg (x : R4) : 0 ≤ rawBump x :=
  Real.smoothTransition.nonneg _

private lemma rawBump_tsupport : tsupport rawBump ⊆ Metric.closedBall (0 : R4) (4 / 5) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  have hpos : 0 < 1 - 2 * normSqR4 x := by
    by_contra hle
    exact hx (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  rw [Metric.mem_closedBall, dist_zero_right]
  dsimp [normSqR4] at hpos
  nlinarith [norm_nonneg x]

private lemma rawBump_hasCompactSupport : HasCompactSupport rawBump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (4 / 5))
    ((subset_tsupport rawBump).trans rawBump_tsupport)

private lemma integral_rawBump_pos : 0 < ∫ x : R4, rawBump x := by
  have hint : Integrable rawBump volume :=
    contDiff_rawBump.continuous.integrable_of_hasCompactSupport rawBump_hasCompactSupport
  rw [integral_pos_iff_support_of_nonneg rawBump_nonneg hint]
  have h0 : rawBump 0 = 1 := by
    simp [rawBump, normSqR4, Real.smoothTransition.one_of_one_le]
  have hopen : IsOpen (Function.support rawBump) :=
    isOpen_ne_fun contDiff_rawBump.continuous continuous_const
  exact hopen.measure_pos volume ⟨0, by simp [h0]⟩

private noncomputable def mollifier (x : R4) : ℝ :=
  (∫ z : R4, rawBump z)⁻¹ * rawBump x

private lemma contDiff_mollifier : ContDiff ℝ (⊤ : ℕ∞) mollifier :=
  contDiff_const.mul contDiff_rawBump

private lemma mollifier_nonneg (x : R4) : 0 ≤ mollifier x :=
  mul_nonneg (inv_nonneg.mpr integral_rawBump_pos.le) (rawBump_nonneg x)

private lemma mollifier_tsupport : tsupport mollifier ⊆ Metric.closedBall (0 : R4) (4 / 5) :=
  (tsupport_smul_subset_right (fun _ : R4 => (∫ z : R4, rawBump z)⁻¹) rawBump).trans
    rawBump_tsupport

private lemma mollifier_zero_of_one_le_norm {x : R4} (hx : 1 ≤ ‖x‖) : mollifier x = 0 := by
  by_contra hne
  have hmem := mollifier_tsupport (subset_tsupport mollifier hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith

private lemma integral_mollifier : (∫ x : R4, mollifier x) = 1 := by
  unfold mollifier
  rw [integral_const_mul, inv_mul_cancel₀ integral_rawBump_pos.ne']

private lemma integrable_mollifier : Integrable mollifier volume :=
  contDiff_mollifier.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (4 / 5))
      ((subset_tsupport mollifier).trans mollifier_tsupport))

private lemma finrank_R4 : Module.finrank ℝ R4 = 4 := by
  simp [R4, Rn]

private lemma integral_comp_pos_smul_R4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (g : R4 → E) :
    (∫ x : R4, g (c • x)) = (c⁻¹ ^ 4) • ∫ x : R4, g x := by
  rw [volume.integral_comp_smul g c, finrank_R4, abs_of_pos (inv_pos.mpr (pow_pos hc 4)), inv_pow]

private noncomputable def mollifierEps (ε : ℝ) (x : R4) : ℝ :=
  ε⁻¹ ^ 4 * mollifier (ε⁻¹ • x)

private lemma contDiff_mollifierEps (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifierEps ε) :=
  contDiff_const.mul (contDiff_mollifier.comp (contDiff_id.const_smul ε⁻¹))

private lemma mollifierEps_nonneg (ε : ℝ) (x : R4) : 0 ≤ mollifierEps ε x :=
  mul_nonneg (by positivity) (mollifier_nonneg _)

private lemma mollifierEps_isSmoothCompactSupp {r ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε)
    (hrε : r + ε < 1) {x : R4} (hx : ‖x‖ ≤ 1) :
    IsSmoothCompactSupp 2 unitBall2 (fun y => (mollifierEps ε (r • x - y) : ℂ)) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y => (mollifierEps ε (r • x - y) : ℂ)) :=
    contDiff_ofReal_comp ((contDiff_mollifierEps ε).comp (contDiff_const.sub contDiff_id))
  have hsub : tsupport (fun y => (mollifierEps ε (r • x - y) : ℂ)) ⊆
      Metric.closedBall (0 : R4) (r + ε) := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, mollifierEps] at hy
    have hm : mollifier (ε⁻¹ • (r • x - y)) ≠ 0 := fun h0 => hy (by simp [h0])
    have hlt : ‖ε⁻¹ • (r • x - y)‖ < 1 := by
      by_contra hge
      exact hm (mollifier_zero_of_one_le_norm (not_lt.mp hge))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0), inv_mul_lt_iff₀ hε0,
      mul_one] at hlt
    rw [Metric.mem_closedBall, dist_zero_right]
    have hrx : ‖r • x‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      exact mul_le_of_le_one_right hr0.le hx
    have htri : ‖y‖ ≤ ‖r • x‖ + ‖r • x - y‖ := by
      calc ‖y‖ = ‖r • x - (r • x - y)‖ := by congr 1; abel
        _ ≤ ‖r • x‖ + ‖r • x - y‖ := norm_sub_le _ _
    linarith
  have hball : Metric.closedBall (0 : R4) (r + ε) ⊆ unitBall2 := fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [unitBall2, Metric.mem_ball, dist_zero_right]
    linarith
  exact ⟨hsm, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r + ε))
    ((subset_tsupport _).trans hsub), hsub.trans hball⟩

/-- Differentiating the dilated mollification `F(x) = int_Omega f(y) phi_eps(r x - y) dy` under
the integral sign. -/
private lemma mollified_c1_and_dbar {f : H00 2 unitBall2} {v : H01 2 unitBall2}
    (hfv : HasDBar0 2 unitBall2 f v) {r ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε) (hrε : r + ε < 1) :
    let F : R4 → ℂ := fun x => ∫ y in unitBall2, f y * (mollifierEps ε (r • x - y) : ℂ)
    ContDiff ℝ 1 F ∧
      ∀ x ∈ unitBall2, ∀ j : Fin 2,
        wirtingerZBar 2 F j x =
          (r : ℂ) * ∫ y in unitBall2, v y j * (mollifierEps ε (r • x - y) : ℂ) := by
  intro F
  let φC : R4 → ℂ := fun z => (mollifierEps ε z : ℂ)
  have hφC : ContDiff ℝ (⊤ : ℕ∞) φC := contDiff_ofReal_comp (contDiff_mollifierEps ε)
  have hφC_supp : HasCompactSupport φC := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R4) ε) ?_
    intro z hz
    simp only [Function.mem_support, ne_eq, φC, Complex.ofReal_eq_zero, mollifierEps] at hz
    have hlt : ‖ε⁻¹ • z‖ < 1 := by
      by_contra hge
      exact hz (by rw [mollifier_zero_of_one_le_norm (not_lt.mp hge), mul_zero])
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0), inv_mul_lt_iff₀ hε0,
      mul_one] at hlt
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hlt.le
  have hfd_cont : Continuous (fderiv ℝ φC) :=
    (hφC.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero
  have hfd_supp : HasCompactSupport (fderiv ℝ φC) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R4) (ε + 1)) ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hout
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hout
    have hev : φC =ᶠ[𝓝 z] 0 := by
      refine Filter.eventually_of_mem
        (isOpen_lt continuous_const continuous_norm |>.mem_nhds
          (show ε < ‖z‖ by linarith)) fun w hw => ?_
      have hge : 1 ≤ ‖ε⁻¹ • w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0)]
        exact (one_le_inv_mul₀ hε0).mpr hw.le
      simp [φC, mollifierEps, mollifier_zero_of_one_le_norm hge]
    exact hz (by rw [hev.fderiv_eq]; simp)
  obtain ⟨C₁, hC₁⟩ := hfd_cont.bounded_above_of_compact_support hfd_supp
  let Cφ : ℝ := max C₁ 0
  have hCφ : ∀ z : R4, ‖fderiv ℝ φC z‖ ≤ Cφ := fun z => (hC₁ z).trans (le_max_left C₁ 0)
  obtain ⟨C₀, hC₀⟩ := hφC.continuous.bounded_above_of_compact_support hφC_supp
  let Mφ : ℝ := max C₀ 0
  have hMφ : ∀ z : R4, ‖φC z‖ ≤ Mφ := fun z => (hC₀ z).trans (le_max_left C₀ 0)
  have hf_int : Integrable f (volume.restrict unitBall2) := integrable_H00 f
  let scaleL : R4 →L[ℝ] R4 := r • ContinuousLinearMap.id ℝ R4
  let kerD : R4 → R4 → (R4 →L[ℝ] ℂ) := fun x y =>
    f y • ((fderiv ℝ φC (r • x - y)).comp scaleL)
  have hker_deriv : ∀ x y : R4,
      HasFDerivAt (fun x' => f y * φC (r • x' - y)) (kerD x y) x := by
    intro x y
    have h1 : HasFDerivAt (fun x' : R4 => r • x' - y) scaleL x := by
      simpa [scaleL] using (scaleL.hasFDerivAt (x := x)).sub_const y
    have h2 : HasFDerivAt (fun x' => φC (r • x' - y))
        ((fderiv ℝ φC (r • x - y)).comp scaleL) x :=
      ((hφC.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x h1
    exact h2.const_smul (f y)
  have hscale_norm : ‖scaleL‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_bound _ hr0.le fun w => ?_
    simp [scaleL, norm_smul, abs_of_pos hr0]
  have hker_bound : ∀ x y : R4, ‖kerD x y‖ ≤ (Cφ * r) * ‖f y‖ := by
    intro x y
    dsimp [kerD]
    rw [norm_smul]
    calc ‖f y‖ * ‖(fderiv ℝ φC (r • x - y)).comp scaleL‖
        ≤ ‖f y‖ * (‖fderiv ℝ φC (r • x - y)‖ * ‖scaleL‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖f y‖ * (Cφ * r) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hCφ _) hscale_norm (norm_nonneg _) (le_max_right C₁ 0)) (norm_nonneg _)
      _ = (Cφ * r) * ‖f y‖ := mul_comm _ _
  have hbound_int : Integrable (fun y => (Cφ * r) * ‖f y‖) (volume.restrict unitBall2) :=
    hf_int.norm.const_mul (Cφ * r)
  have hF_fderiv : ∀ x : R4, HasFDerivAt F (∫ y in unitBall2, kerD x y) x := by
    intro x
    have hF_int : Integrable (fun y => f y * φC (r • x - y)) (volume.restrict unitBall2) := by
      refine Integrable.mono' (hf_int.norm.const_mul Mφ)
        (hf_int.aestronglyMeasurable.mul
          (hφC.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul, mul_comm Mφ]
      exact mul_le_mul_of_nonneg_left (hMφ _) (norm_nonneg _)
    have hD_meas : AEStronglyMeasurable (kerD x) (volume.restrict unitBall2) := by
      refine hf_int.aestronglyMeasurable.smul ?_
      have hc : Continuous (fun y : R4 => (fderiv ℝ φC (r • x - y)).comp scaleL) :=
        (ContinuousLinearMap.compL ℝ R4 R4 ℂ |>.flip scaleL).continuous.comp
          (hfd_cont.comp (continuous_const.sub continuous_id))
      exact hc.aestronglyMeasurable
    exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
      (Filter.Eventually.of_forall fun x' =>
        hf_int.aestronglyMeasurable.mul
          (hφC.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      hF_int hD_meas
      (Filter.Eventually.of_forall fun y x' _ => hker_bound x' y) hbound_int
      (Filter.Eventually.of_forall fun y x' _ => hker_deriv x' y))
  have hF_c1 : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hF_fderiv x).differentiableAt, ?_⟩
    have hfd_eq : fderiv ℝ F = fun x => ∫ y in unitBall2, kerD x y :=
      funext fun x => (hF_fderiv x).fderiv
    rw [hfd_eq]
    refine MeasureTheory.continuous_of_dominated (fun x => ?_)
      (fun x => Filter.Eventually.of_forall fun y => hker_bound x y) hbound_int ?_
    · exact hf_int.aestronglyMeasurable.smul
        (((ContinuousLinearMap.compL ℝ R4 R4 ℂ |>.flip scaleL).continuous.comp
          (hfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun y => ?_
      dsimp only [kerD]
      exact Continuous.const_smul
        ((ContinuousLinearMap.compL ℝ R4 R4 ℂ |>.flip scaleL).continuous.comp
          (hfd_cont.comp ((continuous_id.const_smul r).sub continuous_const))) (f y)
  refine ⟨hF_c1, fun x hx j => ?_⟩
  have hx_le : ‖x‖ ≤ 1 := by
    have : ‖x‖ < 1 := by simpa [unitBall2, Metric.mem_ball, dist_zero_right] using hx
    exact this.le
  let ψ : R4 → ℂ := fun y => φC (r • x - y)
  have hψ : IsSmoothCompactSupp 2 unitBall2 ψ :=
    mollifierEps_isSmoothCompactSupp hr0 hε0 hrε hx_le
  have hpart : ∀ α : Fin 4,
      realPartial 2 F α x = -(r : ℂ) * ∫ y in unitBall2, f y * realPartial 2 ψ α y := by
    intro α
    have hker_int : Integrable (kerD x) (volume.restrict unitBall2) :=
      Integrable.mono' hbound_int
        (hf_int.aestronglyMeasurable.smul
          (((ContinuousLinearMap.compL ℝ R4 R4 ℂ |>.flip scaleL).continuous.comp
            (hfd_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun y => hker_bound x y)
    rw [realPartial_eq_of_hasFDerivAt (hF_fderiv x) α]
    have happ : (∫ y in unitBall2, kerD x y) (eBasis α) =
        ∫ y in unitBall2, kerD x y (eBasis α) :=
      ((ContinuousLinearMap.apply ℝ ℂ (eBasis α)).integral_comp_comm hker_int).symm
    rw [happ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hψy : HasFDerivAt ψ (-(fderiv ℝ φC (r • x - y))) y := by
      have hsub : HasFDerivAt (fun y' : R4 => r • x - y') (-ContinuousLinearMap.id ℝ R4) y :=
        (hasFDerivAt_id y).const_sub (r • x)
      have hc := ((hφC.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y hsub
      exact hc.congr_fderiv (by ext w; simp)
    dsimp only
    rw [realPartial_eq_of_hasFDerivAt hψy α]
    simp only [kerD, scaleL, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, neg_apply, map_smul, smul_eq_mul,
      Complex.real_smul]
    ring
  have hint_rp : ∀ α : Fin 4, Integrable (fun y => f y * realPartial 2 ψ α y)
      (volume.restrict unitBall2) := fun α => by
    refine Integrable.mono' (hf_int.norm.const_mul (Cφ * ‖eBasis α‖))
      (hf_int.aestronglyMeasurable.mul
        (((ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
          ((hψ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv
            one_ne_zero)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun y => ?_)
    have hψy : HasFDerivAt ψ (-(fderiv ℝ φC (r • x - y))) y := by
      have hsub : HasFDerivAt (fun y' : R4 => r • x - y') (-ContinuousLinearMap.id ℝ R4) y :=
        (hasFDerivAt_id y).const_sub (r • x)
      have hc := ((hφC.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y hsub
      exact hc.congr_fderiv (by ext w; simp)
    rw [norm_mul, realPartial_eq_of_hasFDerivAt hψy α, neg_apply, norm_neg,
      mul_comm (Cφ * ‖eBasis α‖)]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hCφ _) (norm_nonneg _))) (norm_nonneg _)
  have hwbar : wirtingerZBar 2 F j x =
      -(r : ℂ) * ∫ y in unitBall2, f y * wirtingerZBar 2 ψ j y := by
    have hrhs : (fun y => f y * wirtingerZBar 2 ψ j y) = fun y =>
        (2 : ℂ)⁻¹ * (f y * realPartial 2 ψ (coordRe 2 j) y) +
          ((2 : ℂ)⁻¹ * I) * (f y * realPartial 2 ψ (coordIm 2 j) y) := by
      ext y; simp only [wirtingerZBar]; ring
    rw [wirtingerZBar, hpart (coordRe 2 j), hpart (coordIm 2 j), hrhs,
      integral_add ((hint_rp _).const_mul _) ((hint_rp _).const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  rw [hwbar]
  have hdbar := hfv j ψ hψ
  calc -(r : ℂ) * ∫ y in unitBall2, f y * wirtingerZBar 2 ψ j y
      = (r : ℂ) * (- ∫ y in unitBall2, f y * wirtingerZBar 2 ψ j y) := by ring
    _ = (r : ℂ) * ∫ y in unitBall2, v y j * ψ y := by rw [← hdbar]

/-- Dual mollifier kernel `K_{r, eps}(h)(y) = int_{x in B^2} phi_eps(r x - y) h(x) dx`: exact
change-of-variables representation, uniform bound, and a.e. limit as `eps -> 0+`. -/
private lemma dual_mollifier_rewrite {h : R4 → ℂ} {r ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε)
    (y : R4) :
    (∫ x in unitBall2, (mollifierEps ε (r • x - y) : ℂ) * h x) =
      ((r⁻¹ ^ 4 : ℝ) : ℂ) *
        ∫ z : R4, if ‖y + ε • z‖ < r then (mollifier z : ℂ) * h (r⁻¹ • (y + ε • z)) else 0 := by
  let G : R4 → ℂ := Set.indicator (Metric.ball (0 : R4) r)
    fun w => (mollifierEps ε (w - y) : ℂ) * h (r⁻¹ • w)
  have h1 : (∫ x in unitBall2, (mollifierEps ε (r • x - y) : ℂ) * h x) =
      ∫ x : R4, G (r • x) := by
    have hmb : MeasurableSet unitBall2 := measurableSet_ball
    rw [← integral_indicator hmb]
    refine congrArg (integral volume) (funext fun x => ?_)
    have hmem : r • x ∈ Metric.ball (0 : R4) r ↔ x ∈ unitBall2 := by
      simp [unitBall2, Metric.mem_ball, dist_zero_right, norm_smul, abs_of_pos hr0,
        mul_lt_iff_lt_one_right hr0]
    by_cases hx : x ∈ unitBall2
    · rw [Set.indicator_of_mem hx]
      simp [G, Set.indicator_of_mem (hmem.mpr hx), inv_smul_smul₀ hr0.ne']
    · rw [Set.indicator_of_notMem hx]
      simp [G, Set.indicator_of_notMem (mt hmem.mp hx)]
  have h2 : (∫ w : R4, G w) =
      ∫ u : R4, if ‖y + u‖ < r then (mollifierEps ε u : ℂ) * h (r⁻¹ • (y + u)) else 0 := by
    rw [← integral_add_right_eq_self G y]
    refine congrArg (integral volume) (funext fun u => ?_)
    by_cases hu : ‖y + u‖ < r
    · have hm : u + y ∈ Metric.ball (0 : R4) r := by
        simpa [Metric.mem_ball, dist_zero_right, add_comm] using hu
      simp [G, hu, add_comm u y]
    · have hm : u + y ∉ Metric.ball (0 : R4) r := by
        simpa [Metric.mem_ball, dist_zero_right, add_comm] using hu
      simp [G, Set.indicator_of_notMem hm, hu]
  let H : R4 → ℂ := fun z =>
    if ‖y + ε • z‖ < r then (mollifier z : ℂ) * h (r⁻¹ • (y + ε • z)) else 0
  have h3 : (∫ u : R4, if ‖y + u‖ < r then (mollifierEps ε u : ℂ) * h (r⁻¹ • (y + u)) else 0) =
      ∫ z : R4, H z := by
    have hsc := integral_comp_pos_smul_R4 (inv_pos.mpr hε0) H
    simp only [inv_inv] at hsc
    have hpull : (∫ u : R4,
        if ‖y + u‖ < r then (mollifierEps ε u : ℂ) * h (r⁻¹ • (y + u)) else 0) =
        ((ε⁻¹ ^ 4 : ℝ) : ℂ) * ∫ u : R4, H (ε⁻¹ • u) := by
      rw [← integral_const_mul]
      refine congrArg (integral volume) (funext fun u => ?_)
      simp only [H, smul_inv_smul₀ hε0.ne', mollifierEps]
      split_ifs
      · push_cast; ring
      · simp
    rw [hpull, hsc, Complex.real_smul, ← mul_assoc]
    have hcancel : ((ε⁻¹ ^ 4 : ℝ) : ℂ) * ((ε ^ 4 : ℝ) : ℂ) = 1 := by
      have : ε⁻¹ ^ 4 * ε ^ 4 = 1 := by field_simp
      exact_mod_cast this
    rw [hcancel, one_mul]
  rw [h1, integral_comp_pos_smul_R4 hr0 G, Complex.real_smul, h2, h3]

private lemma dual_mollifier_bound {h : R4 → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ unitBall2, ‖h x‖ ≤ M) {r ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε) (y : R4) :
    ‖∫ x in unitBall2, (mollifierEps ε (r • x - y) : ℂ) * h x‖ ≤ r⁻¹ ^ 4 * M := by
  rw [dual_mollifier_rewrite hr0 hε0 y, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (pow_pos (inv_pos.mpr hr0) 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ z : R4, if ‖y + ε • z‖ < r then (mollifier z : ℂ) * h (r⁻¹ • (y + ε • z)) else 0‖
      ≤ ∫ z : R4, M * mollifier z := by
        refine norm_integral_le_of_norm_le (integrable_mollifier.const_mul M)
          (Filter.Eventually.of_forall fun z => ?_)
        split_ifs with hz
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mollifier_nonneg z),
            mul_comm M]
          have hmem : r⁻¹ • (y + ε • z) ∈ unitBall2 := by
            rw [unitBall2, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr0), inv_mul_lt_iff₀ hr0, mul_one]
            exact hz
          exact mul_le_mul_of_nonneg_left (hM _ hmem) (mollifier_nonneg z)
        · rw [norm_zero]; exact mul_nonneg hM0 (mollifier_nonneg z)
    _ = M := by rw [integral_const_mul, integral_mollifier, mul_one]

private lemma dual_mollifier_tendsto {g : H00 2 unitBall2} {h : R4 → ℂ} (hh : Continuous h)
    {r : ℝ} (hr0 : 0 < r) {εs : ℕ → ℝ} (hε0 : ∀ N, 0 < εs N)
    (hε_lim : Tendsto εs atTop (𝓝 0)) :
    Tendsto (fun N =>
      ∫ y in unitBall2, conj (g y) *
        (∫ x in unitBall2, (mollifierEps (εs N) (r • x - y) : ℂ) * h x))
      atTop (𝓝 (((r⁻¹ ^ 4 : ℝ) : ℂ) *
        ∫ y in unitBall2, conj (g y) *
          (if ‖y‖ < r then h (r⁻¹ • y) else 0))) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn hh.continuousOn
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ x ∈ unitBall2, ‖h x‖ ≤ M := fun x hx =>
    (hM₀ x (Metric.ball_subset_closedBall hx)).trans (le_max_left M₀ 0)
  have hg_int : Integrable g (volume.restrict unitBall2) := integrable_H00 g
  let K : ℕ → R4 → ℂ := fun N y =>
    ∫ x in unitBall2, (mollifierEps (εs N) (r • x - y) : ℂ) * h x
  have hK_cont : ∀ N, Continuous (K N) := by
    intro N
    have := isFiniteMeasure_unitBall2
    obtain ⟨B₀, hB₀⟩ := (contDiff_mollifierEps (εs N)).continuous.bounded_above_of_compact_support
      (by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : R4) (εs N)) fun z hz => ?_
        simp only [Function.mem_support, ne_eq, mollifierEps] at hz
        have hlt : ‖(εs N)⁻¹ • z‖ < 1 := by
          by_contra hge
          exact hz (by rw [mollifier_zero_of_one_le_norm (not_lt.mp hge), mul_zero])
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hε0 N)),
          inv_mul_lt_iff₀ (hε0 N), mul_one] at hlt
        rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le)
    let B : ℝ := max B₀ 0
    have hφe_cont : Continuous (fun z : R4 => (mollifierEps (εs N) z : ℂ)) :=
      Complex.continuous_ofReal.comp (contDiff_mollifierEps (εs N)).continuous
    refine MeasureTheory.continuous_of_dominated
      (fun y => ((hφe_cont.comp ((continuous_id.const_smul r).sub continuous_const)).mul
        hh).aestronglyMeasurable)
      (fun y => ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
      (integrable_const (B * M))
      (ae_restrict_of_forall_mem measurableSet_ball fun x _ =>
        (hφe_cont.comp (continuous_const.sub continuous_id)).mul continuous_const)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mollifierEps_nonneg (εs N) _)]
    have hBle : mollifierEps (εs N) (r • x - y) ≤ B := by
      have hb := (hB₀ (r • x - y)).trans (le_max_left B₀ 0)
      rwa [Real.norm_eq_abs, abs_of_nonneg (mollifierEps_nonneg (εs N) _)] at hb
    exact mul_le_mul hBle (hM x hx) (norm_nonneg _) (le_max_right B₀ 0)
  have hK_pt : ∀ y : R4, ‖y‖ ≠ r →
      Tendsto (fun N => K N y) atTop
        (𝓝 (((r⁻¹ ^ 4 : ℝ) : ℂ) * (if ‖y‖ < r then h (r⁻¹ • y) else 0))) := by
    intro y hyr
    simp_rw [K, dual_mollifier_rewrite hr0 (hε0 _) y]
    refine Tendsto.const_mul _ ?_
    rcases lt_or_gt_of_ne hyr with hlt | hgt
    · rw [if_pos hlt]
      have hlim_eq : h (r⁻¹ • y) = ∫ z : R4, (mollifier z : ℂ) * h (r⁻¹ • y) := by
        have hmi : (∫ z : R4, (mollifier z : ℂ)) = ((∫ z : R4, mollifier z : ℝ) : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm integrable_mollifier
        rw [integral_mul_const, hmi, integral_mollifier, Complex.ofReal_one, one_mul]
      rw [hlim_eq]
      refine tendsto_integral_of_dominated_convergence (fun z => M * mollifier z)
        (fun N => ?_) (integrable_mollifier.const_mul M)
        (fun N => Filter.Eventually.of_forall fun z => ?_)
        (Filter.Eventually.of_forall fun z => ?_)
      · have hm : MeasurableSet {z : R4 | ‖y + εs N • z‖ < r} :=
          (isOpen_lt (continuous_norm.comp (continuous_const.add
            (continuous_id.const_smul (εs N)))) continuous_const).measurableSet
        have hc : Continuous (fun z : R4 =>
            (mollifier z : ℂ) * h (r⁻¹ • (y + εs N • z))) :=
          (Complex.continuous_ofReal.comp contDiff_mollifier.continuous).mul
            (hh.comp ((continuous_const.add (continuous_id.const_smul (εs N))).const_smul r⁻¹))
        exact (hc.aestronglyMeasurable.indicator hm).congr (Filter.Eventually.of_forall fun z => by
          by_cases hz : ‖y + εs N • z‖ < r <;> simp [Set.indicator, hz])
      · split_ifs with hz
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mollifier_nonneg z),
            mul_comm M]
          have hmem : r⁻¹ • (y + εs N • z) ∈ unitBall2 := by
            rw [unitBall2, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr0), inv_mul_lt_iff₀ hr0, mul_one]
            exact hz
          exact mul_le_mul_of_nonneg_left (hM _ hmem) (mollifier_nonneg z)
        · rw [norm_zero]; exact mul_nonneg hM0 (mollifier_nonneg z)
      · by_cases hz1 : 1 ≤ ‖z‖
        · simp [mollifier_zero_of_one_le_norm hz1]
        · push Not at hz1
          have hev_lt : ∀ᶠ N in atTop, ‖y + εs N • z‖ < r := by
            filter_upwards [(tendsto_order.mp hε_lim).2 (r - ‖y‖) (sub_pos.mpr hlt)] with N hN
            calc ‖y + εs N • z‖ ≤ ‖y‖ + ‖εs N • z‖ := norm_add_le _ _
              _ = ‖y‖ + εs N * ‖z‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hε0 N)]
              _ ≤ ‖y‖ + εs N * 1 :=
                  add_le_add_right (mul_le_mul_of_nonneg_left hz1.le (hε0 N).le) _
              _ < r := by linarith
          have harg : Tendsto (fun N => r⁻¹ • (y + εs N • z)) atTop (𝓝 (r⁻¹ • y)) := by
            have ht := ((hε_lim.smul_const z).const_add y).const_smul r⁻¹
            simpa using ht
          exact (((hh.continuousAt.tendsto.comp harg).const_mul (mollifier z : ℂ))).congr'
            (by filter_upwards [hev_lt] with N hN; rw [if_pos hN]; rfl)
    · rw [if_neg (not_lt.mpr hgt.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.mp hε_lim).2 (‖y‖ - r) (sub_pos.mpr hgt)] with N hN
      symm
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz1 : 1 ≤ ‖z‖
      · simp [mollifier_zero_of_one_le_norm hz1]
      · push Not at hz1
        have hnot : ¬ ‖y + εs N • z‖ < r := by
          apply not_lt.mpr
          have htri : ‖y‖ ≤ ‖y + εs N • z‖ + ‖εs N • z‖ := by
            calc ‖y‖ = ‖(y + εs N • z) - εs N • z‖ := by congr 1; abel
              _ ≤ ‖y + εs N • z‖ + ‖εs N • z‖ := norm_sub_le _ _
          have hsz : ‖εs N • z‖ < ‖y‖ - r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hε0 N)]
            calc εs N * ‖z‖ ≤ εs N * 1 := mul_le_mul_of_nonneg_left hz1.le (hε0 N).le
              _ < ‖y‖ - r := by linarith
          linarith
        dsimp only; rw [if_neg hnot]; rfl
  have hsphere_null : ∀ᵐ y ∂(volume.restrict unitBall2), ‖y‖ ≠ r := by
    have h0 : volume (Metric.sphere (0 : R4) r) = 0 := volume.addHaar_sphere (0 : R4) r
    have hmb : MeasurableSet unitBall2 := measurableSet_ball
    have hres : volume.restrict unitBall2 (Metric.sphere (0 : R4) r) = 0 := by
      rw [Measure.restrict_apply' hmb]
      exact measure_mono_null Set.inter_subset_left h0
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hres
    simpa [Metric.mem_sphere, dist_zero_right] using hy
  have hrhs_pull : ((r⁻¹ ^ 4 : ℝ) : ℂ) *
      (∫ y in unitBall2, conj (g y) * (if ‖y‖ < r then h (r⁻¹ • y) else 0)) =
      ∫ y in unitBall2, conj (g y) *
        (((r⁻¹ ^ 4 : ℝ) : ℂ) * (if ‖y‖ < r then h (r⁻¹ • y) else 0)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [hrhs_pull]
  refine tendsto_integral_of_dominated_convergence (fun y => (r⁻¹ ^ 4 * M) * ‖g y‖)
    (fun N => (continuous_conj.comp_aestronglyMeasurable hg_int.aestronglyMeasurable).mul
      (hK_cont N).aestronglyMeasurable)
    (hg_int.norm.const_mul (r⁻¹ ^ 4 * M))
    (fun N => Filter.Eventually.of_forall fun y => ?_)
    (by filter_upwards [hsphere_null] with y hy; exact (hK_pt y hy).const_mul (conj (g y)))
  rw [norm_mul, RCLike.norm_conj, mul_comm (r⁻¹ ^ 4 * M)]
  exact mul_le_mul_of_nonneg_left (dual_mollifier_bound hM0 hM hr0 (hε0 N) y) (norm_nonneg _)

private lemma fubini_mollifier {g : H00 2 unitBall2} {h : R4 → ℂ} (hh : Continuous h)
    {r ε : ℝ} (hε0 : 0 < ε) :
    (∫ x in unitBall2, conj (∫ y in unitBall2, g y * (mollifierEps ε (r • x - y) : ℂ)) * h x) =
      ∫ y in unitBall2, conj (g y) *
        (∫ x in unitBall2, (mollifierEps ε (r • x - y) : ℂ) * h x) := by
  have := isFiniteMeasure_unitBall2
  let μ := volume.restrict unitBall2
  have hg_int : Integrable g μ := integrable_H00 g
  obtain ⟨Mh₀, hMh₀⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
    hh.continuousOn
  let Mh : ℝ := max Mh₀ 0
  obtain ⟨Mφ₀, hMφ₀⟩ := (contDiff_mollifierEps ε).continuous.bounded_above_of_compact_support (by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R4) ε)
      fun z hz => ?_
    simp only [Function.mem_support, ne_eq, mollifierEps] at hz
    have hlt : ‖ε⁻¹ • z‖ < 1 := by
      by_contra hge
      exact hz (by rw [mollifier_zero_of_one_le_norm (not_lt.mp hge), mul_zero])
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0), inv_mul_lt_iff₀ hε0,
      mul_one] at hlt
    rw [Metric.mem_closedBall, dist_zero_right]; exact hlt.le)
  let Mφ : ℝ := max Mφ₀ 0
  let P : R4 × R4 → ℂ := fun p =>
    conj (g p.2) * ((mollifierEps ε (r • p.1 - p.2) : ℂ) * h p.1)
  have hP_int : Integrable P (μ.prod μ) := by
    have hdom : Integrable (fun p : R4 × R4 => (Mφ * Mh) * ‖g p.2‖) (μ.prod μ) := by
      simpa [mul_comm] using (integrable_const (Mφ * Mh) (μ := μ)).mul_prod hg_int.norm
    have hP_meas : AEStronglyMeasurable P (μ.prod μ) := by
      have h1 : AEStronglyMeasurable (fun p : R4 × R4 => conj (g p.2)) (μ.prod μ) :=
        (continuous_conj.comp_aestronglyMeasurable hg_int.aestronglyMeasurable).comp_snd
      have h2 : Continuous (fun p : R4 × R4 => (mollifierEps ε (r • p.1 - p.2) : ℂ) * h p.1) :=
        ((Complex.continuous_ofReal.comp (contDiff_mollifierEps ε).continuous).comp
          ((continuous_fst.const_smul r).sub continuous_snd)).mul
          (hh.comp continuous_fst)
      exact h1.mul h2.aestronglyMeasurable
    refine Integrable.mono' hdom hP_meas ?_
    have hae : ∀ᵐ p : R4 × R4 ∂(μ.prod μ), p.1 ∈ unitBall2 :=
      Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (measurableSet_ball : MeasurableSet unitBall2))
    filter_upwards [hae] with p hp1
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mollifierEps_nonneg ε _), mul_comm (Mφ * Mh)]
    have hφle : mollifierEps ε (r • p.1 - p.2) ≤ Mφ := by
      have hb := (hMφ₀ (r • p.1 - p.2)).trans (le_max_left Mφ₀ 0)
      rwa [Real.norm_eq_abs, abs_of_nonneg (mollifierEps_nonneg ε _)] at hb
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hφle
        ((hMh₀ p.1 (Metric.ball_subset_closedBall hp1)).trans (le_max_left Mh₀ 0))
        (norm_nonneg _) (le_max_right Mφ₀ 0)) (norm_nonneg _)
  have hswap := MeasureTheory.integral_integral_swap (f := fun x y => P (x, y)) hP_int
  have hL : (∫ x, (∫ y, P (x, y) ∂μ) ∂μ) =
      ∫ x in unitBall2,
        conj (∫ y in unitBall2, g y * (mollifierEps ε (r • x - y) : ℂ)) * h x := by
    refine congrArg (integral μ) (funext fun x => ?_)
    rw [← integral_conj, ← integral_mul_const]
    refine congrArg (integral μ) (funext fun y => ?_)
    simp [P, map_mul, mul_assoc]
  have hR : (∫ y, (∫ x, P (x, y) ∂μ) ∂μ) =
      ∫ y in unitBall2, conj (g y) *
        (∫ x in unitBall2, (mollifierEps ε (r • x - y) : ℂ) * h x) := by
    refine congrArg (integral μ) (funext fun y => ?_)
    simp only [P, integral_const_mul]; rfl
  rw [← hL, hswap, hR]

/-- Exact Hilbert-space adjoint identity `dbar_0* (eigFormL2 m lam) = lam • potFnL2 m lam` on
`unitBall2` whenever `B_m(lam) = 0`. -/
private theorem hasDBar0Adj_eigForm (m : ℕ) (lam : ℝ) (hbc : besselBC m lam = 0) :
    HasDBar0Adj 2 unitBall2 (eigFormL2 m lam) ((lam : ℂ) • potFnL2 m lam) := by
  intro f v hfv
  have : IsFiniteMeasure (volume.restrict unitBall2) := isFiniteMeasure_unitBall2
  let vComp : Fin 2 → H00 2 unitBall2 := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℂ) j).compLp v)
  have hvComp_ae : ∀ j : Fin 2, ∀ᵐ y ∂(volume.restrict unitBall2), vComp j y = v y j :=
    fun j => ContinuousLinearMap.coeFn_compLp _ v
  have hdil : ∀ r : ℝ, 0 < r → r < 1 →
      (r : ℂ) * ((∫ y in unitBall2, conj (v y 0) *
          (if ‖y‖ < r then eigComp0 m lam (r⁻¹ • y) else 0)) +
        (∫ y in unitBall2, conj (v y 1) *
          (if ‖y‖ < r then eigComp1 m lam (r⁻¹ • y) else 0))) =
      ∫ y in unitBall2, conj (f y) *
        (if ‖y‖ < r then (lam : ℂ) * potFn m lam (r⁻¹ • y) else 0) := by
    intro r hr0 hr1
    let εs : ℕ → ℝ := fun N => (1 - r) / ((N : ℝ) + 4)
    have hε0 : ∀ N, 0 < εs N := fun N => div_pos (sub_pos.mpr hr1) (by positivity)
    have hrε : ∀ N, r + εs N < 1 := fun N => by
      have : εs N < 1 - r := by
        dsimp [εs]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [sub_pos.mpr hr1, Nat.cast_nonneg (α := ℝ) N]
      linarith
    have hε_lim : Tendsto εs atTop (𝓝 0) := by
      simpa [εs, div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_natCast_atTop_atTop)).const_mul
          (1 - r)
    have hN_eq : ∀ N : ℕ,
        (r : ℂ) * ((∫ y in unitBall2, conj (vComp 0 y) *
            (∫ x in unitBall2, (mollifierEps (εs N) (r • x - y) : ℂ) * eigComp0 m lam x)) +
          (∫ y in unitBall2, conj (vComp 1 y) *
            (∫ x in unitBall2, (mollifierEps (εs N) (r • x - y) : ℂ) * eigComp1 m lam x))) =
        ∫ y in unitBall2, conj (f y) *
          (∫ x in unitBall2, (mollifierEps (εs N) (r • x - y) : ℂ) *
            ((lam : ℂ) * potFn m lam x)) := by
      intro N
      obtain ⟨hFc1, hFdbar⟩ := mollified_c1_and_dbar hfv hr0 (hε0 N) (hrε N)
      let F : R4 → ℂ := fun x => ∫ y in unitBall2, f y * (mollifierEps (εs N) (r • x - y) : ℂ)
      have hibp := smooth_ibp_eigForm m lam hbc hFc1
      have hcw : ∀ j : Fin 2, Continuous (wirtingerZBar 2 F j) := fun j => by
        unfold wirtingerZBar
        have hfd := hFc1.continuous_fderiv one_ne_zero
        exact continuous_const.mul
          (((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp hfd).add
            (continuous_const.mul ((ContinuousLinearMap.apply ℝ ℂ (eBasis _)).continuous.comp hfd)))
      have hi0 : Integrable (fun x => conj (wirtingerZBar 2 F 0 x) * eigComp0 m lam x)
          (volume.restrict unitBall2) :=
        (memLp_unitBall2_of_continuous
          ((continuous_conj.comp (hcw 0)).mul (contDiff_eigComp0 m lam).continuous)).integrable
          one_le_two
      have hi1 : Integrable (fun x => conj (wirtingerZBar 2 F 1 x) * eigComp1 m lam x)
          (volume.restrict unitBall2) :=
        (memLp_unitBall2_of_continuous
          ((continuous_conj.comp (hcw 1)).mul (contDiff_eigComp1 m lam).continuous)).integrable
          one_le_two
      rw [integral_add hi0 hi1] at hibp
      have hj_eq : ∀ (j : Fin 2) (u : R4 → ℂ) (hu : Continuous u),
          (∫ x in unitBall2, conj (wirtingerZBar 2 F j x) * u x) =
            (r : ℂ) * ∫ y in unitBall2, conj (vComp j y) *
              (∫ x in unitBall2, (mollifierEps (εs N) (r • x - y) : ℂ) * u x) := by
        intro j u hu
        have hcongr : (∫ x in unitBall2, conj (wirtingerZBar 2 F j x) * u x) =
            (r : ℂ) * ∫ x in unitBall2,
              conj (∫ y in unitBall2, vComp j y * (mollifierEps (εs N) (r • x - y) : ℂ)) * u x := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
          have hvj : (∫ y in unitBall2, vComp j y * (mollifierEps (εs N) (r • x - y) : ℂ)) =
              ∫ y in unitBall2, v y j * (mollifierEps (εs N) (r • x - y) : ℂ) := by
            refine integral_congr_ae ?_
            filter_upwards [hvComp_ae j] with y hy
            rw [hy]
          dsimp only
          rw [hFdbar x hx j, ← hvj, map_mul, Complex.conj_ofReal, mul_assoc]
        rw [hcongr, fubini_mollifier hu (hε0 N)]
      rw [hj_eq 0 _ (contDiff_eigComp0 m lam).continuous,
        hj_eq 1 _ (contDiff_eigComp1 m lam).continuous, ← mul_add,
        fubini_mollifier (h := fun x => (lam : ℂ) * potFn m lam x)
          (continuous_const.mul (contDiff_potFn m lam).continuous) (hε0 N)] at hibp
      exact hibp
    have ht0 := dual_mollifier_tendsto (g := vComp 0) (contDiff_eigComp0 m lam).continuous
      hr0 hε0 hε_lim
    have ht1 := dual_mollifier_tendsto (g := vComp 1) (contDiff_eigComp1 m lam).continuous
      hr0 hε0 hε_lim
    have htf := dual_mollifier_tendsto (g := f) (h := fun x => (lam : ℂ) * potFn m lam x)
      (continuous_const.mul (contDiff_potFn m lam).continuous) hr0 hε0 hε_lim
    have hlimL := (ht0.add ht1).const_mul (r : ℂ)
    have heq := tendsto_nhds_unique (hlimL.congr fun N => hN_eq N) htf
    have hr4_ne : ((r⁻¹ ^ 4 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 (inv_ne_zero hr0.ne'))
    have hcancel : (r : ℂ) * ((∫ y in unitBall2, conj (vComp 0 y) *
          (if ‖y‖ < r then eigComp0 m lam (r⁻¹ • y) else 0)) +
        (∫ y in unitBall2, conj (vComp 1 y) *
          (if ‖y‖ < r then eigComp1 m lam (r⁻¹ • y) else 0))) =
        ∫ y in unitBall2, conj (f y) *
          (if ‖y‖ < r then (lam : ℂ) * potFn m lam (r⁻¹ • y) else 0) := by
      apply mul_left_cancel₀ hr4_ne
      linear_combination heq
    have hc0 : (∫ y in unitBall2, conj (vComp 0 y) *
        (if ‖y‖ < r then eigComp0 m lam (r⁻¹ • y) else 0)) =
        ∫ y in unitBall2, conj (v y 0) *
          (if ‖y‖ < r then eigComp0 m lam (r⁻¹ • y) else 0) :=
      integral_congr_ae (by filter_upwards [hvComp_ae 0] with y hy; rw [hy])
    have hc1 : (∫ y in unitBall2, conj (vComp 1 y) *
        (if ‖y‖ < r then eigComp1 m lam (r⁻¹ • y) else 0)) =
        ∫ y in unitBall2, conj (v y 1) *
          (if ‖y‖ < r then eigComp1 m lam (r⁻¹ • y) else 0) :=
      integral_congr_ae (by filter_upwards [hvComp_ae 1] with y hy; rw [hy])
    rwa [hc0, hc1] at hcancel
  let rs : ℕ → ℝ := fun N => 1 - 1 / ((N : ℝ) + 3)
  have hrs0 : ∀ N, 0 < rs N := fun N => by
    have : 1 / ((N : ℝ) + 3) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
    dsimp [rs]; linarith
  have hrs1 : ∀ N, rs N < 1 := fun N => by
    dsimp [rs]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 3) by positivity]
  have hrs_lim : Tendsto rs atTop (𝓝 1) := by
    have h0 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 3)) atTop (𝓝 0) := by
      have hc : Tendsto (fun N : ℕ => ((N : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [one_div] using hc
    simpa [rs] using tendsto_const_nhds.sub h0
  have hrad_lim : ∀ (g : R4 → ℂ) (hg : Integrable g (volume.restrict unitBall2))
      (h : R4 → ℂ) (hh : Continuous h),
      Tendsto (fun N => ∫ y in unitBall2, conj (g y) *
        (if ‖y‖ < rs N then h ((rs N)⁻¹ • y) else 0))
        atTop (𝓝 (∫ y in unitBall2, conj (g y) * h y)) := by
    intro g hg h hh
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
      hh.continuousOn
    let M : ℝ := max M₀ 0
    refine tendsto_integral_of_dominated_convergence (fun y => M * ‖g y‖)
      (fun N => (continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
        (by
          have hm : MeasurableSet {y : R4 | ‖y‖ < rs N} :=
            (isOpen_lt continuous_norm continuous_const).measurableSet
          have hc : Continuous (fun y : R4 => h ((rs N)⁻¹ • y)) :=
            hh.comp (continuous_id.const_smul (rs N)⁻¹)
          exact (hc.aestronglyMeasurable.indicator hm).congr
            (Filter.Eventually.of_forall fun y => by
              by_cases hy : ‖y‖ < rs N <;> simp [Set.indicator, hy])))
      (hg.norm.const_mul M)
      (fun N => Filter.Eventually.of_forall fun y => ?_)
      (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
    · rw [norm_mul, RCLike.norm_conj, mul_comm M]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      split_ifs with hlt
      · have hmem : (rs N)⁻¹ • y ∈ Metric.closedBall (0 : R4) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (hrs0 N))]
          exact (inv_mul_le_one₀ (hrs0 N)).mpr hlt.le
        exact (hM₀ _ hmem).trans (le_max_left M₀ 0)
      · rw [norm_zero]; exact le_max_right M₀ 0
    · have hy1 : ‖y‖ < 1 := by simpa [unitBall2, Metric.mem_ball, dist_zero_right] using hy
      have hev : ∀ᶠ N in atTop, ‖y‖ < rs N := (tendsto_order.mp hrs_lim).1 ‖y‖ hy1
      have harg : Tendsto (fun N => (rs N)⁻¹ • y) atTop (𝓝 y) := by
        have ht := (hrs_lim.inv₀ one_ne_zero).smul_const y
        simpa using ht
      exact ((hh.continuousAt.tendsto.comp harg).const_mul (conj (g y))).congr'
        (by filter_upwards [hev] with N hN; rw [if_pos hN]; rfl)
  have hrc_lim : Tendsto (fun N => (rs N : ℂ)) atTop (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto 1).comp hrs_lim
  have hL_tend := hrc_lim.mul
    ((hrad_lim _ (integrable_H01_comp v 0) _ (contDiff_eigComp0 m lam).continuous).add
      (hrad_lim _ (integrable_H01_comp v 1) _ (contDiff_eigComp1 m lam).continuous))
  have hR_tend := hrad_lim _ (integrable_H00 f) (fun x => (lam : ℂ) * potFn m lam x)
    (continuous_const.mul (contDiff_potFn m lam).continuous)
  have hfin := tendsto_nhds_unique (hL_tend.congr fun N => hdil (rs N) (hrs0 N) (hrs1 N)) hR_tend
  rw [one_mul] at hfin
  have hinnerL : inner ℂ v (eigFormL2 m lam) =
      (∫ y in unitBall2, conj (v y 0) * eigComp0 m lam y) +
        (∫ y in unitBall2, conj (v y 1) * eigComp1 m lam y) := by
    have hi0 : Integrable (fun y => conj (v y 0) * eigComp0 m lam y)
        (volume.restrict unitBall2) := by
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
        (contDiff_eigComp0 m lam).continuous.continuousOn
      refine Integrable.mono' ((integrable_H01_comp v 0).norm.const_mul (max C 0))
        ((continuous_conj.comp_aestronglyMeasurable
          (integrable_H01_comp v 0).aestronglyMeasurable).mul
          (contDiff_eigComp0 m lam).continuous.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
      rw [norm_mul, RCLike.norm_conj, mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left
        ((hC y (Metric.ball_subset_closedBall hy)).trans (le_max_left C 0)) (norm_nonneg _)
    have hi1 : Integrable (fun y => conj (v y 1) * eigComp1 m lam y)
        (volume.restrict unitBall2) := by
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
        (contDiff_eigComp1 m lam).continuous.continuousOn
      refine Integrable.mono' ((integrable_H01_comp v 1).norm.const_mul (max C 0))
        ((continuous_conj.comp_aestronglyMeasurable
          (integrable_H01_comp v 1).aestronglyMeasurable).mul
          (contDiff_eigComp1 m lam).continuous.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_)
      rw [norm_mul, RCLike.norm_conj, mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left
        ((hC y (Metric.ball_subset_closedBall hy)).trans (le_max_left C 0)) (norm_nonneg _)
    rw [L2.inner_def, ← integral_add hi0 hi1]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toH01 (continuous_eigForm m lam)] with y hy
    simp [eigFormL2, hy, PiLp.inner_apply, Fin.sum_univ_two, eigForm_apply, eigComp, mul_comm]
  have hinnerR : inner ℂ f ((lam : ℂ) • potFnL2 m lam) =
      ∫ y in unitBall2, conj (f y) * ((lam : ℂ) * potFn m lam y) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (lam : ℂ) (potFnL2 m lam),
      coeFn_toH00 (contDiff_potFn m lam).continuous] with y hy1 hy2
    dsimp only [RCLike.inner_apply]
    rw [hy1, Pi.smul_apply, smul_eq_mul]
    unfold potFnL2; rw [hy2]; ring
  rw [hinnerL, hinnerR, hfin]

/-- Eigenform relation `L (eigFormL2 m lam) = lam • eigFormL2 m lam` when `B_m(lam) = 0`. -/
private theorem hasDBarNeumannLap_eigForm (m : ℕ) (lam : ℝ) (hbc : besselBC m lam = 0) :
    HasDBarNeumannLap 2 unitBall2 (eigFormL2 m lam) ((lam : ℂ) • eigFormL2 m lam) :=
  ⟨(lam : ℂ) • potFnL2 m lam, (lam : ℂ) • eigFormL2 m lam, 0, 0,
    hasDBar0Adj_eigForm m lam hbc,
    hasDBar0_smul (hasDBar0_potFn m lam),
    hasDBar1_eigForm m lam,
    hasDBar1Adj_zero,
    (add_zero _).symm⟩

/-- Universal symmetry `<L u_1, u_2> = <u_1, L u_2>` of the dbar-Neumann Laplacian. -/
private lemma dbarNeumannLap_symm {u₁ y₁ u₂ y₂ : H01 2 unitBall2}
    (h1 : HasDBarNeumannLap 2 unitBall2 u₁ y₁) (h2 : HasDBarNeumannLap 2 unitBall2 u₂ y₂) :
    inner ℂ y₁ u₂ = inner ℂ u₁ y₂ := by
  rcases h1 with ⟨g₁, y₁₀, w₁, y₁₁, ha1, hb1, hc1, hd1, rfl⟩
  rcases h2 with ⟨g₂, y₂₀, w₂, y₂₁, ha2, hb2, hc2, hd2, rfl⟩
  have hA : inner ℂ y₁₀ u₂ = inner ℂ u₁ y₂₀ := by
    calc inner ℂ y₁₀ u₂ = inner ℂ g₁ g₂ := ha2 g₁ y₁₀ hb1
      _ = conj (inner ℂ g₂ g₁) := (inner_conj_symm g₁ g₂).symm
      _ = conj (inner ℂ y₂₀ u₁) := by rw [ha1 g₂ y₂₀ hb2]
      _ = inner ℂ u₁ y₂₀ := inner_conj_symm u₁ y₂₀
  have hB : inner ℂ y₁₁ u₂ = inner ℂ u₁ y₂₁ := by
    calc inner ℂ y₁₁ u₂ = conj (inner ℂ u₂ y₁₁) := (inner_conj_symm y₁₁ u₂).symm
      _ = conj (inner ℂ w₂ w₁) := by rw [hd1 u₂ w₂ hc2]
      _ = inner ℂ w₁ w₂ := inner_conj_symm w₁ w₂
      _ = inner ℂ u₁ y₂₁ := hd2 u₁ w₁ hc1
  rw [inner_add_left, inner_add_right, hA, hB]

/-! ## Section 5: Tangential Reeb first-order operator `X` and perturbed eigenrelations -/

/-- Smooth tangential Reeb first-order operator
`X = i ((x_0 d_1 - x_1 d_0) + (x_2 d_3 - x_3 d_2)) - 2` acting diagonally on `(0, 1)`-forms. -/
private noncomputable def reebFirstCoeff (j k : Fin 2) (α : Fin 4) (x : R4) : ℂ :=
  if j = k then
    match α with
    | ⟨0, _⟩ => -I * (x 1 : ℂ)
    | ⟨1, _⟩ => I * (x 0 : ℂ)
    | ⟨2, _⟩ => -I * (x 3 : ℂ)
    | ⟨3, _⟩ => I * (x 2 : ℂ)
  else 0

private noncomputable def reebOp : FirstOrderDiffOp01 2 where
  firstCoeff := reebFirstCoeff
  zeroCoeff j k _ := if j = k then (-2 : ℂ) else 0
  smooth_first j k α := by
    by_cases hjk : j = k
    · fin_cases α <;>
        (unfold reebFirstCoeff; simp only [hjk, ↓reduceIte];
          exact contDiff_const.mul (contDiff_coordC _))
    · unfold reebFirstCoeff; simp only [hjk, ↓reduceIte]; exact contDiff_const
  smooth_zero j k := contDiff_const

/-- Scalar Reeb derivation `T f = i ((x_0 d_1 f - x_1 d_0 f) + (x_2 d_3 f - x_3 d_2 f))`. -/
private noncomputable def reebDeriv (f : R4 → ℂ) (x : R4) : ℂ :=
  I * ((x 0 : ℂ) * realPartial 2 f 1 x - (x 1 : ℂ) * realPartial 2 f 0 x +
    (x 2 : ℂ) * realPartial 2 f 3 x - (x 3 : ℂ) * realPartial 2 f 2 x)

private lemma reebOp_sum_eq (f : Fin 2 → Fin 4 → ℂ) (v : Fin 2 → ℂ) (j : Fin 2) (x : R4) :
    (∑ k : Fin 2, ∑ α : Fin 4, reebOp.firstCoeff j k α x * f k α) +
      (∑ k : Fin 2, reebOp.zeroCoeff j k x * v k) =
    I * ((x 0 : ℂ) * f j 1 - (x 1 : ℂ) * f j 0 + (x 2 : ℂ) * f j 3 - (x 3 : ℂ) * f j 2) +
      (-2 : ℂ) * v j := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases j <;>
    · simp only [reebOp, reebFirstCoeff, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        one_ne_zero, zero_ne_one, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
      rw [Fin.sum_univ_four]
      change (-I * (x 1 : ℂ)) * f _ 0 + (I * (x 0 : ℂ)) * f _ 1 +
          (-I * (x 3 : ℂ)) * f _ 2 + (I * (x 2 : ℂ)) * f _ 3 + (-2 : ℂ) * v _ = _
      ring

private lemma reebDeriv_add {f g : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    reebDeriv (fun y => f y + g y) x = reebDeriv f x + reebDeriv g x := by
  simp only [reebDeriv, realPartial_add hf hg]; ring

private lemma reebDeriv_mul {f g : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    reebDeriv (fun y => f y * g y) x = reebDeriv f x * g x + f x * reebDeriv g x := by
  simp only [reebDeriv, realPartial_mul hf hg]; ring

private lemma reebDeriv_pow {f : R4 → ℂ} {x : R4}
    (hf : DifferentiableAt ℝ f x) (m : ℕ) :
    reebDeriv (fun y => f y ^ m) x = (m : ℂ) * f x ^ (m - 1) * reebDeriv f x := by
  simp only [reebDeriv, realPartial_pow hf m]; ring

private lemma reebDeriv_comp_normSqR4 {G : ℝ → ℝ} {x : R4}
    (hG : DifferentiableAt ℝ G (normSqR4 x)) :
    reebDeriv (fun y => (G (normSqR4 y) : ℂ)) x = 0 := by
  simp only [reebDeriv, realPartial_comp_normSqR4 hG]
  push_cast; ring

private lemma reebDeriv_zCoord (j : Fin 2) (x : R4) :
    reebDeriv (zCoord j) x = -zCoord j x := by
  have hcalc : ∀ α : Fin 4, realPartial 2 (zCoord j) α x =
      (if coordRe 2 j = α then 1 else 0) + I * (if coordIm 2 j = α then 1 else 0) := fun α => by
    have hd1 : DifferentiableAt ℝ (fun y : R4 => (y (coordRe 2 j) : ℂ)) x :=
      (coordC _).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun y : R4 => (y (coordIm 2 j) : ℂ)) x :=
      (coordC _).differentiableAt
    unfold zCoord
    rw [realPartial_add hd1 (show DifferentiableAt ℝ (fun y => I * _) x from hd2.const_mul I),
      realPartial_const_mul I hd2, realPartial_coordC, realPartial_coordC]
  simp only [reebDeriv, hcalc]
  fin_cases j
  · simp only [Fin.zero_eta, coordRe_zero, coordIm_zero, zCoord]
    norm_num; ring_nf; simp [I_sq, sub_eq_add_neg]
  · simp only [Fin.mk_one, coordRe_one, coordIm_one, zCoord]
    norm_num; ring_nf; simp [I_sq, sub_eq_add_neg]

private lemma reebDeriv_zBarCoord (j : Fin 2) (x : R4) :
    reebDeriv (zBarCoord j) x = zBarCoord j x := by
  have hcalc : ∀ α : Fin 4, realPartial 2 (zBarCoord j) α x =
      (if coordRe 2 j = α then 1 else 0) - I * (if coordIm 2 j = α then 1 else 0) := fun α => by
    have hd1 : DifferentiableAt ℝ (fun y : R4 => (y (coordRe 2 j) : ℂ)) x :=
      (coordC _).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun y : R4 => (y (coordIm 2 j) : ℂ)) x :=
      (coordC _).differentiableAt
    unfold zBarCoord
    rw [realPartial_sub hd1 (show DifferentiableAt ℝ (fun y => I * _) x from hd2.const_mul I),
      realPartial_const_mul I hd2, realPartial_coordC, realPartial_coordC]
  simp only [reebDeriv, hcalc]
  fin_cases j
  · simp only [Fin.zero_eta, coordRe_zero, coordIm_zero, zBarCoord]
    norm_num; ring_nf; simp [I_sq, sub_eq_add_neg]
  · simp only [Fin.mk_one, coordRe_one, coordIm_one, zBarCoord]
    norm_num; ring_nf; simp [I_sq, sub_eq_add_neg]

private lemma reebDeriv_eigComp (m : ℕ) (lam : ℝ) (j : Fin 2) (x : R4) :
    reebDeriv (eigComp m lam j) x + (-2 : ℂ) * eigComp m lam j x =
      -((m : ℂ) + 2) * eigComp m lam j x := by
  have hg : DifferentiableAt ℝ (besselG m lam) (normSqR4 x) :=
    (hasDerivAt_besselSeries m 0 lam (normSqR4 x)).differentiableAt
  have hdg : DifferentiableAt ℝ (deriv (besselG m lam)) (normSqR4 x) := by
    rw [deriv_besselG_eq]
    exact (hasDerivAt_besselSeries m 1 lam (normSqR4 x)).differentiableAt
  have hgc : DifferentiableAt ℝ (fun y : R4 => (besselG m lam (normSqR4 y) : ℂ)) x :=
    ((contDiff_ofReal_comp ((contDiff_besselG m lam).comp contDiff_normSqR4)).differentiable
      (by simp)).differentiableAt
  have hdgc : DifferentiableAt ℝ (fun y : R4 => ((deriv (besselG m lam) (normSqR4 y) : ℝ) : ℂ)) x :=
    ((contDiff_ofReal_comp ((contDiff_deriv_besselG m lam).comp contDiff_normSqR4)).differentiable
      (by simp)).differentiableAt
  have hz0 : DifferentiableAt ℝ (zCoord 0) x := diffAt_zCoord 0 x
  have hz1 : DifferentiableAt ℝ (zCoord 1) x := diffAt_zCoord 1 x
  have hzb1 : DifferentiableAt ℝ (zBarCoord 1) x := diffAt_zBarCoord 1 x
  fin_cases j
  · have hec : eigComp m lam 0 = eigComp0 m lam := rfl
    change reebDeriv (eigComp0 m lam) x + (-2 : ℂ) * eigComp0 m lam x =
      -((m : ℂ) + 2) * eigComp0 m lam x
    have hT : reebDeriv (eigComp0 m lam) x = -(m : ℂ) * eigComp0 m lam x := by
      unfold eigComp0
      rw [reebDeriv_mul
          (show DifferentiableAt ℝ (fun y => _ * _ ^ (m + 1)) x from hdgc.mul (hz0.pow (m + 1)))
          hzb1,
        reebDeriv_mul hdgc
          (show DifferentiableAt ℝ (fun y => _ ^ (m + 1)) x from hz0.pow (m + 1)),
        reebDeriv_comp_normSqR4 hdg,
        reebDeriv_pow hz0 (m + 1), reebDeriv_zCoord, reebDeriv_zBarCoord]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, zero_mul, zero_add]
      have hp : zCoord 0 x ^ (m + 1) = zCoord 0 x ^ m * zCoord 0 x := pow_succ _ _
      rw [hp]; ring
    rw [hT]; ring
  · have hec : eigComp m lam 1 = eigComp1 m lam := rfl
    change reebDeriv (eigComp1 m lam) x + (-2 : ℂ) * eigComp1 m lam x =
      -((m : ℂ) + 2) * eigComp1 m lam x
    have hT : reebDeriv (eigComp1 m lam) x = -(m : ℂ) * eigComp1 m lam x := by
      unfold eigComp1
      rw [reebDeriv_mul
          (show DifferentiableAt ℝ (fun y => _ * (_ * _) + _) x from
            (hdgc.mul (hz1.mul hzb1)).add hgc)
          (show DifferentiableAt ℝ (fun y => _ ^ m) x from hz0.pow m),
        reebDeriv_add
          (show DifferentiableAt ℝ (fun y => _ * (_ * _)) x from hdgc.mul (hz1.mul hzb1)) hgc,
        reebDeriv_mul hdgc (show DifferentiableAt ℝ (fun y => _ * _) x from hz1.mul hzb1),
        reebDeriv_mul hz1 hzb1,
        reebDeriv_comp_normSqR4 hdg, reebDeriv_comp_normSqR4 hg,
        reebDeriv_pow hz0 m, reebDeriv_zCoord, reebDeriv_zCoord, reebDeriv_zBarCoord]
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        have hp : zCoord 0 x ^ (r + 1) = zCoord 0 x ^ r * zCoord 0 x := pow_succ _ _
        rw [hp]; ring
    rw [hT]; ring

/-- Action `X (eigFormL2 m lam) = -(m + 2) • eigFormL2 m lam` on `unitBall2`. -/
private theorem hasFirstOrderAction_eigForm (m : ℕ) (lam : ℝ) :
    HasFirstOrderAction 2 unitBall2 reebOp (eigFormL2 m lam)
      (-((m : ℂ) + 2) • eigFormL2 m lam) := by
  have hpart_cont : ∀ (k : Fin 2) (α : Fin 4), Continuous (realPartial 2 (eigComp m lam k) α) :=
    fun k α => (ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
      (((contDiff_eigComp m lam k).of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv
        one_ne_zero)
  let du : Fin 2 → Fin 4 → H00 2 unitBall2 := fun k α =>
    toH00 (realPartial 2 (eigComp m lam k) α) (hpart_cont k α)
  refine ⟨du, fun k α ψ hψ => ?_, ?_⟩
  · have hL : (∫ x in unitBall2, du k α x * ψ x) =
        ∫ x in unitBall2, realPartial 2 (eigComp m lam k) α x * ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toH00 (hpart_cont k α)] with x hx
      simp [du, hx]
    have hR : (∫ x in unitBall2, eigFormL2 m lam x k * realPartial 2 ψ α x) =
        ∫ x in unitBall2, eigComp m lam k x * realPartial 2 ψ α x := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toH01 (continuous_eigForm m lam)] with x hx
      simp [eigFormL2, hx, eigForm_apply]
    rw [hL, hR]
    exact ibp_realPartial_compactSupp ((contDiff_eigComp m lam k).of_le (by simp)) hψ α
  · have hdu_ae : ∀ᵐ x ∂(volume.restrict unitBall2), ∀ (k : Fin 2) (α : Fin 4),
        du k α x = realPartial 2 (eigComp m lam k) α x := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro α
      exact coeFn_toH00 (hpart_cont k α)
    filter_upwards [hdu_ae, coeFn_toH01 (continuous_eigForm m lam),
      Lp.coeFn_smul (-((m : ℂ) + 2)) (eigFormL2 m lam)] with x hdux hux hsmx
    intro j
    have hlhs : (-((m : ℂ) + 2) • eigFormL2 m lam) x j =
        -((m : ℂ) + 2) * eigComp m lam j x := by
      rw [hsmx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
      unfold eigFormL2; rw [hux, eigForm_apply]
    rw [hlhs, reebOp_sum_eq (fun k α => du k α x) (fun k => eigFormL2 m lam x k) j x]
    unfold eigFormL2
    simp only [hdux, hux, eigForm_apply]
    exact (reebDeriv_eigComp m lam j x).symm

/-- Universal tangential symmetry `<X u, u_{m, lam}> = <u, -(m + 2) u_{m, lam}>` proved via radial
compactly supported cutoffs (using `T(radCut eps) = 0`, with zero boundary trace needed). -/
private theorem reebOp_symm_eigForm (m : ℕ) (lam : ℝ) {u z : H01 2 unitBall2}
    (huz : HasFirstOrderAction 2 unitBall2 reebOp u z) :
    inner ℂ z (eigFormL2 m lam) = inner ℂ u (-((m : ℂ) + 2) • eigFormL2 m lam) := by
  rcases huz with ⟨du, hdu, hzae⟩
  have hcut_id : ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ j : Fin 2,
      (∫ x in unitBall2, (radCut ε x : ℂ) * (conj (z x j) * eigComp m lam j x)) =
        ∫ x in unitBall2, (radCut ε x : ℂ) *
          (conj (u x j) * (-((m : ℂ) + 2) * eigComp m lam j x)) := by
    intro ε hε0 hε1 j
    let χ : R4 → ℂ := fun x => (radCut ε x : ℂ)
    have hχ : IsSmoothCompactSupp 2 unitBall2 χ := radCut_isSmoothCompactSupp hε0 hε1
    let v : R4 → ℂ := eigComp m lam j
    have hv : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_eigComp m lam j
    have hpair : ∀ (β γ : Fin 4), β ≠ γ →
        (∫ x in unitBall2, conj (du j γ x) * ((x β : ℂ) * χ x * v x)) =
          -(∫ x in unitBall2, conj (u x j) * ((x β : ℂ) * (realPartial 2 χ γ x * v x +
            χ x * realPartial 2 v γ x))) := by
      intro β γ hβγ
      let ψ : R4 → ℂ := fun x => (x β : ℂ) * χ x * conj (v x)
      have hψ : IsSmoothCompactSupp 2 unitBall2 ψ := by
        have hsm : ContDiff ℝ (⊤ : ℕ∞) ψ :=
          ((contDiff_coordC β).mul hχ.1).mul
            (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hv)
        have hsub : tsupport ψ ⊆ tsupport χ :=
          closure_minimal (fun x hx => subset_closure fun h0 => hx (by simp [ψ, h0]))
            (isClosed_tsupport χ)
        exact ⟨hsm, (hχ.2.1.mul_left.mul_right),
          hsub.trans hχ.2.2⟩
      have hwk := congrArg conj (hdu j γ ψ hψ)
      rw [map_neg, ← integral_conj, ← integral_conj] at hwk
      have hL : (∫ x in unitBall2, conj (du j γ x * ψ x)) =
          ∫ x in unitBall2, conj (du j γ x) * ((x β : ℂ) * χ x * v x) := by
        refine congrArg (integral _) (funext fun x => ?_)
        simp [ψ, χ, map_mul, mul_assoc]
      have hR : (∫ x in unitBall2, conj (u x j * realPartial 2 ψ γ x)) =
          ∫ x in unitBall2, conj (u x j) * ((x β : ℂ) * (realPartial 2 χ γ x * v x +
            χ x * realPartial 2 v γ x)) := by
        refine congrArg (integral _) (funext fun x => ?_)
        have hd1 : DifferentiableAt ℝ (fun y : R4 => (y β : ℂ)) x := (coordC β).differentiableAt
        have hdχ : DifferentiableAt ℝ χ x := (hχ.1.differentiable (by simp)).differentiableAt
        have hdv : DifferentiableAt ℝ v x := (hv.differentiable (by simp)).differentiableAt
        have hdcv : DifferentiableAt ℝ (fun y => conj (v y)) x :=
          (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hv |>.differentiable
            (by simp)).differentiableAt
        have hp : realPartial 2 ψ γ x =
            (x β : ℂ) * (realPartial 2 χ γ x * conj (v x) +
              χ x * conj (realPartial 2 v γ x)) := by
          dsimp [ψ]
          rw [realPartial_mul (show DifferentiableAt ℝ (fun y => _ * _) x from hd1.mul hdχ) hdcv,
            realPartial_mul hd1 hdχ,
            realPartial_coordC, if_neg hβγ, realPartial_conj hdv]
          ring
        rw [map_mul, hp]
        simp only [map_mul, map_add, Complex.conj_ofReal, conj_conj, χ,
          realPartial_radCut]
      rw [hL, hR] at hwk
      exact hwk
    have hint_bdd : ∀ (g : R4 → ℂ), Integrable g (volume.restrict unitBall2) →
        ∀ (h : R4 → ℂ), Continuous h →
          Integrable (fun x => conj (g x) * h x) (volume.restrict unitBall2) := by
      intro g hg h hh
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
        hh.continuousOn
      refine Integrable.mono' (hg.norm.const_mul (max C 0))
        ((continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
          hh.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
      rw [norm_mul, RCLike.norm_conj, mul_comm (max C 0)]
      exact mul_le_mul_of_nonneg_left
        ((hC x (Metric.ball_subset_closedBall hx)).trans (le_max_left C 0)) (norm_nonneg _)
    have hcont_dp : ∀ (f : R4 → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → ∀ α : Fin 4,
        Continuous (realPartial 2 f α) := fun f hf α =>
      (ContinuousLinearMap.apply ℝ ℂ (eBasis α)).continuous.comp
        ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero)
    have hcont_term : ∀ β : Fin 4, Continuous (fun x : R4 => (x β : ℂ) * χ x * v x) :=
      fun β => ((coordC β).continuous.mul hχ.1.continuous).mul hv.continuous
    have hcont_rterm : ∀ β γ : Fin 4, Continuous (fun x : R4 =>
        (x β : ℂ) * (realPartial 2 χ γ x * v x + χ x * realPartial 2 v γ x)) :=
      fun β γ => (coordC β).continuous.mul
        (((hcont_dp χ hχ.1 γ).mul hv.continuous).add (hχ.1.continuous.mul (hcont_dp v hv γ)))
    have hexp : (∫ x in unitBall2, χ x * (conj (z x j) * v x)) =
        (-I) * (∫ x in unitBall2, conj (du j 1 x) * ((x 0 : ℂ) * χ x * v x)) +
        I * (∫ x in unitBall2, conj (du j 0 x) * ((x 1 : ℂ) * χ x * v x)) +
        (-I) * (∫ x in unitBall2, conj (du j 3 x) * ((x 2 : ℂ) * χ x * v x)) +
        I * (∫ x in unitBall2, conj (du j 2 x) * ((x 3 : ℂ) * χ x * v x)) +
        (-2 : ℂ) * (∫ x in unitBall2, conj (u x j) * (χ x * v x)) := by
      have i1 := (hint_bdd _ (integrable_H00 (du j 1)) _ (hcont_term 0)).const_mul (-I)
      have i2 := (hint_bdd _ (integrable_H00 (du j 0)) _ (hcont_term 1)).const_mul I
      have i3 := (hint_bdd _ (integrable_H00 (du j 3)) _ (hcont_term 2)).const_mul (-I)
      have i4 := (hint_bdd _ (integrable_H00 (du j 2)) _ (hcont_term 3)).const_mul I
      have i5 := (hint_bdd _ (integrable_H01_comp u j) _
        (hχ.1.continuous.mul hv.continuous)).const_mul (-2 : ℂ)
      have hsum5 : (∫ x in unitBall2,
          ((-I) * (conj (du j 1 x) * ((x 0 : ℂ) * χ x * v x)) +
            I * (conj (du j 0 x) * ((x 1 : ℂ) * χ x * v x)) +
            (-I) * (conj (du j 3 x) * ((x 2 : ℂ) * χ x * v x)) +
            I * (conj (du j 2 x) * ((x 3 : ℂ) * χ x * v x)) +
            (-2 : ℂ) * (conj (u x j) * (χ x * v x)))) =
          (-I) * (∫ x in unitBall2, conj (du j 1 x) * ((x 0 : ℂ) * χ x * v x)) +
          I * (∫ x in unitBall2, conj (du j 0 x) * ((x 1 : ℂ) * χ x * v x)) +
          (-I) * (∫ x in unitBall2, conj (du j 3 x) * ((x 2 : ℂ) * χ x * v x)) +
          I * (∫ x in unitBall2, conj (du j 2 x) * ((x 3 : ℂ) * χ x * v x)) +
          (-2 : ℂ) * (∫ x in unitBall2, conj (u x j) * (χ x * v x)) := by
        have i12 : Integrable (fun x =>
            (-I) * (conj (du j 1 x) * ((x 0 : ℂ) * χ x * v x)) +
            I * (conj (du j 0 x) * ((x 1 : ℂ) * χ x * v x))) _ := i1.add i2
        have i123 : Integrable (fun x =>
            (-I) * (conj (du j 1 x) * ((x 0 : ℂ) * χ x * v x)) +
            I * (conj (du j 0 x) * ((x 1 : ℂ) * χ x * v x)) +
            (-I) * (conj (du j 3 x) * ((x 2 : ℂ) * χ x * v x))) _ := i12.add i3
        have i1234 : Integrable (fun x =>
            (-I) * (conj (du j 1 x) * ((x 0 : ℂ) * χ x * v x)) +
            I * (conj (du j 0 x) * ((x 1 : ℂ) * χ x * v x)) +
            (-I) * (conj (du j 3 x) * ((x 2 : ℂ) * χ x * v x)) +
            I * (conj (du j 2 x) * ((x 3 : ℂ) * χ x * v x))) _ := i123.add i4
        have i5' : Integrable (fun x => (-2 : ℂ) * (conj (u x j) * (χ x * v x))) _ := i5
        rw [integral_add i1234 i5', integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
        simp only [integral_const_mul]
      rw [← hsum5]
      refine integral_congr_ae ?_
      filter_upwards [hzae] with x hzx
      rw [hzx j, reebOp_sum_eq (fun k α => du k α x) (fun k => u x k) j x]
      simp only [map_add, map_mul, map_sub, map_neg, map_ofNat, conj_I, Complex.conj_ofReal]
      ring
    rw [hexp,
      hpair 0 1 (by intro h; cases h),
      hpair 1 0 (by intro h; cases h),
      hpair 2 3 (by intro h; cases h),
      hpair 3 2 (by intro h; cases h)]
    have r1 := (hint_bdd _ (integrable_H01_comp u j) _ (hcont_rterm 0 1)).const_mul I
    have r2 := (hint_bdd _ (integrable_H01_comp u j) _ (hcont_rterm 1 0)).const_mul (-I)
    have r3 := (hint_bdd _ (integrable_H01_comp u j) _ (hcont_rterm 2 3)).const_mul I
    have r4 := (hint_bdd _ (integrable_H01_comp u j) _ (hcont_rterm 3 2)).const_mul (-I)
    have r5 := (hint_bdd _ (integrable_H01_comp u j) _
      (hχ.1.continuous.mul hv.continuous)).const_mul (-2 : ℂ)
    have hneg_simp : ∀ (c a : ℂ), c * (-a) = (-c) * a := fun _ _ => by ring
    rw [hneg_simp (-I), hneg_simp I, hneg_simp (-I), hneg_simp I, neg_neg]
    have hrsum : (∫ x in unitBall2,
        (I * (conj (u x j) * ((x 0 : ℂ) * (realPartial 2 χ 1 x * v x +
            χ x * realPartial 2 v 1 x))) +
          (-I) * (conj (u x j) * ((x 1 : ℂ) * (realPartial 2 χ 0 x * v x +
            χ x * realPartial 2 v 0 x))) +
          I * (conj (u x j) * ((x 2 : ℂ) * (realPartial 2 χ 3 x * v x +
            χ x * realPartial 2 v 3 x))) +
          (-I) * (conj (u x j) * ((x 3 : ℂ) * (realPartial 2 χ 2 x * v x +
            χ x * realPartial 2 v 2 x))) +
          (-2 : ℂ) * (conj (u x j) * (χ x * v x)))) =
        I * (∫ x in unitBall2, conj (u x j) * ((x 0 : ℂ) * (realPartial 2 χ 1 x * v x +
          χ x * realPartial 2 v 1 x))) +
        (-I) * (∫ x in unitBall2, conj (u x j) * ((x 1 : ℂ) * (realPartial 2 χ 0 x * v x +
          χ x * realPartial 2 v 0 x))) +
        I * (∫ x in unitBall2, conj (u x j) * ((x 2 : ℂ) * (realPartial 2 χ 3 x * v x +
          χ x * realPartial 2 v 3 x))) +
        (-I) * (∫ x in unitBall2, conj (u x j) * ((x 3 : ℂ) * (realPartial 2 χ 2 x * v x +
          χ x * realPartial 2 v 2 x))) +
        (-2 : ℂ) * (∫ x in unitBall2, conj (u x j) * (χ x * v x)) := by
      have r12 : Integrable (fun x =>
          I * (conj (u x j) * ((x 0 : ℂ) * (realPartial 2 χ 1 x * v x +
            χ x * realPartial 2 v 1 x))) +
          (-I) * (conj (u x j) * ((x 1 : ℂ) * (realPartial 2 χ 0 x * v x +
            χ x * realPartial 2 v 0 x)))) _ := r1.add r2
      have r123 : Integrable (fun x =>
          I * (conj (u x j) * ((x 0 : ℂ) * (realPartial 2 χ 1 x * v x +
            χ x * realPartial 2 v 1 x))) +
          (-I) * (conj (u x j) * ((x 1 : ℂ) * (realPartial 2 χ 0 x * v x +
            χ x * realPartial 2 v 0 x))) +
          I * (conj (u x j) * ((x 2 : ℂ) * (realPartial 2 χ 3 x * v x +
            χ x * realPartial 2 v 3 x)))) _ := r12.add r3
      have r1234 : Integrable (fun x =>
          I * (conj (u x j) * ((x 0 : ℂ) * (realPartial 2 χ 1 x * v x +
            χ x * realPartial 2 v 1 x))) +
          (-I) * (conj (u x j) * ((x 1 : ℂ) * (realPartial 2 χ 0 x * v x +
            χ x * realPartial 2 v 0 x))) +
          I * (conj (u x j) * ((x 2 : ℂ) * (realPartial 2 χ 3 x * v x +
            χ x * realPartial 2 v 3 x))) +
          (-I) * (conj (u x j) * ((x 3 : ℂ) * (realPartial 2 χ 2 x * v x +
            χ x * realPartial 2 v 2 x)))) _ := r123.add r4
      have r5' : Integrable (fun x => (-2 : ℂ) * (conj (u x j) * (χ x * v x))) _ := r5
      rw [integral_add r1234 r5', integral_add r123 r4, integral_add r12 r3, integral_add r1 r2]
      simp only [integral_const_mul]
    rw [← hrsum]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hχ_reeb : (x 0 : ℂ) * realPartial 2 χ 1 x - (x 1 : ℂ) * realPartial 2 χ 0 x +
        (x 2 : ℂ) * realPartial 2 χ 3 x - (x 3 : ℂ) * realPartial 2 χ 2 x = 0 := by
      simp only [χ, realPartial_radCut]
      push_cast; ring
    have hpt : I * (conj (u x j) * ((x 0 : ℂ) * (realPartial 2 χ 1 x * v x +
          χ x * realPartial 2 v 1 x))) +
        -I * (conj (u x j) * ((x 1 : ℂ) * (realPartial 2 χ 0 x * v x +
          χ x * realPartial 2 v 0 x))) +
        I * (conj (u x j) * ((x 2 : ℂ) * (realPartial 2 χ 3 x * v x +
          χ x * realPartial 2 v 3 x))) +
        -I * (conj (u x j) * ((x 3 : ℂ) * (realPartial 2 χ 2 x * v x +
          χ x * realPartial 2 v 2 x))) +
        (-2 : ℂ) * (conj (u x j) * (χ x * v x)) =
      I * conj (u x j) * v x *
          ((x 0 : ℂ) * realPartial 2 χ 1 x - (x 1 : ℂ) * realPartial 2 χ 0 x +
            (x 2 : ℂ) * realPartial 2 χ 3 x - (x 3 : ℂ) * realPartial 2 χ 2 x) +
        χ x * (conj (u x j) * (reebDeriv v x + (-2 : ℂ) * v x)) := by
      simp only [reebDeriv]; ring
    dsimp only
    rw [hpt, hχ_reeb, mul_zero, zero_add, reebDeriv_eigComp m lam j x]
  let εs : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 4)
  have hε0 : ∀ N, 0 < εs N := fun N => by dsimp [εs]; positivity
  have hε1 : ∀ N, εs N < 1 := fun N => by
    dsimp [εs]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpass : ∀ (g : R4 → ℂ), Integrable g (volume.restrict unitBall2) →
      ∀ (h : R4 → ℂ), Continuous h →
        Tendsto (fun N => ∫ x in unitBall2, (radCut (εs N) x : ℂ) * (conj (g x) * h x))
          atTop (𝓝 (∫ x in unitBall2, conj (g x) * h x)) := by
    intro g hg h hh
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
      hh.continuousOn
    let M : ℝ := max C 0
    refine tendsto_integral_of_dominated_convergence (fun x => M * ‖g x‖)
      (fun N => (contDiff_ofReal_comp (contDiff_radCut _)).continuous.aestronglyMeasurable.mul
        ((continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable).mul
          hh.aestronglyMeasurable))
      (hg.norm.const_mul M)
      (fun N => ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (radCut_bounds _ x).1, RCLike.norm_conj]
      calc radCut (εs N) x * (‖g x‖ * ‖h x‖)
          ≤ 1 * (‖g x‖ * M) := mul_le_mul (radCut_bounds _ x).2
            (mul_le_mul_of_nonneg_left
              ((hC x (Metric.ball_subset_closedBall hx)).trans (le_max_left C 0)) (norm_nonneg _))
            (by positivity) zero_le_one
        _ = M * ‖g x‖ := by ring
    · have hpos : 0 < 1 - normSqR4 x := by
        have hx1 : ‖x‖ < 1 := by simpa [unitBall2, Metric.mem_ball, dist_zero_right] using hx
        dsimp [normSqR4]; nlinarith [norm_nonneg x]
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / (1 - normSqR4 x))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      have h2e : 2 * εs N ≤ 1 - normSqR4 x := by
        dsimp [εs]
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have : 2 / (1 - normSqR4 x) < (N : ℝ) + 4 := by
          have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
          linarith
        linarith [(div_lt_iff₀ hpos).mp this]
      rw [radCut_eq_one (hε0 N) h2e, Complex.ofReal_one, one_mul]
  have hcomp_eq : ∀ j : Fin 2,
      (∫ x in unitBall2, conj (z x j) * eigComp m lam j x) =
        ∫ x in unitBall2, conj (u x j) * (-((m : ℂ) + 2) * eigComp m lam j x) := fun j =>
    tendsto_nhds_unique
      ((hpass _ (integrable_H01_comp z j) _ (contDiff_eigComp m lam j).continuous).congr
        fun N => hcut_id (εs N) (hε0 N) (hε1 N) j)
      (hpass _ (integrable_H01_comp u j) _
        (continuous_const.mul (contDiff_eigComp m lam j).continuous))
  have hint_pair : ∀ (w : H01 2 unitBall2) (c : ℂ) (j : Fin 2),
      Integrable (fun x => conj (w x j) * (c * eigComp m lam j x))
        (volume.restrict unitBall2) := by
    intro w c j
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R4) 1).exists_bound_of_continuousOn
      (continuous_const.mul (contDiff_eigComp m lam j).continuous).continuousOn
    refine Integrable.mono' ((integrable_H01_comp w j).norm.const_mul (max C 0))
      ((continuous_conj.comp_aestronglyMeasurable
        (integrable_H01_comp w j).aestronglyMeasurable).mul
        (continuous_const.mul (contDiff_eigComp m lam j).continuous).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_)
    rw [norm_mul, RCLike.norm_conj, mul_comm (max C 0)]
    exact mul_le_mul_of_nonneg_left
      ((hC x (Metric.ball_subset_closedBall hx)).trans (le_max_left C 0)) (norm_nonneg _)
  have hL : inner ℂ z (eigFormL2 m lam) =
      (∫ x in unitBall2, conj (z x 0) * eigComp m lam 0 x) +
        (∫ x in unitBall2, conj (z x 1) * eigComp m lam 1 x) := by
    have i0 : Integrable (fun x => conj (z x 0) * eigComp m lam 0 x)
        (volume.restrict unitBall2) := by simpa using hint_pair z 1 0
    have i1 : Integrable (fun x => conj (z x 1) * eigComp m lam 1 x)
        (volume.restrict unitBall2) := by simpa using hint_pair z 1 1
    rw [L2.inner_def, ← integral_add i0 i1]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toH01 (continuous_eigForm m lam)] with x hx
    simp [eigFormL2, hx, PiLp.inner_apply, Fin.sum_univ_two, eigForm_apply, mul_comm]
  have hR : inner ℂ u (-((m : ℂ) + 2) • eigFormL2 m lam) =
      (∫ x in unitBall2, conj (u x 0) * (-((m : ℂ) + 2) * eigComp m lam 0 x)) +
        (∫ x in unitBall2, conj (u x 1) * (-((m : ℂ) + 2) * eigComp m lam 1 x)) := by
    rw [L2.inner_def, ← integral_add (hint_pair u _ 0) (hint_pair u _ 1)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (-((m : ℂ) + 2)) (eigFormL2 m lam),
      coeFn_toH01 (continuous_eigForm m lam)] with x hx1 hx2
    rw [hx1, Pi.smul_apply]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul,
      RCLike.inner_apply]
    unfold eigFormL2; rw [hx2]; simp only [eigForm_apply]; ring
  rw [hL, hR, hcomp_eq 0, hcomp_eq 1]

/-! ## Section 6: Linearity on unit eigenforms and non-Fredholmness of `L + X` -/

private lemma hasDBar0Adj_smul {c : ℂ} {u : H01 2 unitBall2} {g : H00 2 unitBall2}
    (h : HasDBar0Adj 2 unitBall2 u g) : HasDBar0Adj 2 unitBall2 (c • u) (c • g) := by
  intro f v hfv
  rw [inner_smul_right, inner_smul_right, h f v hfv]

private lemma hasDBar1_smul {c : ℂ} {u : H01 2 unitBall2} (h : HasDBar1 2 unitBall2 u 0) :
    HasDBar1 2 unitBall2 (c • u) 0 := by
  intro p ψ hψ
  have h0 := h p ψ hψ
  have hL : (∫ x in unitBall2, (0 : H02 2 unitBall2) x p * ψ x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero (Form02 2) 2 (volume.restrict unitBall2)] with x hx
    rw [hx]; simp
  rw [hL] at h0 ⊢
  have hR : (∫ x in unitBall2,
      ((c • u) x p.1.2 * wirtingerZBar 2 ψ p.1.1 x -
        (c • u) x p.1.1 * wirtingerZBar 2 ψ p.1.2 x)) =
      c * ∫ x in unitBall2,
        (u x p.1.2 * wirtingerZBar 2 ψ p.1.1 x -
          u x p.1.1 * wirtingerZBar 2 ψ p.1.2 x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c u] with x hx
    rw [hx]; dsimp; ring
  have h0' : (∫ x in unitBall2,
      (u x p.1.2 * wirtingerZBar 2 ψ p.1.1 x -
        u x p.1.1 * wirtingerZBar 2 ψ p.1.2 x)) = 0 := neg_eq_zero.mp h0.symm
  rw [hR, h0', mul_zero, neg_zero]

private lemma hasDBarNeumannLap_smul {c : ℂ} {u y : H01 2 unitBall2}
    (g : H00 2 unitBall2) (ha : HasDBar0Adj 2 unitBall2 u g) (hb : HasDBar0 2 unitBall2 g y)
    (hc : HasDBar1 2 unitBall2 u 0) :
    HasDBarNeumannLap 2 unitBall2 (c • u) (c • y) :=
  ⟨c • g, c • y, 0, 0, hasDBar0Adj_smul ha, hasDBar0_smul hb, hasDBar1_smul hc,
    hasDBar1Adj_zero, (add_zero _).symm⟩

private lemma hasFirstOrderAction_smul {c : ℂ} {u z : H01 2 unitBall2}
    (h : HasFirstOrderAction 2 unitBall2 reebOp u z) :
    HasFirstOrderAction 2 unitBall2 reebOp (c • u) (c • z) := by
  rcases h with ⟨du, hdu, hzae⟩
  refine ⟨fun k α => c • du k α, fun k α ψ hψ => ?_, ?_⟩
  · have hL : (∫ x in unitBall2, (c • du k α) x * ψ x) =
        c * ∫ x in unitBall2, du k α x * ψ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c (du k α)] with x hx
      simp [hx, mul_assoc]
    have hR : (∫ x in unitBall2, (c • u) x k * realPartial 2 ψ α x) =
        c * ∫ x in unitBall2, u x k * realPartial 2 ψ α x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c u] with x hx
      simp [hx, mul_assoc]
    rw [hL, hR, hdu k α ψ hψ]; ring
  · have hdu_ae : ∀ᵐ x ∂(volume.restrict unitBall2), ∀ (k : Fin 2) (α : Fin 4),
        (c • du k α) x = c * du k α x := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro α
      exact Lp.coeFn_smul c (du k α)
    filter_upwards [hzae, hdu_ae, Lp.coeFn_smul c u, Lp.coeFn_smul c z] with x hzx hdux hux hzcx
    intro j
    rw [hzcx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, hzx j, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by rw [hdux k α]; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hux]; dsimp; ring

private lemma hasPerturbedAction_unitEig_smul (r : ℕ) (c : ℂ) :
    HasPerturbedAction 2 unitBall2 reebOp (c • unitEig r)
      ((c * (modeShift r : ℂ)) • unitEig r) := by
  let s : ℂ := c * ((‖rawEig r‖⁻¹ : ℝ) : ℂ)
  have hbc : besselBC (modeDeg r) (modeEig r) = 0 := (modePair_spec r).1
  have hcu : c • unitEig r = s • rawEig r := by simp [unitEig, s, smul_smul]
  have hL : HasDBarNeumannLap 2 unitBall2 (s • rawEig r)
      (s • ((modeEig r : ℂ) • rawEig r)) :=
    hasDBarNeumannLap_smul ((modeEig r : ℂ) • potFnL2 (modeDeg r) (modeEig r))
      (hasDBar0Adj_eigForm _ _ hbc)
      (hasDBar0_smul (hasDBar0_potFn (modeDeg r) (modeEig r)))
      (hasDBar1_eigForm _ _)
  have hX : HasFirstOrderAction 2 unitBall2 reebOp (s • rawEig r)
      (s • (-((modeDeg r : ℂ) + 2) • rawEig r)) :=
    hasFirstOrderAction_smul (hasFirstOrderAction_eigForm (modeDeg r) (modeEig r))
  refine ⟨s • ((modeEig r : ℂ) • rawEig r), s • (-((modeDeg r : ℂ) + 2) • rawEig r),
    hcu ▸ hL, hcu ▸ hX, ?_⟩
  simp only [unitEig, s, modeShift, smul_smul, ← add_smul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  congr 1; ring

private lemma inner_unitEig_of_hasPerturbedAction (r : ℕ) {u w : H01 2 unitBall2}
    (huw : HasPerturbedAction 2 unitBall2 reebOp u w) :
    inner ℂ (unitEig r) w = (modeShift r : ℂ) * inner ℂ (unitEig r) u := by
  rcases huw with ⟨y, z, hy, hz, rfl⟩
  have hbc : besselBC (modeDeg r) (modeEig r) = 0 := (modePair_spec r).1
  have hsymL : inner ℂ y (rawEig r) = inner ℂ u ((modeEig r : ℂ) • rawEig r) :=
    dbarNeumannLap_symm hy (hasDBarNeumannLap_eigForm (modeDeg r) (modeEig r) hbc)
  have hsymX : inner ℂ z (rawEig r) = inner ℂ u (-((modeDeg r : ℂ) + 2) • rawEig r) :=
    reebOp_symm_eigForm (modeDeg r) (modeEig r) hz
  have hraw : inner ℂ (y + z) (rawEig r) = (modeShift r : ℂ) * inner ℂ u (rawEig r) := by
    rw [inner_add_left, hsymL, hsymX, inner_smul_right, inner_smul_right]
    simp only [modeShift, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_ofNat]
    ring
  have hconj := congrArg conj hraw
  simp only [inner_conj_symm, map_mul, Complex.conj_ofReal] at hconj
  simp only [unitEig, inner_smul_left, Complex.conj_ofReal, hconj]
  ring

/-- The perturbed operator `L + reebOp` on `unitBall2` is not Fredholm. -/
private theorem not_isFredholm_reebOp :
    ¬ IsFredholmOperator (HasPerturbedAction 2 unitBall2 reebOp) := by
  rintro ⟨K, S, hK, hS, hKfin, hSclosed, -⟩
  by_cases hinf : ∀ N : ℕ, ∃ r : ℕ, N ≤ r ∧ modeShift r = 0
  · let idx : ℕ → ℕ := fun k =>
      Nat.rec (Classical.choose (hinf 0))
        (fun _ prev => Classical.choose (hinf (prev + 1))) k
    have hidx_zero : ∀ k : ℕ, modeShift (idx k) = 0 := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hinf 0)).2
      | succ j => exact (Classical.choose_spec (hinf (idx j + 1))).2
    have hidx_mono : StrictMono idx :=
      strictMono_nat_of_lt_succ fun j =>
        Nat.lt_of_succ_le (Classical.choose_spec (hinf (idx j + 1))).1
    have hmemK : ∀ k : ℕ, unitEig (idx k) ∈ K := by
      intro k
      have : unitEig (idx k) ∈ (K : Set (H01 2 unitBall2)) := by
        rw [hK]
        have hp := hasPerturbedAction_unitEig_smul (idx k) 1
        simpa [hidx_zero k] using hp
      exact this
    let kerVec : ℕ → K := fun k => ⟨unitEig (idx k), hmemK k⟩
    have horth : Orthonormal ℂ (fun k : ℕ => unitEig (idx k)) :=
      orthonormal_unitEig.comp idx hidx_mono.injective
    have hli_H : LinearIndependent ℂ (fun k : ℕ => unitEig (idx k)) := horth.linearIndependent
    have hli_K : LinearIndependent ℂ kerVec := by
      have : (fun k : ℕ => unitEig (idx k)) = K.subtype ∘ kerVec := rfl
      exact LinearIndependent.of_comp K.subtype hli_H
    have : Module.Finite ℂ K := hKfin
    let d : ℕ := Module.finrank ℂ K
    have hli_fin : LinearIndependent ℂ (fun i : Fin (d + 1) => kerVec i.1) :=
      hli_K.comp (fun i : Fin (d + 1) => i.1) Fin.val_injective
    have hcard : Fintype.card (Fin (d + 1)) ≤ Module.finrank ℂ K :=
      hli_fin.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  · push Not at hinf
    rcases hinf with ⟨N, hN⟩
    let e : ℕ → H01 2 unitBall2 := fun k => unitEig (N + k)
    let ν : ℕ → ℝ := fun k => modeShift (N + k)
    have horth : Orthonormal ℂ e :=
      orthonormal_unitEig.comp (fun k => N + k) (fun a b h => Nat.add_left_cancel h)
    have hν_ne : ∀ k : ℕ, ν k ≠ 0 := fun k => hN (N + k) (Nat.le_add_right N k)
    have hν_le : ∀ k : ℕ, |ν k| ≤ (1 / 4 : ℝ) ^ (k + 1) := fun k =>
      ((modePair_spec (N + k)).2).trans
        (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) (by omega))
    let coeff : ℕ → ℂ := fun k => ((1 / 2 : ℝ) ^ (k + 1) : ℝ)
    let term : ℕ → H01 2 unitBall2 := fun k => coeff k • e k
    have hterm_sum : Summable term := by
      refine Summable.of_norm ?_
      have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
      refine hgeom.congr fun k => ?_
      simp only [term, coeff, norm_smul, horth.1 k, mul_one, Complex.norm_real, Real.norm_eq_abs,
        pow_succ']
      rw [abs_of_pos (by positivity)]
    let w : H01 2 unitBall2 := ∑' k : ℕ, term k
    have hterm_memS : ∀ k : ℕ, term k ∈ S := by
      intro k
      have : term k ∈ (S : Set (H01 2 unitBall2)) := by
        rw [hS]
        refine ⟨(coeff k / (ν k : ℂ)) • e k, ?_⟩
        have hνc : (ν k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hν_ne k)
        have hmul : (coeff k / (ν k : ℂ)) * (ν k : ℂ) = coeff k := div_mul_cancel₀ _ hνc
        simpa [term, e, ν, hmul] using
          hasPerturbedAction_unitEig_smul (N + k) (coeff k / (ν k : ℂ))
      exact this
    have hfinSum_memS : ∀ M : ℕ, (∑ k ∈ Finset.range M, term k) ∈ (S : Set (H01 2 unitBall2)) :=
      fun M => S.sum_mem fun k _ => hterm_memS k
    have hw_memS : w ∈ (S : Set (H01 2 unitBall2)) :=
      hSclosed.mem_of_tendsto hterm_sum.hasSum.tendsto_sum_nat
        (Filter.Eventually.of_forall hfinSum_memS)
    rw [hS] at hw_memS
    rcases hw_memS with ⟨u, huw⟩
    have hcoeff_inner : ∀ k : ℕ, inner ℂ (e k) w = coeff k := by
      intro k
      have hhas : HasSum (fun j => inner ℂ (e k) (term j)) (inner ℂ (e k) w) :=
        hterm_sum.hasSum.mapL (innerSL ℂ (e k))
      rw [← hhas.tsum_eq, tsum_eq_single k]
      · simp [term, inner_smul_right, horth.1 k]
      · intro j hjk
        simp [term, inner_smul_right, horth.2 hjk.symm]
    have hlarge : ∀ k : ℕ, (1 : ℝ) ≤ ‖inner ℂ (e k) u‖ := by
      intro k
      have heq : (ν k : ℂ) * inner ℂ (e k) u = coeff k := by
        rw [← inner_unitEig_of_hasPerturbedAction (N + k) huw, hcoeff_inner k]
      have hnorm := congrArg norm heq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
      have hc_val : ‖coeff k‖ = (1 / 2 : ℝ) ^ (k + 1) := by
        simp [coeff]
      rw [hc_val] at hnorm
      have hν_pos : 0 < |ν k| := abs_pos.mpr (hν_ne k)
      have h4_le : |ν k| ≤ (1 / 2 : ℝ) ^ (k + 1) :=
        (hν_le k).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) (k + 1))
      by_contra hlt
      push Not at hlt
      have : |ν k| * ‖inner ℂ (e k) u‖ < (1 / 2 : ℝ) ^ (k + 1) :=
        calc |ν k| * ‖inner ℂ (e k) u‖ < |ν k| * 1 :=
              mul_lt_mul_of_pos_left hlt hν_pos
          _ ≤ (1 / 2 : ℝ) ^ (k + 1) := by linarith
      linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (‖u‖ ^ 2)
    have hbessel : (∑ k ∈ Finset.range M, ‖inner ℂ (e k) u‖ ^ 2) ≤ ‖u‖ ^ 2 :=
      horth.sum_inner_products_le u
    have hlow : (M : ℝ) ≤ ∑ k ∈ Finset.range M, ‖inner ℂ (e k) u‖ ^ 2 := by
      calc (M : ℝ) = ∑ _k ∈ Finset.range M, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range M, ‖inner ℂ (e k) u‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => by nlinarith [hlarge k]
    linarith

end MO403871

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403871.main) := by
  intro h
  exact MO403871.not_isFredholm_reebOp
    (h 2 (le_refl 2) MO403871.unitBall2 MO403871.unitBall2_isStronglyPseudoconvex
      MO403871.reebOp)
