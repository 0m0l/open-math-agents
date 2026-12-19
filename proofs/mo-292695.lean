import OMAStatements.S_mo_292695
import Mathlib

/-!
# Disproof of MO 292695: Conformal L^p rigidity of Riemannian manifolds with boundary

We take `d = 4`, `p = 5 > 4`, `M = N = B̄_1(0) = {x ∈ ℝ^4 : ∑ i, x_i^2 - 1 ≤ 0}`, the smooth
non-conformally-flat diagonal Riemannian metric `g(x) = diag(1 + x_2^2, 1, 1, 1)`, and the flat
Euclidean metric `h(y) = I_4`.

1. **Vanishing infimum energy**: For every `ε ∈ (0, 1]`, the scaling map `f_ε(x) = ε • x` is a
   smooth orientation-preserving embedding `M → M` with `jacMat f_ε x = ε • I_4`.
   Comparing with `B_x = ε • diag(√(1 + x_2^2), 1, 1, 1) ∈ CO(g_x, I_4)` gives
   `distToCO(g_x, I_4, ε • I_4) ≤ ε` uniformly on `M`, so `conformalEnergy M g h 5 f_ε ≤ ε^5 * C`
   for a finite constant `C`, yielding `sInf {E_5(f) | f ∈ F} = 0`.

2. **No smooth conformal immersion**: Suppose `f : M → N` satisfies
   `(jacMat f x)ᵀ (jacMat f x) = μ(x) g(x)` with `μ(x) = λ(x)^2 > 0` on a neighborhood of `0`.
   Normalizing by `f̃(x) = λ(0)⁻¹ Rᵀ (f(x) - f(0))` gives `f̃` smooth near `0` with `df̃_0 = I_4`,
   `μ̃(0) = 1`, and `df̃_xᵀ df̃_x = μ̃(x) g(x)`.
   Differentiating once at `0` gives the Koszul relation
   `c_{a,ij} = (1/2) (u_i δ_{ja} + u_j δ_{ia} - u_a δ_{ij})` where `c_{a,ij} = ∂_j ∂_i f̃_a(0)`
   and `u_k = ∂_k μ̃(0)`.
   Differentiating twice at `0` and forming the curvature combination
   `E(i,j) := B(i,i,j,j) - B(i,j,j,i) - B(j,i,i,j) + B(j,j,i,i)` eliminates all third partials
   `d_{a,ikl} = ∂_l ∂_k ∂_i f̃_a(0)` by symmetry of mixed partial derivatives (`E(i,j) = 0`),
   whereas substituting `c_{a,ij}` yields the Weyl obstruction
   `E(0,2) + E(1,3) - E(0,1) - E(2,3) = 2 ≠ 0`, contradiction.
-/

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Matrix OMA.S_mo_292695

namespace Mo292695Disproof

/-- Standard basis vector in `Fin 4 → ℝ`. -/
private def eb (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

/-- Smooth defining function `x ↦ ∑ i, x_i^2 - 1` of the closed Euclidean unit ball in `ℝ^4`. -/
private def ballFn (x : Fin 4 → ℝ) : ℝ := (∑ i : Fin 4, (x i) ^ 2) - 1

private lemma hasFDerivAt_ballFn (x : Fin 4 → ℝ) :
    HasFDerivAt ballFn
      (∑ i : Fin 4, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := by
  have hsum : HasFDerivAt (fun y : Fin 4 → ℝ => ∑ i : Fin 4, (y i) ^ 2)
      (∑ i : Fin 4, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hp : HasFDerivAt (fun y : Fin 4 → ℝ => y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
    have hsq := hp.pow 2
    simpa [smul_smul, pow_one, mul_comm] using hsq
  exact hsum.sub_const (1 : ℝ)

private lemma contDiff_ballFn : ContDiff ℝ ∞ ballFn := by
  unfold ballFn
  refine (ContDiff.sum fun i _ => ?_).sub contDiff_const
  exact (contDiff_apply ℝ ℝ i).pow 2

private lemma ball_subset_closedBall :
    {x : Fin 4 → ℝ | ballFn x ≤ 0} ⊆ Metric.closedBall 0 1 := by
  intro x hx
  simp only [Set.mem_ofPred_eq, ballFn, sub_nonpos] at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  intro i
  have hle : (x i) ^ 2 ≤ ∑ j : Fin 4, (x j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hsq : (x i) ^ 2 ≤ 1 := hle.trans hx
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (x i)]

/-- The closed Euclidean unit ball `B̄_1(0) ⊂ ℝ^4` as a `SmoothCompactDomain 4`. -/
private def unitBall4 : SmoothCompactDomain 4 where
  definingFn := ballFn
  smooth_fn := contDiff_ballFn
  reg_bdy := by
    intro x hx hzero
    have hsum1 : ∑ i : Fin 4, (x i) ^ 2 = 1 := by
      simp only [ballFn, sub_eq_zero] at hx; exact hx
    have hfd : fderiv ℝ ballFn x =
        ∑ i : Fin 4, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i :=
      (hasFDerivAt_ballFn x).fderiv
    have hev : (fderiv ℝ ballFn x) x = 2 := by
      rw [hfd]
      simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      calc ∑ i : Fin 4, 2 * x i * x i
          = 2 * ∑ i : Fin 4, (x i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 2 := by rw [hsum1, mul_one]
    rw [hzero, _root_.zero_apply] at hev
    norm_num at hev
  compact_set := by
    refine (isCompact_closedBall (0 : Fin 4 → ℝ) 1).of_isClosed_subset ?_ ball_subset_closedBall
    exact isClosed_le contDiff_ballFn.continuous continuous_const
  connected_set := by
    have hconv : Convex ℝ {x : Fin 4 → ℝ | ballFn x ≤ 0} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, ballFn, sub_nonpos, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hx hy ⊢
      have hterm : ∀ i : Fin 4, (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := by
        intro i
        have h : 0 ≤ a * b * (x i - y i) ^ 2 := by positivity
        nlinarith [sq_nonneg (x i - y i)]
      calc ∑ i : Fin 4, (a * x i + b * y i) ^ 2
          ≤ ∑ i : Fin 4, (a * (x i) ^ 2 + b * (y i) ^ 2) := Finset.sum_le_sum fun i _ => hterm i
        _ = a * ∑ i : Fin 4, (x i) ^ 2 + b * ∑ i : Fin 4, (y i) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ a * 1 + b * 1 := by gcongr
        _ = 1 := by linarith
    refine hconv.isConnected ⟨0, ?_⟩
    simp [ballFn]
  nonempty_int := ⟨0, by simp [ballFn]⟩

/-- Diagonal weights `w_0(x) = 1 + x_2^2`, `w_1 = w_2 = w_3 = 1` for the curved metric `g`. -/
private def gDiag (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then 1 + (x 2) ^ 2 else 1

private lemma gDiag_pos (x : Fin 4 → ℝ) (i : Fin 4) : 0 < gDiag x i := by
  unfold gDiag; split_ifs <;> positivity

/-- Curved smooth metric `g(x) = diag(1 + x_2^2, 1, 1, 1)` on `ℝ^4`. -/
private def curvedMetric : SmoothMetric 4 where
  mat := fun x => Matrix.diagonal (gDiag x)
  smooth_mat := by
    intro i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0
      · subst hi
        simpa [Matrix.diagonal_apply, gDiag] using
          (contDiff_const.add ((contDiff_apply ℝ ℝ (2 : Fin 4)).pow 2))
      · simpa [Matrix.diagonal_apply, gDiag, hi] using (contDiff_const : ContDiff ℝ ∞ fun _ : Fin 4 → ℝ => (1 : ℝ))
    · simpa [Matrix.diagonal_apply, hij] using (contDiff_const : ContDiff ℝ ∞ fun _ : Fin 4 → ℝ => (0 : ℝ))
  posDef := fun x => Matrix.PosDef.diagonal (gDiag_pos x)

/-- Flat Euclidean metric `h(y) = I_4` on `ℝ^4`. -/
private def flatMetric : SmoothMetric 4 where
  mat := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ)
  smooth_mat := fun _ _ => contDiff_const
  posDef := fun _ => Matrix.PosDef.one

private lemma jacMat_smul (ε : ℝ) (x : Fin 4 → ℝ) :
    jacMat (fun y : Fin 4 → ℝ => ε • y) x = ε • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  have hfd : fderiv ℝ (fun y : Fin 4 → ℝ => ε • y) x = ε • ContinuousLinearMap.id ℝ (Fin 4 → ℝ) :=
    (ε • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).hasFDerivAt.fderiv
  ext i j
  rw [jacMat, hfd, LinearMap.toMatrix_apply]
  simp [Pi.basisFun_apply, Pi.basisFun_repr, Matrix.one_apply, Pi.single_apply]

private lemma distToCO_curved_le {x : Fin 4 → ℝ} {ε : ℝ} (hε : 0 < ε) :
    distToCO (curvedMetric.mat x) (flatMetric.mat (ε • x)) (ε • (1 : Matrix (Fin 4) (Fin 4) ℝ)) ≤ ε := by
  let s : Fin 4 → ℝ := fun i => Real.sqrt (gDiag x i)
  let R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal s
  have hR_so : R ∈ soPair (curvedMetric.mat x) (flatMetric.mat (ε • x)) := by
    constructor
    · ext i j
      simp only [R, curvedMetric, flatMetric, Matrix.diagonal_transpose, Matrix.mul_one,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs
      · exact Real.mul_self_sqrt (gDiag_pos x i).le
      · rfl
    · rw [Matrix.det_diagonal]
      exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (gDiag_pos x i)
  have hB_co : ε • R ∈ coPair (curvedMetric.mat x) (flatMetric.mat (ε • x)) :=
    ⟨ε, R, hε, hR_so, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ B ∈ coPair (curvedMetric.mat x) (flatMetric.mat (ε • x)),
      r = homNorm (curvedMetric.mat x) (flatMetric.mat (ε • x)) (ε • 1 - B)} :=
    ⟨0, by rintro r ⟨B, _, rfl⟩; exact Real.sqrt_nonneg _⟩
  refine (csInf_le hbdd ⟨ε • R, hB_co, rfl⟩).trans ?_
  unfold homNorm
  refine Real.sqrt_le_iff.mpr ⟨hε.le, ?_⟩
  have hinv : (curvedMetric.mat x)⁻¹ = Matrix.diagonal (fun i => (gDiag x i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [curvedMetric, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (gDiag_pos x i).ne'
    · rfl
  have hdiff : ε • (1 : Matrix (Fin 4) (Fin 4) ℝ) - ε • R =
      Matrix.diagonal (fun i => ε * (1 - s i)) := by
    ext i j
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [hinv, hdiff]
  simp only [flatMetric, Matrix.diagonal_transpose, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_four]
  have hs1 : s 1 = 1 := by simp [s, gDiag]
  have hs2 : s 2 = 1 := by simp [s, gDiag]
  have hs3 : s 3 = 1 := by simp [s, gDiag]
  rw [hs1, hs2, hs3]
  have hg0 : 1 ≤ gDiag x 0 := by simp [gDiag]; positivity
  have hs0_ge1 : 1 ≤ s 0 := Real.one_le_sqrt.mpr hg0
  have hs0_sq : (s 0) ^ 2 = gDiag x 0 := Real.sq_sqrt (gDiag_pos x 0).le
  have hterm0 : (gDiag x 0)⁻¹ * (ε * (1 - s 0)) * (ε * (1 - s 0)) ≤ ε ^ 2 := by
    have hnum : (1 - s 0) ^ 2 ≤ gDiag x 0 := by
      rw [← hs0_sq]; nlinarith
    have hpos : 0 < gDiag x 0 := gDiag_pos x 0
    have hdiv : (gDiag x 0)⁻¹ * (1 - s 0) ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ hpos, mul_one]; exact hnum
    calc (gDiag x 0)⁻¹ * (ε * (1 - s 0)) * (ε * (1 - s 0))
        = ε ^ 2 * ((gDiag x 0)⁻¹ * (1 - s 0) ^ 2) := by ring
      _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left hdiv (sq_nonneg ε)
      _ = ε ^ 2 := mul_one _
  linarith

private lemma energy_inf_eq_zero :
    sInf {e : ℝ≥0∞ | ∃ f, IsSmoothImmersion unitBall4 unitBall4 f ∧
      e = conformalEnergy unitBall4 curvedMetric flatMetric 5 f} = 0 := by
  refine le_antisymm ?_ zero_le
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  rw [zero_add]
  have hvol_lt : volume unitBall4.carrier < ⊤ := unitBall4.compact_set.measure_lt_top
  let C : ℝ := (volume unitBall4.carrier).toReal * 2 + 1
  have hC_pos : 0 < C := by positivity
  by_cases hδ_top : δ = ⊤
  · subst hδ_top; exact le_top
  have hδR_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ_top
  let ε : ℝ := min 1 ((δ.toReal / C) ^ ((1 : ℝ) / 5))
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hδR_pos hC_pos) _)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_pow : ε ^ (5 : ℝ) ≤ δ.toReal / C := by
    calc ε ^ (5 : ℝ)
        ≤ ((δ.toReal / C) ^ ((1 : ℝ) / 5)) ^ (5 : ℝ) :=
          Real.rpow_le_rpow hε_pos.le (min_le_right _ _) (by norm_num)
      _ = (δ.toReal / C) ^ (((1 : ℝ) / 5) * 5) :=
          (Real.rpow_mul (div_pos hδR_pos hC_pos).le _ _).symm
      _ = δ.toReal / C := by norm_num
  let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => ε • x
  have hf_imm : IsSmoothImmersion unitBall4 unitBall4 f := by
    refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩, ?_, ?_⟩
    · exact (ε • ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).contDiff.contDiffOn
    · intro x hx
      simp only [SmoothCompactDomain.carrier, unitBall4, Set.mem_ofPred_eq, ballFn,
        sub_nonpos, f, Pi.smul_apply, smul_eq_mul] at hx ⊢
      calc ∑ i : Fin 4, (ε * x i) ^ 2
          = ε ^ 2 * ∑ i : Fin 4, (x i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 1 ^ 2 * 1 := by gcongr
        _ = 1 := by norm_num
    · intro x _
      rw [jacMat_smul, Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hε_pos.ne'
  have hmem_sInf : conformalEnergy unitBall4 curvedMetric flatMetric 5 f ∈
      {e : ℝ≥0∞ | ∃ g, IsSmoothImmersion unitBall4 unitBall4 g ∧
        e = conformalEnergy unitBall4 curvedMetric flatMetric 5 g} := ⟨f, hf_imm, rfl⟩
  refine (sInf_le hmem_sInf).trans ?_
  unfold conformalEnergy
  have hpt : ∀ x ∈ unitBall4.carrier,
      ENNReal.ofReal ((distToCO (curvedMetric.mat x) (flatMetric.mat (f x)) (jacMat f x)) ^ (5 : ℝ) *
        Real.sqrt (curvedMetric.mat x).det) ≤ ENNReal.ofReal (ε ^ (5 : ℝ) * 2) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    have hd_nn : 0 ≤ distToCO (curvedMetric.mat x) (flatMetric.mat (f x)) (jacMat f x) :=
      Real.sInf_nonneg fun r ⟨B, _, hr⟩ => hr ▸ Real.sqrt_nonneg _
    have hd_le : distToCO (curvedMetric.mat x) (flatMetric.mat (f x)) (jacMat f x) ≤ ε := by
      rw [jacMat_smul]; exact distToCO_curved_le hε_pos
    have hdet_le : Real.sqrt (curvedMetric.mat x).det ≤ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      simp only [curvedMetric, Matrix.det_diagonal, Fin.prod_univ_four, gDiag,
        Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have hx2 : (x 2) ^ 2 ≤ 1 := by
        have hsum_le : ∑ j : Fin 4, (x j) ^ 2 ≤ 1 := by
          simpa [SmoothCompactDomain.carrier, unitBall4, ballFn, sub_nonpos] using hx
        exact (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ (2 : Fin 4))).trans
          hsum_le
      linarith
    refine mul_le_mul (Real.rpow_le_rpow hd_nn hd_le (by norm_num)) hdet_le (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hε_pos.le _)
  calc ∫⁻ x in unitBall4.carrier,
        ENNReal.ofReal ((distToCO (curvedMetric.mat x) (flatMetric.mat (f x)) (jacMat f x)) ^ (5 : ℝ) *
          Real.sqrt (curvedMetric.mat x).det)
      ≤ ∫⁻ _x in unitBall4.carrier, ENNReal.ofReal (ε ^ (5 : ℝ) * 2) :=
        setLIntegral_mono' (unitBall4.compact_set.measurableSet) hpt
    _ = ENNReal.ofReal (ε ^ (5 : ℝ) * 2) * volume unitBall4.carrier := by
        rw [setLIntegral_const]
    _ = ENNReal.ofReal (ε ^ (5 : ℝ) * 2 * (volume unitBall4.carrier).toReal) := by
        rw [ENNReal.ofReal_mul (p := ε ^ (5 : ℝ) * 2) (by positivity),
          ENNReal.ofReal_toReal hvol_lt.ne]
    _ ≤ ENNReal.ofReal δ.toReal := by
        apply ENNReal.ofReal_le_ofReal
        have hmul : ε ^ (5 : ℝ) * C ≤ δ.toReal := (le_div_iff₀ hC_pos).mp hε_pow
        have h2v : 2 * (volume unitBall4.carrier).toReal ≤ C := by dsimp [C]; linarith
        calc ε ^ (5 : ℝ) * 2 * (volume unitBall4.carrier).toReal
            = ε ^ (5 : ℝ) * (2 * (volume unitBall4.carrier).toReal) := by ring
          _ ≤ ε ^ (5 : ℝ) * C := mul_le_mul_of_nonneg_left h2v (Real.rpow_nonneg hε_pos.le _)
          _ ≤ δ.toReal := hmul
    _ = δ := ENNReal.ofReal_toReal hδ_top

/-- Second-derivative evaluation of `gDiag x i` at `x = 0` in directions `eb k, eb l`. -/
private lemma snd_deriv_gDiag_zero (i k l : Fin 4) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => gDiag z i) y (eb k)) 0 (eb l) =
      if i = 0 ∧ k = 2 ∧ l = 2 then 2 else 0 := by
  by_cases hi : i = 0
  · subst hi
    have hfirst : ∀ y : Fin 4 → ℝ,
        fderiv ℝ (fun z => gDiag z 0) y (eb k) = if k = 2 then 2 * y 2 else 0 := by
      intro y
      have hp : HasFDerivAt (fun z : Fin 4 → ℝ => z 2)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt
      have h1 := (hp.pow 2).const_add (1 : ℝ)
      have hfn : (fun z : Fin 4 → ℝ => gDiag z 0) = fun z => 1 + (z 2) ^ 2 := rfl
      rw [hfn, h1.fderiv]
      simp [eb, Pi.single_apply, eq_comm]
    simp_rw [hfirst]
    by_cases hk : k = 2
    · subst hk
      have hp : HasFDerivAt (fun y : Fin 4 → ℝ => 2 * y 2)
          ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) 0 :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt).const_mul 2
      simp only [↓reduceIte, true_and]
      rw [hp.fderiv]
      simp [eb, Pi.single_apply, eq_comm]
    · simp [hk]
  · have : (fun z : Fin 4 → ℝ => gDiag z i) = fun _ => 1 := by ext z; simp [gDiag, hi]
    simp [this, hi]

/-- First-derivative evaluation of `gDiag x i` at `x = 0` in direction `eb k`. -/
private lemma fst_deriv_gDiag_zero (i k : Fin 4) :
    fderiv ℝ (fun z => gDiag z i) 0 (eb k) = 0 := by
  by_cases hi : i = 0
  · subst hi
    have hp : HasFDerivAt (fun z : Fin 4 → ℝ => z 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt
    have h1 := (hp.pow 2).const_add (1 : ℝ)
    have hfn : (fun z : Fin 4 → ℝ => gDiag z 0) = fun z => 1 + (z 2) ^ 2 := rfl
    rw [hfn, h1.fderiv]; simp
  · have : (fun z : Fin 4 → ℝ => gDiag z i) = fun _ => 1 := by ext z; simp [gDiag, hi]
    simp [this]

/-- Symmetry of mixed second directional derivatives of a smooth scalar function. -/
private lemma symm_snd_dir_deriv {φ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hφ : ContDiffAt ℝ ∞ φ x) (v w : Fin 4 → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have h2le : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun y => fderiv ℝ φ y v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => fderiv ℝ φ y w) x =
      (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ φ) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
  rw [h1, h2]
  exact hφ.isSymmSndFDerivAt (by simpa using h2le) w v

/-- Non-existence of any smooth conformal immersion from `(unitBall4, curvedMetric)` to
`(unitBall4, flatMetric)`, proved via the 4D Weyl curvature obstruction at `0`. -/
private lemma no_conformal_immersion :
    ¬ ∃ f, IsSmoothConformalImmersion unitBall4 curvedMetric unitBall4 flatMetric f := by
  rintro ⟨f, ⟨⟨U, hU_open, hMU, hf_smooth⟩, _, _⟩, hf_conf⟩
  have h0_int : (0 : Fin 4 → ℝ) ∈ {x | ballFn x < 0} := by simp [ballFn]
  have hint_open : IsOpen {x : Fin 4 → ℝ | ballFn x < 0} :=
    isOpen_lt contDiff_ballFn.continuous continuous_const
  have hint_sub : {x : Fin 4 → ℝ | ballFn x < 0} ⊆ unitBall4.carrier :=
    fun _ hx => show ballFn _ ≤ 0 from le_of_lt hx
  have h0_mem : (0 : Fin 4 → ℝ) ∈ unitBall4.carrier := hint_sub h0_int
  -- Extract conformal relation at 0 and normalize f to f̃ with df̃_0 = I_4.
  obtain ⟨lam0, R0, hlam0_pos, ⟨hR0_orth, _⟩, hjac0⟩ := hf_conf 0 h0_mem
  have hg0_eq : curvedMetric.mat 0 = 1 := by
    ext i j; simp [curvedMetric, Matrix.diagonal_apply, Matrix.one_apply, gDiag]
  have hR0_mul : R0.transpose * R0 = 1 := by
    simpa [flatMetric, hg0_eq] using hR0_orth
  have hR0_mul' : R0 * R0.transpose = 1 := by
    have hinv : R0.transpose = R0⁻¹ := (Matrix.inv_eq_left_inv hR0_mul).symm
    rw [hinv]
    exact Matrix.mul_nonsing_inv R0 (isUnit_iff_ne_zero.mpr fun hd => by
      have := congr_arg Matrix.det hR0_mul
      simp [Matrix.det_mul, hd] at this)
  let L0 : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    (lam0⁻¹ • (Matrix.toLin (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) R0.transpose)).toContinuousLinearMap
  let ft : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => L0 (f x - f 0)
  have hft_smooth : ∀ x ∈ {y : Fin 4 → ℝ | ballFn y < 0}, ContDiffAt ℝ ∞ ft x := by
    intro x hx
    have hf_at : ContDiffAt ℝ ∞ f x :=
      hf_smooth.contDiffAt (hU_open.mem_nhds (hMU (hint_sub hx)))
    exact L0.contDiff.contDiffAt.comp x (hf_at.sub contDiffAt_const)
  have hft_jac : ∀ x ∈ {y : Fin 4 → ℝ | ballFn y < 0},
      jacMat ft x = lam0⁻¹ • (R0.transpose * jacMat f x) := by
    intro x hx
    have hf_diff : DifferentiableAt ℝ f x :=
      (hf_smooth.contDiffAt (hU_open.mem_nhds (hMU (hint_sub hx)))).differentiableAt (by simp)
    have hfd : fderiv ℝ ft x = L0.comp (fderiv ℝ f x) :=
      (L0.hasFDerivAt.comp x (hf_diff.hasFDerivAt.sub_const (f 0))).fderiv
    unfold jacMat
    rw [hfd]
    change LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
      (L0.toLinearMap.comp (fderiv ℝ f x).toLinearMap) = _
    rw [LinearMap.toMatrix_comp (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))]
    have hL0_mat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))
        L0.toLinearMap = lam0⁻¹ • R0.transpose := by
      ext i j
      simp [L0, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Pi.basisFun_apply,
        Pi.basisFun_repr, Pi.single_apply, smul_eq_mul]
    rw [hL0_mat, Matrix.smul_mul]
  have hft_jac0 : jacMat ft 0 = 1 := by
    rw [hft_jac 0 h0_int, hjac0, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam0_pos.ne',
      one_smul, hR0_mul]
  -- Define partial derivative fields p a i x = ∂_i ft_a(x), q a i k x = ∂_k ∂_i ft_a(x).
  let p : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ := fun a i x => fderiv ℝ (fun y => ft y a) x (eb i)
  let q : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ := fun a i k x => fderiv ℝ (p a i) x (eb k)
  let μ : (Fin 4 → ℝ) → ℝ := fun x => ∑ a : Fin 4, (p a 1 x) ^ 2
  have hp_smooth : ∀ a i, ∀ x ∈ {y : Fin 4 → ℝ | ballFn y < 0}, ContDiffAt ℝ ∞ (p a i) x := by
    intro a i x hx
    have hcomp : ContDiffAt ℝ ∞ (fun y => ft y a) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).contDiff.contDiffAt).comp
        x (hft_smooth x hx)
    exact ((ContinuousLinearMap.apply ℝ ℝ (eb i)).contDiff.contDiffAt).comp
      x (hcomp.fderiv_right (by simp))
  have hq_smooth : ∀ a i k, ∀ x ∈ {y : Fin 4 → ℝ | ballFn y < 0}, ContDiffAt ℝ ∞ (q a i k) x := by
    intro a i k x hx
    exact ((ContinuousLinearMap.apply ℝ ℝ (eb k)).contDiff.contDiffAt).comp
      x ((hp_smooth a i x hx).fderiv_right (by simp))
  have hμ_smooth : ∀ x ∈ {y : Fin 4 → ℝ | ballFn y < 0}, ContDiffAt ℝ ∞ μ x := by
    intro x hx
    exact ContDiffAt.sum fun a _ => (hp_smooth a 1 x hx).pow 2
  -- Relate p a i x to jacMat ft x a i.
  have hp_eq_jac : ∀ a i, ∀ x ∈ {y : Fin 4 → ℝ | ballFn y < 0}, p a i x = jacMat ft x a i := by
    intro a i x hx
    have hdiff : DifferentiableAt ℝ ft x := (hft_smooth x hx).differentiableAt (by simp)
    have hproj : fderiv ℝ (fun y => ft y a) x =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).comp (fderiv ℝ ft x) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).hasFDerivAt.comp
        x hdiff.hasFDerivAt).fderiv
    simp only [p, hproj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      jacMat, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, eb]
    rfl
  -- Conformal equation in coordinates on {x | ballFn x < 0}: ∑_a p a i x * p a j x = μ x * g_{ij}(x).
  have hconf_eq : ∀ i j, ∀ x ∈ {y : Fin 4 → ℝ | ballFn y < 0},
      ∑ a : Fin 4, p a i x * p a j x = μ x * curvedMetric.mat x i j := by
    intro i j x hx
    obtain ⟨lam, R, hlam_pos, ⟨hR_orth, _⟩, hjac⟩ := hf_conf x (hint_sub hx)
    have hgram : (jacMat ft x).transpose * (jacMat ft x) =
        (lam0⁻¹ * lam) ^ 2 • curvedMetric.mat x := by
      rw [hft_jac x hx, hjac]
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [← sq, Matrix.mul_assoc, ← Matrix.mul_assoc R0 R0.transpose, hR0_mul', Matrix.one_mul]
      congr 1
      simpa [flatMetric] using hR_orth
    have hμ_val : μ x = (lam0⁻¹ * lam) ^ 2 := by
      have h11 := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 1 1) hgram
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        curvedMetric, Matrix.diagonal_apply, ↓reduceIte, gDiag] at h11
      have : (1 : Fin 4) ≠ 0 := by decide
      simp only [this, ↓reduceIte, mul_one] at h11
      rw [← h11]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hp_eq_jac a 1 x hx, sq]
    rw [hμ_val]
    have hij := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hgram
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at hij
    rw [← hij]
    refine Finset.sum_congr rfl fun a _ => by rw [hp_eq_jac a i x hx, hp_eq_jac a j x hx]
  have hp0 : ∀ a i, p a i 0 = if a = i then 1 else 0 := by
    intro a i
    rw [hp_eq_jac a i 0 h0_int, hft_jac0, Matrix.one_apply]
  have hμ0 : μ 0 = 1 := by
    simp [μ, hp0, Fin.sum_univ_four]
  -- First directional derivative identity on {y | ballFn y < 0}.
  have hfst_deriv_id : ∀ i j k, ∀ x ∈ {y : Fin 4 → ℝ | ballFn y < 0},
      ∑ a : Fin 4, (q a i k x * p a j x + p a i x * q a j k x) =
        fderiv ℝ μ x (eb k) * curvedMetric.mat x i j +
          μ x * fderiv ℝ (fun z => curvedMetric.mat z i j) x (eb k) := by
    intro i j k x hx
    have hnhds : {y : Fin 4 → ℝ | ballFn y < 0} ∈ nhds x := hint_open.mem_nhds hx
    have heq_ev : (fun y => ∑ a : Fin 4, p a i y * p a j y) =ᶠ[nhds x]
        (fun y => μ y * curvedMetric.mat y i j) :=
      Filter.eventually_of_mem hnhds (hconf_eq i j)
    have hfd_eq := congr_arg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (eb k)) heq_ev.fderiv_eq
    have hlhs : HasFDerivAt (fun y => ∑ a : Fin 4, p a i y * p a j y)
        (∑ a : Fin 4, (p a i x • fderiv ℝ (p a j) x + p a j x • fderiv ℝ (p a i) x)) x := by
      refine HasFDerivAt.fun_sum fun a _ => ?_
      have h1 := ((hp_smooth a i x hx).differentiableAt (by simp)).hasFDerivAt
      have h2 := ((hp_smooth a j x hx).differentiableAt (by simp)).hasFDerivAt
      exact h1.mul h2
    have hrhs : HasFDerivAt (fun y => μ y * curvedMetric.mat y i j)
        (μ x • fderiv ℝ (fun z => curvedMetric.mat z i j) x +
          curvedMetric.mat x i j • fderiv ℝ μ x) x :=
      ((hμ_smooth x hx).differentiableAt (by simp)).hasFDerivAt.mul
        ((curvedMetric.smooth_mat i j).contDiffAt.differentiableAt (by simp)).hasFDerivAt
    rw [hlhs.fderiv, hrhs.fderiv] at hfd_eq
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hfd_eq
    calc ∑ a : Fin 4, (q a i k x * p a j x + p a i x * q a j k x)
        = ∑ a : Fin 4, (p a i x * q a j k x + p a j x * q a i k x) := by
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = μ x * fderiv ℝ (fun z => curvedMetric.mat z i j) x (eb k) +
            curvedMetric.mat x i j * fderiv ℝ μ x (eb k) := hfd_eq
      _ = fderiv ℝ μ x (eb k) * curvedMetric.mat x i j +
            μ x * fderiv ℝ (fun z => curvedMetric.mat z i j) x (eb k) := by ring
  -- Evaluate Taylor coefficients at 0.
  let c : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a i k => q a i k 0
  let d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a i k l => fderiv ℝ (q a i k) 0 (eb l)
  let u : Fin 4 → ℝ := fun k => fderiv ℝ μ 0 (eb k)
  let v : Fin 4 → Fin 4 → ℝ := fun k l => fderiv ℝ (fun y => fderiv ℝ μ y (eb k)) 0 (eb l)
  have hq_symm : ∀ a i k, ∀ x ∈ {y : Fin 4 → ℝ | ballFn y < 0}, q a i k x = q a k i x := by
    intro a i k x hx
    have hcomp : ContDiffAt ℝ ∞ (fun y => ft y a) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).contDiff.contDiffAt).comp
        x (hft_smooth x hx)
    exact symm_snd_dir_deriv hcomp (eb i) (eb k)
  have hc_symm : ∀ a i k, c a i k = c a k i := fun a i k => hq_symm a i k 0 h0_int
  have hd_symm23 : ∀ a i k l, d a i k l = d a i l k := fun a i k l =>
    symm_snd_dir_deriv (hp_smooth a i 0 h0_int) (eb k) (eb l)
  have hd_symm12 : ∀ a i k l, d a i k l = d a k i l := by
    intro a i k l
    have hev : q a i k =ᶠ[nhds 0] q a k i :=
      Filter.eventually_of_mem (hint_open.mem_nhds h0_int) (hq_symm a i k)
    exact congr_arg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (eb l)) hev.fderiv_eq
  -- First-order relation at 0: c j i k + c i j k = u k * δ_{ij}.
  have hfst0 : ∀ i j k, c j i k + c i j k = if i = j then u k else 0 := by
    intro i j k
    have h := hfst_deriv_id i j k 0 h0_int
    have hg_fd0 : fderiv ℝ (fun z => curvedMetric.mat z i j) 0 (eb k) = 0 := by
      by_cases hij : i = j
      · subst hij
        simpa [curvedMetric, Matrix.diagonal_apply] using fst_deriv_gDiag_zero i k
      · have : (fun z : Fin 4 → ℝ => curvedMetric.mat z i j) = fun _ => 0 := by
          ext z; simp [curvedMetric, hij]
        simp [this]
    have hg0ij : curvedMetric.mat 0 i j = if i = j then 1 else 0 := by
      rw [hg0_eq, Matrix.one_apply]
    rw [hg_fd0, mul_zero, add_zero, hg0ij] at h
    have hlhs : ∑ a : Fin 4, (q a i k 0 * p a j 0 + p a i 0 * q a j k 0) = c j i k + c i j k := by
      rw [Finset.sum_add_distrib]
      simp [hp0, c]
    rw [hlhs] at h
    simpa [u] using h
  -- Solve for c via Koszul formula.
  have hc_koszul : ∀ a i j, c a i j =
      ((if j = a then u i else 0) + (if i = a then u j else 0) - (if i = j then u a else 0)) / 2 := by
    intro a i j
    have h1 := hfst0 j a i
    have h2 := hfst0 a i j
    have h3 := hfst0 i j a
    rw [hc_symm a j i, hc_symm j a i] at h1
    rw [hc_symm i a j] at h2
    have hsym_ia : (if a = i then u j else 0) = (if i = a then u j else 0) := by
      by_cases h : i = a
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hsym_ia] at h2
    linarith
  -- Second-order relation at 0: differentiate hfst_deriv_id in direction eb l.
  have hsnd0 : ∀ i j k l,
      d j i k l + d i j k l + ∑ a : Fin 4, (c a i k * c a j l + c a i l * c a j k) =
        (if i = j then v k l else 0) + (if i = 0 ∧ j = 0 ∧ k = 2 ∧ l = 2 then 2 else 0) := by
    intro i j k l
    have hev : (fun x => ∑ a : Fin 4, (q a i k x * p a j x + p a i x * q a j k x)) =ᶠ[nhds 0]
        (fun x => fderiv ℝ μ x (eb k) * curvedMetric.mat x i j +
          μ x * fderiv ℝ (fun z => curvedMetric.mat z i j) x (eb k)) :=
      Filter.eventually_of_mem (hint_open.mem_nhds h0_int) (hfst_deriv_id i j k)
    have hfd_eq := congr_arg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (eb l)) hev.fderiv_eq
    have hlhs : HasFDerivAt (fun x => ∑ a : Fin 4, (q a i k x * p a j x + p a i x * q a j k x))
        (∑ a : Fin 4,
          ((q a i k 0 • fderiv ℝ (p a j) 0 + p a j 0 • fderiv ℝ (q a i k) 0) +
           (p a i 0 • fderiv ℝ (q a j k) 0 + q a j k 0 • fderiv ℝ (p a i) 0))) 0 := by
      refine HasFDerivAt.fun_sum fun a _ => ?_
      have hqi := ((hq_smooth a i k 0 h0_int).differentiableAt (by simp)).hasFDerivAt
      have hpj := ((hp_smooth a j 0 h0_int).differentiableAt (by simp)).hasFDerivAt
      have hpi := ((hp_smooth a i 0 h0_int).differentiableAt (by simp)).hasFDerivAt
      have hqj := ((hq_smooth a j k 0 h0_int).differentiableAt (by simp)).hasFDerivAt
      exact (hqi.mul hpj).add (hpi.mul hqj)
    have hd_dμ : DifferentiableAt ℝ (fun y => fderiv ℝ μ y (eb k)) 0 :=
      (((ContinuousLinearMap.apply ℝ ℝ (eb k)).contDiff.contDiffAt).comp 0
        ((hμ_smooth 0 h0_int).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp))).differentiableAt
          (by simp)
    have hd_g : DifferentiableAt ℝ (fun y => curvedMetric.mat y i j) 0 :=
      (curvedMetric.smooth_mat i j).contDiffAt.differentiableAt (by simp)
    have hd_dg : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => curvedMetric.mat z i j) y (eb k)) 0 :=
      (((ContinuousLinearMap.apply ℝ ℝ (eb k)).contDiff.contDiffAt).comp 0
        ((curvedMetric.smooth_mat i j).contDiffAt.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞))
          (by simp))).differentiableAt (by simp)
    have hrhs : HasFDerivAt (fun x => fderiv ℝ μ x (eb k) * curvedMetric.mat x i j +
          μ x * fderiv ℝ (fun z => curvedMetric.mat z i j) x (eb k))
        ((fderiv ℝ μ 0 (eb k) • fderiv ℝ (fun y => curvedMetric.mat y i j) 0 +
          curvedMetric.mat 0 i j • fderiv ℝ (fun y => fderiv ℝ μ y (eb k)) 0) +
         (μ 0 • fderiv ℝ (fun y => fderiv ℝ (fun z => curvedMetric.mat z i j) y (eb k)) 0 +
          fderiv ℝ (fun z => curvedMetric.mat z i j) 0 (eb k) • fderiv ℝ μ 0)) 0 :=
      (hd_dμ.hasFDerivAt.mul hd_g.hasFDerivAt).add
        (((hμ_smooth 0 h0_int).differentiableAt (by simp)).hasFDerivAt.mul hd_dg.hasFDerivAt)
    rw [hlhs.fderiv, hrhs.fderiv] at hfd_eq
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hfd_eq
    have hg_fd0_k : fderiv ℝ (fun z => curvedMetric.mat z i j) 0 (eb k) = 0 := by
      by_cases hij : i = j
      · subst hij; simpa [curvedMetric, Matrix.diagonal_apply] using fst_deriv_gDiag_zero i k
      · have : (fun z : Fin 4 → ℝ => curvedMetric.mat z i j) = fun _ => 0 := by
          ext z; simp [curvedMetric, hij]
        simp [this]
    have hg_fd0_l : fderiv ℝ (fun z => curvedMetric.mat z i j) 0 (eb l) = 0 := by
      by_cases hij : i = j
      · subst hij; simpa [curvedMetric, Matrix.diagonal_apply] using fst_deriv_gDiag_zero i l
      · have : (fun z : Fin 4 → ℝ => curvedMetric.mat z i j) = fun _ => 0 := by
          ext z; simp [curvedMetric, hij]
        simp [this]
    have hg_snd0 : fderiv ℝ (fun y => fderiv ℝ (fun z => curvedMetric.mat z i j) y (eb k)) 0 (eb l) =
        if i = 0 ∧ j = 0 ∧ k = 2 ∧ l = 2 then 2 else 0 := by
      by_cases hij : i = j
      · subst hij
        have heq : (fun z : Fin 4 → ℝ => curvedMetric.mat z i i) = fun z => gDiag z i := by
          ext z; simp [curvedMetric]
        rw [heq, snd_deriv_gDiag_zero]
        by_cases h : i = 0 ∧ k = 2 ∧ l = 2 <;> simp_all
      · have heq : (fun z : Fin 4 → ℝ => curvedMetric.mat z i j) = fun _ => 0 := by
          ext z; simp [curvedMetric, hij]
        have hne : ¬ (i = 0 ∧ j = 0 ∧ k = 2 ∧ l = 2) := fun ⟨hi0, hj0, _⟩ => hij (hi0.trans hj0.symm)
        simp [heq, hne]
    have hg0ij : curvedMetric.mat 0 i j = if i = j then 1 else 0 := by
      rw [hg0_eq, Matrix.one_apply]
    rw [hg_fd0_k, hg_fd0_l, hg_snd0, hg0ij, hμ0] at hfd_eq
    have hlhs_simp :
        ∑ a : Fin 4, ((q a i k 0 * fderiv ℝ (p a j) 0 (eb l) + p a j 0 * fderiv ℝ (q a i k) 0 (eb l)) +
          (p a i 0 * fderiv ℝ (q a j k) 0 (eb l) + q a j k 0 * fderiv ℝ (p a i) 0 (eb l))) =
        d j i k l + d i j k l + ∑ a : Fin 4, (c a i k * c a j l + c a i l * c a j k) := by
      have hrearr : ∀ a : Fin 4,
          (q a i k 0 * fderiv ℝ (p a j) 0 (eb l) + p a j 0 * fderiv ℝ (q a i k) 0 (eb l)) +
            (p a i 0 * fderiv ℝ (q a j k) 0 (eb l) + q a j k 0 * fderiv ℝ (p a i) 0 (eb l)) =
          (p a j 0 * d a i k l + p a i 0 * d a j k l) + (c a i k * c a j l + c a i l * c a j k) := by
        intro a; dsimp [c, d, q]; ring
      simp_rw [hrearr, Finset.sum_add_distrib]
      simp [hp0]
    rw [hlhs_simp] at hfd_eq
    simpa [v] using hfd_eq
  -- Curvature combination E(i, j) := B(i,i,j,j) - B(i,j,j,i) - B(j,i,i,j) + B(j,j,i,i) = 0.
  let B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k l =>
    (if i = j then v k l else 0) + (if i = 0 ∧ j = 0 ∧ k = 2 ∧ l = 2 then 2 else 0) -
      ∑ a : Fin 4, (c a i k * c a j l + c a i l * c a j k)
  have hB_eq : ∀ i j k l, B i j k l = d j i k l + d i j k l := by
    intro i j k l; dsimp [B]; linarith [hsnd0 i j k l]
  have hE_zero : ∀ i j : Fin 4,
      B i i j j - B i j j i - B j i i j + B j j i i = 0 := by
    intro i j
    rw [hB_eq, hB_eq, hB_eq, hB_eq]
    have h1 : d i j j i = d i i j j := by
      rw [hd_symm23 i j j i, hd_symm12 i j i j]
    have h2 : d i j i j = d i i j j := hd_symm12 i j i j
    have h3 : d j i j i = d j j i i := by
      rw [hd_symm12 j i j i]
    have h4 : d j i i j = d j j i i := by
      rw [hd_symm23 j i i j, hd_symm12 j i j i]
    linarith
  -- Plug in the Weyl identity: E(0,2) + E(1,3) - E(0,1) - E(2,3) = 2 ≠ 0!
  have h02 := hE_zero 0 2
  have h13 := hE_zero 1 3
  have h01 := hE_zero 0 1
  have h23 := hE_zero 2 3
  simp only [B, Fin.sum_univ_four, hc_koszul, Fin.isValue, Fin.reduceEq,
    and_false, and_true, ↓reduceIte] at h02 h13 h01 h23
  ring_nf at h02 h13 h01 h23
  linarith

end Mo292695Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292695.main) := by
  intro hmain
  exact Mo292695Disproof.no_conformal_immersion
    (hmain 4 (by norm_num) 5 (by norm_num)
      Mo292695Disproof.unitBall4 Mo292695Disproof.unitBall4
      Mo292695Disproof.curvedMetric Mo292695Disproof.flatMetric
      Mo292695Disproof.energy_inf_eq_zero)
