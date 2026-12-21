import OMAReductions.R_mo_464253_R1

/-!
# Closed infinite proper subgroups of SO(n) and invariant abelian or simple Lie subalgebras

Given a proper infinite closed subgroup `H` of `SO(n)` (`n = 196883`), we construct its
Lie algebra `g = {X | forall t : R, exp (t * X) in H}` inside `so(n)` using the matrix
exponential via the operator-norm Banach algebra `(Fin n -> R) ->L[R] (Fin n -> R)`,
the inverse function theorem for `exp` at `0`, the Trotter product formula, and the
commutator product formula. Compactness of `SO(n)` and infinitude of `H` yield a nonzero
element of `g`, while Givens rotations show that `g = so(n)` forces `H = top`. Using the
Ad-invariant Frobenius inner product on `so(n)`, orthogonal complements of ideals of `g`
are ideals. If the center of `g` is nontrivial we take `L = center(g)` and `K = top`;
otherwise `g` has trivial center, every minimal nonzero ideal of `g` is simple, distinct
minimal nonzero ideals are pairwise orthogonal (hence at most `dim so(n) = n(n-1)/2`), and
taking `L` to be a minimal nonzero ideal with `K` its stabilizer in `H` gives the index bound.
-/

namespace OMA.Mo464253H3

open scoped BigOperators Topology
open Filter Set Metric Matrix

section GeneralN

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Op (n : ℕ) := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)
abbrev SOGrp (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℝ
abbrev soAlg (n : ℕ) := LieAlgebra.Orthogonal.so (Fin n) ℝ

local instance : LieRing (Mat n) := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ (Mat n) := LieAlgebra.ofAssociativeAlgebra
noncomputable local instance : NormedAlgebra ℚ (Op n) := NormedAlgebra.restrictScalars ℚ ℝ (Op n)

/- Part 1: Exponential, Trotter, and commutator formulas in Op n -/

private lemma hasStrictFDerivAt_exp_zero_op :
    HasStrictFDerivAt (NormedSpace.exp : Op n → Op n)
      ((ContinuousLinearEquiv.refl ℝ (Op n) : Op n ≃L[ℝ] Op n) : Op n →L[ℝ] Op n) (0 : Op n) := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := Op n)).hasStrictFDerivAt
  have heq : (continuousMultilinearCurryFin1 ℝ (Op n) (Op n)) (NormedSpace.expSeries ℝ (Op n) 1) =
      ((ContinuousLinearEquiv.refl ℝ (Op n) : Op n ≃L[ℝ] Op n) : Op n →L[ℝ] Op n) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [continuousMultilinearCurryFin1_apply]
    have hsnoc : (Fin.snoc (0 : Fin 0 → Op n) v : Fin 1 → Op n) = fun _ => v := by
      funext i; fin_cases i; rfl
    rw [hsnoc]
    have h1 : (NormedSpace.expSeries ℝ (Op n) 1) (fun _ => v) = ((1 : ℕ).factorial : ℝ)⁻¹ • v ^ 1 :=
      NormedSpace.expSeries_apply_eq v 1
    simpa using h1
  rwa [heq] at h

private lemma exp_smul_add_op (X : Op n) (s t : ℝ) :
    NormedSpace.exp ((s + t) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (t • X) := by
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute ((Commute.refl X).smul_left s |>.smul_right t)

private lemma exp_nsmul_op (k : ℕ) (X : Op n) :
    NormedSpace.exp ((k : ℝ) • X) = NormedSpace.exp X ^ k := by
  induction k with
  | zero => simp [NormedSpace.exp_zero]
  | succ k ih =>
    rw [Nat.cast_succ, exp_smul_add_op, ih, one_smul, pow_succ]

private lemma exp_neg_mul_op (X : Op n) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl X)),
    neg_add_cancel, NormedSpace.exp_zero]

private lemma exp_mul_neg_op (X : Op n) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl X)),
    add_neg_cancel, NormedSpace.exp_zero]

private lemma hasDerivAt_exp_smul_op (X : Op n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  have h2 : HasFDerivAt (NormedSpace.exp : Op n → Op n)
      (ContinuousLinearMap.id ℝ (Op n)) ((0 : ℝ) • X) := by
    simpa using (hasStrictFDerivAt_exp_zero_op (n := n)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt 0 h1
  simpa [Function.comp_def] using h3

private lemma hasDerivAt_exp_smul_at_op (X : Op n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) (X * NormedSpace.exp (t • X)) t := by
  have hsub : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h0 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X)) X ((fun s : ℝ => s - t) t) := by
    simpa [sub_self] using hasDerivAt_exp_smul_op X
  have hshift : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s - t) • X)) X t := by
    simpa [Function.comp_def] using
      HasDerivAt.scomp (g₁ := fun s : ℝ => NormedSpace.exp (s • X)) (h := fun s : ℝ => s - t) t h0 hsub
  have hmul := hshift.mul_const (NormedSpace.exp (t • X))
  refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← exp_smul_add_op, sub_add_cancel]

private lemma pow_tendsto_exp_op {A : ℕ → Op n} {k : ℕ → ℕ} {Z : Op n}
    (hk : Tendsto k atTop atTop)
    (hlim : Tendsto (fun m => (k m : ℝ) • (A m - 1)) atTop (𝓝 Z)) :
    Tendsto (fun m => A m ^ k m) atTop (𝓝 (NormedSpace.exp Z)) := by
  have hsf := hasStrictFDerivAt_exp_zero_op (n := n)
  let e := hsf.toOpenPartialHomeomorph (NormedSpace.exp : Op n → Op n)
  have hinv : HasStrictFDerivAt e.symm (ContinuousLinearMap.id ℝ (Op n)) (NormedSpace.exp (0 : Op n)) := by
    simpa [e, HasStrictFDerivAt.localInverse_def] using hsf.to_localInverse
  have h1eq : NormedSpace.exp (0 : Op n) = 1 := NormedSpace.exp_zero
  rw [h1eq] at hinv
  have hA1 : Tendsto A atTop (𝓝 (1 : Op n)) := by
    have hinvk : Tendsto (fun m => ((k m : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hk)
    have hsub : Tendsto (fun m => A m - 1) atTop (𝓝 (0 : Op n)) := by
      have h0 : Tendsto (fun m => ((k m : ℝ))⁻¹ • ((k m : ℝ) • (A m - 1))) atTop (𝓝 ((0 : ℝ) • Z)) :=
        hinvk.smul hlim
      rw [zero_smul] at h0
      refine h0.congr' ?_
      filter_upwards [hk.eventually_gt_atTop 0] with m hm
      have hm' : (k m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      rw [smul_smul, inv_mul_cancel₀ hm', one_smul]
    simpa using hsub.add_const (1 : Op n)
  have hL_o : (fun u : Op n => e.symm u - e.symm 1 - (u - 1)) =o[𝓝 (1 : Op n)] (fun u : Op n => u - 1) := by
    simpa using hinv.hasFDerivAt.isLittleO
  have hL1 : e.symm 1 = 0 := by
    rw [← h1eq]
    simpa [e, HasStrictFDerivAt.localInverse_def] using hsf.localInverse_apply_image
  have hkL : Tendsto (fun m => (k m : ℝ) • e.symm (A m)) atTop (𝓝 Z) := by
    have hcomp := hL_o.comp_tendsto hA1
    have hrem : Tendsto (fun m => (k m : ℝ) • (e.symm (A m) - (A m - 1))) atTop (𝓝 (0 : Op n)) := by
      rw [Asymptotics.isLittleO_iff] at hcomp
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hnorm : Tendsto (fun m => ‖(k m : ℝ) • (A m - 1)‖) atTop (𝓝 ‖Z‖) := hlim.norm
      have hbdd : ∀ᶠ m in atTop, ‖(k m : ℝ) • (A m - 1)‖ ≤ ‖Z‖ + 1 :=
        hnorm.eventually (ge_mem_nhds (by linarith))
      have hc : 0 < ε / (2 * (‖Z‖ + 1)) := by positivity
      filter_upwards [hcomp hc, hbdd] with m hm hb
      dsimp only [Function.comp_apply] at hm
      rw [hL1, sub_zero] at hm
      rw [dist_zero_right]
      calc
        ‖(k m : ℝ) • (e.symm (A m) - (A m - 1))‖
            = |(k m : ℝ)| * ‖e.symm (A m) - (A m - 1)‖ := norm_smul _ _
        _ ≤ |(k m : ℝ)| * (ε / (2 * (‖Z‖ + 1)) * ‖A m - 1‖) :=
            mul_le_mul_of_nonneg_left hm (abs_nonneg _)
        _ = ε / (2 * (‖Z‖ + 1)) * (|(k m : ℝ)| * ‖A m - 1‖) := by ring
        _ = ε / (2 * (‖Z‖ + 1)) * ‖(k m : ℝ) • (A m - 1)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ε / (2 * (‖Z‖ + 1)) * (‖Z‖ + 1) :=
            mul_le_mul_of_nonneg_left hb (le_of_lt hc)
        _ = ε / 2 := by
            have hpos : (‖Z‖ + 1) ≠ 0 := by positivity
            field_simp [hpos]
        _ < ε := by linarith
    have hsum := hrem.add hlim
    rw [zero_add] at hsum
    refine hsum.congr fun m => ?_
    rw [← smul_add, sub_add_cancel]
  have hexp_lim : Tendsto (fun m => NormedSpace.exp ((k m : ℝ) • e.symm (A m)))
      atTop (𝓝 (NormedSpace.exp Z)) :=
    (NormedSpace.exp_continuous.tendsto Z).comp hkL
  refine hexp_lim.congr' ?_
  have hmem_tgt : ∀ᶠ m in atTop, A m ∈ e.target :=
    hA1.eventually (e.open_target.mem_nhds (by
      rw [← h1eq]
      exact e.map_source hsf.mem_toOpenPartialHomeomorph_source))
  filter_upwards [hmem_tgt] with m hm
  rw [exp_nsmul_op]
  congr 1
  exact e.right_inv hm

private lemma trotter_formula_op (X Y : Op n) :
    Tendsto (fun m : ℕ => (NormedSpace.exp ((m : ℝ)⁻¹ • X) * NormedSpace.exp ((m : ℝ)⁻¹ • Y)) ^ m)
      atTop (𝓝 (NormedSpace.exp (X + Y))) := by
  refine pow_tendsto_exp_op tendsto_id ?_
  have hd : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp (s • Y)) (X + Y) 0 := by
    have h := (hasDerivAt_exp_smul_op X).mul (hasDerivAt_exp_smul_op Y)
    have h' : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp (s • Y))
        (X * NormedSpace.exp ((0 : ℝ) • Y) + NormedSpace.exp ((0 : ℝ) • X) * Y) 0 :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simpa [NormedSpace.exp_zero] using h'
  have hslope := hd.tendsto_slope_zero_right
  have hinv' : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
      Eventually.of_forall fun m => by
        show (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹
        positivity⟩
  have h2 := hslope.comp hinv'
  have hshift : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) •
      (NormedSpace.exp (((m + 1 : ℕ) : ℝ)⁻¹ • X) * NormedSpace.exp (((m + 1 : ℕ) : ℝ)⁻¹ • Y) - 1))
      atTop (𝓝 (X + Y)) := by
    refine h2.congr fun m => ?_
    simp [NormedSpace.exp_zero]
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

private lemma isBigO_cube_smul_cont {tail : ℝ → Op n} (hcont : Continuous tail) :
    (fun s : ℝ => (s ^ 3) • tail s) =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖tail 0‖ + 1, ?_⟩
  have hbdd : ∀ᶠ s in 𝓝 (0 : ℝ), ‖tail s‖ ≤ ‖tail 0‖ + 1 :=
    (hcont.continuousAt.norm).eventually (ge_mem_nhds (by linarith))
  filter_upwards [hbdd] with s hs
  rw [norm_smul]
  calc
    ‖s ^ 3‖ * ‖tail s‖ ≤ ‖s ^ 3‖ * (‖tail 0‖ + 1) :=
      mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = (‖tail 0‖ + 1) * ‖s ^ 3‖ := mul_comm _ _

private lemma exp_taylor2_op (X : Op n) :
    (fun s : ℝ => NormedSpace.exp (s • X) - (1 + s • X + ((s ^ 2) / 2) • (X * X))) =O[𝓝 (0 : ℝ)]
      (fun s : ℝ => s ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖X‖ ^ 3 * Real.exp ‖X‖, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • X)
  have hfin : (∑ i ∈ Finset.range 3, ((i.factorial : ℝ)⁻¹ • (s • X) ^ i)) =
      1 + s • X + ((s ^ 2) / 2) • (X * X) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h2 : ((2 : ℕ).factorial : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
      pow_zero, one_smul, pow_one, h2, pow_two, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [one_mul]
    congr 2
    ring
  have htail : HasSum (fun k : ℕ => (((k + 3).factorial : ℝ)⁻¹ • (s • X) ^ (k + 3)))
      (NormedSpace.exp (s • X) - (1 + s • X + ((s ^ 2) / 2) • (X * X))) := by
    rw [← hfin]
    exact (hasSum_nat_add_iff' 3).mpr hsum
  have hbound : ∀ k : ℕ, ‖(((k + 3).factorial : ℝ)⁻¹ • (s • X) ^ (k + 3))‖ ≤
      |s| ^ 3 * ‖X‖ ^ 3 * (‖X‖ ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Nat.cast_nonneg _)]
    have hpow : ‖(s • X) ^ (k + 3)‖ ≤ ‖s • X‖ ^ (k + 3) := norm_pow_le' _ (by omega)
    have hsmul : ‖s • X‖ = |s| * ‖X‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hfac : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hinv_le : ((k + 3).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ hfac_pos hfac
    have hs_pow : |s| ^ (k + 3) ≤ |s| ^ 3 := by
      rw [pow_add]
      have hk1 : |s| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (le_of_lt (by simpa using hs))
      nlinarith [pow_nonneg (abs_nonneg s) 3]
    calc
      ((k + 3).factorial : ℝ)⁻¹ * ‖(s • X) ^ (k + 3)‖
          ≤ (k.factorial : ℝ)⁻¹ * (|s| * ‖X‖) ^ (k + 3) := by
            refine mul_le_mul hinv_le ?_ (norm_nonneg _) (by positivity)
            rwa [← hsmul]
      _ = (k.factorial : ℝ)⁻¹ * (|s| ^ (k + 3) * ‖X‖ ^ (k + 3)) := by rw [mul_pow]
      _ ≤ (k.factorial : ℝ)⁻¹ * (|s| ^ 3 * (‖X‖ ^ k * ‖X‖ ^ 3)) := by
            rw [pow_add ‖X‖ k 3]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hs_pow
                (mul_nonneg (pow_nonneg (norm_nonneg X) k) (pow_nonneg (norm_nonneg X) 3)))
              (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = |s| ^ 3 * ‖X‖ ^ 3 * (‖X‖ ^ k / (k.factorial : ℝ)) := by ring
  have hsum_rhs : HasSum (fun k : ℕ => |s| ^ 3 * ‖X‖ ^ 3 * (‖X‖ ^ k / (k.factorial : ℝ)))
      (|s| ^ 3 * ‖X‖ ^ 3 * Real.exp ‖X‖) := by
    have hre := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).mul_left (|s| ^ 3 * ‖X‖ ^ 3)
    rw [← Real.exp_eq_exp_ℝ] at hre
    refine hre.congr_fun fun k => ?_
    simp [div_eq_inv_mul, smul_eq_mul]
  have hsumm_norm : Summable (fun k : ℕ => ‖(((k + 3).factorial : ℝ)⁻¹ • (s • X) ^ (k + 3))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_rhs.summable
  have hnorm_le : ‖NormedSpace.exp (s • X) - (1 + s • X + ((s ^ 2) / 2) • (X * X))‖ ≤
      |s| ^ 3 * ‖X‖ ^ 3 * Real.exp ‖X‖ := by
    have h1 := norm_tsum_le_tsum_norm hsumm_norm
    rw [htail.tsum_eq] at h1
    have h2 := Summable.tsum_le_tsum hbound hsumm_norm hsum_rhs.summable
    rw [hsum_rhs.tsum_eq] at h2
    exact le_trans h1 h2
  simpa [Real.norm_eq_abs, abs_pow, mul_comm, mul_left_comm, mul_assoc] using hnorm_le

private lemma exp_mul_taylor2_op (X Y : Op n) :
    (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) -
      (1 + s • (X + Y) + (s ^ 2) • ((1 / 2 : ℝ) • (X * X) + X * Y + (1 / 2 : ℝ) • (Y * Y))))
      =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
  let p (Z : Op n) (s : ℝ) : Op n := 1 + s • Z + ((s ^ 2) / 2) • (Z * Z)
  let r (Z : Op n) (s : ℝ) : Op n := NormedSpace.exp (s • Z) - p Z s
  have hr (Z : Op n) : r Z =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := exp_taylor2_op Z
  have hp_O1 (Z : Op n) : p Z =O[𝓝 (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) :=
    (show Continuous (p Z) by fun_prop).continuousAt.isBigO_one ℝ
  have hexp_O1 (Z : Op n) : (fun s : ℝ => NormedSpace.exp (s • Z)) =O[𝓝 (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) :=
    (show Continuous (fun s : ℝ => NormedSpace.exp (s • Z)) from
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).continuousAt.isBigO_one ℝ
  have hdiff : (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) - p X s * p Y s)
      =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
    have hid : ∀ s : ℝ, NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) - p X s * p Y s =
        r X s * NormedSpace.exp (s • Y) + p X s * r Y s := by
      intro s; simp only [r, sub_mul, mul_sub]; abel
    simp_rw [hid]
    have h1 : (fun s : ℝ => r X s * NormedSpace.exp (s • Y)) =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
      simpa using (hr X).mul (hexp_O1 Y)
    have h2 : (fun s : ℝ => p X s * r Y s) =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
      simpa using (hp_O1 X).mul (hr Y)
    exact h1.add h2
  have hpoly : (fun s : ℝ => p X s * p Y s -
      (1 + s • (X + Y) + (s ^ 2) • ((1 / 2 : ℝ) • (X * X) + X * Y + (1 / 2 : ℝ) • (Y * Y))))
      =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
    let tail (s : ℝ) : Op n :=
      (1 / 2 : ℝ) • (X * (Y * Y) + (X * X) * Y) + (s / 4) • ((X * X) * (Y * Y))
    have hid : ∀ s : ℝ, p X s * p Y s -
        (1 + s • (X + Y) + (s ^ 2) • ((1 / 2 : ℝ) • (X * X) + X * Y + (1 / 2 : ℝ) • (Y * Y))) =
        (s ^ 3) • tail s := by
      intro s
      simp only [p, tail, smul_add, add_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    simp_rw [hid]
    exact isBigO_cube_smul_cont (by fun_prop)
  have hsum := hdiff.add hpoly
  refine hsum.congr' (Eventually.of_forall fun s => by abel) (Eventually.of_forall fun _ => rfl)

private lemma commutator_formula_op (X Y : Op n) :
    Tendsto (fun m : ℕ =>
      (NormedSpace.exp ((m : ℝ)⁻¹ • X) * NormedSpace.exp ((m : ℝ)⁻¹ • Y) *
        NormedSpace.exp (-((m : ℝ)⁻¹ • X)) * NormedSpace.exp (-((m : ℝ)⁻¹ • Y))) ^ (m ^ 2))
      atTop (𝓝 (NormedSpace.exp (X * Y - Y * X))) := by
  have hsq_top : Tendsto (fun m : ℕ => m ^ 2) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m : ℕ => show m ≤ m ^ 2 by nlinarith) tendsto_id
  refine pow_tendsto_exp_op hsq_top ?_
  let f (s : ℝ) : Op n :=
    (NormedSpace.exp (s • X) * NormedSpace.exp (s • Y)) *
      (NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • (-Y)))
  let u : Op n := X + Y
  let v : Op n := (1 / 2 : ℝ) • (X * X) + X * Y + (1 / 2 : ℝ) • (Y * Y)
  let q1 (s : ℝ) : Op n := 1 + s • u + (s ^ 2) • v
  let q2 (s : ℝ) : Op n := 1 - s • u + (s ^ 2) • v
  have h1 : (fun s : ℝ => NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) - q1 s)
      =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := exp_mul_taylor2_op X Y
  have h2 : (fun s : ℝ => NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • (-Y)) - q2 s)
      =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
    have h := exp_mul_taylor2_op (-X) (-Y)
    refine h.congr' (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun _ => rfl)
    dsimp only
    have hneg1 : -X + -Y = -u := by simp only [u]; abel
    have hneg2 : (1 / 2 : ℝ) • ((-X) * (-X)) + (-X) * (-Y) + (1 / 2 : ℝ) • ((-Y) * (-Y)) = v :=
      ContinuousLinearMap.ext fun w => by simp [v]
    rw [hneg1, hneg2, smul_neg s u]
    simp only [q2]
    abel
  have hq1_O1 : q1 =O[𝓝 (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) :=
    (show Continuous q1 by fun_prop).continuousAt.isBigO_one ℝ
  have hf2_O1 : (fun s : ℝ => NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • (-Y)))
      =O[𝓝 (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) :=
    (show Continuous (fun s : ℝ => NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • (-Y))) from
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).mul
        (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))).continuousAt.isBigO_one ℝ
  have hdiff : (fun s : ℝ => f s - q1 s * q2 s) =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
    have hid : ∀ s : ℝ, f s - q1 s * q2 s =
        (NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) - q1 s) *
          (NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • (-Y))) +
        q1 s * (NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • (-Y)) - q2 s) := by
      intro s; simp only [f, sub_mul, mul_sub]; abel
    simp_rw [hid]
    have ha : (fun s : ℝ => (NormedSpace.exp (s • X) * NormedSpace.exp (s • Y) - q1 s) *
        (NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • (-Y)))) =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
      simpa using h1.mul hf2_O1
    have hb : (fun s : ℝ => q1 s * (NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • (-Y)) - q2 s))
        =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
      simpa using hq1_O1.mul h2
    exact ha.add hb
  have hpoly : (fun s : ℝ => q1 s * q2 s - 1 - (s ^ 2) • (X * Y - Y * X))
      =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
    let tail (s : ℝ) : Op n := (u * v - v * u) + s • (v * v)
    have huv : (2 : ℝ) • v - u * u = X * Y - Y * X := by
      simp only [u, v, add_mul, mul_add, smul_add, smul_smul]
      module
    have hid : ∀ s : ℝ, q1 s * q2 s - 1 - (s ^ 2) • (X * Y - Y * X) = (s ^ 3) • tail s := by
      intro s
      rw [← huv]
      simp only [q1, q2, tail, add_mul, mul_add, mul_sub,
        one_mul, mul_one, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    simp_rw [hid]
    exact isBigO_cube_smul_cont (by fun_prop)
  have hbigO : (fun s : ℝ => f s - 1 - (s ^ 2) • (X * Y - Y * X))
      =O[𝓝 (0 : ℝ)] (fun s : ℝ => s ^ 3) := by
    have hsum := hdiff.add hpoly
    refine hsum.congr' (Eventually.of_forall fun s => by abel) (Eventually.of_forall fun _ => rfl)
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨C, hC⟩ := hbigO
  have hinv0 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hrem0 : Tendsto (fun m : ℕ => ((m ^ 2 : ℕ) : ℝ) • (f ((m : ℝ)⁻¹) - 1) - (X * Y - Y * X))
      atTop (𝓝 (0 : Op n)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ m : ℕ in atTop, C * (m : ℝ)⁻¹ < ε := by
      have ht : Tendsto (fun m : ℕ => C * (m : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa using hinv0.const_mul C
      exact ht.eventually (gt_mem_nhds hε)
    filter_upwards [hinv0.eventually hC, Filter.eventually_gt_atTop (0 : ℕ), hsmall] with m hm hm0 hlt
    rw [dist_zero_right]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm0)
    have hrew : ((m ^ 2 : ℕ) : ℝ) • (f ((m : ℝ)⁻¹) - 1) - (X * Y - Y * X) =
        ((m : ℝ) ^ 2) • (f ((m : ℝ)⁻¹) - 1 - ((m : ℝ)⁻¹ ^ 2) • (X * Y - Y * X)) := by
      have h1' : (m : ℝ) ^ 2 * (m : ℝ)⁻¹ ^ 2 = 1 := by field_simp [hmR]
      rw [Nat.cast_pow, smul_sub ((m : ℝ) ^ 2) (f ((m : ℝ)⁻¹) - 1), smul_smul, h1', one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hm_bound : ‖f ((m : ℝ)⁻¹) - 1 - ((m : ℝ)⁻¹ ^ 2) • (X * Y - Y * X)‖ ≤
        C * |(m : ℝ)⁻¹ ^ 3| := by simpa [Real.norm_eq_abs] using hm
    calc
      (m : ℝ) ^ 2 * ‖f ((m : ℝ)⁻¹) - 1 - ((m : ℝ)⁻¹ ^ 2) • (X * Y - Y * X)‖
          ≤ (m : ℝ) ^ 2 * (C * |(m : ℝ)⁻¹ ^ 3|) :=
            mul_le_mul_of_nonneg_left hm_bound (sq_nonneg _)
      _ = C * (m : ℝ)⁻¹ := by
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹ ^ 3)]
            field_simp [hmR]
      _ < ε := hlt
  have hfinal := hrem0.add_const (X * Y - Y * X)
  rw [zero_add] at hfinal
  refine hfinal.congr fun m => ?_
  simp only [f, sub_add_cancel, smul_neg, mul_assoc]

/- Part 2: Matrix bridge to Op n, compactness of SO(n), and lieAlg -/

private noncomputable def toOp (A : Mat n) : Op n :=
  (Matrix.toLin' A).toContinuousLinearMap

private noncomputable def ofOp (T : Op n) : Mat n :=
  Matrix.toLin'.symm T.toLinearMap

private lemma toOp_ofOp (T : Op n) : toOp (ofOp T) = T := by
  refine ContinuousLinearMap.ext fun v => ?_
  change (Matrix.toLin' (Matrix.toLin'.symm T.toLinearMap)) v = T v
  rw [LinearEquiv.apply_symm_apply]
  rfl

private lemma ofOp_toOp (A : Mat n) : ofOp (toOp A) = A := by
  change Matrix.toLin'.symm (Matrix.toLin' A) = A
  exact Matrix.toLin'.symm_apply_apply A

private lemma toOp_zero : toOp (0 : Mat n) = 0 := by ext v; simp [toOp]
private lemma toOp_one : toOp (1 : Mat n) = 1 := by ext v; simp [toOp]
private lemma toOp_add (A B : Mat n) : toOp (A + B) = toOp A + toOp B := by ext v; simp [toOp]
private lemma toOp_sub (A B : Mat n) : toOp (A - B) = toOp A - toOp B := by ext v; simp [toOp]
private lemma toOp_neg (A : Mat n) : toOp (-A) = -toOp A := by ext v; simp [toOp]
private lemma toOp_smul (c : ℝ) (A : Mat n) : toOp (c • A) = c • toOp A := by ext v; simp [toOp]
private lemma toOp_mul (A B : Mat n) : toOp (A * B) = toOp A * toOp B := by
  ext v; simp [toOp, ContinuousLinearMap.mul_def]
private lemma toOp_pow (A : Mat n) (k : ℕ) : toOp (A ^ k) = toOp A ^ k := by
  induction k with
  | zero => exact toOp_one
  | succ k ih => rw [pow_succ, toOp_mul, ih, pow_succ]

private lemma ofOp_one : ofOp (1 : Op n) = 1 := by rw [← toOp_one, ofOp_toOp]
private lemma ofOp_mul (S T : Op n) : ofOp (S * T) = ofOp S * ofOp T := by
  rw [← toOp_ofOp S, ← toOp_ofOp T, ← toOp_mul, ofOp_toOp, ofOp_toOp, ofOp_toOp]
private lemma ofOp_pow (T : Op n) (k : ℕ) : ofOp (T ^ k) = ofOp T ^ k := by
  rw [← toOp_ofOp T, ← toOp_pow, ofOp_toOp, ofOp_toOp]
private lemma ofOp_add (S T : Op n) : ofOp (S + T) = ofOp S + ofOp T := by
  rw [← toOp_ofOp S, ← toOp_ofOp T, ← toOp_add, ofOp_toOp, ofOp_toOp, ofOp_toOp]
private lemma ofOp_smul (c : ℝ) (T : Op n) : ofOp (c • T) = c • ofOp T := by
  rw [← toOp_ofOp T, ← toOp_smul, ofOp_toOp, ofOp_toOp]

private noncomputable def toOpLinear : Mat n →ₗ[ℝ] Op n where
  toFun := toOp
  map_add' := toOp_add
  map_smul' := toOp_smul

private noncomputable def ofOpLinear : Op n →ₗ[ℝ] Mat n where
  toFun := ofOp
  map_add' := ofOp_add
  map_smul' := ofOp_smul

private lemma continuous_toOp : Continuous (toOp : Mat n → Op n) :=
  toOpLinear.continuous_of_finiteDimensional

private lemma continuous_ofOp : Continuous (ofOp : Op n → Mat n) :=
  ofOpLinear.continuous_of_finiteDimensional

private noncomputable def expM (X : Mat n) : Mat n :=
  ofOp (NormedSpace.exp (toOp X))

private lemma expM_zero : expM (0 : Mat n) = 1 := by
  simp [expM, toOp_zero, NormedSpace.exp_zero, ofOp_one]

private lemma expM_nsmul (k : ℕ) (X : Mat n) :
    expM ((k : ℝ) • X) = expM X ^ k := by
  simp only [expM, toOp_smul, exp_nsmul_op, ofOp_pow]

private lemma expM_neg_mul (X : Mat n) : expM (-X) * expM X = 1 := by
  simp only [expM, toOp_neg, ← ofOp_mul, exp_neg_mul_op, ofOp_one]

private lemma star_eq_transpose_real (A : Mat n) : star A = Aᵀ := by
  ext i j
  simp

private lemma mem_SOGrp_iff (A : Mat n) :
    A ∈ SOGrp n ↔ (A * Aᵀ = 1 ∧ Aᵀ * A = 1) ∧ A.det = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rintro ⟨hu, hdet⟩
    have h1 : A * Aᵀ = 1 := by simpa [star_eq_transpose_real] using Matrix.mem_unitaryGroup_iff.mp hu
    have h2 : Aᵀ * A = 1 := by simpa [star_eq_transpose_real] using Matrix.mem_unitaryGroup_iff'.mp hu
    exact ⟨⟨h1, h2⟩, hdet⟩
  · rintro ⟨⟨h1, _⟩, hdet⟩
    exact ⟨Matrix.mem_unitaryGroup_iff.mpr (by simpa [star_eq_transpose_real] using h1), hdet⟩

private lemma isClosed_SOGrp : IsClosed (SOGrp n : Set (Mat n)) := by
  have h1 : IsClosed {A : Mat n | A * Aᵀ = 1} :=
    isClosed_eq (continuous_id.mul continuous_id.matrix_transpose) continuous_const
  have h2 : IsClosed {A : Mat n | A.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have heq : (SOGrp n : Set (Mat n)) = {A : Mat n | A * Aᵀ = 1} ∩ {A : Mat n | A.det = 1} := by
    ext A
    simp only [SetLike.mem_coe, mem_SOGrp_iff, mem_inter_iff]
    constructor
    · rintro ⟨⟨h, _⟩, hd⟩; exact ⟨h, hd⟩
    · rintro ⟨h, hd⟩
      have hu : A ∈ Matrix.unitaryGroup (Fin n) ℝ :=
        Matrix.mem_unitaryGroup_iff.mpr (by simpa [star_eq_transpose_real] using h)
      have h' : Aᵀ * A = 1 := by simpa [star_eq_transpose_real] using Matrix.mem_unitaryGroup_iff'.mp hu
      exact ⟨⟨h, h'⟩, hd⟩
  rw [heq]
  exact h1.inter h2

private lemma isCompact_SOGrp : IsCompact (SOGrp n : Set (Mat n)) := by
  let box : Set (Mat n) := Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset isClosed_SOGrp fun A hA i _ j _ => ?_
  have hmul : A * Aᵀ = 1 := ((mem_SOGrp_iff A).mp hA).1.1
  have hdiag : ∑ k : Fin n, A i k * A i k = 1 := by
    have h1 : (A * Aᵀ) i i = 1 := by rw [hmul]; simp
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using h1
  have hle : A i j * A i j ≤ ∑ k : Fin n, A i k * A i k :=
    Finset.single_le_sum (f := fun k => A i k * A i k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [hdiag] at hle
  exact ⟨by nlinarith, by nlinarith⟩

private lemma expM_conj_SOGrp (g : SOGrp n) (X : Mat n) :
    expM (g.val * X * (g⁻¹).val) = g.val * expM X * (g⁻¹).val := by
  have hm1 : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hm2 : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have hmul1 : toOp g.val * toOp (g⁻¹).val = 1 := by rw [← toOp_mul, hm1, toOp_one]
  have hmul2 : toOp (g⁻¹).val * toOp g.val = 1 := by rw [← toOp_mul, hm2, toOp_one]
  let φ : Op n →+* Op n :=
    { toFun := fun T => toOp g.val * T * toOp (g⁻¹).val
      map_one' := by simp [hmul1]
      map_mul' := fun S T => by
        calc
          toOp g.val * (S * T) * toOp (g⁻¹).val
              = toOp g.val * S * (1 * T) * toOp (g⁻¹).val := by simp [mul_assoc]
          _ = toOp g.val * S * (toOp (g⁻¹).val * toOp g.val * T) * toOp (g⁻¹).val := by rw [hmul2]
          _ = (toOp g.val * S * toOp (g⁻¹).val) * (toOp g.val * T * toOp (g⁻¹).val) := by
                simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun S T => by simp [mul_add, add_mul] }
  have hcont : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  have h := (NormedSpace.map_exp φ hcont (toOp X)).symm
  simp only [expM, toOp_mul]
  change ofOp (NormedSpace.exp (φ (toOp X))) = g.val * ofOp (NormedSpace.exp (toOp X)) * (g⁻¹).val
  rw [h]
  change ofOp (toOp g.val * NormedSpace.exp (toOp X) * toOp (g⁻¹).val) = _
  rw [ofOp_mul, ofOp_mul, ofOp_toOp, ofOp_toOp]

private noncomputable def transposeOp : Op n →L[ℝ] Op n :=
  { toFun := fun T => toOp (ofOp T)ᵀ
    map_add' := fun S T => by rw [ofOp_add, Matrix.transpose_add, toOp_add]
    map_smul' := fun c T => by
      simp only [RingHom.id_apply]
      rw [ofOp_smul, Matrix.transpose_smul, toOp_smul]
    cont := continuous_toOp.comp (continuous_id.matrix_transpose.comp continuous_ofOp) }

private lemma mem_so_of_expM_mem_SOGrp {X : Mat n}
    (h : ∀ t : ℝ, expM (t • X) ∈ SOGrp n) : X ∈ soAlg n := by
  rw [LieAlgebra.Orthogonal.mem_so]
  have hprod : (fun t : ℝ => transposeOp (NormedSpace.exp (t • toOp X)) *
      NormedSpace.exp (t • toOp X)) = fun _ => (1 : Op n) := by
    funext t
    have h1 : (expM (t • X))ᵀ * expM (t • X) = 1 := ((mem_SOGrp_iff _).mp (h t)).1.2
    have h2 : toOp ((expM (t • X))ᵀ * expM (t • X)) = 1 := by rw [h1, toOp_one]
    rw [toOp_mul] at h2
    simpa only [transposeOp, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      expM, toOp_smul, toOp_ofOp] using h2
  have hd1 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • toOp X)) (toOp X) 0 :=
    hasDerivAt_exp_smul_op (toOp X)
  have hd2 : HasDerivAt (fun t : ℝ => transposeOp (NormedSpace.exp (t • toOp X)))
      (transposeOp (toOp X)) 0 := by
    simpa [Function.comp_def] using transposeOp.hasFDerivAt.comp_hasDerivAt 0 hd1
  have hdmul : HasDerivAt (fun t : ℝ => transposeOp (NormedSpace.exp (t • toOp X)) *
      NormedSpace.exp (t • toOp X))
      (transposeOp (toOp X) * NormedSpace.exp ((0 : ℝ) • toOp X) +
        transposeOp (NormedSpace.exp ((0 : ℝ) • toOp X)) * toOp X) 0 :=
    (hd2.mul hd1).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  rw [hprod] at hdmul
  have hz : transposeOp (toOp X) * NormedSpace.exp ((0 : ℝ) • toOp X) +
      transposeOp (NormedSpace.exp ((0 : ℝ) • toOp X)) * toOp X = 0 :=
    hdmul.unique (hasDerivAt_const (0 : ℝ) (1 : Op n))
  simp only [zero_smul, NormedSpace.exp_zero, mul_one] at hz
  have ht1 : transposeOp (1 : Op n) = 1 := by
    change toOp (ofOp (1 : Op n))ᵀ = 1
    rw [ofOp_one, Matrix.transpose_one, toOp_one]
  rw [ht1, one_mul] at hz
  have htx : transposeOp (toOp X) = toOp (Xᵀ) := by
    change toOp (ofOp (toOp X))ᵀ = toOp (Xᵀ)
    rw [ofOp_toOp]
  rw [htx, ← toOp_add] at hz
  have hzM : Xᵀ + X = 0 := by
    have := congrArg ofOp hz
    rw [ofOp_toOp] at this
    simpa [← toOp_zero, ofOp_toOp] using this
  exact eq_neg_of_add_eq_zero_left hzM

private lemma trotter_expM (X Y : Mat n) :
    Tendsto (fun m : ℕ => (expM ((m : ℝ)⁻¹ • X) * expM ((m : ℝ)⁻¹ • Y)) ^ m)
      atTop (𝓝 (expM (X + Y))) := by
  have h := (continuous_ofOp.tendsto _).comp (trotter_formula_op (toOp X) (toOp Y))
  rw [← toOp_add] at h
  refine h.congr fun m => ?_
  simp only [Function.comp_apply, expM, toOp_smul, ofOp_pow, ofOp_mul]

private lemma commutator_expM (X Y : Mat n) :
    Tendsto (fun m : ℕ =>
      (expM ((m : ℝ)⁻¹ • X) * expM ((m : ℝ)⁻¹ • Y) *
        expM (-((m : ℝ)⁻¹ • X)) * expM (-((m : ℝ)⁻¹ • Y))) ^ (m ^ 2))
      atTop (𝓝 (expM (X * Y - Y * X))) := by
  have h := (continuous_ofOp.tendsto _).comp (commutator_formula_op (toOp X) (toOp Y))
  have hrew : toOp X * toOp Y - toOp Y * toOp X = toOp (X * Y - Y * X) := by
    rw [toOp_sub, toOp_mul, toOp_mul]
  rw [hrew] at h
  refine h.congr fun m => ?_
  simp only [Function.comp_apply, expM, toOp_neg, toOp_smul, ofOp_pow, ofOp_mul]

private def Hset (H : Subgroup (SOGrp n)) : Set (Mat n) :=
  Subtype.val '' (H : Set (SOGrp n))

private lemma one_mem_Hset (H : Subgroup (SOGrp n)) : (1 : Mat n) ∈ Hset H :=
  ⟨1, H.one_mem, rfl⟩

private lemma mul_mem_Hset (H : Subgroup (SOGrp n)) {A B : Mat n}
    (hA : A ∈ Hset H) (hB : B ∈ Hset H) : A * B ∈ Hset H := by
  rcases hA with ⟨a, ha, rfl⟩
  rcases hB with ⟨b, hb, rfl⟩
  exact ⟨a * b, H.mul_mem ha hb, rfl⟩

private lemma pow_mem_Hset (H : Subgroup (SOGrp n)) {A : Mat n}
    (hA : A ∈ Hset H) (k : ℕ) : A ^ k ∈ Hset H := by
  induction k with
  | zero => simpa using one_mem_Hset H
  | succ k ih => rw [pow_succ]; exact mul_mem_Hset H ih hA

private lemma isClosed_Hset {H : Subgroup (SOGrp n)} (hH : IsClosed (H : Set (SOGrp n))) :
    IsClosed (Hset H) :=
  (isClosed_SOGrp.isClosedMap_subtype_val) (H : Set (SOGrp n)) hH

private lemma isCompact_Hset {H : Subgroup (SOGrp n)} (hH : IsClosed (H : Set (SOGrp n))) :
    IsCompact (Hset H) :=
  isCompact_SOGrp.of_isClosed_subset (isClosed_Hset hH) (by rintro _ ⟨g, _, rfl⟩; exact g.property)

private noncomputable def lieAlg (H : Subgroup (SOGrp n)) (hH : IsClosed (H : Set (SOGrp n))) :
    LieSubalgebra ℝ (Mat n) where
  carrier := {X : Mat n | ∀ t : ℝ, expM (t • X) ∈ Hset H}
  zero_mem' := fun t => by simp [expM_zero, one_mem_Hset]
  add_mem' := fun {X Y} hX hY t => by
    have hlim := trotter_expM (t • X) (t • Y)
    rw [← smul_add] at hlim
    refine (isClosed_Hset hH).mem_of_tendsto hlim (Eventually.of_forall fun m => ?_)
    refine pow_mem_Hset H (mul_mem_Hset H ?_ ?_) m
    · rw [smul_smul]; exact hX _
    · rw [smul_smul]; exact hY _
  smul_mem' := fun c {X} hX t => by
    rw [smul_smul]; exact hX (t * c)
  lie_mem' := fun {X Y} hX hY t => by
    change expM (t • (X * Y - Y * X)) ∈ Hset H
    by_cases ht : 0 ≤ t
    · let s := Real.sqrt t
      have hs : s * s = t := Real.mul_self_sqrt ht
      have hlim := commutator_expM (s • X) (s • Y)
      have heq : (s • X) * (s • Y) - (s • Y) * (s • X) = t • (X * Y - Y * X) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hs, smul_sub]
      rw [heq] at hlim
      refine (isClosed_Hset hH).mem_of_tendsto hlim (Eventually.of_forall fun m => ?_)
      refine pow_mem_Hset H (mul_mem_Hset H (mul_mem_Hset H (mul_mem_Hset H ?_ ?_) ?_) ?_) (m ^ 2)
      · rw [smul_smul]; exact hX _
      · rw [smul_smul]; exact hY _
      · rw [← neg_smul, smul_smul]; exact hX _
      · rw [← neg_smul, smul_smul]; exact hY _
    · push Not at ht
      let s := Real.sqrt (-t)
      have hs : s * s = -t := Real.mul_self_sqrt (by linarith)
      have hlim := commutator_expM (s • Y) (s • X)
      have heq : (s • Y) * (s • X) - (s • X) * (s • Y) = t • (X * Y - Y * X) := by
        calc
          (s • Y) * (s • X) - (s • X) * (s • Y)
              = (s * s) • (Y * X - X * Y) := by
                simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
          _ = (-t) • (Y * X - X * Y) := by rw [hs]
          _ = t • (-(Y * X - X * Y)) := by rw [neg_smul, smul_neg]
          _ = t • (X * Y - Y * X) := by rw [neg_sub]
      rw [heq] at hlim
      refine (isClosed_Hset hH).mem_of_tendsto hlim (Eventually.of_forall fun m => ?_)
      refine pow_mem_Hset H (mul_mem_Hset H (mul_mem_Hset H (mul_mem_Hset H ?_ ?_) ?_) ?_) (m ^ 2)
      · rw [smul_smul]; exact hY _
      · rw [smul_smul]; exact hX _
      · rw [← neg_smul, smul_smul]; exact hY _
      · rw [← neg_smul, smul_smul]; exact hX _

private lemma lieAlg_le_so (H : Subgroup (SOGrp n)) (hH : IsClosed (H : Set (SOGrp n))) :
    (lieAlg H hH).toSubmodule ≤ (soAlg n).toSubmodule := by
  intro X hX
  exact mem_so_of_expM_mem_SOGrp fun t => by
    rcases hX t with ⟨g, _, hg⟩
    rw [← hg]
    exact g.property

private lemma lieAlg_conj_mem (H : Subgroup (SOGrp n)) (hH : IsClosed (H : Set (SOGrp n)))
    (g : H) {X : Mat n} (hX : X ∈ lieAlg H hH) :
    g.val.val * X * (g.val⁻¹).val ∈ lieAlg H hH := by
  intro t
  have h1 : t • (g.val.val * X * (g.val⁻¹).val) = g.val.val * (t • X) * (g.val⁻¹).val := by
    simp
  rw [h1, expM_conj_SOGrp]
  rcases hX t with ⟨a, ha, haeq⟩
  rw [← haeq]
  exact ⟨g.val * a * g.val⁻¹, H.mul_mem (H.mul_mem g.property ha) (H.inv_mem g.property), rfl⟩

/- Part 3: Infinite H implies lieAlg H != bot -/

private lemma expM_zsmul_eq (g : SOGrp n) (X : Mat n) (hX : expM X = g.val)
    (z : ℤ) : expM ((z : ℝ) • X) = (g ^ z).val := by
  cases z with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, expM_nsmul, hX]
    rfl
  | negSucc k =>
    have hinv : expM (-X) = (g⁻¹).val := by
      have h1 : expM (-X) * g.val = 1 := by rw [← hX]; exact expM_neg_mul X
      have h2 : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
      calc
        expM (-X) = expM (-X) * 1 := (Matrix.mul_one _).symm
        _ = expM (-X) * (g.val * (g⁻¹).val) := by rw [h2]
        _ = (expM (-X) * g.val) * (g⁻¹).val := (Matrix.mul_assoc _ _ _).symm
        _ = (g⁻¹).val := by rw [h1, Matrix.one_mul]
    have hcast : ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, neg_smul, ← smul_neg, expM_nsmul, hinv, zpow_negSucc]
    have hpow : ∀ m : ℕ, ((g ^ m)⁻¹).val = ((g⁻¹).val) ^ m := by
      intro m
      rw [← inv_pow]
      rfl
    exact (hpow (k + 1)).symm

private lemma lieAlg_ne_bot (H : Subgroup (SOGrp n)) (hH : IsClosed (H : Set (SOGrp n)))
    (hinf : Infinite H) : (lieAlg H hH).toSubmodule ≠ ⊥ := by
  have hinf_set : (H : Set (SOGrp n)).Infinite := Set.infinite_coe_iff.mp hinf
  have hinf_Hset : (Hset H).Infinite := hinf_set.image (Subtype.val_injective.injOn)
  let emb : ℕ ↪ Hset H := hinf_Hset.natEmbedding
  have hcomp_op : IsCompact (toOp '' Hset H) := (isCompact_Hset hH).image continuous_toOp
  obtain ⟨b₀, hb₀, ψ, hψ_mono, hψ_lim_op⟩ :=
    hcomp_op.tendsto_subseq (x := fun k => toOp (emb k).val) (fun k => ⟨(emb k).val, (emb k).property, rfl⟩)
  obtain ⟨a₀, ha₀, rfl⟩ := hb₀
  have hψ_lim : Tendsto (fun k => (emb (ψ k)).val) atTop (𝓝 a₀) := by
    have h := (continuous_ofOp.tendsto (toOp a₀)).comp hψ_lim_op
    simpa [Function.comp_def, ofOp_toOp] using h
  have hemb_inj : Function.Injective (fun k => ((emb (ψ k) : Hset H) : Mat n)) :=
    Subtype.val_injective.comp (emb.injective.comp hψ_mono.injective)
  have hev_ne : ∀ᶠ k in atTop, ((emb (ψ k) : Hset H) : Mat n) ≠ a₀ := by
    by_cases hex : ∃ k₀, ((emb (ψ k₀) : Hset H) : Mat n) = a₀
    · obtain ⟨k₀, hk₀⟩ := hex
      filter_upwards [Filter.eventually_gt_atTop k₀] with k hk heq
      have := hemb_inj (heq.trans hk₀.symm)
      omega
    · push Not at hex
      exact Eventually.of_forall hex
  obtain ⟨g₀, hg₀, rfl⟩ := ha₀
  choose g hg_mem hg_val using fun k => (emb (ψ k)).property
  let h : ℕ → SOGrp n := fun k => g k * g₀⁻¹
  have hh_mem : ∀ k, h k ∈ H := fun k => H.mul_mem (hg_mem k) (H.inv_mem hg₀)
  have hh_lim : Tendsto (fun k => toOp (h k).val) atTop (𝓝 (1 : Op n)) := by
    have h1 : Tendsto (fun k => (g k).val * (g₀⁻¹).val) atTop (𝓝 (g₀.val * (g₀⁻¹).val)) :=
      (hψ_lim.congr fun k => (hg_val k).symm).mul tendsto_const_nhds
    have hmul : g₀.val * (g₀⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g₀)
    have h2 : Tendsto (fun k => (h k).val) atTop (𝓝 (1 : Mat n)) := by simpa [h, hmul] using h1
    simpa [Function.comp_def, toOp_one] using (continuous_toOp.tendsto (1 : Mat n)).comp h2
  have hh_ne : ∀ᶠ k in atTop, toOp (h k).val ≠ 1 := by
    filter_upwards [hev_ne] with k hk heq
    apply hk
    have hval1 : (g k).val * (g₀⁻¹).val = 1 := by
      have := congrArg ofOp heq
      rwa [ofOp_toOp, ofOp_one] at this
    rw [← hg_val k]
    have h2 : (g₀⁻¹).val * g₀.val = 1 := congrArg Subtype.val (inv_mul_cancel g₀)
    calc
      (g k).val = (g k).val * ((g₀⁻¹).val * g₀.val) := by rw [h2, Matrix.mul_one]
      _ = ((g k).val * (g₀⁻¹).val) * g₀.val := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * g₀.val := by rw [hval1]
      _ = g₀.val := Matrix.one_mul _
  have hsf := hasStrictFDerivAt_exp_zero_op (n := n)
  let e := hsf.toOpenPartialHomeomorph (NormedSpace.exp : Op n → Op n)
  have he0 : e 0 = 1 := NormedSpace.exp_zero
  have hL1 : e.symm 1 = 0 := by
    simpa [he0] using e.left_inv hsf.mem_toOpenPartialHomeomorph_source
  have hmem_tgt : ∀ᶠ k in atTop, toOp (h k).val ∈ e.target :=
    hh_lim.eventually (e.open_target.mem_nhds (by
      rw [← he0]; exact e.map_source hsf.mem_toOpenPartialHomeomorph_source))
  let X : ℕ → Op n := fun k => e.symm (toOp (h k).val)
  have hX_lim : Tendsto X atTop (𝓝 (0 : Op n)) := by
    have hcont : ContinuousAt e.symm 1 := by
      rw [← he0]
      exact e.continuousAt_symm (e.map_source hsf.mem_toOpenPartialHomeomorph_source)
    simpa [Function.comp_def, X, hL1] using hcont.tendsto.comp hh_lim
  have hX_exp : ∀ᶠ k in atTop, NormedSpace.exp (X k) = toOp (h k).val := by
    filter_upwards [hmem_tgt] with k hk
    exact e.right_inv hk
  have hX_ne : ∀ᶠ k in atTop, X k ≠ 0 := by
    filter_upwards [hX_exp, hh_ne] with k hexp hne hzero
    apply hne
    rw [← hexp, hzero, NormedSpace.exp_zero]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hX_exp.and hX_ne)
  let X' : ℕ → Op n := fun k => X (k + K)
  let h' : ℕ → SOGrp n := fun k => h (k + K)
  have hX'_exp : ∀ k, NormedSpace.exp (X' k) = toOp (h' k).val := fun k => (hK (k + K) (by omega)).1
  have hX'_ne : ∀ k, X' k ≠ 0 := fun k => (hK (k + K) (by omega)).2
  have hX'_lim : Tendsto X' atTop (𝓝 (0 : Op n)) := hX_lim.comp (tendsto_add_atTop_nat K)
  let Y : ℕ → Op n := fun k => ‖X' k‖⁻¹ • X' k
  have hY_norm : ∀ k, ‖Y k‖ = 1 := fun k => by
    have hpos : 0 < ‖X' k‖ := norm_pos_iff.mpr (hX'_ne k)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hY_mem : ∀ k, Y k ∈ Metric.closedBall (0 : Op n) 1 := fun k => by
    rw [Metric.mem_closedBall, dist_zero_right, hY_norm k]
  obtain ⟨Y₀, _, τ, hτ_mono, hτ_lim⟩ :=
    (isCompact_closedBall (0 : Op n) 1).tendsto_subseq hY_mem
  have hY₀_norm : ‖Y₀‖ = 1 := by
    have h1 : Tendsto (fun k => ‖Y (τ k)‖) atTop (𝓝 ‖Y₀‖) := hτ_lim.norm
    have h2 : Tendsto (fun k => ‖Y (τ k)‖) atTop (𝓝 (1 : ℝ)) := by
      simp only [hY_norm]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hY₀_ne : ofOp Y₀ ≠ 0 := fun h0 => by
    have h1 : Y₀ = 0 := by rw [← toOp_ofOp Y₀, h0, toOp_zero]
    rw [h1, norm_zero] at hY₀_norm; norm_num at hY₀_norm
  have hY₀_mem : ofOp Y₀ ∈ lieAlg H hH := by
    intro t
    let r : ℕ → ℝ := fun k => ‖X' (τ k)‖
    let m : ℕ → ℤ := fun k => ⌊t / r k⌋
    have hr_pos : ∀ k, 0 < r k := fun k => norm_pos_iff.mpr (hX'_ne (τ k))
    have hr_lim : Tendsto r atTop (𝓝 (0 : ℝ)) := by
      simpa [r] using (hX'_lim.comp hτ_mono.tendsto_atTop).norm
    have hmr_lim : Tendsto (fun k => (m k : ℝ) * r k) atTop (𝓝 t) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp hr_lim) ε hε] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos k)] at hk
      rw [Real.dist_eq]
      have hfl1 : (m k : ℝ) ≤ t / r k := Int.floor_le _
      have hfl2 : t / r k - 1 < (m k : ℝ) := Int.sub_one_lt_floor _
      have h1 : (m k : ℝ) * r k ≤ t := (le_div_iff₀ (hr_pos k)).mp hfl1
      have h2 : t - r k < (m k : ℝ) * r k :=
        (div_lt_iff₀ (hr_pos k)).mp (by
          rw [sub_div, div_self (hr_pos k).ne']
          exact hfl2)
      rw [abs_lt]
      constructor <;> linarith
    have hmX_lim : Tendsto (fun k => (m k : ℝ) • X' (τ k)) atTop (𝓝 (t • Y₀)) := by
      have hprod := hmr_lim.smul hτ_lim
      refine hprod.congr fun k => ?_
      dsimp only [Function.comp_apply, Y]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hr_pos k).ne', mul_one]
    have hexp_lim : Tendsto (fun k => ofOp (NormedSpace.exp ((m k : ℝ) • X' (τ k))))
        atTop (𝓝 (expM (t • ofOp Y₀))) := by
      have h1 := (continuous_ofOp.tendsto _).comp ((NormedSpace.exp_continuous.tendsto _).comp hmX_lim)
      simpa only [Function.comp_def, expM, toOp_smul, toOp_ofOp] using h1
    refine (isClosed_Hset hH).mem_of_tendsto hexp_lim (Eventually.of_forall fun k => ?_)
    have hXk : expM (ofOp (X' (τ k))) = (h' (τ k)).val := by
      simp [expM, toOp_ofOp, hX'_exp (τ k), ofOp_toOp]
    have heq : ofOp (NormedSpace.exp ((m k : ℝ) • X' (τ k))) =
        expM ((m k : ℝ) • ofOp (X' (τ k))) := by
      simp [expM, toOp_smul, toOp_ofOp]
    rw [heq, expM_zsmul_eq (h' (τ k)) (ofOp (X' (τ k))) hXk (m k)]
    exact ⟨(h' (τ k)) ^ (m k), H.zpow_mem (hh_mem (τ k + K)) (m k), rfl⟩
  intro hbot
  have hmem_bot : ofOp Y₀ ∈ (⊥ : Submodule ℝ (Mat n)) := hbot ▸ hY₀_mem
  exact hY₀_ne ((Submodule.mem_bot ℝ).mp hmem_bot)

/- Part 4: Properness of lieAlg H in so(n) via Givens rotations -/

private def elemSkew (i j : Fin n) : Mat n :=
  Matrix.of fun p q => if p = i ∧ q = j then 1 else if p = j ∧ q = i then -1 else 0

private def diagIJ (i j : Fin n) : Mat n :=
  Matrix.of fun p q => if (p = i ∧ q = i) ∨ (p = j ∧ q = j) then 1 else 0

private lemma elemSkew_mem_so {i j : Fin n} (hij : i ≠ j) : elemSkew i j ∈ soAlg n := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext p q
  simp only [Matrix.transpose_apply, Matrix.neg_apply, elemSkew, Matrix.of_apply]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j <;> simp_all

private noncomputable def givensMat (i j : Fin n) (θ : ℝ) : Mat n :=
  Matrix.of fun p q =>
    if p = i ∧ q = i then Real.cos θ
    else if p = j ∧ q = j then Real.cos θ
    else if p = i ∧ q = j then Real.sin θ
    else if p = j ∧ q = i then -Real.sin θ
    else if p = q then 1 else 0

private lemma givensMat_eq_lin {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    givensMat i j θ = 1 + (Real.cos θ - 1) • diagIJ i j + (Real.sin θ) • elemSkew i j := by
  ext p q
  simp only [givensMat, diagIJ, elemSkew, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j <;> simp_all

private lemma diagIJ_mul_elemSkew {i j : Fin n} (hij : i ≠ j) :
    diagIJ i j * elemSkew i j = elemSkew i j := by
  ext p q
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n, diagIJ i j p k * elemSkew i j k q =
      if k = p then diagIJ i j p p * elemSkew i j p q else 0 := by
    intro k
    by_cases hkp : k = p
    · subst hkp; simp
    · simp only [diagIJ, Matrix.of_apply]
      have hne : ¬ ((p = i ∧ k = i) ∨ (p = j ∧ k = j)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hkp rfl
      simp [hne, hkp]
  rw [Finset.sum_congr rfl fun k _ => hterm k]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, diagIJ, elemSkew, Matrix.of_apply]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j <;> simp_all

private lemma elemSkew_mul_elemSkew {i j : Fin n} (hij : i ≠ j) :
    elemSkew i j * elemSkew i j = -(diagIJ i j) := by
  ext p q
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n, elemSkew i j p k * elemSkew i j k q =
      (if p = i ∧ k = j ∧ q = i then (-1 : ℝ) else 0) +
      (if p = j ∧ k = i ∧ q = j then (-1 : ℝ) else 0) := by
    intro k
    simp only [elemSkew, Matrix.of_apply]
    by_cases hpi : p = i <;> by_cases hpj : p = j <;>
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
      by_cases hqi : q = i <;> by_cases hqj : q = j <;> simp_all
  simp_rw [hterm, Finset.sum_add_distrib]
  have hs1 : (∑ k : Fin n, if p = i ∧ k = j ∧ q = i then (-1 : ℝ) else 0) =
      if p = i ∧ q = i then -1 else 0 := by
    by_cases h : p = i ∧ q = i
    · rcases h with ⟨rfl, rfl⟩; simp
    · have : ∀ k : Fin n, ¬ (p = i ∧ k = j ∧ q = i) := fun _ hk => h ⟨hk.1, hk.2.2⟩
      simp [h, this]
  have hs2 : (∑ k : Fin n, if p = j ∧ k = i ∧ q = j then (-1 : ℝ) else 0) =
      if p = j ∧ q = j then -1 else 0 := by
    by_cases h : p = j ∧ q = j
    · rcases h with ⟨rfl, rfl⟩; simp
    · have : ∀ k : Fin n, ¬ (p = j ∧ k = i ∧ q = j) := fun _ hk => h ⟨hk.1, hk.2.2⟩
      simp [h, this]
  rw [hs1, hs2]
  simp only [Matrix.neg_apply, diagIJ, Matrix.of_apply]
  by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    by_cases hqi : q = i <;> by_cases hqj : q = j <;> simp_all

private lemma givensMat_eq_expM {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    givensMat i j θ = expM (θ • elemSkew i j) := by
  let D : Op n := toOp (diagIJ i j)
  let E : Op n := toOp (elemSkew i j)
  have hDE : D * E = E := by rw [← toOp_mul, diagIJ_mul_elemSkew hij]
  have hEE : E * E = -D := by rw [← toOp_mul, elemSkew_mul_elemSkew hij, toOp_neg]
  let G : ℝ → Op n := fun t => 1 + (Real.cos t - 1) • D + (Real.sin t) • E
  have hGeq : ∀ t : ℝ, toOp (givensMat i j t) = G t := fun t => by
    rw [givensMat_eq_lin hij t, toOp_add, toOp_add, toOp_one, toOp_smul, toOp_smul]
  have hGderiv : ∀ t : ℝ, HasDerivAt G (G t * E) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (1 : Op n)) 0 t := hasDerivAt_const t 1
    have h2 : HasDerivAt (fun s : ℝ => (Real.cos s - 1) • D) ((-Real.sin t) • D) t :=
      ((Real.hasDerivAt_cos t).sub_const 1).smul_const D
    have h3 : HasDerivAt (fun s : ℝ => (Real.sin s) • E) ((Real.cos t) • E) t :=
      (Real.hasDerivAt_sin t).smul_const E
    have h4 := (h1.add h2).add h3
    have hrhs : 0 + (-Real.sin t) • D + (Real.cos t) • E = G t * E := by
      simp only [G, add_mul, one_mul, smul_mul_assoc, hDE, hEE, smul_neg, zero_add]
      module
    rwa [hrhs] at h4
  let F : ℝ → Op n := fun t => G t * NormedSpace.exp (-(t • E))
  have hF0 : F 0 = 1 := by simp [F, G, NormedSpace.exp_zero]
  have hFderiv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • E)))
        ((-E) * NormedSpace.exp (-(t • E))) t := by
      have h := hasDerivAt_exp_smul_at_op (-E) t
      have h' : HasDerivAt (fun s : ℝ => NormedSpace.exp (-(s • E)))
          ((-E) * NormedSpace.exp (t • (-E))) t :=
        h.congr_of_eventuallyEq (Eventually.of_forall fun s => by dsimp only; rw [smul_neg])
      simpa [smul_neg] using h'
    have h3 := ((hGderiv t).mul h2).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hzero : G t * E * NormedSpace.exp (-(t • E)) +
        G t * ((-E) * NormedSpace.exp (-(t • E))) = 0 :=
      ContinuousLinearMap.ext fun v => by simp
    rwa [hzero] at h3
  have hconst : F θ = F 0 := is_const_of_deriv_eq_zero (fun t => (hFderiv t).differentiableAt)
    (fun t => (hFderiv t).deriv) θ 0
  rw [hF0] at hconst
  have hop : G θ = NormedSpace.exp (θ • E) := by
    calc
      G θ = G θ * 1 := (mul_one _).symm
      _ = G θ * (NormedSpace.exp (-(θ • E)) * NormedSpace.exp (θ • E)) := by rw [exp_neg_mul_op]
      _ = F θ * NormedSpace.exp (θ • E) := (mul_assoc _ _ _).symm
      _ = NormedSpace.exp (θ • E) := by rw [hconst, one_mul]
  calc
    givensMat i j θ = ofOp (toOp (givensMat i j θ)) := (ofOp_toOp _).symm
    _ = ofOp (G θ) := by rw [hGeq θ]
    _ = ofOp (NormedSpace.exp (θ • E)) := by rw [hop]
    _ = expM (θ • elemSkew i j) := by simp [expM, E, toOp_smul]

private lemma exists_rot_angle (a b : ℝ) :
    ∃ θ : ℝ, Real.cos θ * a + Real.sin θ * b = Real.sqrt (a ^ 2 + b ^ 2) ∧
      -Real.sin θ * a + Real.cos θ * b = 0 := by
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  by_cases hr : r = 0
  · have hsq : a ^ 2 + b ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity : 0 ≤ a ^ 2 + b ^ 2)).mp hr
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    exact ⟨0, by simp [ha, hb], by simp [ha, hb]⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    let z : ℂ := ⟨a / r, b / r⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      change Real.sqrt ((a / r) ^ 2 + (b / r) ^ 2) = 1
      have h1 : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
        field_simp [hr_pos.ne']
        linarith
      rw [h1, Real.sqrt_one]
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
    refine ⟨z.arg, ?_, ?_⟩
    · have hc : Real.cos z.arg = a / r := by
        have := Complex.cos_arg hz_ne; rw [hz_norm, div_one] at this; exact this
      have hs : Real.sin z.arg = b / r := by
        have := Complex.sin_arg z; rw [hz_norm, div_one] at this; exact this
      rw [hc, hs]
      change a / r * a + b / r * b = r
      field_simp [hr_pos.ne']
      linarith
    · have hc : Real.cos z.arg = a / r := by
        have := Complex.cos_arg hz_ne; rw [hz_norm, div_one] at this; exact this
      have hs : Real.sin z.arg = b / r := by
        have := Complex.sin_arg z; rw [hz_norm, div_one] at this; exact this
      rw [hc, hs]
      ring

private lemma givensMat_mul_apply {i j : Fin n} (hij : i ≠ j) (θ : ℝ) (A : Mat n) (p q : Fin n) :
    (givensMat i j θ * A) p q =
      if p = i then Real.cos θ * A i q + Real.sin θ * A j q
      else if p = j then -Real.sin θ * A i q + Real.cos θ * A j q
      else A p q := by
  rw [Matrix.mul_apply]
  by_cases hpi : p = i
  · subst hpi
    rw [if_pos rfl]
    have hterm : ∀ k : Fin n, givensMat p j θ p k * A k q =
        (if k = p then Real.cos θ * A p q else 0) + (if k = j then Real.sin θ * A j q else 0) := by
      intro k
      simp only [givensMat, Matrix.of_apply]
      by_cases hkp : k = p <;> by_cases hkj : k = j
      · exact absurd (hkp.symm.trans hkj) hij
      · subst hkp; simp [hij]
      · subst hkj; simp [hij, hij.symm]
      · simp [hkp, hkj, Ne.symm hkp]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  · by_cases hpj : p = j
    · subst hpj
      rw [if_neg hpi, if_pos rfl]
      have hterm : ∀ k : Fin n, givensMat i p θ p k * A k q =
          (if k = i then -Real.sin θ * A i q else 0) + (if k = p then Real.cos θ * A p q else 0) := by
        intro k
        simp only [givensMat, Matrix.of_apply]
        by_cases hki : k = i <;> by_cases hkp : k = p
        · exact absurd (hki.symm.trans hkp) hij
        · subst hki; simp [hij, hij.symm]
        · subst hkp; simp [hki]
        · simp [hki, hkp, Ne.symm hkp]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    · rw [if_neg hpi, if_neg hpj]
      have hterm : ∀ k : Fin n, givensMat i j θ p k * A k q = if k = p then A p q else 0 := by
        intro k
        simp only [givensMat, Matrix.of_apply]
        by_cases hkp : k = p
        · subst hkp; simp [hpi, hpj]
        · simp [hpi, hpj, hkp, Ne.symm hkp]
      simp_rw [hterm]
      simp

private lemma eq_one_of_SOGrp_prefix_eq {B : Mat n} (hB : B ∈ SOGrp n)
    (hpref : ∀ p : Fin n, p.val + 1 < n → ∀ q : Fin n,
      B p q = (1 : Mat n) p q ∧ B q p = (1 : Mat n) q p) : B = 1 := by
  have hdiag : ∀ p q : Fin n, p ≠ q → B p q = 0 := by
    intro p q hpq
    by_cases hp : p.val + 1 < n
    · rw [(hpref p hp q).1, Matrix.one_apply_ne hpq]
    · by_cases hq : q.val + 1 < n
      · rw [(hpref q hq p).2, Matrix.one_apply_ne hpq]
      · exfalso
        have : p.val = q.val := by omega
        exact hpq (Fin.ext this)
  have hBdiag : B = Matrix.diagonal (fun p => B p p) := by
    ext p q
    by_cases h : p = q
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, hdiag p q h]
  have hdet : ∏ p : Fin n, B p p = 1 := by
    have h1 := ((mem_SOGrp_iff B).mp hB).2
    rw [hBdiag, Matrix.det_diagonal] at h1
    exact h1
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.one_apply_eq]
    by_cases hp : p.val + 1 < n
    · simpa using (hpref p hp p).1
    · have hother : ∀ r : Fin n, r ≠ p → B r r = 1 := by
        intro r hr
        have hrlt : r.val + 1 < n := by
          have : r.val ≠ p.val := fun h => hr (Fin.ext h)
          omega
        simpa using (hpref r hrlt r).1
      rw [← Finset.mul_prod_erase Finset.univ (fun r => B r r) (Finset.mem_univ p)] at hdet
      have hprod1 : ∏ r ∈ Finset.univ.erase p, B r r = 1 :=
        Finset.prod_eq_one fun r hr => hother r (Finset.mem_erase.mp hr).1
      rw [hprod1, mul_one] at hdet
      exact hdet
  · rw [Matrix.one_apply_ne hpq, hdiag p q hpq]

private lemma lieAlg_lt_so (H : Subgroup (SOGrp n)) (hH : IsClosed (H : Set (SOGrp n)))
    (hne : H ≠ ⊤) : (lieAlg H hH).toSubmodule < (soAlg n).toSubmodule := by
  refine lt_of_le_of_ne (lieAlg_le_so H hH) ?_
  intro heq
  have hexpH : ∀ X ∈ soAlg n, expM X ∈ Hset H := by
    intro X hX
    have hX' : X ∈ lieAlg H hH := by
      change X ∈ (lieAlg H hH).toSubmodule
      rw [heq]; exact hX
    simpa using hX' 1
  have hgivH : ∀ (i j : Fin n), i ≠ j → ∀ θ : ℝ, givensMat i j θ ∈ Hset H := by
    intro i j hij θ
    rw [givensMat_eq_expM hij θ]
    exact hexpH (θ • elemSkew i j) ((soAlg n).smul_mem θ (elemSkew_mem_so hij))
  have hall : ∀ A : SOGrp n, A ∈ H := by
    intro A
    have hstep : ∀ k : ℕ, k ≤ n →
        ∃ Q ∈ Hset H, Q * A.val ∈ SOGrp n ∧
          ∀ p : Fin n, p.val < k → ∀ q : Fin n,
            (Q * A.val) p q = (1 : Mat n) p q ∧ (Q * A.val) q p = (1 : Mat n) q p := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨1, one_mem_Hset H, by simp [A.property], fun p hp => absurd hp (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hkn
        obtain ⟨Q, hQ, hQA_SO, hpref⟩ := ih (by omega)
        by_cases hlast : k + 1 = n
        · have hB1 : Q * A.val = 1 := eq_one_of_SOGrp_prefix_eq hQA_SO (fun p hp => hpref p (by omega))
          refine ⟨Q, hQ, hQA_SO, fun p _ q => ?_⟩
          rw [hB1]; exact ⟨rfl, rfl⟩
        · have hklt : k < n := by omega
          let pk : Fin n := ⟨k, hklt⟩
          have hinner : ∀ m : ℕ, k + 1 ≤ m → m ≤ n →
              ∃ Q' ∈ Hset H, Q' * A.val ∈ SOGrp n ∧
                (∀ p : Fin n, p.val < k → ∀ q : Fin n,
                  (Q' * A.val) p q = (1 : Mat n) p q ∧ (Q' * A.val) q p = (1 : Mat n) q p) ∧
                (∀ j : Fin n, k < j.val → j.val < m → (Q' * A.val) j pk = 0) ∧
                (m = k + 1 ∨ 0 ≤ (Q' * A.val) pk pk) := by
            intro m hkm hmn
            induction m with
            | zero => omega
            | succ m ihm =>
              by_cases hm0 : m = k
              · refine ⟨Q, hQ, hQA_SO, hpref, fun j hj1 hj2 => by omega, Or.inl (by omega)⟩
              · obtain ⟨Q1, hQ1, hQ1_SO, hpref1, hzeros1, _⟩ := ihm (by omega) (by omega)
                have hmlt : m < n := by omega
                let pm : Fin n := ⟨m, hmlt⟩
                have hne_km : pk ≠ pm := fun h => by
                  have := congrArg Fin.val h; dsimp [pk, pm] at this; omega
                obtain ⟨θ, hθ1, hθ2⟩ := exists_rot_angle ((Q1 * A.val) pk pk) ((Q1 * A.val) pm pk)
                let G := givensMat pk pm θ
                have hG_H : G ∈ Hset H := hgivH pk pm hne_km θ
                have hG_SO : G ∈ SOGrp n := by
                  rcases hG_H with ⟨g, _, hg⟩; rw [← hg]; exact g.property
                refine ⟨G * Q1, mul_mem_Hset H hG_H hQ1, ?_, ?_, ?_, Or.inr ?_⟩
                · rw [Matrix.mul_assoc]
                  exact (SOGrp n).mul_mem hG_SO hQ1_SO
                · intro p hp q
                  rw [Matrix.mul_assoc]
                  have hp_ne_k : p ≠ pk := fun h => by
                    have := congrArg Fin.val h; dsimp [pk] at this; omega
                  have hp_ne_m : p ≠ pm := fun h => by
                    have := congrArg Fin.val h; dsimp [pm] at this; omega
                  constructor
                  · rw [givensMat_mul_apply hne_km, if_neg hp_ne_k, if_neg hp_ne_m]
                    exact (hpref1 p hp q).1
                  · rw [givensMat_mul_apply hne_km]
                    split_ifs with hqk hqm
                    · have h1 : (Q1 * A.val) pk p = 0 := by
                        rw [(hpref1 p hp pk).2, Matrix.one_apply_ne (Ne.symm hp_ne_k)]
                      have h2 : (Q1 * A.val) pm p = 0 := by
                        rw [(hpref1 p hp pm).2, Matrix.one_apply_ne (Ne.symm hp_ne_m)]
                      rw [h1, h2, hqk, Matrix.one_apply_ne (Ne.symm hp_ne_k)]
                      ring
                    · have h1 : (Q1 * A.val) pk p = 0 := by
                        rw [(hpref1 p hp pk).2, Matrix.one_apply_ne (Ne.symm hp_ne_k)]
                      have h2 : (Q1 * A.val) pm p = 0 := by
                        rw [(hpref1 p hp pm).2, Matrix.one_apply_ne (Ne.symm hp_ne_m)]
                      rw [h1, h2, hqm, Matrix.one_apply_ne (Ne.symm hp_ne_m)]
                      ring
                    · exact (hpref1 p hp q).2
                · intro j hj1 hj2
                  rw [Matrix.mul_assoc, givensMat_mul_apply hne_km]
                  have hj_ne_k : j ≠ pk := fun h => by
                    have := congrArg Fin.val h; dsimp [pk] at this; omega
                  rw [if_neg hj_ne_k]
                  by_cases hjm : j = pm
                  · rw [if_pos hjm]; exact hθ2
                  · rw [if_neg hjm]
                    have hjlt : j.val < m := by
                      have : j.val ≠ m := fun h => hjm (Fin.ext h)
                      omega
                    exact hzeros1 j hj1 hjlt
                · rw [Matrix.mul_assoc, givensMat_mul_apply hne_km, if_pos rfl, hθ1]
                  exact Real.sqrt_nonneg _
          obtain ⟨Q', hQ', hQ'_SO, hpref', hzeros', hnonneg'⟩ := hinner n (by omega) le_rfl
          have hnonneg : 0 ≤ (Q' * A.val) pk pk := hnonneg'.resolve_left (by omega)
          have hcol_zero : ∀ j : Fin n, j ≠ pk → (Q' * A.val) j pk = 0 := by
            intro j hj
            by_cases hjlt : j.val < k
            · rw [(hpref' j hjlt pk).1, Matrix.one_apply_ne hj]
            · have hjgt : k < j.val := by
                have : j.val ≠ k := fun h => hj (Fin.ext h)
                omega
              exact hzeros' j hjgt j.isLt
          have hcol_norm : ∑ j : Fin n, ((Q' * A.val) j pk) ^ 2 = 1 := by
            have h1 := ((mem_SOGrp_iff _).mp hQ'_SO).1.2
            have hdiag : ((Q' * A.val)ᵀ * (Q' * A.val)) pk pk = 1 := by rw [h1]; simp
            rw [Matrix.mul_apply] at hdiag
            simpa only [Matrix.transpose_apply, sq] using hdiag
          have hkk_sq : ((Q' * A.val) pk pk) ^ 2 = 1 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pk)] at hcol_norm
            have h0 : ∑ j ∈ Finset.univ.erase pk, ((Q' * A.val) j pk) ^ 2 = 0 :=
              Finset.sum_eq_zero fun j hj => by
                rw [hcol_zero j (Finset.mem_erase.mp hj).1]; ring
            linarith
          have hkk : (Q' * A.val) pk pk = 1 := by nlinarith
          have hrow_norm : ∑ q : Fin n, ((Q' * A.val) pk q) ^ 2 = 1 := by
            have h1 := ((mem_SOGrp_iff _).mp hQ'_SO).1.1
            have hdiag : ((Q' * A.val) * (Q' * A.val)ᵀ) pk pk = 1 := by rw [h1]; simp
            rw [Matrix.mul_apply] at hdiag
            simpa only [Matrix.transpose_apply, sq] using hdiag
          have hrow_zero : ∀ q : Fin n, q ≠ pk → (Q' * A.val) pk q = 0 := by
            intro q hq
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pk)] at hrow_norm
            rw [hkk, one_pow] at hrow_norm
            have hsum0 : ∑ r ∈ Finset.univ.erase pk, ((Q' * A.val) pk r) ^ 2 = 0 := by linarith
            have hqsq : ((Q' * A.val) pk q) ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0
                q (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)
            exact sq_eq_zero_iff.mp hqsq
          refine ⟨Q', hQ', hQ'_SO, fun p hp q => ?_⟩
          by_cases hplt : p.val < k
          · exact hpref' p hplt q
          · have hpeq : p = pk := Fin.ext (by dsimp [pk]; omega)
            subst hpeq
            constructor
            · by_cases hq : q = pk
              · subst hq; simpa using hkk
              · rw [Matrix.one_apply_ne (Ne.symm hq), hrow_zero q hq]
            · by_cases hq : q = pk
              · subst hq; simpa using hkk
              · rw [Matrix.one_apply_ne hq, hcol_zero q hq]
    obtain ⟨Q, hQ, _, hpref⟩ := hstep n le_rfl
    have hQA1 : Q * A.val = 1 := by
      ext p q; exact (hpref p p.isLt q).1
    rcases hQ with ⟨g, hg, rfl⟩
    have hAeq : A = g⁻¹ := by
      apply Subtype.ext
      have hmul2 : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
      calc
        A.val = 1 * A.val := (Matrix.one_mul _).symm
        _ = ((g⁻¹).val * g.val) * A.val := by rw [hmul2]
        _ = (g⁻¹).val * (g.val * A.val) := Matrix.mul_assoc _ _ _
        _ = (g⁻¹).val := by rw [hQA1, Matrix.mul_one]
    rw [hAeq]
    exact H.inv_mem hg
  apply hne
  ext A
  simp [hall A]

/- Part 5: Dimension bound, Frobenius inner product, and compact Lie algebra decomposition -/

private lemma finrank_soAlg_le : Module.finrank ℝ (soAlg n) ≤ n * (n - 1) / 2 := by
  let idx := {p : Fin n × Fin n // p.1 < p.2}
  let φ : soAlg n →ₗ[ℝ] (idx → ℝ) :=
    { toFun := fun X p => X.val p.1.1 p.1.2
      map_add' := fun X Y => by ext p; rfl
      map_smul' := fun c X => by ext p; rfl }
  have hinj : Function.Injective φ := by
    intro X Y hXY
    apply Subtype.ext
    ext i j
    have hX : X.valᵀ = -X.val := (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ X.val).mp X.property
    have hY : Y.valᵀ = -Y.val := (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ Y.val).mp Y.property
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact congrFun hXY ⟨(i, j), hij⟩
    · have hXi : X.val i i = -X.val i i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hX i) i
      have hYi : Y.val i i = -Y.val i i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hY i) i
      linarith
    · have hXji : X.val i j = -X.val j i := by
        have := congrFun (congrFun hX j) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
        linarith
      have hYji : Y.val i j = -Y.val j i := by
        have := congrFun (congrFun hY j) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
        linarith
      have hji' : X.val j i = Y.val j i := congrFun hXY ⟨(j, i), hji⟩
      linarith
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_self, mul_one] at hle
  have hcard : Fintype.card idx = n * (n - 1) / 2 := by
    have h1 : Fintype.card idx =
        Fintype.card ↥(Finset.univ.powersetCard 2 : Finset (Finset (Fin n))) := by
      refine Fintype.card_of_bijective (f := fun p : idx =>
        (⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          Finset.card_pair (ne_of_lt p.2)⟩⟩ :
          ↥(Finset.univ.powersetCard 2 : Finset (Finset (Fin n))))) ?_
      constructor
      · intro p q hpq
        have hs : ({p.1.1, p.1.2} : Finset (Fin n)) = {q.1.1, q.1.2} := congrArg Subtype.val hpq
        have hp1 : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) := hs ▸ Finset.mem_insert_self _ _
        have hp2 : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin n)) :=
          hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
        apply Subtype.ext
        rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
        · exfalso; exact (ne_of_lt p.2) (h1.trans h2.symm)
        · exact Prod.ext h1 h2
        · exfalso; exact not_lt_of_gt p.2 (h1 ▸ h2 ▸ q.2)
        · exfalso; exact (ne_of_lt p.2) (h1.trans h2.symm)
      · rintro ⟨S, hS⟩
        obtain ⟨_, hcardS⟩ := Finset.mem_powersetCard.mp hS
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcardS
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨⟨(a, b), hlt⟩, Subtype.ext rfl⟩
        · exact ⟨⟨(b, a), hgt⟩, Subtype.ext (Finset.pair_comm b a)⟩
    rw [h1, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.choose_two_right]
  rw [hcard] at hle
  exact hle

private def frob (X Y : Mat n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, X i j * Y i j

private lemma frob_comm (X Y : Mat n) : frob X Y = frob Y X := by
  simp only [frob, mul_comm]

private lemma frob_add_left (X Y Z : Mat n) : frob (X + Y) Z = frob X Z + frob Y Z := by
  simp only [frob, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frob_smul_left (c : ℝ) (X Y : Mat n) : frob (c • X) Y = c * frob X Y := by
  simp only [frob, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma frob_self_eq_zero {X : Mat n} : frob X X = 0 ↔ X = 0 := by
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp
      hi j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl; simp [frob]

private lemma frob_eq_trace (X Y : Mat n) : frob X Y = (Xᵀ * Y).trace := by
  simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma frob_eq_neg_trace {X : Mat n} (hX : X ∈ soAlg n) (Y : Mat n) :
    frob X Y = -(X * Y).trace := by
  have hXt : Xᵀ = -X := (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ X).mp hX
  rw [frob_eq_trace, hXt, Matrix.neg_mul, Matrix.trace_neg]

private lemma frob_bracket_skew {X Y Z : Mat n} (hX : X ∈ soAlg n) (hY : Y ∈ soAlg n) :
    frob (X * Y - Y * X) Z = -frob Y (X * Z - Z * X) := by
  have hXY : X * Y - Y * X ∈ soAlg n := (soAlg n).lie_mem hX hY
  rw [frob_eq_neg_trace hXY, frob_eq_neg_trace hY, neg_neg]
  have h1 : ((X * Y - Y * X) * Z).trace = (X * (Y * Z)).trace - (Y * (X * Z)).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : (Y * (X * Z - Z * X)).trace = (Y * (X * Z)).trace - (Y * (Z * X)).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  have h3 : (X * (Y * Z)).trace = (Y * (Z * X)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1, h2, h3]
  ring

private def idealOrth {g : LieSubalgebra ℝ (Mat n)} (hg : g.toSubmodule ≤ (soAlg n).toSubmodule)
    (I : LieIdeal ℝ g) : LieIdeal ℝ g where
  carrier := {x : g | ∀ y ∈ I, frob x.val y.val = 0}
  zero_mem' := fun y _ => by simp [frob]
  add_mem' := fun {x1 x2} hx1 hx2 y hy => by
    change frob (x1.val + x2.val) y.val = 0
    rw [frob_add_left, hx1 y hy, hx2 y hy, add_zero]
  smul_mem' := fun c {x} hx y hy => by
    change frob (c • x.val) y.val = 0
    rw [frob_smul_left, hx y hy, mul_zero]
  lie_mem := fun {z x} hx y hy => by
    change frob (z.val * x.val - x.val * z.val) y.val = 0
    rw [frob_bracket_skew (hg z.property) (hg x.property)]
    have hzy : ⁅z, y⁆ ∈ I := I.lie_mem hy
    have h0 := hx ⁅z, y⁆ hzy
    change frob x.val (z.val * y.val - y.val * z.val) = 0 at h0
    rw [h0, neg_zero]

private lemma idealOrth_disjoint {g : LieSubalgebra ℝ (Mat n)}
    (hg : g.toSubmodule ≤ (soAlg n).toSubmodule) (I : LieIdeal ℝ g) :
    I ⊓ idealOrth hg I = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h0 : frob x.val x.val = 0 := hx.2 x hx.1
  have hx0 : x = 0 := Subtype.ext (frob_self_eq_zero.mp h0)
  rw [hx0]
  exact Submodule.zero_mem _

private lemma idealOrth_sup_eq_top {g : LieSubalgebra ℝ (Mat n)}
    (hg : g.toSubmodule ≤ (soAlg n).toSubmodule) (I : LieIdeal ℝ g) :
    I ⊔ idealOrth hg I = ⊤ := by
  let ψ : g →ₗ[ℝ] (I →ₗ[ℝ] ℝ) :=
    { toFun := fun x =>
        { toFun := fun y => frob x.val y.val.val
          map_add' := fun y1 y2 => by
            rw [frob_comm, frob_comm x.val y1.val.val, frob_comm x.val y2.val.val]
            exact frob_add_left y1.val.val y2.val.val x.val
          map_smul' := fun c y => by
            simp only [RingHom.id_apply]
            rw [frob_comm, frob_comm x.val y.val.val]
            exact frob_smul_left c y.val.val x.val }
      map_add' := fun x1 x2 => by
        ext y; exact frob_add_left x1.val x2.val y.val.val
      map_smul' := fun c x => by
        ext y; exact frob_smul_left c x.val y.val.val }
  have hker : LinearMap.ker ψ = (idealOrth hg I : Submodule ℝ g) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.ext_iff]
    constructor
    · intro hx y hy; exact hx ⟨y, hy⟩
    · intro hx y; exact hx y.val y.property
  have hrank := LinearMap.finrank_range_add_finrank_ker ψ
  have hrng_le : Module.finrank ℝ (LinearMap.range ψ) ≤ Module.finrank ℝ (I →ₗ[ℝ] ℝ) :=
    Submodule.finrank_le _
  have hdual : Module.finrank ℝ (I →ₗ[ℝ] ℝ) = Module.finrank ℝ I :=
    Subspace.dual_finrank_eq
  rw [hker] at hrank
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (I : Submodule ℝ g)
    (idealOrth hg I : Submodule ℝ g)
  have hinf : (I : Submodule ℝ g) ⊓ (idealOrth hg I : Submodule ℝ g) = ⊥ :=
    congrArg LieSubmodule.toSubmodule (idealOrth_disjoint hg I)
  rw [hinf, finrank_bot, add_zero] at hdim_sum
  have hsup_ge : Module.finrank ℝ g ≤
      Module.finrank ℝ ((I ⊔ idealOrth hg I : LieIdeal ℝ g) : Submodule ℝ g) := by
    have hsub_eq : ((I ⊔ idealOrth hg I : LieIdeal ℝ g) : Submodule ℝ g) =
        (I : Submodule ℝ g) ⊔ (idealOrth hg I : Submodule ℝ g) := rfl
    have hI_eq : Module.finrank ℝ (I : Submodule ℝ g) = Module.finrank ℝ I := rfl
    rw [hsub_eq, hdim_sum, hI_eq]
    omega
  have htop_sub : ((I ⊔ idealOrth hg I : LieIdeal ℝ g) : Submodule ℝ g) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hsup_ge)
  exact LieSubmodule.toSubmodule_injective htop_sub

private lemma ideal_bracket_eq_bot_of_disjoint {g : LieSubalgebra ℝ (Mat n)}
    {I J : LieIdeal ℝ g} (h : I ⊓ J = ⊥) {x y : g} (hx : x ∈ I) (hy : y ∈ J) : ⁅x, y⁆ = 0 := by
  have h1 : ⁅x, y⁆ ∈ I := by
    rw [← lie_skew]
    exact I.neg_mem (I.lie_mem hx)
  have h2 : ⁅x, y⁆ ∈ J := J.lie_mem hy
  have h3 : ⁅x, y⁆ ∈ I ⊓ J := ⟨h1, h2⟩
  rw [h] at h3
  exact (LieSubmodule.mem_bot _).mp h3

private def idealToSubalg (g : LieSubalgebra ℝ (Mat n)) (I : LieIdeal ℝ g) :
    LieSubalgebra ℝ (Mat n) where
  carrier := {X : Mat n | ∃ x : g, x ∈ I ∧ x.val = X}
  zero_mem' := ⟨0, I.zero_mem, rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, I.add_mem hx hy, rfl⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨c • x, I.smul_mem c hx, rfl⟩
  lie_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨⁅x, y⁆, I.lie_mem hy, rfl⟩

private noncomputable def idealEquivSubalg (g : LieSubalgebra ℝ (Mat n)) (I : LieIdeal ℝ g) :
    I ≃ₗ⁅ℝ⁆ idealToSubalg g I where
  toFun x := ⟨x.val.val, x.val, x.property, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} => rfl
  invFun y := ⟨y.property.choose, y.property.choose_spec.1⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (Exists.choose_spec (⟨x.val, x.property, rfl⟩ : ∃ z : g, z ∈ I ∧ z.val = x.val.val)).2
  right_inv y := by
    apply Subtype.ext
    exact y.property.choose_spec.2

private lemma isSimple_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (h1 : LieAlgebra.IsSimple ℝ L₁) :
    LieAlgebra.IsSimple ℝ L₂ where
  eq_bot_or_eq_top J := by
    let J' : LieIdeal ℝ L₁ :=
      { carrier := e ⁻¹' (J : Set L₂)
        zero_mem' := by simp
        add_mem' := fun {x y} hx hy => by
          change e (x + y) ∈ J
          rw [map_add]
          exact J.add_mem hx hy
        smul_mem' := fun c {x} hx => by
          change e (c • x) ∈ J
          rw [map_smul]
          exact J.smul_mem c hx
        lie_mem := fun {x y} hy => by
          change e ⁅x, y⁆ ∈ J
          rw [e.map_lie]
          exact J.lie_mem hy }
    rcases h1.eq_bot_or_eq_top J' with hbot | htop
    · left
      ext y
      constructor
      · intro hy
        have : e.symm y ∈ J' := by simpa [J'] using hy
        rw [hbot] at this
        have h0 : e.symm y = 0 := (LieSubmodule.mem_bot _).mp this
        have : y = 0 := by rw [← e.apply_symm_apply y, h0, map_zero]
        rw [this]; exact LieSubmodule.zero_mem _
      · intro hy; rw [(LieSubmodule.mem_bot _).mp hy]; exact J.zero_mem
    · right
      ext y
      simp only [LieSubmodule.mem_top, iff_true]
      have : e.symm y ∈ J' := by rw [htop]; trivial
      simpa [J'] using this
  non_abelian := fun hab => h1.non_abelian ⟨fun x y => e.injective (by
    change e ⁅x, y⁆ = e 0
    rw [e.map_lie, map_zero]
    exact hab.trivial (e x) (e y))⟩

private def IsMinimalIdeal {g : LieSubalgebra ℝ (Mat n)} (I : LieIdeal ℝ g) : Prop :=
  I ≠ ⊥ ∧ ∀ J : LieIdeal ℝ g, J ≤ I → J = ⊥ ∨ J = I

private lemma minimal_ideal_isSimple {g : LieSubalgebra ℝ (Mat n)}
    (hg : g.toSubmodule ≤ (soAlg n).toSubmodule)
    (hcenter : ∀ x : g, (∀ y : g, ⁅x, y⁆ = 0) → x = 0)
    {I : LieIdeal ℝ g} (hI : IsMinimalIdeal I) : LieAlgebra.IsSimple ℝ I where
  eq_bot_or_eq_top J := by
    let Jg : LieIdeal ℝ g :=
      { carrier := {x : g | ∃ hx : x ∈ I, (⟨x, hx⟩ : I) ∈ J}
        zero_mem' := ⟨I.zero_mem, J.zero_mem⟩
        add_mem' := by
          rintro x y ⟨hx, hJx⟩ ⟨hy, hJy⟩
          exact ⟨I.add_mem hx hy, J.add_mem hJx hJy⟩
        smul_mem' := by
          rintro c x ⟨hx, hJx⟩
          exact ⟨I.smul_mem c hx, J.smul_mem c hJx⟩
        lie_mem := by
          rintro z x ⟨hx, hJx⟩
          have hz_top : z ∈ (I : Submodule ℝ g) ⊔ (idealOrth hg I : Submodule ℝ g) := by
            have h1 : z ∈ I ⊔ idealOrth hg I := by rw [idealOrth_sup_eq_top hg I]; trivial
            exact h1
          obtain ⟨z1, hz1, z2, hz2, rfl⟩ := Submodule.mem_sup.mp hz_top
          have h2 : ⁅z2, x⁆ = 0 := by
            rw [← lie_skew]
            have := ideal_bracket_eq_bot_of_disjoint (idealOrth_disjoint hg I) hx hz2
            rw [this, neg_zero]
          have h1 : ⁅z1 + z2, x⁆ = ⁅z1, x⁆ := by rw [add_lie, h2, add_zero]
          refine ⟨by rw [h1]; exact I.lie_mem hx, ?_⟩
          have hmem : ⁅(⟨z1, hz1⟩ : I), (⟨x, hx⟩ : I)⁆ ∈ J := J.lie_mem hJx
          convert hmem using 1
          apply Subtype.ext
          exact h1 }
    have hle : Jg ≤ I := fun _ hx => hx.1
    rcases hI.2 Jg hle with hbot | htop
    · left
      ext ⟨x, hx⟩
      constructor
      · intro hJx
        have : x ∈ Jg := ⟨hx, hJx⟩
        rw [hbot] at this
        have hx0 : x = 0 := (LieSubmodule.mem_bot _).mp this
        have : (⟨x, hx⟩ : I) = 0 := Subtype.ext hx0
        rw [this]; exact LieSubmodule.zero_mem _
      · intro h0; rw [(LieSubmodule.mem_bot _).mp h0]; exact J.zero_mem
    · right
      ext ⟨x, hx⟩
      simp only [LieSubmodule.mem_top, iff_true]
      have : x ∈ Jg := by rw [htop]; exact hx
      exact this.2
  non_abelian := fun hab => by
    apply hI.1
    rw [eq_bot_iff]
    intro x hx
    have hx0 : x = 0 := hcenter x fun y => by
      have hy_top : y ∈ (I : Submodule ℝ g) ⊔ (idealOrth hg I : Submodule ℝ g) := by
        have h1 : y ∈ I ⊔ idealOrth hg I := by rw [idealOrth_sup_eq_top hg I]; trivial
        exact h1
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy_top
      rw [lie_add]
      have h1 : ⁅x, y1⁆ = 0 := congrArg Subtype.val (hab.trivial ⟨x, hx⟩ ⟨y1, hy1⟩)
      have h2 : ⁅x, y2⁆ = 0 := ideal_bracket_eq_bot_of_disjoint (idealOrth_disjoint hg I) hx hy2
      rw [h1, h2, add_zero]
    rw [hx0]
    exact LieSubmodule.zero_mem _

private lemma minimal_ideals_orthogonal {g : LieSubalgebra ℝ (Mat n)}
    (hg : g.toSubmodule ≤ (soAlg n).toSubmodule)
    (hcenter : ∀ x : g, (∀ y : g, ⁅x, y⁆ = 0) → x = 0)
    {I J : LieIdeal ℝ g} (hI : IsMinimalIdeal I) (hJ : IsMinimalIdeal J) (hne : I ≠ J)
    {x y : g} (hx : x ∈ I) (hy : y ∈ J) : frob x.val y.val = 0 := by
  have hdisj : I ⊓ J = ⊥ := by
    rcases hI.2 (I ⊓ J) inf_le_left with hbot | htop
    · exact hbot
    · exfalso
      have hIJ : I ≤ J := le_trans (le_of_eq htop.symm) inf_le_right
      rcases hJ.2 I hIJ with hIbot | hIeq
      · exact hI.1 hIbot
      · exact hne hIeq
  have hsimp := minimal_ideal_isSimple hg hcenter hI
  have hder : (⁅I, I⁆ : LieIdeal ℝ g) = I := by
    have hle : (⁅I, I⁆ : LieIdeal ℝ g) ≤ I := LieSubmodule.lie_le_right _ _
    rcases hI.2 ⁅I, I⁆ hle with hbot | heq
    · exfalso
      apply hsimp.non_abelian
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      have hm : ⁅a.val, b.val⁆ ∈ (⁅I, I⁆ : LieIdeal ℝ g) :=
        LieSubmodule.lie_mem_lie a.property b.property
      rw [hbot] at hm
      exact (LieSubmodule.mem_bot _).mp hm
    · exact heq
  have hx' : x ∈ (⁅I, I⁆ : LieIdeal ℝ g).toSubmodule := by
    change x ∈ (⁅I, I⁆ : LieIdeal ℝ g)
    rw [hder]
    exact hx
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span] at hx'
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
  · rintro _ ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
    change frob (a.val * b.val - b.val * a.val) y.val = 0
    rw [frob_bracket_skew (hg a.property) (hg b.property)]
    have h0 : ⁅a, y⁆ = 0 := ideal_bracket_eq_bot_of_disjoint hdisj ha hy
    have h0' : a.val * y.val - y.val * a.val = 0 := congrArg Subtype.val h0
    rw [h0']
    simp [frob]
  · simp [frob]
  · intro u v _ _ hu hv
    change frob (u.val + v.val) y.val = 0
    rw [frob_add_left, hu, hv, add_zero]
  · intro c u _ hu
    change frob (c • u.val) y.val = 0
    rw [frob_smul_left, hu, mul_zero]

private lemma exists_minimal_ideal {g : LieSubalgebra ℝ (Mat n)} (hne : g.toSubmodule ≠ ⊥) :
    ∃ I : LieIdeal ℝ g, IsMinimalIdeal I := by
  classical
  have htop_ne : (⊤ : LieIdeal ℝ g) ≠ ⊥ := by
    intro h
    apply hne
    rw [eq_bot_iff]
    intro X hX
    have hm : (⟨X, hX⟩ : g) ∈ (⊤ : LieIdeal ℝ g) := trivial
    rw [h] at hm
    have h0 : (⟨X, hX⟩ : g) = 0 := (LieSubmodule.mem_bot _).mp hm
    exact (Submodule.mem_bot ℝ).mpr (congrArg Subtype.val h0)
  let P : ℕ → Prop := fun d => ∃ I : LieIdeal ℝ g, I ≠ ⊥ ∧ Module.finrank ℝ I = d
  have hP : ∃ d, P d := ⟨Module.finrank ℝ (⊤ : LieIdeal ℝ g), ⊤, htop_ne, rfl⟩
  let d₀ := Nat.find hP
  obtain ⟨I, hIne, hIdim⟩ := Nat.find_spec hP
  refine ⟨I, hIne, fun J hJI => ?_⟩
  by_cases hJb : J = ⊥
  · exact Or.inl hJb
  · right
    have hle_sub : (J : Submodule ℝ g) ≤ (I : Submodule ℝ g) := hJI
    have hdim_le : Module.finrank ℝ J ≤ Module.finrank ℝ I := Submodule.finrank_mono hle_sub
    have hdim_ge : d₀ ≤ Module.finrank ℝ J := Nat.find_min' hP ⟨J, hJb, rfl⟩
    have hdim_eq : Module.finrank ℝ J = Module.finrank ℝ I := by omega
    exact LieSubmodule.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq hle_sub hdim_eq)

private lemma card_minimal_ideals_le {g : LieSubalgebra ℝ (Mat n)}
    (hg : g.toSubmodule ≤ (soAlg n).toSubmodule)
    (hcenter : ∀ x : g, (∀ y : g, ⁅x, y⁆ = 0) → x = 0) :
    Finite {I : LieIdeal ℝ g // IsMinimalIdeal I} ∧
      Nat.card {I : LieIdeal ℝ g // IsMinimalIdeal I} ≤ Module.finrank ℝ g := by
  classical
  let S := {I : LieIdeal ℝ g // IsMinimalIdeal I}
  have hex : ∀ s : S, ∃ v : g, v ∈ s.val ∧ v ≠ 0 := by
    intro s
    by_contra! hall
    apply s.property.1
    rw [eq_bot_iff]
    intro v hv
    rw [hall v hv]
    exact LieSubmodule.zero_mem _
  choose v hv_mem hv_ne using hex
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have hsum0 : frob (∑ j ∈ t, c j • (v j).val) (v i).val = 0 := by
      have h1 : (∑ j ∈ t, c j • (v j).val) = (∑ j ∈ t, c j • v j).val := by
        simp
      rw [h1, hc]; simp [frob]
    have hlin : ∀ (u : Finset S) (w : Mat n),
        frob (∑ j ∈ u, c j • (v j).val) w = ∑ j ∈ u, c j * frob (v j).val w := by
      intro u w
      induction u using Finset.induction_on with
      | empty => simp [frob]
      | insert a u ha ih =>
        rw [Finset.sum_insert ha, frob_add_left, frob_smul_left, ih, Finset.sum_insert ha]
    rw [hlin] at hsum0
    have hterm : ∑ j ∈ t, c j * frob (v j).val (v i).val = c i * frob (v i).val (v i).val := by
      rw [← Finset.add_sum_erase t _ hi]
      have hrest : ∑ j ∈ t.erase i, c j * frob (v j).val (v i).val = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
          rw [minimal_ideals_orthogonal hg hcenter j.property i.property hne (hv_mem j) (hv_mem i), mul_zero]
      linarith
    rw [hterm] at hsum0
    have hpos : frob (v i).val (v i).val ≠ 0 := fun h0 =>
      hv_ne i (Subtype.ext (frob_self_eq_zero.mp h0))
    exact (mul_eq_zero.mp hsum0).resolve_right hpos
  have hfin : Finite S :=
    Cardinal.lt_aleph0_iff_finite.mp (lt_of_le_of_lt hli.cardinal_le_rank (Module.rank_lt_aleph0 ℝ g))
  let : Fintype S := Fintype.ofFinite S
  refine ⟨hfin, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

private def conjLieEquiv {H : Subgroup (SOGrp n)} {g : LieSubalgebra ℝ (Mat n)}
    (hconj : ∀ a : H, ∀ X ∈ g, a.val.val * X * (a.val⁻¹).val ∈ g) (a : H) :
    g ≃ₗ⁅ℝ⁆ g where
  toFun x := ⟨a.val.val * x.val * (a.val⁻¹).val, hconj a x.val x.property⟩
  map_add' x y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := Subtype.ext (by simp)
  map_lie' := fun {x y} => Subtype.ext (by
    have hmul : (a.val⁻¹).val * a.val.val = 1 := congrArg Subtype.val (inv_mul_cancel a.val)
    change a.val.val * (x.val * y.val - y.val * x.val) * (a.val⁻¹).val =
      (a.val.val * x.val * (a.val⁻¹).val) * (a.val.val * y.val * (a.val⁻¹).val) -
      (a.val.val * y.val * (a.val⁻¹).val) * (a.val.val * x.val * (a.val⁻¹).val)
    calc
      a.val.val * (x.val * y.val - y.val * x.val) * (a.val⁻¹).val
          = a.val.val * x.val * (1 * y.val) * (a.val⁻¹).val -
            a.val.val * y.val * (1 * x.val) * (a.val⁻¹).val := by
              simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = a.val.val * x.val * (((a.val⁻¹).val * a.val.val) * y.val) * (a.val⁻¹).val -
            a.val.val * y.val * (((a.val⁻¹).val * a.val.val) * x.val) * (a.val⁻¹).val := by
              rw [hmul]
      _ = _ := by simp [Matrix.mul_assoc])
  invFun x := ⟨(a.val⁻¹).val * x.val * a.val.val, by
    simpa using hconj a⁻¹ x.val x.property⟩
  left_inv x := Subtype.ext (by
    have h1 : (a.val⁻¹).val * a.val.val = 1 := congrArg Subtype.val (inv_mul_cancel a.val)
    calc
      (a.val⁻¹).val * (a.val.val * x.val * (a.val⁻¹).val) * a.val.val
          = ((a.val⁻¹).val * a.val.val) * x.val * ((a.val⁻¹).val * a.val.val) := by
              simp [Matrix.mul_assoc]
      _ = x.val := by rw [h1]; simp)
  right_inv x := Subtype.ext (by
    have h1 : a.val.val * (a.val⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel a.val)
    calc
      a.val.val * ((a.val⁻¹).val * x.val * a.val.val) * (a.val⁻¹).val
          = (a.val.val * (a.val⁻¹).val) * x.val * (a.val.val * (a.val⁻¹).val) := by
              simp [Matrix.mul_assoc]
      _ = x.val := by rw [h1]; simp)

private def mapIdeal {g : LieSubalgebra ℝ (Mat n)} (e : g ≃ₗ⁅ℝ⁆ g) (I : LieIdeal ℝ g) :
    LieIdeal ℝ g where
  carrier := e '' (I : Set g)
  zero_mem' := ⟨0, I.zero_mem, map_zero e⟩
  add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, I.add_mem hx hy, map_add e x y⟩
  smul_mem' := by rintro c _ ⟨x, hx, rfl⟩; exact ⟨c • x, I.smul_mem c hx, map_smul e c x⟩
  lie_mem := by
    rintro z _ ⟨x, hx, rfl⟩
    refine ⟨⁅e.symm z, x⁆, I.lie_mem hx, ?_⟩
    rw [e.map_lie, e.apply_symm_apply]

private lemma mapIdeal_minimal {g : LieSubalgebra ℝ (Mat n)} (e : g ≃ₗ⁅ℝ⁆ g)
    {I : LieIdeal ℝ g} (hI : IsMinimalIdeal I) : IsMinimalIdeal (mapIdeal e I) := by
  refine ⟨?_, ?_⟩
  · intro hbot
    apply hI.1
    rw [eq_bot_iff]
    intro x hx
    have : e x ∈ mapIdeal e I := ⟨x, hx, rfl⟩
    rw [hbot] at this
    have h0 : e x = 0 := (LieSubmodule.mem_bot _).mp this
    have hx0 : x = 0 := e.injective (h0.trans (map_zero e).symm)
    rw [hx0]; exact LieSubmodule.zero_mem _
  · intro J hJ
    have hle : mapIdeal e.symm J ≤ I := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hJ hy
      have : e.symm y = x := by rw [← hxy, e.symm_apply_apply]
      rwa [this]
    rcases hI.2 (mapIdeal e.symm J) hle with hbot | htop
    · left
      ext y
      constructor
      · intro hy
        have : e.symm y ∈ mapIdeal e.symm J := ⟨y, hy, rfl⟩
        rw [hbot] at this
        have h0 : e.symm y = 0 := (LieSubmodule.mem_bot _).mp this
        have : y = 0 := by rw [← e.apply_symm_apply y, h0, map_zero]
        rw [this]; exact LieSubmodule.zero_mem _
      · intro hy; rw [(LieSubmodule.mem_bot _).mp hy]; exact J.zero_mem
    · right
      ext y
      constructor
      · intro hy; exact hJ hy
      · rintro ⟨x, hx, rfl⟩
        have : x ∈ mapIdeal e.symm J := by rw [htop]; exact hx
        rcases this with ⟨z, hz, hzx⟩
        have : e x = z := by rw [← hzx, e.apply_symm_apply]
        rwa [this]

private theorem main_general (hn : 2 ≤ n) (H : Subgroup (SOGrp n))
    (hH : IsClosed (H : Set (SOGrp n))) (hinf : Infinite H) (hne : H ≠ ⊤) :
    ∃ (K : Subgroup H) (L : LieSubalgebra ℝ (Mat n)),
      0 < K.index ∧ K.index ≤ n * (n - 1) / 2 ∧
      L.toSubmodule ≠ ⊥ ∧ L.toSubmodule < (soAlg n).toSubmodule ∧
      (∀ g : H, g ∈ K → ∀ X ∈ L.toSubmodule, g.val.val * X * (g.val⁻¹).val ∈ L.toSubmodule) ∧
      (IsLieAbelian L ∨ LieAlgebra.IsSimple ℝ L) := by
  classical
  let g : LieSubalgebra ℝ (Mat n) := lieAlg H hH
  have hg_ne : g.toSubmodule ≠ ⊥ := lieAlg_ne_bot H hH hinf
  have hg_lt : g.toSubmodule < (soAlg n).toSubmodule := lieAlg_lt_so H hH hne
  have hg_le : g.toSubmodule ≤ (soAlg n).toSubmodule := hg_lt.le
  have hg_conj : ∀ a : H, ∀ X ∈ g, a.val.val * X * (a.val⁻¹).val ∈ g :=
    fun a _ hX => lieAlg_conj_mem H hH a hX
  have h1_le : 1 ≤ n * (n - 1) / 2 := by
    have : 2 ≤ n * (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      nlinarith
    omega
  by_cases hcent : ∃ x : g, x ≠ 0 ∧ ∀ y : g, ⁅x, y⁆ = 0
  · obtain ⟨x₀, hx₀_ne, hx₀_cent⟩ := hcent
    let L : LieSubalgebra ℝ (Mat n) :=
      { carrier := {X : Mat n | ∃ hX : X ∈ g, ∀ Y ∈ g, X * Y - Y * X = 0}
        zero_mem' := ⟨g.zero_mem, fun Y _ => by simp⟩
        add_mem' := by
          rintro X1 X2 ⟨h1, hc1⟩ ⟨h2, hc2⟩
          refine ⟨g.add_mem h1 h2, fun Y hY => ?_⟩
          have e1 := hc1 Y hY
          have e2 := hc2 Y hY
          calc
            (X1 + X2) * Y - Y * (X1 + X2) = (X1 * Y - Y * X1) + (X2 * Y - Y * X2) := by noncomm_ring
            _ = 0 := by rw [e1, e2, add_zero]
        smul_mem' := by
          rintro c X ⟨hX, hcX⟩
          refine ⟨g.smul_mem c hX, fun Y hY => ?_⟩
          calc
            (c • X) * Y - Y * (c • X) = c • (X * Y - Y * X) := by
              simp [smul_sub]
            _ = 0 := by rw [hcX Y hY, smul_zero]
        lie_mem' := by
          rintro X1 X2 ⟨h1, hc1⟩ ⟨h2, _⟩
          have h0 : X1 * X2 - X2 * X1 = 0 := hc1 X2 h2
          change X1 * X2 - X2 * X1 ∈ _
          rw [h0]
          exact ⟨g.zero_mem, fun Y _ => by simp⟩ }
    refine ⟨⊤, L, ?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩
    · simp
    · simpa using h1_le
    · intro hbot
      have hx_mem : x₀.val ∈ L.toSubmodule := ⟨x₀.property, fun Y hY =>
        congrArg Subtype.val (hx₀_cent ⟨Y, hY⟩)⟩
      rw [hbot] at hx_mem
      exact hx₀_ne (Subtype.ext ((Submodule.mem_bot ℝ).mp hx_mem))
    · exact lt_of_le_of_lt (fun X hX => hX.1) hg_lt
    · intro a _ X hX
      obtain ⟨hXg, hXc⟩ := hX
      refine ⟨hg_conj a X hXg, fun Y hY => ?_⟩
      let Y' : Mat n := (a.val⁻¹).val * Y * a.val.val
      have hY'g : Y' ∈ g := by simpa [Y'] using hg_conj a⁻¹ Y hY
      have h0 : X * Y' - Y' * X = 0 := hXc Y' hY'g
      have hmul1 : a.val.val * (a.val⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel a.val)
      calc
        (a.val.val * X * (a.val⁻¹).val) * Y - Y * (a.val.val * X * (a.val⁻¹).val)
            = a.val.val * (X * Y' - Y' * X) * (a.val⁻¹).val := by
              simp only [Y', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
              have hr1 : a.val.val * (X * ((a.val⁻¹).val * (Y * (a.val.val * (a.val⁻¹).val)))) =
                  a.val.val * (X * ((a.val⁻¹).val * Y)) := by rw [hmul1, Matrix.mul_one]
              have hr2 : a.val.val * ((a.val⁻¹).val * (Y * (a.val.val * (X * (a.val⁻¹).val)))) =
                  Y * (a.val.val * (X * (a.val⁻¹).val)) := by
                rw [← Matrix.mul_assoc a.val.val (a.val⁻¹).val, hmul1, Matrix.one_mul]
              rw [hr1, hr2]
        _ = 0 := by rw [h0]; simp
    · refine ⟨fun X Y => Subtype.ext ?_⟩
      exact X.property.2 Y.val Y.property.1
  · have hcenter : ∀ x : g, (∀ y : g, ⁅x, y⁆ = 0) → x = 0 := by
      intro x hx
      by_contra hne0
      exact hcent ⟨x, hne0, hx⟩
    obtain ⟨I₀, hI₀⟩ := exists_minimal_ideal hg_ne
    let S := {I : LieIdeal ℝ g // IsMinimalIdeal I}
    obtain ⟨hfinS, hcardS⟩ := card_minimal_ideals_le hg_le hcenter
    have : Finite S := hfinS
    let act : MulAction H S :=
      { smul := fun a s => ⟨mapIdeal (conjLieEquiv hg_conj a) s.val,
          mapIdeal_minimal (conjLieEquiv hg_conj a) s.property⟩
        one_smul := fun s => by
          apply Subtype.ext
          ext x
          change (∃ y ∈ s.val, conjLieEquiv hg_conj 1 y = x) ↔ x ∈ s.val
          have h1 : ∀ y : g, conjLieEquiv hg_conj 1 y = y := fun y => Subtype.ext (by
            change (1 : H).val.val * y.val * ((1 : H).val⁻¹).val = y.val
            simp)
          simp [h1]
        mul_smul := fun a b s => by
          apply Subtype.ext
          ext x
          have hcomp : ∀ y : g, conjLieEquiv hg_conj (a * b) y =
              conjLieEquiv hg_conj a (conjLieEquiv hg_conj b y) := fun y => Subtype.ext (by
            change (a * b).val.val * y.val * ((a * b).val⁻¹).val =
              a.val.val * (b.val.val * y.val * (b.val⁻¹).val) * (a.val⁻¹).val
            have hmul : (a * b).val.val = a.val.val * b.val.val := rfl
            have hinv : ((a * b).val⁻¹).val = (b.val⁻¹).val * (a.val⁻¹).val :=
              congrArg Subtype.val (mul_inv_rev a.val b.val)
            rw [hmul, hinv]
            simp [Matrix.mul_assoc])
          constructor
          · rintro ⟨y, hy, rfl⟩
            exact ⟨conjLieEquiv hg_conj b y, ⟨y, hy, rfl⟩, (hcomp y).symm⟩
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
            exact ⟨y, hy, hcomp y⟩ }
    let : MulAction H S := act
    let s₀ : S := ⟨I₀, hI₀⟩
    let K : Subgroup H := MulAction.stabilizer H s₀
    let L : LieSubalgebra ℝ (Mat n) := idealToSubalg g I₀
    have hidx_eq : K.index = Nat.card (MulAction.orbit H s₀) := by
      rw [Subgroup.index_eq_card]
      exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H s₀)).symm
    have horb_pos : 0 < Nat.card (MulAction.orbit H s₀) := by
      have : Nonempty (MulAction.orbit H s₀) := ⟨⟨s₀, MulAction.mem_orbit_self s₀⟩⟩
      exact Nat.card_pos
    have horb_le : Nat.card (MulAction.orbit H s₀) ≤ Nat.card S :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hg_dim_le : Module.finrank ℝ g ≤ n * (n - 1) / 2 :=
      le_trans (Submodule.finrank_mono hg_le) finrank_soAlg_le
    refine ⟨K, L, ?_, ?_, ?_, ?_, ?_, Or.inr ?_⟩
    · rw [hidx_eq]; exact horb_pos
    · rw [hidx_eq]; exact le_trans horb_le (le_trans hcardS hg_dim_le)
    · intro hbot
      apply hI₀.1
      rw [eq_bot_iff]
      intro x hx
      have hm : x.val ∈ L.toSubmodule := ⟨x, hx, rfl⟩
      rw [hbot] at hm
      have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp hm)
      rw [hx0]; exact LieSubmodule.zero_mem _
    · exact lt_of_le_of_lt (by rintro _ ⟨x, _, rfl⟩; exact x.property) hg_lt
    · intro a ha X hX
      rcases hX with ⟨x, hx, rfl⟩
      have hstab : a • s₀ = s₀ := ha
      have hmem : conjLieEquiv hg_conj a x ∈ (a • s₀).val := ⟨x, hx, rfl⟩
      rw [hstab] at hmem
      exact ⟨conjLieEquiv hg_conj a x, hmem, rfl⟩
    · exact isSimple_of_lieEquiv (idealEquivSubalg g I₀)
        (minimal_ideal_isSimple hg_le hcenter hI₀)

end GeneralN

end OMA.Mo464253H3

theorem OMA.solution : OMA.R_mo_464253_R1.H3 := by
  intro H hH hinf hne
  exact OMA.Mo464253H3.main_general (n := 196883) (by omega) H hH hinf hne
