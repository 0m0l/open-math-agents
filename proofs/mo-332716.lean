import OMAStatements.S_mo_332716

open OMA.S_mo_332716
open MeasureTheory Laplacian
open scoped ENNReal NNReal InnerProductSpace ContDiff SchwartzMap LineDeriv Manifold

namespace OMA.P_mo_332716
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

lemma inner_toLp {f g : Space → V} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

lemma pair_bound (B : V →L[ℝ] V →L[ℝ] V) (f g : 𝓢(Space, V)) :
    lpNorm (SchwartzMap.pairing B f g) 2 volume ≤
      ‖B‖ * lpNorm f 4 volume * lpNorm g 4 volume := by
  letI : ENNReal.HolderTriple 4 4 2 := ⟨by
    have h4 : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    rw [h4, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num⟩
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 4) (q := 4) (r := 2)
    (f.memLp 4 volume).aestronglyMeasurable (g.memLp 4 volume).aestronglyMeasurable
    (fun a b => B a b) ‖B‖₊ (Filter.Eventually.of_forall fun x => calc
      ‖B (f x) (g x)‖ ≤ ‖B (f x)‖ * ‖g x‖ := (B (f x)).le_opNorm _
      _ ≤ ‖B‖ * ‖f x‖ * ‖g x‖ := by gcongr; exact B.le_opNorm _)
  have h' := ENNReal.toReal_mono (by finiteness [(f.memLp 4 volume).eLpNorm_ne_top,
    (g.memLp 4 volume).eLpNorm_ne_top]) h
  simpa only [← SchwartzMap.pairing_apply_apply, ENNReal.toReal_mul, ENNReal.coe_toReal,
    coe_nnnorm, toReal_eLpNorm (f.memLp 4 volume).aestronglyMeasurable,
    toReal_eLpNorm (g.memLp 4 volume).aestronglyMeasurable,
    toReal_eLpNorm ((SchwartzMap.pairing B f g).memLp 2 volume).aestronglyMeasurable] using h'

lemma integral_bound (f g : 𝓢(Space, V)) :
    -(lpNorm f 2 volume * lpNorm g 2 volume) ≤ ∫ x, ⟪f x, g x⟫_ℝ := by
  rw [← inner_toLp (f.memLp 2 volume) (g.memLp 2 volume)]
  have h := real_inner_le_norm (-(f.memLp 2 volume).toLp f) ((g.memLp 2 volume).toLp g)
  simpa only [inner_neg_left, norm_neg, Lp.norm_toLp,
    toReal_eLpNorm (f.memLp 2 volume).aestronglyMeasurable,
    toReal_eLpNorm (g.memLp 2 volume).aestronglyMeasurable, neg_le] using h

lemma energy (f : 𝓢(Space, V)) :
    (∫ x, ⟪f x, -(Δ f) x⟫_ℝ) =
    ∑ i : Fin 4, lpNorm ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} f : 𝓢(Space, V)) : Space → V) 2 volume ^ 2 := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ)]
  simp only [SchwartzMap.sum_apply, inner_neg_right, inner_sum, integral_neg]
  rw [integral_finsetSum]
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp_rw [← innerSL_apply_apply ℝ]
    rw [SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left,
      neg_neg]
    change (∫ x, ⟪(∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} f : 𝓢(Space, V)) x,
      (∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} f : 𝓢(Space, V)) x⟫_ℝ) = _
    rw [← inner_toLp ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} f).memLp 2 volume)
      ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} f).memLp 2 volume), real_inner_self_eq_norm_sq,
      Lp.norm_toLp, toReal_eLpNorm ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} f).memLp 2 volume).aestronglyMeasurable]
  · intro i hi
    exact (SchwartzMap.pairing (innerSL ℝ) f (∂_{EuclideanSpace.basisFun (Fin 4) ℝ i}
      (∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} f))).integrable

lemma sob_bound (u : Space → V) (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    lpNorm u 4 volume ≤ (SNormLESNormFDerivOfEqConst V (volume : Measure Space) 2 : ℝ) *
      ∑ i : Fin 4, lpNorm (partialDeriv i u) 2 volume := by
  let f := hc.toSchwartzMap hu
  let D (i : Fin 4) := ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} f
  have hD (i) : (D i : Space → V) = partialDeriv i u := by
    ext x
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv _ _ _
  have hf : MemLp (fderiv ℝ u) 2 volume := (SchwartzMap.fderivCLM ℝ Space V f).memLp 2 volume
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Space)
    (hu.of_le (by simp)) hc (p := 2) (p' := 4) (by norm_num) (by simp [Space]) (by simp [Space]; norm_num)
  have h' := ENNReal.toReal_mono (by finiteness [hf.eLpNorm_ne_top]) h
  rw [toReal_eLpNorm (hu.continuous.aestronglyMeasurable), ENNReal.toReal_mul,
    ENNReal.coe_toReal, toReal_eLpNorm hf.aestronglyMeasurable] at h'
  refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hM : ∀ i : Fin 4, MemLp (fun x => ‖D i x‖) 2 volume := fun i => (D i).memLp 2 volume |>.norm
  calc
    lpNorm (fderiv ℝ u) 2 volume ≤ lpNorm (∑ i : Fin 4, fun x => ‖D i x‖) 2 volume := by
      refine lpNorm_mono_real (memLp_finsetSum' _ fun i _ => hM i) ?_
      intro x
      rw [Finset.sum_apply]
      apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      intro y
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      nth_rw 1 [← b.sum_repr' y, map_sum]
      refine (norm_sum_le _ _).trans ?_
      simp only [map_smul, norm_smul, Real.norm_eq_abs, hD, partialDeriv]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [mul_comm (‖_‖)]
        gcongr
        simpa using abs_real_inner_le_norm (b i) y
    _ ≤ ∑ i : Fin 4, lpNorm (fun x => ‖D i x‖) 2 volume :=
      lpNorm_sum_le (fun i _ => hM i) (by norm_num)
    _ = ∑ i : Fin 4, lpNorm (partialDeriv i u) 2 volume := by
      apply Finset.sum_congr rfl
      intro i _
      rw [lpNorm_norm (D i).continuous.aestronglyMeasurable, hD]

end OMA.P_mo_332716

open OMA.P_mo_332716

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_332716.main := by
  intro V _ _ _ G _ _ _ _ _ _
  intro hinv
  letI : LieGroup (modelWithCornersSelf ℝ V) (minSmoothness ℝ 3) G :=
    LieGroup.of_le (by rw [minSmoothness_of_isRCLikeNormedField])
  letI : Bracket V V := (inferInstance : Bracket (GroupLieAlgebra (modelWithCornersSelf ℝ V) G)
    (GroupLieAlgebra (modelWithCornersSelf ℝ V) G))
  letI : LieRing (Module.End ℝ (GroupLieAlgebra (modelWithCornersSelf ℝ V) G)) :=
    LieRing.ofAssociativeRing
  let L : V →ₗ[ℝ] V →ₗ[ℝ] V := (LieModule.toEnd ℝ
    (GroupLieAlgebra (modelWithCornersSelf ℝ V) G)
    (GroupLieAlgebra (modelWithCornersSelf ℝ V) G)).toLinearMap
  let B : V →L[ℝ] V →L[ℝ] V := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp L)
  let C := (SNormLESNormFDerivOfEqConst V (volume : Measure Space) 2 : ℝ)
  refine ⟨1 / (4 * (‖B‖ + 1) * (C + 1)), by positivity, ?_⟩
  intro A hA hAc hdiv hsmall lam hlam hdisc
  obtain ⟨v, hv, hvg⟩ := hdisc.1
  have hclosed : IsClosed {p : Hilbert V × Hilbert V | 0 ≤ ⟪p.1, p.2⟫_ℝ} :=
    isClosed_le continuous_const (continuous_fst.inner continuous_snd)
  have hsub : operatorGraph A ⊆ {p : Hilbert V × Hilbert V | 0 ≤ ⟪p.1, p.2⟫_ℝ} := by
    apply closure_minimal _ hclosed
    rintro p ⟨u, hu, hc, hum, hLum, rfl⟩
    rw [Set.mem_setOf_eq, inner_toLp hum hLum]
    let f := hc.toSchwartzMap hu
    let a (i : Fin 4) := (hAc i).toSchwartzMap (hA i)
    let D (i : Fin 4) := ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} f
    let E := ∑ i : Fin 4, lpNorm (D i) 2 volume ^ 2
    let M := ∑ i : Fin 4, lpNorm (D i) 2 volume
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hDi (i : Fin 4) : lpNorm (D i) 2 volume ≤ M :=
      Finset.single_le_sum (f := fun j => lpNorm (D j) 2 volume) (fun _ _ => lpNorm_nonneg) (Finset.mem_univ i)
    have hSq : M ^ 2 ≤ 4 * E := by
      simpa [M, E] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 4 => (1 : ℝ))
        (fun i => lpNorm (D i) 2 volume)
    have hSob : lpNorm u 4 volume ≤ C * M := sob_bound u hu hc
    have hterm (i : Fin 4) : -(‖B‖ * lpNorm (A i) 4 volume * (C * M) * M) ≤
        ∫ x, ⟪u x, B (A i x) (D i x)⟫_ℝ := by
      have h := integral_bound (D i) (-(SchwartzMap.pairing B (a i) f))
      have hh := pair_bound B (a i) f
      simp only [SchwartzMap.neg_apply, inner_neg_right, SchwartzMap.pairing_apply_apply] at h
      have heq : (fun x => -⟪D i x, B (a i x) (f x)⟫_ℝ) =
          fun x => ⟪u x, B (A i x) (D i x)⟫_ℝ := by
        funext x
        change -⟪D i x, ⁅A i x, u x⁆⟫_ℝ = ⟪u x, ⁅A i x, D i x⁆⟫_ℝ
        rw [real_inner_comm (⁅A i x, D i x⁆) (u x)]
        exact (eq_neg_of_add_eq_zero_left (hinv (A i x) (D i x) (u x))).symm
      rw [heq] at h
      refine le_trans ?_ h
      change _ ≤ -(lpNorm (D i) 2 volume *
        lpNorm (-(SchwartzMap.pairing B (a i) f : Space → V)) 2 volume)
      rw [lpNorm_neg]
      apply neg_le_neg
      calc
        lpNorm (D i) 2 volume * lpNorm (SchwartzMap.pairing B (a i) f) 2 volume
            ≤ M * (‖B‖ * lpNorm (A i) 4 volume * lpNorm u 4 volume) :=
          mul_le_mul (hDi i) hh lpNorm_nonneg hM
        _ ≤ _ := by
          rw [mul_comm M]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSob (mul_nonneg (norm_nonneg B) lpNorm_nonneg)) hM
    have hLap (x : Space) : (Δ f) x = (Δ u) x := SchwartzMap.laplacian_apply f x
    have henergy : (∫ x, ⟪u x, -(Δ u) x⟫_ℝ) = E := by
      change (∫ x, ⟪f x, -(Δ u) x⟫_ℝ) = E
      simp_rw [← hLap]
      exact energy f
    have hsplit : (∫ x, ⟪u x, differential A u x⟫_ℝ) =
        E + ∑ i : Fin 4, ∫ x, ⟪u x, B (A i x) (D i x)⟫_ℝ := by
      simp only [differential, inner_add_right, inner_sum]
      rw [integral_add, henergy, integral_finsetSum]
      · rfl
      · intro i _
        exact (SchwartzMap.pairing (innerSL ℝ) f (SchwartzMap.pairing B (a i) (D i))).integrable
      · change Integrable (fun x => ⟪f x, -(Δ u) x⟫_ℝ) volume
        simp_rw [← hLap]
        exact (SchwartzMap.pairing (innerSL ℝ) f (-Δ f)).integrable
      · apply integrable_finsetSum
        intro i _
        exact (SchwartzMap.pairing (innerSL ℝ) f (SchwartzMap.pairing B (a i) (D i))).integrable
    rw [hsplit]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    have hsum' : -(‖B‖ * C * coefficientSize A * M ^ 2) ≤
        ∑ i : Fin 4, ∫ x, ⟪u x, B (A i x) (D i x)⟫_ℝ := by
      refine le_trans (le_of_eq ?_) hsum
      rw [Finset.sum_neg_distrib]
      simp only [coefficientSize]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hsize : 0 ≤ coefficientSize A := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
    have hcoef : 4 * (‖B‖ * C * coefficientSize A) ≤ 1 := by
      have hh := (lt_div_iff₀ (show 0 < 4 * (‖B‖ + 1) * (C + 1) by positivity)).mp hsmall
      calc
        _ ≤ coefficientSize A * (4 * (‖B‖ + 1) * (C + 1)) := by
          calc
            _ = coefficientSize A * (4 * ‖B‖ * C) := by ring
            _ ≤ _ := by gcongr <;> linarith
        _ ≤ _ := hh.le
    have hbound : ‖B‖ * C * coefficientSize A * M ^ 2 ≤ E := by
      calc
        _ ≤ ‖B‖ * C * coefficientSize A * (4 * E) := by gcongr
        _ = (4 * (‖B‖ * C * coefficientSize A)) * E := by ring
        _ ≤ E := by simpa using mul_le_mul_of_nonneg_right hcoef hE
    linarith
  have hp := hsub hvg
  change 0 ≤ ⟪v, lam • v⟫_ℝ at hp
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hp
  exact (not_le_of_gt (mul_neg_of_neg_of_pos hlam (sq_pos_of_pos (norm_pos_iff.mpr hv)))) hp
