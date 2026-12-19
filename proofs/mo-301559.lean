import OMAStatements.S_mo_301559
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proof of MathOverflow 301559

Disproof of smoothness via the explicit `C^1` map `f(x) = ||x||^(2 / k) * x` on the open unit ball
`Omega = Metric.ball 0 1` in `EuclideanSpace R (Fin d)`.
-/

namespace OMA

open scoped ENNReal
open S_mo_301559 MeasureTheory

section Helpers

variable (d k : ℕ)

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def fFun (x : Euc d) : Euc d :=
  ((‖x‖ ^ 2 : ℝ) ^ (1 / (k : ℝ))) • x

private noncomputable def dualMap (x : Euc d) : Euc d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v => inner ℝ x v
      map_add' := fun u v => inner_add_right x u v
      map_smul' := fun c v => by simp [inner_smul_right] }
    ‖x‖
    (fun v => by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm x v)

private lemma dualMap_apply (x v : Euc d) : dualMap d x v = inner ℝ x v := rfl

private noncomputable def rankOne (x : Euc d) : Euc d →L[ℝ] Euc d :=
  (dualMap d x).smulRight x

private lemma rankOne_apply (x v : Euc d) : rankOne d x v = inner ℝ x v • x := rfl

private noncomputable def dfFun (x : Euc d) : Euc d →L[ℝ] Euc d :=
  ((‖x‖ ^ 2 : ℝ) ^ (1 / (k : ℝ))) • ContinuousLinearMap.id ℝ (Euc d) +
    ((2 / (k : ℝ)) * (‖x‖ ^ 2 : ℝ) ^ (1 / (k : ℝ) - 1)) • rankOne d x

private lemma dfFun_zero (hk : 1 ≤ k) : dfFun d k 0 = 0 := by
  have hinv : ((k : ℝ)⁻¹) ≠ 0 := by positivity
  refine ContinuousLinearMap.ext fun v => ?_
  simp [dfFun, Real.zero_rpow hinv, rankOne_apply]

private lemma norm_sq_eq_inner (x : Euc d) : ‖x‖ ^ 2 = inner ℝ x x :=
  (real_inner_self_eq_norm_sq x).symm

private lemma hasFDerivAt_norm_sq (x : Euc d) :
    HasFDerivAt (fun y : Euc d => ‖y‖ ^ 2) ((2 : ℝ) • dualMap d x) x := by
  have hinner : (fun y : Euc d => inner ℝ (id y) (id y)) = (fun y : Euc d => ‖y‖ ^ 2) :=
    funext fun y => real_inner_self_eq_norm_sq y
  rw [← hinner]
  refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [fderivInnerCLM_apply, dualMap_apply, real_inner_comm, two_smul]

private lemma hasFDerivAt_fFun (hk : 2 ≤ k) (x : Euc d) :
    HasFDerivAt (fFun d k) (dfFun d k x) x := by
  by_cases hx : x = 0
  · subst hx
    rw [dfFun_zero d k (by omega)]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [fFun, zero_add, sub_zero, zero_apply, norm_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hkpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have hinv : ((k : ℝ)⁻¹) ≠ 0 := by positivity
    have hcont : ContinuousAt (fun y : Euc d => (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ))) 0 := by
      have hc1 : Continuous (fun y : Euc d => (‖y‖ ^ 2 : ℝ)) := continuous_norm.pow 2
      exact (hc1.rpow_const fun _ => Or.inr hkpos.le).continuousAt
    have htend : Filter.Tendsto (fun y : Euc d => (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ))) (nhds 0) (nhds 0) := by
      simpa [Real.zero_rpow hinv] using hcont.tendsto
    filter_upwards [htend.eventually (gt_mem_nhds hc)] with y hy
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right hy.le (norm_nonneg y)
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hrpow : HasDerivAt (fun t : ℝ => t ^ (1 / (k : ℝ)))
        ((1 / (k : ℝ)) * (‖x‖ ^ 2) ^ (1 / (k : ℝ) - 1)) (‖x‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcoeff : HasFDerivAt (fun y : Euc d => (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ)))
        (((1 / (k : ℝ)) * (‖x‖ ^ 2) ^ (1 / (k : ℝ) - 1)) • ((2 : ℝ) • dualMap d x)) x := by
      simpa only [Function.comp_def] using hrpow.comp_hasFDerivAt x (hasFDerivAt_norm_sq d x)
    have hprod := hcoeff.smul (hasFDerivAt_id x)
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [dfFun, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, rankOne_apply,
      dualMap_apply, id_eq, add_comm]
    rw [smul_smul, smul_smul]
    congr 1
    congr 1
    ring

private lemma continuous_rankOne : Continuous (rankOne d) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let M : ℝ := 2 * ‖x‖ + 2
  have hMpos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hMpos), fun {y} hy => ?_⟩
  have hy1 : ‖y - x‖ < 1 := (dist_eq_norm y x ▸ hy).trans_le (min_le_left _ _)
  have hy2 : ‖y - x‖ < ε / M := (dist_eq_norm y x ▸ hy).trans_le (min_le_right _ _)
  have hynorm : ‖y‖ ≤ ‖x‖ + 1 := by
    have := norm_sub_norm_le y x
    linarith
  have hdiff_bound : ‖rankOne d y - rankOne d x‖ ≤ (‖x‖ + ‖y‖) * ‖y - x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hvec : rankOne d y v - rankOne d x v =
        inner ℝ (y - x) v • y + inner ℝ x v • (y - x) := by
      simp only [rankOne_apply, inner_sub_left, sub_smul, smul_sub]
      abel
    rw [sub_apply, hvec]
    calc ‖inner ℝ (y - x) v • y + inner ℝ x v • (y - x)‖
        ≤ ‖inner ℝ (y - x) v • y‖ + ‖inner ℝ x v • (y - x)‖ := norm_add_le _ _
      _ = |inner ℝ (y - x) v| * ‖y‖ + |inner ℝ x v| * ‖y - x‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ (‖y - x‖ * ‖v‖) * ‖y‖ + (‖x‖ * ‖v‖) * ‖y - x‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (y - x) v) (norm_nonneg y))
            (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x v) (norm_nonneg (y - x)))
      _ = (‖x‖ + ‖y‖) * ‖y - x‖ * ‖v‖ := by ring
  rw [dist_eq_norm]
  calc ‖rankOne d y - rankOne d x‖
      ≤ (‖x‖ + ‖y‖) * ‖y - x‖ := hdiff_bound
    _ < M * (ε / M) := by
        have hsum_le : ‖x‖ + ‖y‖ ≤ M := by linarith
        have hpos_m : 0 ≤ ‖x‖ + ‖y‖ := by positivity
        calc (‖x‖ + ‖y‖) * ‖y - x‖
            ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
          _ < M * (ε / M) := mul_lt_mul_of_pos_left hy2 hMpos
    _ = ε := mul_div_cancel₀ ε hMpos.ne'

private lemma continuous_dfFun (hk : 2 ≤ k) : Continuous (dfFun d k) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hkpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have hinv : ((k : ℝ)⁻¹) ≠ 0 := by positivity
    have htend : Filter.Tendsto (fun y : Euc d => (1 + 2 / (k : ℝ)) * (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ)))
        (nhds 0) (nhds 0) := by
      have hcont : Continuous (fun y : Euc d => (1 + 2 / (k : ℝ)) * (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ))) :=
        continuous_const.mul ((continuous_norm.pow 2).rpow_const fun _ => Or.inr hkpos.le)
      simpa [Real.zero_rpow hinv] using hcont.tendsto (0 : Euc d)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
    refine ⟨δ, hδpos, fun {y} hy => ?_⟩
    rw [dfFun_zero d k (by omega), dist_zero_right]
    by_cases hy0 : y = 0
    · subst hy0; simp [dfFun_zero d k (by omega), hε]
    · have hpos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
      have hpow : (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ) - 1) * (‖y‖ ^ 2) = (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ)) := by
        rw [Real.rpow_sub hpos, Real.rpow_one, div_mul_cancel₀ _ hpos.ne']
      have hbound : ‖dfFun d k y‖ ≤ (1 + 2 / (k : ℝ)) * (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ)) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        calc
          ‖dfFun d k y v‖
              ≤ ‖((‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ))) • v‖ +
                ‖((2 / (k : ℝ)) * (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ) - 1)) • (inner ℝ y v • y)‖ :=
                  norm_add_le _ _
          _ ≤ (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ)) * ‖v‖ +
              (2 / (k : ℝ)) * (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ) - 1) * (‖y‖ * ‖v‖ * ‖y‖) := by
                refine add_le_add ?_ ?_
                · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
                · rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc
                    |inner ℝ y v| * ‖y‖ ≤ (‖y‖ * ‖v‖) * ‖y‖ :=
                        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y v) (norm_nonneg y)
                    _ = ‖y‖ * ‖v‖ * ‖y‖ := rfl
          _ = (1 + 2 / (k : ℝ)) * (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ)) * ‖v‖ := by
                have hy2 : ‖y‖ * ‖v‖ * ‖y‖ = (‖y‖ ^ 2) * ‖v‖ := by ring
                rw [hy2, ← mul_assoc ((2 / (k : ℝ)) * _), mul_assoc (2 / (k : ℝ)) _ (‖y‖ ^ 2), hpow]
                ring
      have hyb := hδ hy
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hyb
      exact hbound.trans_lt hyb
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have h1 : ContinuousAt (fun y : Euc d => (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ))) x :=
      ((continuous_norm.pow 2).continuousAt).rpow continuousAt_const (Or.inl hpos.ne')
    have h2 : ContinuousAt (fun y : Euc d => (‖y‖ ^ 2 : ℝ) ^ (1 / (k : ℝ) - 1)) x :=
      ((continuous_norm.pow 2).continuousAt).rpow continuousAt_const (Or.inl hpos.ne')
    have h3 : ContinuousAt (fun y : Euc d => rankOne d y) x :=
      (continuous_rankOne d).continuousAt
    exact (h1.smul continuousAt_const).add ((continuousAt_const.mul h2).smul h3)

private lemma continuous_fFun (hk : 2 ≤ k) : Continuous (fFun d k) := by
  have hkpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  exact ((continuous_norm.pow 2).rpow_const fun _ => Or.inr hkpos.le).smul continuous_id

private lemma isFiniteMeasure_ball :
    IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc d) 1)) :=
  ⟨by simpa [Measure.restrict_apply_univ] using measure_ball_lt_top⟩

private lemma memLp_of_bounded_ball {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : Euc d → G) (hg : Continuous g) (p : ℝ≥0∞) :
    MemLp g p (volume.restrict (Metric.ball (0 : Euc d) 1)) := by
  have hcomp : IsCompact (Metric.closedBall (0 : Euc d) 1) := isCompact_closedBall 0 1
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
  have := isFiniteMeasure_ball d
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (Metric.ball_subset_closedBall hx)

private lemma isWeakFDeriv_ball (hd : 1 ≤ d) (hk : 2 ≤ k) :
    IsWeakFDeriv (Metric.ball (0 : Euc d) 1) (fFun d k) (dfFun d k) := by
  intro φ hφ hsupp htsupp v
  obtain ⟨n, hn⟩ : ∃ n : ℕ, d = n + 1 := ⟨d - 1, by omega⟩
  subst hn
  let e := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  have he : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin (n + 1))
  have he_coe : ∀ w, e.toContinuousLinearMap w = e w := fun _ => rfl
  let R : ℝ := 2
  let a : Fin (n + 1) → ℝ := fun _ => -R
  let b : Fin (n + 1) → ℝ := fun _ => R
  have hle : a ≤ b := fun _ => by norm_num [a, b, R]
  let g : (Fin (n + 1) → ℝ) → Fin (n + 1) → Euc (n + 1) :=
    fun y i => (v i * φ (e y)) • fFun (n + 1) k (e y)
  let g' : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → Euc (n + 1) :=
    fun y => ContinuousLinearMap.pi fun i =>
      (v i) • ((fderiv ℝ φ (e y) ∘L e.toContinuousLinearMap).smulRight (fFun (n + 1) k (e y)) +
        (φ (e y)) • (dfFun (n + 1) k (e y) ∘L e.toContinuousLinearMap))
  have hHc : ContinuousOn g (Set.Icc a b) := by
    refine continuousOn_pi.mpr fun i => ?_
    exact ((continuous_const.mul (hφ.continuous.comp e.continuous)).smul
      ((continuous_fFun (n + 1) k hk).comp e.continuous)).continuousOn
  have hHd : ∀ y ∈ (Set.univ.pi fun i => Set.Ioo (a i) (b i)) \ ∅, HasFDerivAt g (g' y) y := by
    intro y _
    rw [hasFDerivAt_pi]
    intro i
    have hφd : HasFDerivAt (fun z => φ (e z)) (fderiv ℝ φ (e y) ∘L e.toContinuousLinearMap) y :=
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y e.toContinuousLinearMap.hasFDerivAt
    have hfd : HasFDerivAt (fun z => fFun (n + 1) k (e z))
        (dfFun (n + 1) k (e y) ∘L e.toContinuousLinearMap) y :=
      (hasFDerivAt_fFun (n + 1) k hk (e y)).comp y e.toContinuousLinearMap.hasFDerivAt
    have hsmul := (hφd.const_mul (v i)).smul hfd
    refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, he_coe, smul_add, smul_smul, smul_eq_mul]
    exact add_comm _ _
  have hHi : IntegrableOn (fun y => ∑ i, (g' y) (Pi.single i 1) i) (Set.Icc a b) volume := by
    have hcont : Continuous (fun y => ∑ i, (g' y) (Pi.single i 1) i) := by
      refine continuous_finsetSum _ fun i _ => ?_
      have hc1 : Continuous (fun y => fderiv ℝ φ (e y) (e (Pi.single i 1)) • fFun (n + 1) k (e y)) :=
        (((hφ.continuous_fderiv (by simp)).comp e.continuous).clm_apply continuous_const).smul
          ((continuous_fFun (n + 1) k hk).comp e.continuous)
      have hc2 : Continuous (fun y => φ (e y) • dfFun (n + 1) k (e y) (e (Pi.single i 1))) :=
        (hφ.continuous.comp e.continuous).smul
          (((continuous_dfFun (n + 1) k hk).comp e.continuous).clm_apply continuous_const)
      have hg'_eq : (fun y => (g' y) (Pi.single i 1) i) = fun y =>
          v i • (fderiv ℝ φ (e y) (e (Pi.single i 1)) • fFun (n + 1) k (e y) +
            φ (e y) • dfFun (n + 1) k (e y) (e (Pi.single i 1))) := by
        ext y
        simp only [g', ContinuousLinearMap.pi_apply, smul_apply,
          add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, he_coe]
      rw [hg'_eq]
      exact (continuous_const (y := v i)).smul (hc1.add hc2)
    exact hcont.continuousOn.integrableOn_Icc
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hle g g' ∅
    Set.countable_empty hHc hHd hHi
  have hbdry : ∀ i : Fin (n + 1),
      (∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          g (i.insertNth (b i) x) i) = 0 ∧
      (∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          g (i.insertNth (a i) x) i) = 0 := by
    have hzero : ∀ (i : Fin (n + 1)) (c : ℝ) (hc : 1 ≤ |c|) (x : Fin n → ℝ),
        φ (e (i.insertNth c x)) = 0 := by
      intro i c hc x
      by_contra hne
      have hmem : e (i.insertNth c x) ∈ Metric.ball (0 : Euc (n + 1)) 1 :=
        htsupp (subset_tsupport φ hne)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      have hcoord : |e (i.insertNth c x) i| ≤ ‖e (i.insertNth c x)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (e (i.insertNth c x)) i
      have heq : e (i.insertNth c x) i = c := by simp [e]
      rw [heq] at hcoord
      linarith
    intro i
    refine ⟨?_, ?_⟩
    · simp [g, hzero i (b i) (by norm_num [b, R])]
    · simp [g, hzero i (a i) (by norm_num [a, R])]
  have hsum_zero : ∫ y in Set.Icc a b, ∑ i, (g' y) (Pi.single i 1) i = 0 := by
    rw [hdiv]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(hbdry i).1, (hbdry i).2, sub_self]
  have hsum_eq : ∀ y : Fin (n + 1) → ℝ,
      ∑ i, (g' y) (Pi.single i 1) i =
        fderiv ℝ φ (e y) v • fFun (n + 1) k (e y) + φ (e y) • dfFun (n + 1) k (e y) v := by
    intro y
    have hv : ∑ i : Fin (n + 1), v i • e (Pi.single i 1) = v := by
      ext j
      simp [e, Pi.single_apply]
    calc
      ∑ i, (g' y) (Pi.single i 1) i
          = ∑ i, ((v i * fderiv ℝ φ (e y) (e (Pi.single i 1))) • fFun (n + 1) k (e y) +
              (v i * φ (e y)) • dfFun (n + 1) k (e y) (e (Pi.single i 1))) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [g', ContinuousLinearMap.pi_apply, smul_apply,
              add_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.comp_apply, he_coe, smul_add, smul_smul]
      _ = (∑ i, (v i * fderiv ℝ φ (e y) (e (Pi.single i 1))) • fFun (n + 1) k (e y)) +
            (∑ i, (v i * φ (e y)) • dfFun (n + 1) k (e y) (e (Pi.single i 1))) :=
            Finset.sum_add_distrib
      _ = fderiv ℝ φ (e y) v • fFun (n + 1) k (e y) + φ (e y) • dfFun (n + 1) k (e y) v := by
            have hv1 : fderiv ℝ φ (e y) v =
                ∑ i, v i * fderiv ℝ φ (e y) (e (Pi.single i 1)) := by
              conv_lhs => rw [← hv]
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, smul_eq_mul]
            have hv2 : dfFun (n + 1) k (e y) v =
                ∑ i, v i • dfFun (n + 1) k (e y) (e (Pi.single i 1)) := by
              conv_lhs => rw [← hv]
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul]
            rw [hv1, hv2, Finset.sum_smul, Finset.smul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_smul, mul_comm (v i)]
  simp_rw [hsum_eq] at hsum_zero
  have hpre : e ⁻¹' (Metric.ball (0 : Euc (n + 1)) 1) ⊆ Set.Icc a b := by
    intro y hy
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hy
    rw [Set.mem_Icc]
    constructor <;> intro i
    · have hcoord : |y i| ≤ ‖e y‖ := by
        simpa [e, Real.norm_eq_abs] using (PiLp.norm_apply_le (e y) i)
      have hlt : |y i| < 1 := hcoord.trans_lt hy
      linarith [abs_lt.mp hlt]
    · have hcoord : |y i| ≤ ‖e y‖ := by
        simpa [e, Real.norm_eq_abs] using (PiLp.norm_apply_le (e y) i)
      have hlt : |y i| < 1 := hcoord.trans_lt hy
      linarith [abs_lt.mp hlt]
  have hvanish : ∀ y, y ∉ e ⁻¹' (Metric.ball (0 : Euc (n + 1)) 1) →
      fderiv ℝ φ (e y) v • fFun (n + 1) k (e y) + φ (e y) • dfFun (n + 1) k (e y) v = 0 := by
    intro y hy
    have hnot : e y ∉ tsupport φ := fun hmem => hy (htsupp hmem)
    have hφ0 : φ (e y) = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hfd0 : fderiv ℝ φ (e y) = 0 := by
      have hzero_on : ∀ᶠ z in nhds (e y), φ z = 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      exact (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const _ _) hzero_on).fderiv
    simp [hφ0, hfd0]
  have heq_set :
      ∫ y in Set.Icc a b,
          (fderiv ℝ φ (e y) v • fFun (n + 1) k (e y) + φ (e y) • dfFun (n + 1) k (e y) v) =
        ∫ y in e ⁻¹' (Metric.ball (0 : Euc (n + 1)) 1),
          (fderiv ℝ φ (e y) v • fFun (n + 1) k (e y) + φ (e y) • dfFun (n + 1) k (e y) v) := by
    rw [← integral_indicator measurableSet_Icc,
      ← integral_indicator (measurableSet_ball.preimage e.continuous.measurable)]
    congr 1
    ext y
    by_cases hy : y ∈ e ⁻¹' (Metric.ball (0 : Euc (n + 1)) 1)
    · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (hpre hy)]
    · by_cases hyIcc : y ∈ Set.Icc a b
      · simp [Set.indicator_of_mem hyIcc, Set.indicator_of_notMem hy, hvanish y hy]
      · simp [Set.indicator_of_notMem hyIcc, Set.indicator_of_notMem hy]
  rw [heq_set] at hsum_zero
  have he_inv :
      ∫ y in e ⁻¹' (Metric.ball (0 : Euc (n + 1)) 1),
          (fderiv ℝ φ (e y) v • fFun (n + 1) k (e y) + φ (e y) • dfFun (n + 1) k (e y) v) =
        ∫ x in Metric.ball (0 : Euc (n + 1)) 1,
          (fderiv ℝ φ x v • fFun (n + 1) k x + φ x • dfFun (n + 1) k x v) := by
    rw [← MeasurePreserving.setIntegral_preimage_emb he e.toHomeomorph.measurableEmbedding _ _]
  rw [he_inv] at hsum_zero
  have hi1 : IntegrableOn (fun x => fderiv ℝ φ x v • fFun (n + 1) k x)
      (Metric.ball (0 : Euc (n + 1)) 1) volume := by
    have hc : Continuous (fun x => fderiv ℝ φ x v • fFun (n + 1) k x) :=
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
        (continuous_fFun (n + 1) k hk))
    have := isFiniteMeasure_ball (n + 1)
    exact (memLp_of_bounded_ball (n + 1) _ hc 1).integrable le_rfl
  have hi2 : IntegrableOn (fun x => φ x • dfFun (n + 1) k x v)
      (Metric.ball (0 : Euc (n + 1)) 1) volume := by
    have hc : Continuous (fun x => φ x • dfFun (n + 1) k x v) :=
      hφ.continuous.smul ((continuous_dfFun (n + 1) k hk).clm_apply continuous_const)
    have := isFiniteMeasure_ball (n + 1)
    exact (memLp_of_bounded_ball (n + 1) _ hc 1).integrable le_rfl
  rw [integral_add hi1 hi2] at hsum_zero
  exact eq_neg_of_add_eq_zero_left hsum_zero

private lemma det_dfFun_pos (_hd : 1 ≤ d) (hk : 2 ≤ k) (x : Euc d) (hx : x ≠ 0) :
    0 < (dfFun d k x).det := by
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  let c : ℝ := (‖x‖ ^ 2 : ℝ) ^ (1 / (k : ℝ))
  have hcpos : 0 < c := Real.rpow_pos_of_pos hpos _
  let β : ℝ := (2 / (k : ℝ)) / (‖x‖ ^ 2)
  have hβpos : 0 < β := by positivity
  let P : Euc d →L[ℝ] Euc d := rankOne d x
  let A : ℝ → (Euc d →L[ℝ] Euc d) := fun t => ContinuousLinearMap.id ℝ (Euc d) + (t * β) • P
  have hPP : P.comp P = (‖x‖ ^ 2) • P := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [P, ContinuousLinearMap.comp_apply, smul_apply,
      rankOne_apply, inner_smul_right, norm_sq_eq_inner d x]
    rw [mul_comm, ← smul_smul]
  have hA1 : dfFun d k x = c • A 1 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hpow : (‖x‖ ^ 2 : ℝ) ^ (1 / (k : ℝ) - 1) = c / (‖x‖ ^ 2) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    simp only [dfFun, A, P, c, β, smul_apply, add_apply,
      ContinuousLinearMap.id_apply, rankOne_apply, one_mul, smul_add, smul_smul]
    rw [hpow]
    congr 1
    congr 1
    ring
  have hdet_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).det ≠ 0 := by
    intro t ht
    have hdenom : 0 < 1 + t * β * (‖x‖ ^ 2) := by
      have : 0 ≤ t * β * (‖x‖ ^ 2) := mul_nonneg (mul_nonneg ht.1 hβpos.le) hpos.le
      linarith
    let B : Euc d →L[ℝ] Euc d :=
      ContinuousLinearMap.id ℝ (Euc d) - ((t * β) / (1 + t * β * (‖x‖ ^ 2))) • P
    have hAB : (A t).comp B = ContinuousLinearMap.id ℝ (Euc d) := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hPv : P (P v) = (‖x‖ ^ 2) • P v := by
        have h := ContinuousLinearMap.ext_iff.mp hPP v
        simpa [ContinuousLinearMap.comp_apply] using h
      simp only [A, B, ContinuousLinearMap.comp_apply, add_apply,
        sub_apply, smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul, hPv]
      have hcoeff : t * β - (t * β) / (1 + t * β * ‖x‖ ^ 2) -
          t * β * ((t * β) / (1 + t * β * ‖x‖ ^ 2) * ‖x‖ ^ 2) = 0 := by
        field_simp [hdenom.ne']
        ring
      trans v + (t * β - (t * β) / (1 + t * β * ‖x‖ ^ 2) -
          t * β * ((t * β) / (1 + t * β * ‖x‖ ^ 2) * ‖x‖ ^ 2)) • P v
      · simp only [smul_add, smul_smul]
        module
      · rw [hcoeff, zero_smul, add_zero]
    have hmul : (A t).det * B.det = 1 := by
      have h1 : (A t).det * B.det = ((A t).comp B).det := by
        simp [ContinuousLinearMap.det, ← LinearMap.det_comp]
      rw [h1, hAB]
      simp [ContinuousLinearMap.det]
    intro h0
    rw [h0, zero_mul] at hmul
    norm_num at hmul
  have hcont_det : Continuous (fun t : ℝ => (A t).det) := by
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    have hmat : Continuous (fun t : ℝ => LinearMap.toMatrix b.toBasis b.toBasis (A t).toLinearMap) := by
      refine continuous_matrix fun i j => ?_
      have hA_cont : Continuous A := continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
      have hcomp : Continuous (fun t => b.repr ((A t) (b j)) i) :=
        (((b.repr.continuous.comp (hA_cont.clm_apply continuous_const))).comp continuous_id) |>
          fun h => (PiLp.continuous_apply _ _ i).comp h
      simpa [LinearMap.toMatrix_apply] using hcomp
    have heq : (fun t => (A t).det) = (fun t => (LinearMap.toMatrix b.toBasis b.toBasis (A t).toLinearMap).det) := by
      ext t
      simp [ContinuousLinearMap.det, LinearMap.det_toMatrix]
    rw [heq]
    exact hmat.matrix_det
  have hA1_pos : 0 < (A 1).det := by
    by_contra hle
    push Not at hle
    have hA0 : (A 0).det = 1 := by simp [A, ContinuousLinearMap.det]
    have hmem : (0 : ℝ) ∈ Set.Icc (A 1).det (A 0).det := ⟨hle, by linarith⟩
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont_det.continuousOn hmem
    exact hdet_ne t ht htz
  rw [hA1]
  have hd_det : (c • A 1).det = c ^ d * (A 1).det := by
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      finrank_euclideanSpace_fin]
  rw [hd_det]
  exact mul_pos (pow_pos hcpos d) hA1_pos

private noncomputable def quadOpAux (_hk : 2 ≤ k) (x y : Euc d)
    (ω : Euc d [⋀^Fin k]→L[ℝ] ℝ) : Euc d [⋀^Fin k]→L[ℝ] ℝ where
  toFun v := (inner ℝ x y) * ω v +
    ((2 : ℝ) / k) * ∑ j : Fin k, (inner ℝ x (v j)) * ω (Function.update v j y)
  map_update_add' := by
    intro inst v j v₁ v₂
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    have hsum : ∑ i : Fin k, inner ℝ x ((Function.update v j (v₁ + v₂)) i) *
          ω (Function.update (Function.update v j (v₁ + v₂)) i y) =
        (∑ i : Fin k, inner ℝ x ((Function.update v j v₁) i) *
          ω (Function.update (Function.update v j v₁) i y)) +
        (∑ i : Fin k, inner ℝ x ((Function.update v j v₂) i) *
          ω (Function.update (Function.update v j v₂) i y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp [Function.update_self, Function.update_idem, inner_add_right, add_mul]
      · have h1 : Function.update (Function.update v j (v₁ + v₂)) i y =
            Function.update (Function.update v i y) j (v₁ + v₂) :=
          Function.update_comm (Ne.symm hij) (v₁ + v₂) y v
        have h2 : Function.update (Function.update v j v₁) i y =
            Function.update (Function.update v i y) j v₁ :=
          Function.update_comm (Ne.symm hij) v₁ y v
        have h3 : Function.update (Function.update v j v₂) i y =
            Function.update (Function.update v i y) j v₂ :=
          Function.update_comm (Ne.symm hij) v₂ y v
        rw [Function.update_of_ne hij, Function.update_of_ne hij, Function.update_of_ne hij,
          h1, h2, h3, ω.map_update_add, mul_add]
    simp only [ω.map_update_add, mul_add]
    rw [hsum]
    ring
  map_update_smul' := by
    intro inst v j c u
    obtain rfl : inst = instDecidableEqFin k := Subsingleton.elim _ _
    have hsum : ∑ i : Fin k, inner ℝ x ((Function.update v j (c • u)) i) *
          ω (Function.update (Function.update v j (c • u)) i y) =
        c * ∑ i : Fin k, inner ℝ x ((Function.update v j u) i) *
          ω (Function.update (Function.update v j u) i y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp [Function.update_self, Function.update_idem, inner_smul_right, mul_assoc]
      · have h1 : Function.update (Function.update v j (c • u)) i y =
            Function.update (Function.update v i y) j (c • u) :=
          Function.update_comm (Ne.symm hij) (c • u) y v
        have h2 : Function.update (Function.update v j u) i y =
            Function.update (Function.update v i y) j u :=
          Function.update_comm (Ne.symm hij) u y v
        rw [Function.update_of_ne hij, Function.update_of_ne hij, h1, h2,
          ω.map_update_smul, smul_eq_mul]
        ring
    simp only [ω.map_update_smul, smul_eq_mul]
    rw [hsum]
    ring
  cont := by
    refine Continuous.add (continuous_const.mul ω.cont)
      (continuous_const.mul (continuous_finsetSum _ fun j _ => ?_))
    refine Continuous.mul (continuous_const.inner (continuous_apply j)) ?_
    refine ω.cont.comp (continuous_pi fun i => ?_)
    by_cases hij : i = j
    · subst hij
      have hfn : (fun v : Fin k → Euc d => Function.update v i y i) = fun _ => y :=
        funext fun v => Function.update_self i y v
      rw [hfn]
      exact continuous_const
    · have hfn : (fun v : Fin k → Euc d => Function.update v j y i) = fun v => v i :=
        funext fun v => Function.update_of_ne hij y v
      rw [hfn]
      exact continuous_apply i
  map_eq_zero_of_eq' := by
    intro v a b hvab hab
    have h1 : ω v = 0 := ω.map_eq_zero_of_eq v hvab hab
    have h2 : ∑ j : Fin k, inner ℝ x (v j) * ω (Function.update v j y) = 0 := by
      have hterm : ∀ j : Fin k, j ≠ a → j ≠ b →
          inner ℝ x (v j) * ω (Function.update v j y) = 0 := by
        intro j hja hjb
        have hzero : ω (Function.update v j y) = 0 := by
          refine ω.map_eq_zero_of_eq (Function.update v j y) ?_ hab
          simp [Function.update_of_ne (Ne.symm hja), Function.update_of_ne (Ne.symm hjb), hvab]
        rw [hzero, mul_zero]
      have hpair : inner ℝ x (v a) * ω (Function.update v a y) +
          inner ℝ x (v b) * ω (Function.update v b y) = 0 := by
        have hsw : Function.update v b y = (Function.update v a y) ∘ Equiv.swap a b := by
          ext i
          by_cases hia : i = a
          · subst hia
            simp [Function.update_of_ne hab, Function.update_of_ne (Ne.symm hab),
              Equiv.swap_apply_left, hvab]
          · by_cases hib : i = b
            · subst hib
              simp [Function.update_self, Equiv.swap_apply_right]
            · simp [Function.update_of_ne hia, Function.update_of_ne hib,
                Equiv.swap_apply_of_ne_of_ne hia hib]
        have hms : ω ((Function.update v a y) ∘ Equiv.swap a b) = -ω (Function.update v a y) :=
          ω.toAlternatingMap.map_swap (Function.update v a y) hab
        rw [hsw, hms, hvab]
        ring
      have hsplit : ∑ j : Fin k, inner ℝ x (v j) * ω (Function.update v j y) =
          (inner ℝ x (v a) * ω (Function.update v a y) +
            inner ℝ x (v b) * ω (Function.update v b y)) +
          ∑ j ∈ Finset.univ.erase a |>.erase b,
            inner ℝ x (v j) * ω (Function.update v j y) := by
        have ha : a ∈ Finset.univ := Finset.mem_univ a
        have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hb, add_assoc]
      rw [hsplit, hpair, zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjb := (Finset.mem_erase.mp hj).1
      have hja := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      exact hterm j hja hjb
    rw [h1, mul_zero, zero_add, h2, mul_zero]

private lemma quadOpAux_apply (hk : 2 ≤ k) (x y : Euc d)
    (ω : Euc d [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → Euc d) :
    quadOpAux d k hk x y ω v = (inner ℝ x y) * ω v +
      ((2 : ℝ) / k) * ∑ j : Fin k, (inner ℝ x (v j)) * ω (Function.update v j y) := rfl

private lemma quadOpAux_opNorm_le (hk : 2 ≤ k) (x y : Euc d) (ω : Euc d [⋀^Fin k]→L[ℝ] ℝ) :
    ‖quadOpAux d k hk x y ω‖ ≤ ((1 + 2 / (k : ℝ) * k) * ‖x‖ * ‖y‖) * ‖ω‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hb1 : |inner ℝ x y * ω v| ≤ (‖x‖ * ‖y‖ * ‖ω‖) * ∏ i : Fin k, ‖v i‖ := by
    rw [abs_mul]
    calc
      |inner ℝ x y| * |ω v| ≤ (‖x‖ * ‖y‖) * (‖ω‖ * ∏ i : Fin k, ‖v i‖) :=
        mul_le_mul (abs_real_inner_le_norm x y) (ω.le_opNorm v) (abs_nonneg _) (by positivity)
      _ = (‖x‖ * ‖y‖ * ‖ω‖) * ∏ i : Fin k, ‖v i‖ := by ring
  have hb2 : |((2 : ℝ) / k) * ∑ j : Fin k, inner ℝ x (v j) * ω (Function.update v j y)| ≤
      ((2 / (k : ℝ) * k) * ‖x‖ * ‖y‖ * ‖ω‖) * ∏ i : Fin k, ‖v i‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (k : ℝ))]
    calc
      (2 / (k : ℝ)) * |∑ j : Fin k, inner ℝ x (v j) * ω (Function.update v j y)|
          ≤ (2 / (k : ℝ)) * ∑ j : Fin k, |inner ℝ x (v j) * ω (Function.update v j y)| :=
            mul_le_mul_of_nonneg_left
              (Finset.abs_sum_le_sum_abs (fun j => inner ℝ x (v j) * ω (Function.update v j y)) Finset.univ)
              (by positivity)
      _ ≤ (2 / (k : ℝ)) * ∑ _j : Fin k, (‖x‖ * ‖y‖ * ‖ω‖ * ∏ i : Fin k, ‖v i‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
            have hprod : ∏ i : Fin k, ‖Function.update v j y i‖ =
                ‖y‖ * ∏ i ∈ Finset.univ.erase j, ‖v i‖ := by
              rw [← Finset.mul_prod_erase Finset.univ (fun i => ‖Function.update v j y i‖) (Finset.mem_univ j),
                Function.update_self]
              congr 1
              refine Finset.prod_congr rfl fun i hi => ?_
              rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
            have hprod_v : ‖v j‖ * ∏ i ∈ Finset.univ.erase j, ‖v i‖ = ∏ i : Fin k, ‖v i‖ :=
              Finset.mul_prod_erase Finset.univ (fun i => ‖v i‖) (Finset.mem_univ j)
            rw [abs_mul]
            calc
              |inner ℝ x (v j)| * |ω (Function.update v j y)|
                  ≤ (‖x‖ * ‖v j‖) * (‖ω‖ * ∏ i : Fin k, ‖Function.update v j y i‖) :=
                    mul_le_mul (abs_real_inner_le_norm x (v j)) (ω.le_opNorm _) (abs_nonneg _) (by positivity)
              _ = ‖x‖ * ‖y‖ * ‖ω‖ * (‖v j‖ * ∏ i ∈ Finset.univ.erase j, ‖v i‖) := by
                    rw [hprod]; ring
              _ = ‖x‖ * ‖y‖ * ‖ω‖ * ∏ i : Fin k, ‖v i‖ := by rw [hprod_v]
      _ = ((2 / (k : ℝ) * k) * ‖x‖ * ‖y‖ * ‖ω‖) * ∏ i : Fin k, ‖v i‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc
    ‖quadOpAux d k hk x y ω v‖
        ≤ |inner ℝ x y * ω v| +
          |((2 : ℝ) / k) * ∑ j : Fin k, inner ℝ x (v j) * ω (Function.update v j y)| :=
            norm_add_le _ _
    _ ≤ ((1 + 2 / (k : ℝ) * k) * ‖x‖ * ‖y‖) * ‖ω‖ * ∏ i : Fin k, ‖v i‖ := by
          linarith

private noncomputable def quadOpCLM (hk : 2 ≤ k) (x y : Euc d) :
    (Euc d [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (Euc d [⋀^Fin k]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ω => quadOpAux d k hk x y ω
      map_add' := fun ω₁ ω₂ => by
        refine ContinuousAlternatingMap.ext fun v => ?_
        have hadd : ∀ (α β : Euc d [⋀^Fin k]→L[ℝ] ℝ) w, (α + β) w = α w + β w := fun _ _ _ => rfl
        simp only [quadOpAux_apply, hadd, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c ω => by
        refine ContinuousAlternatingMap.ext fun v => ?_
        have hsmul : ∀ (a : ℝ) (α : Euc d [⋀^Fin k]→L[ℝ] ℝ) w, (a • α) w = a * α w :=
          fun _ _ _ => rfl
        simp only [quadOpAux_apply, hsmul, RingHom.id_apply]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
    ((1 + 2 / (k : ℝ) * k) * ‖x‖ * ‖y‖)
    (quadOpAux_opNorm_le d k hk x y)

private lemma quadOpCLM_apply (hk : 2 ≤ k) (x y : Euc d)
    (ω : Euc d [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → Euc d) :
    quadOpCLM d k hk x y ω v = quadOpAux d k hk x y ω v := rfl

private noncomputable def quadLeft (hk : 2 ≤ k) (y : Euc d) :
    Euc d →ₗ[ℝ] ((Euc d [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (Euc d [⋀^Fin k]→L[ℝ] ℝ)) where
  toFun x := quadOpCLM d k hk x y
  map_add' x₁ x₂ := by
    refine ContinuousLinearMap.ext fun ω => ContinuousAlternatingMap.ext fun v => ?_
    have hadd : ∀ (α β : Euc d [⋀^Fin k]→L[ℝ] ℝ) w, (α + β) w = α w + β w := fun _ _ _ => rfl
    simp only [add_apply, hadd, quadOpCLM_apply, quadOpAux_apply, inner_add_left, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    refine ContinuousLinearMap.ext fun ω => ContinuousAlternatingMap.ext fun v => ?_
    have hsmul : ∀ (a : ℝ) (α : Euc d [⋀^Fin k]→L[ℝ] ℝ) w, (a • α) w = a * α w :=
      fun _ _ _ => rfl
    simp only [RingHom.id_apply, smul_apply, hsmul, quadOpCLM_apply, quadOpAux_apply,
      inner_smul_left, starRingEnd_apply, star_trivial]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring

private noncomputable def quadRight (hk : 2 ≤ k) (x : Euc d) :
    Euc d →ₗ[ℝ] ((Euc d [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (Euc d [⋀^Fin k]→L[ℝ] ℝ)) where
  toFun y := quadOpCLM d k hk x y
  map_add' y₁ y₂ := by
    refine ContinuousLinearMap.ext fun ω => ContinuousAlternatingMap.ext fun v => ?_
    have hadd : ∀ (α β : Euc d [⋀^Fin k]→L[ℝ] ℝ) w, (α + β) w = α w + β w := fun _ _ _ => rfl
    simp only [add_apply, hadd, quadOpCLM_apply, quadOpAux_apply, inner_add_right,
      ω.map_update_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    refine ContinuousLinearMap.ext fun ω => ContinuousAlternatingMap.ext fun v => ?_
    have hsmul : ∀ (a : ℝ) (α : Euc d [⋀^Fin k]→L[ℝ] ℝ) w, (a • α) w = a * α w :=
      fun _ _ _ => rfl
    simp only [RingHom.id_apply, smul_apply, hsmul, quadOpCLM_apply, quadOpAux_apply,
      inner_smul_right, ω.map_update_smul, smul_eq_mul]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring

private lemma extPowerPullback_dfFun (hk : 2 ≤ k) (x : Euc d) :
    extPowerPullback k (dfFun d k x) = quadOpCLM d k hk x x := by
  refine ContinuousLinearMap.ext fun ω => ContinuousAlternatingMap.ext fun v => ?_
  change ω (fun i => dfFun d k x (v i)) = quadOpAux d k hk x x ω v
  by_cases hx : x = 0
  · subst hx
    rw [dfFun_zero d k (by omega)]
    have hzero : ω (fun _ : Fin k => (0 : Euc d)) = 0 := by
      let i0 : Fin k := ⟨0, by omega⟩
      have hupd := ω.map_update_smul (fun _ : Fin k => (0 : Euc d)) i0 (0 : ℝ) 0
      have heq : Function.update (fun _ : Fin k => (0 : Euc d)) i0 ((0 : ℝ) • (0 : Euc d)) =
          fun _ => 0 := by
        ext i; by_cases hi : i = i0 <;> simp [hi]
      rw [heq, zero_smul] at hupd
      exact hupd
    simp [quadOpAux_apply, hzero]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    let r : ℝ := ‖x‖ ^ 2
    let a : ℝ := r ^ (1 / (k : ℝ))
    let b : ℝ := (2 / (k : ℝ)) * r ^ (1 / (k : ℝ) - 1)
    have hk_pos : (0 : ℝ) < k := by positivity
    have ha_pow : a ^ k = r := by
      calc a ^ k = a ^ (k : ℝ) := (Real.rpow_natCast a k).symm
        _ = r ^ ((1 / (k : ℝ)) * (k : ℝ)) := by
            dsimp only [a]
            rw [← Real.rpow_mul hpos.le]
        _ = r := by rw [one_div_mul_cancel hk_pos.ne', Real.rpow_one]
    have hab_pow : a ^ (k - 1) * b = 2 / (k : ℝ) := by
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      calc a ^ (k - 1) * b
          = a ^ ((k - 1 : ℕ) : ℝ) * ((2 / (k : ℝ)) * r ^ (1 / (k : ℝ) - 1)) := by
              rw [Real.rpow_natCast]
        _ = (2 / (k : ℝ)) * (r ^ ((1 / (k : ℝ)) * ((k : ℝ) - 1)) * r ^ (1 / (k : ℝ) - 1)) := by
              dsimp only [a]
              rw [hsub, ← Real.rpow_mul hpos.le]
              ring
        _ = (2 / (k : ℝ)) * r ^ ((1 / (k : ℝ)) * ((k : ℝ) - 1) + (1 / (k : ℝ) - 1)) := by
              rw [← Real.rpow_add hpos]
        _ = (2 / (k : ℝ)) * r ^ (0 : ℝ) := by
              congr 2; field_simp [hk_pos.ne']; ring
        _ = 2 / (k : ℝ) := by simp
    let m₁ : Fin k → Euc d := fun i => a • v i
    let m₂ : Fin k → Euc d := fun i => (b * inner ℝ x (v i)) • x
    have hsplit_arg : (fun i => dfFun d k x (v i)) = m₁ + m₂ := by
      ext i
      simp only [dfFun, m₁, m₂, a, b, r, Pi.add_apply, add_apply,
        smul_apply, ContinuousLinearMap.id_apply, rankOne_apply, smul_smul]
    rw [hsplit_arg]
    change ω.toContinuousMultilinearMap (m₁ + m₂) = _
    rw [ω.toContinuousMultilinearMap.map_add_univ]
    let term : Finset (Fin k) → ℝ := fun s => ω (s.piecewise m₁ m₂)
    have hterm_univ : term Finset.univ = inner ℝ x x * ω v := by
      change ω (Finset.univ.piecewise m₁ m₂) = _
      have heq : Finset.univ.piecewise m₁ m₂ = fun i => a • v i := by
        ext i; simp [m₁]
      rw [heq]
      have hsmul : ω (fun i => a • v i) = (∏ _i : Fin k, a) * ω v :=
        ω.toContinuousMultilinearMap.toMultilinearMap.map_smul_univ (fun _ : Fin k => a) v
      rw [hsmul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ha_pow,
        ← norm_sq_eq_inner d x]
    have hterm_erase : ∀ j : Fin k,
        term (Finset.univ.erase j) = (2 / (k : ℝ)) * (inner ℝ x (v j) * ω (Function.update v j x)) := by
      intro j
      change ω ((Finset.univ.erase j).piecewise m₁ m₂) = _
      let c : Fin k → ℝ := fun i => if i = j then b * inner ℝ x (v j) else a
      have heq : (Finset.univ.erase j).piecewise m₁ m₂ = fun i => c i • Function.update v j x i := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [c, m₂]
        · simp [c, m₁, hij]
      rw [heq]
      have hsmul : ω (fun i => c i • Function.update v j x i) =
          (∏ i : Fin k, c i) * ω (Function.update v j x) :=
        ω.toContinuousMultilinearMap.toMultilinearMap.map_smul_univ c (Function.update v j x)
      have hprod : ∏ i : Fin k, c i = a ^ (k - 1) * (b * inner ℝ x (v j)) := by
        rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j)]
        have hrest : ∏ i ∈ Finset.univ.erase j, c i = a ^ (k - 1) := by
          have hcongr : ∏ i ∈ Finset.univ.erase j, c i = ∏ _i ∈ Finset.univ.erase j, a :=
            Finset.prod_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
          rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
            Finset.card_univ, Fintype.card_fin]
        have hcj : c j = b * inner ℝ x (v j) := if_pos rfl
        rw [hcj, hrest, mul_comm]
      rw [hsmul, hprod]
      calc (a ^ (k - 1) * (b * inner ℝ x (v j))) * ω (Function.update v j x)
          = (a ^ (k - 1) * b) * (inner ℝ x (v j) * ω (Function.update v j x)) := by ring
        _ = (2 / (k : ℝ)) * (inner ℝ x (v j) * ω (Function.update v j x)) := by rw [hab_pow]
    let S₀ : Finset (Finset (Fin k)) :=
      insert Finset.univ (Finset.univ.image fun j : Fin k => Finset.univ.erase j)
    have hzero_outside : ∀ s ∈ (Finset.univ : Finset (Finset (Fin k))), s ∉ S₀ → term s = 0 := by
      intro s _ hs
      have hne_univ : s ≠ Finset.univ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
      have hne_erase : ∀ j : Fin k, s ≠ Finset.univ.erase j := fun j h =>
        hs (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩))
      have hcard_ge : 2 ≤ (Finset.univ \ s).card := by
        by_contra hlt
        push Not at hlt
        have hlt_or : (Finset.univ \ s).card = 0 ∨ (Finset.univ \ s).card = 1 := by omega
        rcases hlt_or with h0 | h1
        · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.univ_subset_iff] at h0
          exact hne_univ h0
        · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
          apply hne_erase j
          ext i
          by_cases hij : i = j
          · rw [hij]
            have : j ∈ Finset.univ \ s := hj ▸ Finset.mem_singleton_self j
            simp [(Finset.mem_sdiff.mp this).2]
          · have hnot : i ∉ Finset.univ \ s := by rw [hj, Finset.mem_singleton]; exact hij
            simp [hij]
            by_contra hnis
            exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnis⟩)
      obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ s).card)
      have hj₁' : j₁ ∉ s := (Finset.mem_sdiff.mp hj₁).2
      have hj₂' : j₂ ∉ s := (Finset.mem_sdiff.mp hj₂).2
      let u : Fin k → Euc d := fun i => if i ∈ s then a • v i else x
      let g : Fin k → ℝ := fun i => if i ∈ s then 1 else b * inner ℝ x (v i)
      have heq : s.piecewise m₁ m₂ = fun i => g i • u i := by
        ext i
        by_cases his : i ∈ s
        · simp [u, g, m₁, his]
        · simp [u, g, m₂, his]
      change ω (s.piecewise m₁ m₂) = 0
      rw [heq]
      have hsmul : ω (fun i => g i • u i) = (∏ i : Fin k, g i) * ω u :=
        ω.toContinuousMultilinearMap.toMultilinearMap.map_smul_univ g u
      have hu : u j₁ = u j₂ := by simp [u, hj₁', hj₂']
      have hωu : ω u = 0 := ω.map_eq_zero_of_eq u hu hjne
      rw [hsmul, hωu, mul_zero]
    change ∑ s : Finset (Fin k), term s = quadOpAux d k hk x x ω v
    rw [← Finset.sum_subset (Finset.subset_univ S₀) hzero_outside]
    have hnot_mem : Finset.univ ∉ (Finset.univ.image fun j : Fin k => Finset.univ.erase j) := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j
      rw [← hj] at this
      exact (Finset.notMem_erase j Finset.univ) this
    have hinj : Function.Injective (fun j : Fin k => (Finset.univ : Finset (Fin k)).erase j) := by
      intro j₁ j₂ h
      dsimp only at h
      by_contra hne
      have : j₁ ∈ Finset.univ.erase j₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j₁⟩
      rw [← h] at this
      exact Finset.notMem_erase j₁ Finset.univ this
    calc ∑ s ∈ S₀, term s
        = term Finset.univ +
            ∑ s ∈ Finset.univ.image (fun j : Fin k => Finset.univ.erase j), term s :=
          Finset.sum_insert hnot_mem
      _ = inner ℝ x x * ω v + ∑ j : Fin k, term (Finset.univ.erase j) := by
          rw [hterm_univ, Finset.sum_image (fun j₁ _ j₂ _ h => hinj h)]
      _ = inner ℝ x x * ω v +
            ∑ j : Fin k, ((2 / (k : ℝ)) * (inner ℝ x (v j) * ω (Function.update v j x))) := by
          congr 1
          exact Finset.sum_congr rfl fun j _ => hterm_erase j
      _ = quadOpAux d k hk x x ω v := by
          simp [quadOpAux_apply, Finset.mul_sum]

private lemma contDiff_smul_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Euc d → ℝ) (T : F) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x => g x • T) :=
  hg.smul contDiff_const

private lemma contDiff_extPower_dfFun (hk : 2 ≤ k) :
    ContDiffOn ℝ ⊤ (fun x => extPowerPullback k (dfFun d k x)) (Metric.ball 0 1) := by
  let coord : Fin d → (Euc d →L[ℝ] ℝ) := fun i =>
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
  let basisVec : Fin d → Euc d := fun i =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single i 1)
  have hbasis : ∀ x : Euc d, x = ∑ i : Fin d, (coord i x) • basisVec i := by
    intro x
    ext j
    simp [coord, basisVec, Pi.single_apply]
  have hquad_eq : (fun x : Euc d => extPowerPullback k (dfFun d k x)) = fun x : Euc d =>
      ∑ i : Fin d, ∑ l : Fin d, ((coord i x) * (coord l x)) •
        quadOpCLM d k hk (basisVec i) (basisVec l) := by
    refine funext fun x => ?_
    rw [extPowerPullback_dfFun d k hk x]
    have hL : quadOpCLM d k hk x x = quadLeft d k hk x x := rfl
    rw [hL]
    conv_lhs =>
      arg 2
      rw [hbasis x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    have hR : quadLeft d k hk x (basisVec i) = quadRight d k hk (basisVec i) x := rfl
    rw [hR]
    conv_lhs =>
      arg 2
      arg 2
      rw [hbasis x]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_smul]
    rfl
  rw [hquad_eq]
  refine (ContDiff.sum fun i _ => ContDiff.sum fun l _ => ?_).contDiffOn
  exact contDiff_smul_const d _ (quadOpCLM d k hk (basisVec i) (basisVec l))
    ((coord i).contDiff.mul (coord l).contDiff)

private lemma not_contDiffOn_fFun (hd : 3 ≤ d) (hk : 2 ≤ k) :
    ¬ ContDiffOn ℝ ⊤ (fFun d k) (Metric.ball 0 1) := by
  intro hcd
  have hcdAt : ContDiffAt ℝ ⊤ (fFun d k) 0 :=
    hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  let i0 : Fin d := ⟨0, by omega⟩
  let e0 : Euc d := EuclideanSpace.basisFun (Fin d) ℝ i0
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i0
  let L : ℝ →L[ℝ] Euc d := (ContinuousLinearMap.id ℝ ℝ).smulRight e0
  let R : Euc d →L[ℝ] ℝ := dualMap d e0
  let γ : ℝ → ℝ := fun t => R (fFun d k (L t))
  have hcdAt' : ContDiffAt ℝ ⊤ (fFun d k) (L 0) := by
    simpa only [map_zero] using hcdAt
  have hfL_cd : ContDiffAt ℝ ⊤ (fun t => fFun d k (L t)) 0 :=
    hcdAt'.comp 0 L.contDiff.contDiffAt
  have hγ : ContDiffAt ℝ ⊤ γ 0 :=
    R.contDiff.contDiffAt.comp 0 hfL_cd
  have hfd_cd : ContDiffAt ℝ (1 : ℕ) (fderiv ℝ γ) 0 :=
    hγ.fderiv_right (by simp : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ ⊤)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ γ) 0 :=
    hfd_cd.differentiableAt (by simp)
  have hderiv_diff : DifferentiableAt ℝ (deriv γ) 0 := by
    have hfun : deriv γ = fun t => fderiv ℝ γ t 1 := funext fun t => rfl
    rw [hfun]
    exact hfd_diff.clm_apply (differentiableAt_const 1)
  have hderiv_eq : ∀ t : ℝ, deriv γ t = (1 + 2 / (k : ℝ)) * (t ^ 2 : ℝ) ^ (1 / (k : ℝ)) := by
    intro t
    have hL : HasDerivAt L e0 t := by
      simpa [L] using L.hasFDerivAt.hasDerivAt
    have hf := hasFDerivAt_fFun d k hk (L t)
    have hcomp : HasDerivAt γ (R (dfFun d k (L t) e0)) t :=
      (R.hasFDerivAt.comp (L t) hf).comp_hasDerivAt t hL
    rw [hcomp.deriv]
    have hLt_norm : ‖t • e0‖ ^ 2 = t ^ 2 := by
      simp [norm_smul, he0_norm]
    have hee : inner ℝ e0 e0 = 1 := by
      rw [real_inner_self_eq_norm_sq, he0_norm]; norm_num
    by_cases ht : t = 0
    · subst ht
      have hinv : ((k : ℝ)⁻¹) ≠ 0 := by positivity
      simp [L, R, dualMap_apply, dfFun_zero d k (by omega), Real.zero_rpow hinv]
    · have hpos : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have hpow : (t ^ 2 : ℝ) ^ (1 / (k : ℝ) - 1) * t ^ 2 = (t ^ 2 : ℝ) ^ (1 / (k : ℝ)) := by
        rw [Real.rpow_sub hpos, Real.rpow_one, div_mul_cancel₀ _ hpos.ne']
      simp only [R, L, dfFun, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        add_apply, smul_apply, dualMap_apply, rankOne_apply, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial, hee, mul_one,
        inner_add_right]
      rw [hLt_norm]
      calc (t ^ 2 : ℝ) ^ (1 / (k : ℝ)) +
            (2 / (k : ℝ)) * (t ^ 2 : ℝ) ^ (1 / (k : ℝ) - 1) * (t * t)
          = (t ^ 2 : ℝ) ^ (1 / (k : ℝ)) +
            (2 / (k : ℝ)) * ((t ^ 2 : ℝ) ^ (1 / (k : ℝ) - 1) * t ^ 2) := by ring
        _ = (t ^ 2 : ℝ) ^ (1 / (k : ℝ)) + (2 / (k : ℝ)) * (t ^ 2 : ℝ) ^ (1 / (k : ℝ)) := by rw [hpow]
        _ = (1 + 2 / (k : ℝ)) * (t ^ 2 : ℝ) ^ (1 / (k : ℝ)) := by ring
  let ψ : ℝ → ℝ := fun t => (t ^ 2 : ℝ) ^ (1 / (k : ℝ))
  have hc_pos : (0 : ℝ) < 1 + 2 / (k : ℝ) := by positivity
  have hψ_diff : DifferentiableAt ℝ ψ 0 := by
    have hfun : ψ = fun t => (1 + 2 / (k : ℝ))⁻¹ * deriv γ t := by
      ext t
      rw [hderiv_eq t, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    rw [hfun]
    exact hderiv_diff.const_mul _
  have hψ_even : ∀ t, ψ (-t) = ψ t := fun t => by simp [ψ]
  let D : ℝ := deriv ψ 0
  have hD : HasDerivAt ψ D 0 := hψ_diff.hasDerivAt
  have hinv : ((k : ℝ)⁻¹) ≠ 0 := by positivity
  have hψ0 : ψ 0 = 0 := by
    simp [ψ, Real.zero_rpow hinv]
  have hD0 : D = 0 := by
    have hsl := hasDerivAt_iff_tendsto_slope.mp hD
    have ht_pos : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall fun m => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
    have ht_neg : Filter.Tendsto (fun m : ℕ => -((1 : ℝ) / ((m : ℝ) + 1))) Filter.atTop
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      have ht0 : Filter.Tendsto (fun m : ℕ => -((1 : ℝ) / ((m : ℝ) + 1))) Filter.atTop (nhds 0) := by
        simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      refine ⟨ht0, Filter.Eventually.of_forall fun m => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero]
      positivity
    have hlim1 : Filter.Tendsto (fun m : ℕ => slope ψ 0 ((1 : ℝ) / ((m : ℝ) + 1)))
        Filter.atTop (nhds D) := hsl.comp ht_pos
    have hlim2 : Filter.Tendsto (fun m : ℕ => slope ψ 0 (-((1 : ℝ) / ((m : ℝ) + 1))))
        Filter.atTop (nhds D) := hsl.comp ht_neg
    have hlim2' : Filter.Tendsto (fun m : ℕ => -slope ψ 0 ((1 : ℝ) / ((m : ℝ) + 1)))
        Filter.atTop (nhds (-D)) := hlim1.neg
    have heq_neg : (fun m : ℕ => slope ψ 0 (-((1 : ℝ) / ((m : ℝ) + 1)))) =
        fun m : ℕ => -slope ψ 0 ((1 : ℝ) / ((m : ℝ) + 1)) := by
      ext m
      simp [slope_def_field, hψ_even, div_neg]
    rw [heq_neg] at hlim2
    have hDeq : D = -D := tendsto_nhds_unique hlim2 hlim2'
    linarith
  have hD0' : HasDerivAt ψ 0 0 := hD0 ▸ hD
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t⁻¹ • (ψ (0 + t) - ψ 0) < 1 :=
    hD0'.tendsto_slope_zero_right.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδpos)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have ht_lt_δ : t < δ := (min_le_right _ _).trans_lt (half_lt_self hδpos)
  have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact ht_lt_δ
  have hslope_lt : t⁻¹ • (ψ (0 + t) - ψ 0) < 1 := hδ ⟨ht_mem, ht_pos⟩
  rw [zero_add, hψ0, sub_zero, smul_eq_mul, ← div_eq_inv_mul] at hslope_lt
  have hψt_ge : t ≤ ψ t := by
    have h1 : ψ t = t ^ (2 / (k : ℝ)) := by
      calc ((t ^ 2 : ℝ) ^ (1 / (k : ℝ)))
          = ((t ^ (2 : ℝ)) ^ (1 / (k : ℝ))) := by norm_cast
        _ = t ^ ((2 : ℝ) * (1 / (k : ℝ))) := (Real.rpow_mul ht_pos.le _ _).symm
        _ = t ^ (2 / (k : ℝ)) := by ring_nf
    rw [h1]
    have hexp_le : (2 : ℝ) / k ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hk
    calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (2 / (k : ℝ)) := Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt_one.le hexp_le
  have hge_one : 1 ≤ ψ t / t := (one_le_div ht_pos).mpr hψt_ge
  linarith

end Helpers

end OMA

open OMA S_mo_301559 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_301559.main := by
  intro d k hd hk _hkd _hodd p _hp
  refine ⟨Metric.ball 0 1, fFun d k, dfFun d k, Metric.isOpen_ball,
    ⟨0, Metric.mem_ball_self zero_lt_one⟩, ?_, ?_,
    contDiff_extPower_dfFun d k hk, not_contDiffOn_fFun d k hd hk⟩
  · refine ⟨memLp_of_bounded_ball d (fFun d k) (continuous_fFun d k hk) p,
      memLp_of_bounded_ball d (dfFun d k) (continuous_dfFun d k hk) p,
      isWeakFDeriv_ball d k (by omega) hk⟩
  · have h_nontriv : Nontrivial (Euc d) := by
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      have h0 : (b ⟨0, by omega⟩) ≠ 0 := by
        have hn := b.orthonormal.1 ⟨0, by omega⟩
        intro hzero
        rw [hzero, norm_zero] at hn
        norm_num at hn
      exact ⟨⟨b ⟨0, by omega⟩, 0, h0⟩⟩
    have h_ae : ∀ᵐ x ∂(volume : Measure (Euc d)), x ≠ 0 := by
      rw [ae_iff]
      simp [measure_singleton]
    exact MeasureTheory.ae_restrict_of_ae (h_ae.mono fun x hx =>
      det_dfFun_pos d k (by omega) hk x hx)
